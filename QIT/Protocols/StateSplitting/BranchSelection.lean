/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.LocalBranch
public import QIT.Protocols.StateSplitting.BranchBudget

/-!
# Selecting a physical splitting branch

The integer gain determines the resource request before the common register
size is chosen. When the merging threshold fails, this gain vanishes and
exact support transmission fits the same rounded payload bound.
-/

@[expose] public section

namespace QIT.SplittingReversal

open SpectralBinning.Quaternary

noncomputable section

variable {a ap r : Type}
variable [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap]
variable [Fintype r] [DecidableEq r]

/-- The support compressed by merging has the rank of the transferred marginal. -/
theorem log2_card_sourceSupport (φ : PureVector (Prod (Prod a ap) r)) :
    log2 (Fintype.card (stateSplittingSourceSupport φ) : ℝ) =
      (stateSplittingReferenceMarginal φ).marginalA.H0Real := by
  have hm : (coherentMergingAliceInput (stateSplittingMergingSource φ)).state.marginalA.matrix =
      (stateSplittingReferenceMarginal φ).marginalA.matrix := by
    ext x y
    simp only [State.marginalA_matrix, partialTraceB, Fintype.sum_prod_type,
      PureVector.state_matrix_apply, coherentMergingAliceInput_amp, stateSplittingReferenceMarginal,
      coherentMergingReferenceMarginal_matrix]
    rw [Finset.sum_comm]
  rw [coherentMergingSourceSupport_card_eq_rank, hm, State.H0Real]

/-- Compress before applying the dimension bound, so the bound uses only
the support dimension even for a rank-deficient marginal. -/
theorem conditionalMinEntropy_le_log2_card_sourceSupport
    (φ : PureVector (Prod (Prod a ap) r)) :
    (stateSplittingReferenceMarginal φ).conditionalMinEntropy ≤
      log2 (Fintype.card (stateSplittingSourceSupport φ) : ℝ) := by
  let ψ := stateSplittingMergingSource φ
  have hr : Nonempty r := φ.nonempty_index.elim (fun x => ⟨x.2⟩)
  have ha : Nonempty ap := φ.nonempty_index.elim (fun x => ⟨x.1.2⟩)
  have hs := coherentMergingSourceSupport_nonempty ψ
  let ρ := coherentMergingReferenceMarginal (coherentMergingCompressedSource ψ)
  have ht : 0 < (SubnormalizedState.ofStateScale ρ 1 one_pos.le le_rfl).matrix.trace.re := by
    rw [SubnormalizedState.ofStateScale_trace_re]
    exact one_pos
  have h := SubnormalizedState.conditionalMinEntropy_sourceIsometryApply _ ht
    (coherentMergingSupportIsometry ψ)
  rw [coherentMergingCompressedSource_referenceMarginal_sourceIsometryApply_smul,
    SubnormalizedState.conditionalMinEntropy_ofStateScale _ one_pos,
    SubnormalizedState.conditionalMinEntropy_ofStateScale _ one_pos] at h
  exact (sub_left_inj.mp h).le.trans (State.conditionalMinEntropy_le_log2_card_left ρ)

/-- A message space and a physical branch valid in every sufficiently large
common entanglement register. -/
structure SelectedBranch (φ : PureVector (Prod (Prod a ap) r)) (σ : State (Prod ap r))
    (ε : ℝ) where
  q : Type
  [fq : Fintype q]
  [dq : DecidableEq q]
  [nq : Nonempty q]
  branch : ∀ {E : ℕ} (hg : coherentMergingSourceGain σ.marginalA.H0Real
    σ.conditionalMinEntropy ε ≤ E), LocalBranch φ q hg ε
  hq : log2 (Fintype.card q : ℝ) ≤ (payloadExponent σ ε : ℝ)

attribute [instance] SelectedBranch.fq SelectedBranch.dq SelectedBranch.nq

/-- Reverse a normalized merging protocol when feasible. Otherwise the
zero-gain branch transmits the unpadded support. -/
def selectBranch (φ : PureVector (Prod (Prod a ap) r)) (σ : State (Prod ap r))
    (hσ : stateSplittingReferenceMarginal φ = σ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (htr : ∀ E, LocalBranch φ (stateSplittingSourceSupport φ) (Nat.zero_le E) ε) :
    SelectedBranch φ σ ε := by
  classical
  have hs : Nonempty (stateSplittingSourceSupport φ) :=
    coherentMergingSourceSupport_nonempty (stateSplittingMergingSource φ)
  have hk := log2_card_sourceSupport φ
  rw [hσ] at hk
  by_cases hf : 2 * log2 (1 / ε) ≤ (σ.marginalA.H0Real + σ.conditionalMinEntropy) / 2
  · have hh : σ.conditionalMinEntropy ≤
        (stateSplittingReferenceMarginal φ).conditionalMinEntropy - log2 1 := by
      rw [hσ, log2_one, sub_zero]
    have hu := conditionalMinEntropy_le_log2_card_sourceSupport φ
    rw [hσ, hk] at hu
    let g := coherentMergingSourceGain σ.marginalA.H0Real σ.conditionalMinEntropy ε
    have hex := PureVector.exists_coherentMergingOneShotProtocol_general
      (stateSplittingMergingSource φ) one_pos le_rfl hε hε' σ.conditionalMinEntropy hh
      (m := Nat.ceil σ.marginalA.H0Real) (by rw [hk]) (hu.trans (Nat.le_ceil _))
      (by rw [hk]; exact hf) g (by rw [hk])
    have he := hex.choose_spec.1
    rw [CoherentMergingOneShotProtocol.subnormalizedPurifiedError_one] at he
    have ha : Nonempty a := φ.nonempty_index.elim (fun x => ⟨x.1.1⟩)
    have hq : Nonempty (Fin (2 ^ payloadExponent σ ε)) := Fintype.card_pos_iff.mp (by simp)
    refine { q := Fin (2 ^ payloadExponent σ ε), branch := ?_, hq := ?_ }
    · intro E hg
      exact LocalBranch.ofMerging hg hex.choose (Classical.choice hq, Classical.choice ha)
        (Classical.choice hs) he
    · rw [Fintype.card_fin, log2_two_pow_nat]
  · have hz : coherentMergingSourceGain σ.marginalA.H0Real σ.conditionalMinEntropy ε = 0 :=
      Nat.floor_eq_zero.mpr (by linarith only [lt_of_not_ge hf])
    refine { q := stateSplittingSourceSupport φ, branch := ?_, hq := ?_ }
    · intro E hg
      revert hg
      rw [hz]
      exact fun _ => htr E
    · rw [hk, payloadExponent, hz, Nat.sub_zero]
      exact Nat.le_ceil _

end

end QIT.SplittingReversal
