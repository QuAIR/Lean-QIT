/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.BranchAssembly
public import QIT.Protocols.StateSplitting.BranchSelection
public import QIT.Protocols.StateSplitting.SupportTransfer

/-!
# Communication and error of the assembled splitting protocol

Choose a circuit for each positive label, then compute the maximum ebit count
and the largest payload dimension from these actual circuits.
-/

@[expose] public section

namespace QIT.SplittingReversal

open scoped ComplexOrder MatrixOrder
open SpectralBinning SpectralBinning.Quaternary SplittingLocalProtocol SubnormalizedState

noncomputable section

variable {ι a ap r : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype ap] [DecidableEq ap] [Nonempty ap]
variable [Fintype r] [DecidableEq r] [Nonempty r]

set_option synthInstance.maxSize 1024 in
/-- Each branch marginal is the normalized PVM outcome of the untruncated
source. This is enough to bound all messages by the same max-information. -/
theorem ProjectedEnsemble.achievable {φ : PureVector (Prod (Prod a ap) r)}
    (D : ProjectedEnsemble ι φ) (ψ : PureVector (Prod (Prod a ap) r))
    (μ : SubnormalizedState (Prod ap r)) (hμ : μ.matrix ≠ 0)
    (hd : 2 ≤ Fintype.card ap) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (m : ℕ)
    (label : ι ↪ Fin (quaternaryBinCount (Fintype.card ap)))
    (hp : ∀ i, 0 < (quaternaryPVM μ.marginalA.matrix
      μ.marginalA.pos.isHermitian).jointBranchWeight μ (label i).castSucc)
    (hσ : ∀ i, stateSplittingReferenceMarginal (D.branch i) = (quaternaryPVM
      μ.marginalA.matrix μ.marginalA.pos.isHermitian).jointBranchState μ (hp i))
    (hη : (ofStateScale ψ.state 1 zero_le_one le_rfl).purifiedBall
      ((Fintype.card ap : ℝ) ^ (-(1 / 2) : ℝ) / 2) (ofStateScale φ.state 1 zero_le_one le_rfl)) :
    CanSplit ψ 1
      (ε + (cyclicShiftEmbezzlingResource m).accuracy * log2 (Fintype.card ap : ℝ) +
        (Fintype.card ap : ℝ) ^ (-(1 / 2) : ℝ))
      (μ.maxInformationReal / 2 + 2 * log2 (1 / ε) + 4 + log2 (log2 (Fintype.card ap : ℝ)))
      (cyclicShiftEmbezzlingResource m).accuracy := by
  let σ := fun i ↦ (quaternaryPVM μ.marginalA.matrix
    μ.marginalA.pos.isHermitian).jointBranchState μ (hp i)
  let S := fun i ↦ selectBranch (D.branch i) (σ i) (hσ i) hε hε'
    (fun E ↦ LocalBranch.supportTransfer (D.branch i) E hε.le)
  let g := fun i ↦ coherentMergingSourceGain (σ i).marginalA.H0Real (σ i).conditionalMinEntropy ε
  have h : ∀ i, g i ≤ Finset.univ.sup g := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  let q := fun i ↦ (S i).q
  let : ∀ i, Fintype (q i) := fun i ↦ (S i).fq
  let : ∀ i, DecidableEq (q i) := fun i ↦ (S i).dq
  have : ∀ i, Nonempty (q i) := fun i ↦ (S i).nq
  have : Nonempty (FixedPayload q) :=
    ⟨payloadEmbedding q (Classical.arbitrary ι) (Classical.arbitrary _)⟩
  let L := fun i ↦ ((S i).branch (h i)).pad (payloadIsometry q i) (Classical.arbitrary (q i))
  let R := cyclicShiftEmbezzlingResource m
  have hc := fixedPayload_cost_of_retained μ hμ hd hε hε' q label hp (fun i ↦ (S i).hq)
  have hg := maxEbits_le_log2_card σ hε hε' g (fun i ↦ le_rfl)
  obtain ⟨k, hk, hk'⟩ := D.canSplit (h := h) L R hε.le ψ hη
  refine ⟨k, ?_, hk'.trans hc⟩
  cases hk with
  | intro W he ha =>
    exact .intro W (he.trans (by
      linarith only [mul_le_mul_of_nonneg_left hg R.accuracy_pos.le])) ha

end

end QIT.SplittingReversal
