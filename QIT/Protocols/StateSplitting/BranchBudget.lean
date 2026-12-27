/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.QuaternaryBinning
public import QIT.Protocols.CoherentStateTransfer.OneShot
public import QIT.OneShot.SmoothEndpoint.Normalized

/-!
# Fixed payload and single-label cost for radix-four splitting

Each message embeds in a register of the largest actual branch dimension.
The two integer roundings and the entropy spread cost three bits together.
The radix-four label contributes at most one additional bit above the
doubly logarithmic overhead.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT.SpectralBinning.Quaternary

noncomputable section

section Payload

variable {ι : Type*} [Fintype ι] (q : ι → Type*) [∀ i, Fintype (q i)]

/-- The common payload carries no copy of the branch label. -/
abbrev FixedPayload := Fin (Finset.univ.sup (fun i ↦ Fintype.card (q i)))

/-- A basis injection into the largest message space. -/
def payloadEmbedding (i : ι) : q i ↪ FixedPayload q :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]
    exact Finset.le_sup (f := fun j ↦ Fintype.card (q j)) (Finset.mem_univ i)))

/-- Isometric inclusion for the coherent message padding circuit. -/
def payloadIsometry [∀ i, DecidableEq (q i)] (i : ι) :
    ReferenceIsometry (q i) (FixedPayload q) :=
  ReferenceIsometry.ofInjective (payloadEmbedding q i) (payloadEmbedding q i).injective

variable [Nonempty ι] [∀ i, Nonempty (q i)]

/-- One label is transmitted in addition to the fixed payload. -/
theorem fixedPayload_cost_le {d : ℕ} (hd : 2 ≤ d)
    (hc : Fintype.card ι ≤ quaternaryBinCount d) {I ε : ℝ}
    (hq : ∀ i, log2 (Fintype.card (q i) : ℝ) ≤ I / 2 + 2 * log2 (1 / ε) + 3) :
    log2 (Fintype.card (Prod (FixedPayload q) ι) : ℝ) ≤
      I / 2 + 2 * log2 (1 / ε) + 4 + log2 (log2 (d : ℝ)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j ↦ Fintype.card (q j))
  have hι : (0 : ℝ) < Fintype.card ι := by positivity
  have hlabel := (log2_mono_of_pos hι (Nat.cast_le.mpr hc)).trans
    (log2_quaternaryBinCount_le hd)
  rw [Fintype.card_prod, Fintype.card_fin, hi, Nat.cast_mul,
    log2_mul (by positivity) hι.ne']
  linarith only [hq i, hlabel]

end Payload

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private theorem rank_pos (ρ : State a) : (0 : ℝ) < ρ.matrix.rank := by
  classical
  rw [QIT.Matrix.rank_eq_card_psdSupportIndex ρ.matrix ρ.pos]
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr
    (psdSupportIndex_nonempty_of_ne_zero ρ.pos ρ.density_matrix_ne_zero))

/-- The padded exponent subtracts the integer merging gain from rounded support. -/
def payloadExponent (σ : State (Prod a b)) (ε : ℝ) : ℕ :=
  Nat.ceil σ.marginalA.H0Real -
    coherentMergingSourceGain σ.marginalA.H0Real σ.conditionalMinEntropy ε

variable [Nonempty a] [Nonempty b]

/-- A positive retained bin satisfies the three-bit payload bound, even when
the floor in the entanglement gain truncates to zero. -/
theorem payloadExponent_le (ρ : SubnormalizedState (Prod a b))
    (hρ : ρ.matrix ≠ 0) (hd : 2 ≤ Fintype.card a)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    {i : Fin (quaternaryBinCount (Fintype.card a) + 1)}
    (hi : i.val < quaternaryBinCount (Fintype.card a))
    (hp : 0 < (quaternaryPVM ρ.marginalA.matrix
      ρ.marginalA.pos.isHermitian).jointBranchWeight ρ i) :
    (payloadExponent ((quaternaryPVM ρ.marginalA.matrix
      ρ.marginalA.pos.isHermitian).jointBranchState ρ hp) ε : ℝ) ≤
      ρ.maxInformationReal / 2 + 2 * log2 (1 / ε) + 3 := by
  let σ := (quaternaryPVM ρ.marginalA.matrix ρ.marginalA.pos.isHermitian).jointBranchState ρ hp
  have hs : σ.marginalA.H0Real ≤ σ.marginalA.minEntropy + 2 := by
    have h := quaternaryPVM_jointBranchState_spread ρ hd hi hp
    rw [← State.coe_H0Real] at h
    exact EReal.coe_le_coe_iff.mp h
  have hm : σ.maxInformation ≤ ρ.maxInformationReal := by
    apply EReal.coe_le_coe_iff.mp
    rw [State.coe_maxInformation, SubnormalizedState.coe_maxInformationReal _ hρ]
    exact ProjectiveMeasurement.maxInformationE_jointBranch_le _ _ hp
  have hr := rank_pos σ.marginalA
  have hk : 0 ≤ σ.marginalA.H0Real := by
    have hr' : (1 : ℝ) ≤ σ.marginalA.matrix.rank := by
      exact_mod_cast (Nat.cast_pos.mp hr : 0 < σ.marginalA.matrix.rank)
    simpa only [State.H0Real, log2_one] using log2_mono_of_pos zero_lt_one hr'
  let t := (σ.marginalA.H0Real + σ.conditionalMinEntropy) / 2 - 2 * log2 (1 / ε)
  change ((Nat.ceil σ.marginalA.H0Real - Nat.floor t : ℕ) : ℝ) ≤ _
  by_cases hc : Nat.floor t ≤ Nat.ceil σ.marginalA.H0Real
  · rw [Nat.cast_sub hc]
    have h := Nat.lt_floor_add_one t
    unfold t at h ⊢
    linarith only [Nat.ceil_lt_add_one hk, h, hs, hm,
      State.minEntropy_sub_conditionalMinEntropy_le_maxInformation σ]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hc), Nat.cast_zero]
    linarith only [SubnormalizedState.maxInformationReal_nonneg ρ hρ,
      two_mul_log2_one_div_nonneg hε hε']

/-- Neither the support entropy nor the conditional min-entropy can exceed the
physical log-dimension, so the same bound applies to the integer gain. -/
theorem branchGain_le_log2_card (σ : State (Prod a b))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    (coherentMergingSourceGain σ.marginalA.H0Real σ.conditionalMinEntropy ε : ℝ) ≤
      log2 (Fintype.card a : ℝ) := by
  have hk : σ.marginalA.H0Real ≤ log2 (Fintype.card a : ℝ) :=
    log2_mono_of_pos (rank_pos σ.marginalA)
      (Nat.cast_le.mpr (Matrix.rank_le_card_height σ.marginalA.matrix))
  have hu := State.conditionalMinEntropy_le_log2_card_left σ
  unfold coherentMergingSourceGain
  by_cases hp : 0 ≤ (σ.marginalA.H0Real + σ.conditionalMinEntropy) / 2 - 2 * log2 (1 / ε)
  · exact (Nat.floor_le hp).trans (by linarith [two_mul_log2_one_div_nonneg hε hε'])
  · rw [Nat.floor_eq_zero.mpr (by linarith), Nat.cast_zero]
    have hd : (1 : ℝ) ≤ Fintype.card a := by
      exact_mod_cast (Fintype.card_pos (α := a))
    simpa only [log2_one] using log2_mono_of_pos zero_lt_one hd

/-- The physical cost bound for any choice of positive retained labels and
branch circuits respecting their rounded message exponents. -/
theorem fixedPayload_cost_of_retained (ρ : SubnormalizedState (Prod a b))
    (hρ : ρ.matrix ≠ 0) (hd : 2 ≤ Fintype.card a)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (q : ι → Type*) [∀ i, Fintype (q i)] [∀ i, Nonempty (q i)]
    (label : ι ↪ Fin (quaternaryBinCount (Fintype.card a)))
    (hp : ∀ i, 0 < (quaternaryPVM ρ.marginalA.matrix
      ρ.marginalA.pos.isHermitian).jointBranchWeight ρ (label i).castSucc)
    (hq : ∀ i, log2 (Fintype.card (q i) : ℝ) ≤
      (payloadExponent ((quaternaryPVM ρ.marginalA.matrix
        ρ.marginalA.pos.isHermitian).jointBranchState ρ (hp i)) ε : ℝ)) :
    log2 (Fintype.card (Prod (FixedPayload q) ι) : ℝ) ≤
      ρ.maxInformationReal / 2 + 2 * log2 (1 / ε) + 4 + log2 (log2 (Fintype.card a : ℝ)) := by
  have hc := Fintype.card_le_of_injective label label.injective
  rw [Fintype.card_fin] at hc
  exact fixedPayload_cost_le q hd hc fun i ↦
    (hq i).trans (payloadExponent_le ρ hρ hd hε hε' (label i).isLt (hp i))

/-- The integer maximum charged by the coherent protocol is bounded by the
physical log-dimension. A branch using no ebits can occur in the same family. -/
theorem maxEbits_le_log2_card {ι : Type*} [Fintype ι] [Nonempty ι]
    (σ : ι → State (Prod a b)) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (gain : ι → ℕ) (hg : ∀ i, gain i ≤ coherentMergingSourceGain
      (σ i).marginalA.H0Real (σ i).conditionalMinEntropy ε) :
    ((Finset.univ.sup gain : ℕ) : ℝ) ≤ log2 (Fintype.card a : ℝ) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty gain
  rw [hi]
  exact (Nat.cast_le.mpr (hg i)).trans (branchGain_le_log2_card (σ i) hε hε')

end

end QIT.SpectralBinning.Quaternary
