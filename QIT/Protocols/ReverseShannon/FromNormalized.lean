/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.FromSplitting
public import QIT.Protocols.StateSplitting.Direct

/-!
# Reduction to normalized, unsmoothed state splitting

The CKR source, post-selection polynomial and entropy overheads in
[BertaChristandlRenner2009Qrst, QRST_v18.tex:631-696] can be handled with two
smoothing radii. Only a unit-trace splitting construction is required here.
-/

@[expose] public section

open Filter

namespace QIT.ReverseShannonRate

open ReverseShannonEstimates SplittingLocalProtocol SubnormalizedState
open SpectralBinning

noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a]
variable [Fintype b] [DecidableEq b] [Nonempty b]

omit [Nonempty b] in
/-- The entropy term sees the CKR output on the transferred system and reference. -/
theorem ckrSource_marginal (N : Channel a b) (n : ℕ) :
    stateSplittingAPrimeRMarginal (ofStateScale
      (FiniteBlock.ckrStateSplittingSourceVector N n).state 1 zero_le_one le_rfl) =
      (FiniteBlock.ckrIdealStateSplittingTargetMarginal N n).toSubnormalized := by
  apply SubnormalizedState.ext
  rw [stateSplittingAPrimeRMarginal, applyTraceNonincreasingCP_matrix, ofStateScale_matrix,
    one_smul]
  exact congrArg State.matrix (FiniteBlock.ckrStateSplittingSource_targetMarginal N n)

/-- Only the dimensions in the CKR construction at this blocklength are needed. -/
abbrev NormalizedBlockSplitting (a b : Type) [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] [Nonempty b] (n : ℕ) : Prop :=
  NormalizedSplitting
    (ACPlusReference (TensorPower b n) (Prod (TensorPower a n) (ckrPurifyingRegister a n))
      (TensorPower (Prod a b) n))
    (TensorPower b n) (Prod (TensorPower a n) (ckrPurifyingRegister a n))

/-- The unsmoothed contribution and the two smoothing displacements give three
radii in total. The resource can be chosen as accurately as required. -/
theorem ckr_splitting_of_normalized (N : Channel a b) (hb : 2 ≤ Fintype.card b)
    {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1)
    (h : NormalizedBlockSplitting a b n) :
    CanSplit (FiniteBlock.ckrStateSplittingSourceVector N n) 1
      (3 * scheduleRadius a b β n + dimensionDecay b n) (splittingBudget N hβ n) := by
  have : Nonempty (ckrPurifyingRegister a n) := TensorPowerProfile.nonempty (a := Prod a a) n
  have hd : 2 ≤ Fintype.card (TensorPower b n) := by
    rw [tensorPower_card]
    exact hb.trans (Nat.le_self_pow (by omega) _)
  have hp := scheduleRadius_pos a b hβ n
  have hl := scheduleRadius_lt_one a b hβ' n
  have hδ : 0 < blockDelta a b β n := by
    unfold blockDelta
    exact div_pos hp (mul_pos (Nat.cast_pos.mpr hn) (log2_card_pos b hb))
  have hm := ckrSource_marginal N n
  have hs := smooth_of_normalized_absorb (FiniteBlock.ckrStateSplittingSourceVector N n)
    1 zero_le_one le_rfl hd hp hl.le hδ hp.le
    (by rw [hm, State.toSubnormalized_trace, Complex.one_re, Real.sqrt_one]; exact hl) h
  have hpow : ((Fintype.card b : ℝ) ^ n) ^ (-(1 / 2) : ℝ) = dimensionDecay b n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    unfold dimensionDecay
    ring_nf
  rw [hm, tensorPower_card, Nat.cast_pow, hpow, show scheduleRadius a b β n +
    2 * scheduleRadius a b β n = 3 * scheduleRadius a b β n by ring] at hs
  exact hs.mono_accuracy le_top

/-- The operational equalities and attainment reduce to a normalized circuit for
each sufficiently large block. The constant-output case requires no such input. -/
theorem capacity_of_normalized (N : Channel a b)
    (h : 2 ≤ Fintype.card b → ∀ᶠ n in atTop, NormalizedBlockSplitting a b n) :
    N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} =
      (N.entanglementAssistedClassicalCapacity : EReal) ∧
    N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} =
      (N.entanglementAssistedInformation : EReal) ∧
    N.IsReverseShannonAchievableRate.{0,0,0,0,0,0,0,0,0,0}
      N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} := by
  apply capacity_of_scheduledSplitting
  intro hb β hβ hβ'
  filter_upwards [eventually_ge_atTop (1 : ℕ), h hb] with n hn hs
  exact ckr_splitting_of_normalized N hb hn hβ hβ' hs

end

end QIT.ReverseShannonRate
