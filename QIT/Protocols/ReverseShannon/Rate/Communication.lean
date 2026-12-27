/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Rate.ReferenceBound
public import QIT.Protocols.StateSplitting.SpectralBinning

/-!
# Rate of the teleported state-splitting wire

Two smoothing radii and one splitting radius suffice. The least admissible
wire dimension eliminates the slack needed to choose a finite embezzling
resource. The four constant qubits cost eight classical bits after teleportation.
-/

@[expose] public section

open Filter
open scoped Topology

namespace QIT.ReverseShannonRate

noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a]
variable [Fintype b] [DecidableEq b] [Nonempty b]

/-- Quantum communication budget for the CKR source, before teleportation. -/
def splittingBudget (N : Channel a b) {β : ℝ} (hβ : 0 < β) (n : ℕ) : ℝ :=
  SpectralBinning.smoothMaxInformationReal
      (FiniteBlock.ckrIdealStateSplittingTargetMarginal N n).toSubnormalized
      (scheduleRadius a b β n) (scheduleRadius_pos a b hβ n).le / 2 +
    2 * log2 (1 / scheduleRadius a b β n) + 4 + log2 (log2 ((Fintype.card b : ℝ) ^ n))

/-- The explicit normalized overhead after applying the reference and branch AEP bounds. -/
def communicationOverhead (a b : Type) [Fintype a] [Fintype b] (β : ℝ) (n : ℕ) : ℝ :=
  (ckrOverheadCoeff a + 4 * (ckrPolyExponent a : ℝ)) *
    (log2 ((n : ℝ) + 1) / (n : ℝ)) +
    2 * ((log2 (log2 ((Fintype.card b : ℝ) ^ n)) + (2 * log2 (12 / β) + 4)) / (n : ℝ))

omit [DecidableEq a] [Nonempty a] [DecidableEq b] [Nonempty b] in
theorem communicationOverhead_tendsto_zero (β : ℝ) (hb : 2 ≤ Fintype.card b) :
    Tendsto (communicationOverhead a b β) atTop (𝓝 0) := by
  unfold communicationOverhead
  simpa only [mul_zero, add_zero] using
    (tendsto_log2_natCast_add_one_div_natCast.const_mul
      (ckrOverheadCoeff a + 4 * (ckrPolyExponent a : ℝ))).add
      ((tendsto_log2_log2_pow_add_div_natCast hb (2 * log2 (12 / β) + 4)).const_mul 2)

/-- For every fixed positive error budget and rate slack the classical transcript of a
teleported splitting circuit eventually fits the rate. The AEP threshold may depend on both. -/
theorem eventually_splittingBudget_le (N : Channel a b) (hb : 2 ≤ Fintype.card b)
    {β μ : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) (hμ : 0 < μ) :
    ∀ᶠ n : ℕ in atTop,
      2 * splittingBudget N hβ n / (n : ℝ) ≤ N.entanglementAssistedInformation + μ := by
  have hhalf := half_pos hμ
  obtain ⟨m, hm⟩ := ckrIdealTarget_smoothMaxInformationE_le N hβ hβ' hhalf
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop (0 : ℕ),
    (communicationOverhead_tendsto_zero (a := a) β hb).eventually (gt_mem_nhds hhalf)]
    with n hn hn' ho
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn'
  have : Nonempty (ckrPurifyingRegister a n) :=
    TensorPowerProfile.nonempty (a := Prod a a) n
  have hbot := SpectralBinning.smoothMaxInformationE_ne_bot_of_radius_lt_sqrt_trace
    (FiniteBlock.ckrIdealStateSplittingTargetMarginal N n).toSubnormalized
    (scheduleRadius_pos a b hβ n).le (by
      rw [State.toSubnormalized_trace, Complex.one_re, Real.sqrt_one]
      exact scheduleRadius_lt_one a b hβ' n)
  have hinfo := EReal.toReal_le_toReal (hm n hn) hbot (EReal.coe_ne_top _)
  rw [EReal.toReal_coe] at hinfo
  have hlog := log2_inv_scheduleRadius_le a b hβ n
  change communicationOverhead a b β n < μ / 2 at ho
  calc
    _ ≤ N.entanglementAssistedInformation + μ / 2 + communicationOverhead a b β n := by
      unfold splittingBudget SpectralBinning.smoothMaxInformationReal communicationOverhead
      field_simp
      linarith only [hinfo, hlog]
    _ ≤ _ := by linarith only [ho]

end

end QIT.ReverseShannonRate
