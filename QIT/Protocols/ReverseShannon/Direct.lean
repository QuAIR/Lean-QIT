/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.FromNormalized
public import QIT.Protocols.ReverseShannon.Minimum
public import QIT.Protocols.StateSplitting.Achievability

/-!
# Quantum reverse Shannon theorem

The simulator in [BertaChristandlRenner2009Qrst, QRST_v18.tex:631-696]
is chosen for the channel and blocklength before receiving the unknown
input. The diamond error controls all inputs, including entangled inputs.
The converse and this achievable rate identify the operational minimum
[BertaChristandlRenner2009Qrst, QRST_v18.tex:583-605].
-/

@[expose] public section

open Filter

namespace QIT

noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a]
variable [Fintype b] [DecidableEq b] [Nonempty b]

namespace ReverseShannonRate

open ReverseShannonCapacity ReverseShannonEstimates

private theorem normalizedBlock (hb : 2 ≤ Fintype.card b) {n : ℕ} (hn : 1 ≤ n) :
    NormalizedBlockSplitting a b n := by
  have : Nonempty (ckrPurifyingRegister a n) := TensorPowerProfile.nonempty (a := Prod a a) n
  apply SplittingReversal.normalizedSplitting
  rw [tensorPower_card]
  exact hb.trans (Nat.le_self_pow (by omega) _)

/-- One input-independent, full-diamond simulation whenever the blocklength
permits the requested post-selection error budget. -/
theorem finiteBlock (N : Channel a b) (hb : 2 ≤ Fintype.card b)
    {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1)
    (hsched : scheduleRadius a b β n = rawRadius a b β n) :
    ∃ W : ClassicalSimulation (N.tensorPower n),
      W.protocol.diamondError ≤ β ∧
      W.protocol.classicalCommunicationCost ≤ 2 * splittingBudget N hβ n :=
  simulation_of_ckr_splitting N hb hn hsched
    (ckr_splitting_of_normalized N hb hn hβ hβ' (normalizedBlock hb hn))

/-- The patched finite prefix eventually disappears at every fixed positive tolerance. -/
theorem eventually_finiteBlock (N : Channel a b) (hb : 2 ≤ Fintype.card b)
    {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∀ᶠ n in atTop, ∃ W : ClassicalSimulation (N.tensorPower n),
      W.protocol.diamondError ≤ β ∧
      W.protocol.classicalCommunicationCost ≤ 2 * splittingBudget N hβ n := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_scheduleRadius_eq_rawRadius a b hβ hb] with n hn hr
  exact finiteBlock N hb hn hβ hβ' hr

/-- One sequence with no quantum transmission at any blocklength has classical
cost at most the optimized mutual information. -/
theorem exists_classicalCost_le (N : Channel a b) :
    ∃ c ∈ classicalCosts N, c ≤ (N.entanglementAssistedInformation : EReal) := by
  apply classicalCost_of_scheduledSplitting
  intro hb β hβ hβ'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact ckr_splitting_of_normalized N hb hn hβ hβ' (normalizedBlock hb hn)

/-- A single sequence achieves the optimized mutual information, with vanishing
diamond error and a limsup bound on the classical bits per channel use. -/
theorem achievable (N : Channel a b) :
    N.IsReverseShannonAchievableRate.{0,0,0,0,0,0,0,0,0,0}
      N.entanglementAssistedInformation := by
  obtain ⟨_, hc, hle⟩ := exists_classicalCost_le N
  exact achievable_of_classicalCost_le hc hle

/-- In particular every rate strictly above capacity is achievable. -/
theorem achievable_above_capacity (N : Channel a b) {r : EReal}
    (hr : (N.entanglementAssistedClassicalCapacity : EReal) < r) :
    N.IsReverseShannonAchievableRate.{0,0,0,0,0,0,0,0,0,0} r :=
  achievable_of_capacity_lt N (achievable N) hr

end ReverseShannonRate

namespace ReverseShannonCapacity

/-- The least asymptotic simulation cost is the entanglement-assisted capacity. -/
theorem cost_eq_capacity (N : Channel a b) :
    N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} =
      (N.entanglementAssistedClassicalCapacity : EReal) :=
  cost_eq_capacity_of_achievable N (ReverseShannonRate.achievable N)

/-- Mutual-information formula for the operational simulation cost. -/
theorem cost_eq_information (N : Channel a b) :
    N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} =
      (N.entanglementAssistedInformation : EReal) :=
  cost_eq_information_of_achievable N (ReverseShannonRate.achievable N)

open ReverseShannonRate

/-- Restricting the auxiliary wire to a singleton at every blocklength still
attains the operational minimum. Membership records the actual limsup cost. -/
theorem classical_isLeast (N : Channel a b) :
    IsLeast (classicalCosts N) N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} := by
  have lower : ∀ {c : EReal}, c ∈ classicalCosts N →
      N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} ≤ c :=
    fun hc ↦ (cost_isLeast N).2 (achievable_of_classicalCost_le hc le_rfl)
  refine ⟨?_, fun _ hc ↦ lower hc⟩
  obtain ⟨c, hc, hle⟩ := exists_classicalCost_le N
  rwa [le_antisymm (lower hc) (hle.trans (cost_eq_information N).ge)]

/-- The infimum with purely classical communication agrees with the cost
allowing a vanishing auxiliary quantum rate. -/
theorem classicalCost_eq_cost (N : Channel a b) :
    sInf (classicalCosts N) = N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} :=
  (classical_isLeast N).csInf_eq

/-- The minimum for forward classical communication alone is the
entanglement-assisted classical capacity. -/
theorem classical_capacity (N : Channel a b) :
    IsLeast (classicalCosts N) (N.entanglementAssistedClassicalCapacity : EReal) := by
  rw [← cost_eq_capacity N]
  exact classical_isLeast N

/-- One sequence realizes capacity with a trivial quantum wire at every
blocklength, vanishing full diamond error and the exact transcript limsup. -/
theorem exists_optimal_classical_simulation (N : Channel a b) :
    ∃ W : (n : ℕ) → ClassicalSimulation (N.tensorPower n),
      Tendsto (fun n ↦ (W n).protocol.diamondError) atTop (nhds 0) ∧
      limsup (fun n ↦ (((W n).protocol.classicalCommunicationCost / (n : ℝ) : ℝ) :
        EReal)) atTop = (N.entanglementAssistedClassicalCapacity : EReal) :=
  (classical_capacity N).1

/-- The finite-dimensional quantum reverse Shannon theorem, including attainment. -/
theorem capacity (N : Channel a b) :
    N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} =
      (N.entanglementAssistedClassicalCapacity : EReal) ∧
    N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} =
      (N.entanglementAssistedInformation : EReal) ∧
    N.IsReverseShannonAchievableRate.{0,0,0,0,0,0,0,0,0,0}
      N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} :=
  ⟨cost_eq_capacity N, cost_eq_information N, (cost_isLeast N).1⟩

end ReverseShannonCapacity

end

end QIT
