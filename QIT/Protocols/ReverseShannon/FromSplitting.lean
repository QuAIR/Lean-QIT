/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.InputTeleportation
public import QIT.Protocols.ReverseShannon.Rate.Attainment
public import QIT.Protocols.ReverseShannon.Rate.Communication
public import QIT.Protocols.ReverseShannon.Simulation.SimulationProtocol
public import QIT.Protocols.StateSplitting.ProtocolTransfer

/-!
# Operational reverse Shannon simulation from CKR state splitting

Only the fixed purified CKR source is used to select each splitting circuit. Teleportation
and a shared uniform permutation give a physical simulator for arbitrary inputs. The rate
argument uses a single diagonal sequence of those circuits.
-/

@[expose] public section

open Filter
open scoped Topology

namespace QIT.ReverseShannonRate

open ReverseShannonCapacity ReverseShannonPermutation ReverseShannonEstimates SplittingLocalProtocol

noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a]
variable [Fintype b] [DecidableEq b] [Nonempty b]

/-- An integer wire bound becomes the communication bound for the actual classical transcript.
The protocol keeps the original resource and adds entanglement for teleportation and the seed. -/
theorem simulation_of_ckr_splitting (N : Channel a b) (hb : 2 ≤ Fintype.card b)
    {n : ℕ} (hn : 1 ≤ n) {β cost : ℝ}
    (hsched : scheduleRadius a b β n = rawRadius a b β n)
    (hsplit : CanSplit (FiniteBlock.ckrStateSplittingSourceVector N n) 1
      (3 * scheduleRadius a b β n + dimensionDecay b n) cost) :
    ∃ W : ClassicalSimulation (N.tensorPower n),
      W.protocol.diamondError ≤ β ∧ W.protocol.classicalCommunicationCost ≤ 2 * cost := by
  obtain ⟨k, hk, hc⟩ := hsplit
  cases hk with
  | @intro q tA tB ea eb pa pb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P herr _ =>
    let W : ClassicalSimulation (N.tensorPower n) := {
      x := TeleportationSimulation.TeleportationTranscript q
      tA := Prod (TensorPower (Prod a b) n) tA
      tB := tB
      ea := Prod (Prod ea q) (Equiv.Perm (Fin n))
      eb := Prod (Prod eb q) (Equiv.Perm (Fin n))
      pa := pa
      pb := pb
      protocol := ckrSymmetrizedSimulationProtocol N n P }
    refine ⟨W, ckrSymmetrizedSimulationProtocol_diamondError_scheduleRadius_le_beta
      N n P hn hb hsched ?_, ?_⟩
    · unfold stateSplittingErrorEnvelope
      rw [blockDelta_mul_n_log2 a b β hn hb]
      linarith only [herr]
    · change (ckrSymmetrizedSimulationProtocol N n P).classicalCommunicationCost ≤ _
      rw [ckrSymmetrizedSimulationProtocol_classicalCommunicationCost]
      exact mul_le_mul_of_nonneg_left hc (by norm_num)

/-- The remaining finite-block input concerns a single pure state at each blocklength.
No uniform register type or optimizer across blocklengths is required. -/
def HasScheduledSplitting (N : Channel a b) : Prop :=
  ∀ (β : ℝ) (hβ : 0 < β), β ≤ 1 → ∀ᶠ n : ℕ in atTop,
    CanSplit (FiniteBlock.ckrStateSplittingSourceVector N n) 1
      (3 * scheduleRadius a b β n + dimensionDecay b n) (splittingBudget N hβ n)

omit [Nonempty b] in
/-- A constant channel has a classical sequence with a singleton transcript at
every blocklength and identically zero simulation error. -/
theorem zero_mem_classicalCosts_K (σ : State b) :
    0 ∈ classicalCosts (K (a := a) σ) := by
  let T := constantOutputSequence (a := a)
    (x := fun _ ↦ PUnit.{1}) (q := fun _ ↦ PUnit.{1})
    (tA := fun _ ↦ PUnit.{1}) (tB := fun _ ↦ PUnit.{1})
    (ea := fun _ ↦ PUnit.{1}) (eb := fun _ ↦ PUnit.{1})
    (pa := fun _ ↦ twoT.{0}) (pb := fun _ ↦ twoT.{0}) σ
    (fun _ ↦ PureVector.basisPureVector.state)
    (fun _ ↦ K PureVector.basisPureVector.state)
    (fun _ ↦ trivialEmbezzlingResource twoEquiv twoT_card)
  let W : (n : ℕ) → ClassicalSimulation ((K (a := a) σ).tensorPower n) :=
    fun n ↦ {
      x := PUnit
      tA := PUnit
      tB := PUnit
      ea := PUnit
      eb := PUnit
      pa := twoT
      pb := twoT
      protocol := T.protocol n }
  refine ⟨W, T.error_tendsto_zero, ?_⟩
  simp [W, ReverseShannonOneShotProtocol.classicalCommunicationCost, log2_one, limsup_const]

/-- The post-selection factor, entropy overhead, finite prefix and two limiting parameters
are all discharged before constructing the operational rate witness. -/
theorem classicalCost_of_scheduledSplitting (N : Channel a b)
    (hsplit : 2 ≤ Fintype.card b → HasScheduledSplitting N) :
    ∃ c ∈ classicalCosts N, c ≤ (N.entanglementAssistedInformation : EReal) := by
  by_cases hb : 2 ≤ Fintype.card b
  · choose initial _ using fun n ↦ exists_exact_simulation (N.tensorPower n)
    apply classicalCost_of_eventually_simulable initial
    intro β hβ hβ'
    filter_upwards [eventually_ge_atTop (1 : ℕ), hsplit hb β hβ hβ',
      eventually_scheduleRadius_eq_rawRadius a b hβ hb,
      eventually_splittingBudget_le N hb hβ hβ' hβ] with n hn hs hr hc
    obtain ⟨W, he, hw⟩ := simulation_of_ckr_splitting N hb hn hr hs
    exact ⟨W, he, (div_le_div_of_nonneg_right hw (Nat.cast_nonneg n)).trans hc⟩
  · have h1 : Fintype.card b = 1 := by
      have := Fintype.card_pos (α := b)
      omega
    rw [entaInformation_zero_of_card_b_eq_one N h1, EReal.coe_zero, eq_K_of_card_b_eq_one N h1]
    exact ⟨0, zero_mem_classicalCosts_K _, le_rfl⟩

/-- The same sequence witnesses achievability in the larger protocol class. -/
theorem achievable_of_scheduledSplitting (N : Channel a b)
    (hsplit : 2 ≤ Fintype.card b → HasScheduledSplitting N) :
    N.IsReverseShannonAchievableRate.{0,0,0,0,0,0,0,0,0,0}
      N.entanglementAssistedInformation := by
  obtain ⟨_, hc, hle⟩ := classicalCost_of_scheduledSplitting N hsplit
  exact achievable_of_classicalCost_le hc hle

/-- Operational cost, optimized mutual information and capacity agree once the
scheduled CKR source admits the stated finite splitting circuits. -/
theorem capacity_of_scheduledSplitting (N : Channel a b)
    (hsplit : 2 ≤ Fintype.card b → HasScheduledSplitting N) :
    N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} =
      (N.entanglementAssistedClassicalCapacity : EReal) ∧
    N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} =
      (N.entanglementAssistedInformation : EReal) ∧
    N.IsReverseShannonAchievableRate.{0,0,0,0,0,0,0,0,0,0}
      N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} := by
  have h := achievable_of_scheduledSplitting N hsplit
  exact ⟨cost_eq_capacity_of_achievable N h, cost_eq_information_of_achievable N h,
    cost_achievable_of_achievable N h⟩

end

end QIT.ReverseShannonRate
