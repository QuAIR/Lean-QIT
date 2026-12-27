/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.CapacityBounds
public import QIT.Protocols.ReverseShannon.Simulation.Teleportation
public import QIT.Protocols.ReverseShannon.Rate.Attainment
public import QIT.Protocols.ReverseShannon.Rate.Overhead
public import QIT.Protocols.StateSplitting.Converse

/-!
# Exact simulation by teleporting the input

An explicit feasible sequence bounds the operational infimum for every channel.
For the identity the converse meets this bound without any state-splitting assumption.
-/

@[expose] public section

namespace QIT.ReverseShannonCapacity

open TeleportationSimulation ReverseShannonSimulation ReverseShannonRate Filter

noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Alice sends the entire input and Bob applies the channel. The auxiliary resource
is kept separate from the Bell pair used by the teleportation replacement. -/
def forwardInput (N : Channel a b) (μ : PureVector (Prod PUnit.{1} PUnit.{1})) :
    ForwardQuantumMessageCircuit a b a PUnit.{1} PUnit.{1} PUnit.{1} PUnit.{1} where
  resource := μ
  alice := Channel.idChannel _
  bob := N.prod (Channel.idChannel _)

/-- Discarding the two resource registers in the forward circuit leaves exactly the
original channel, as an equality of maps on arbitrary matrices. -/
theorem forwardInput_realization (N : Channel a b)
    (μ : PureVector (Prod PUnit.{1} PUnit.{1})) :
    (forwardInput N μ).realization = N := by
  apply Channel.ext_map
  apply LinearMap.ext
  intro X
  simp only [ForwardQuantumMessageCircuit.realization, postGadget, preGadget, forwardInput,
    Channel.comp, Channel.traceOutRight, Channel.prod, MatrixMap.partialTraceB,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, pureResourceAttachChannel_map]
  rw [MatrixMap.partialTraceB_kron_idChannel_right, MatrixMap.partialTraceB_kron_idChannel_right]
  apply congrArg N.map
  have hμ := μ.state.trace_eq_one
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fintype.sum_unique] at hμ
  ext i j
  simp only [partialTraceB, Fintype.sum_unique, Channel.reindex_map_submatrix,
    Matrix.submatrix_apply, MatrixMap.kron_idChannel_apply_slice,
    preGadgetEquiv, postGadgetEquiv, reverseShannonResourceAttachEquiv, Equiv.coe_fn_symm_mk]
  refine (idChannel_map_apply (fun u v : Prod a PUnit.{1} ↦
    Matrix.kronecker X μ.state.matrix (u.1, u.2, default) (v.1, v.2, default))
    (i, default) (j, default)).trans ?_
  change X i j * μ.state.matrix default default = X i j
  rw [hμ, mul_one]

variable [Nonempty a]

/-- A finite simulation for every blocklength, with its transcript charged exactly. -/
theorem exists_exact_simulation (N : Channel a b) :
    ∃ W : ClassicalSimulation N, W.protocol.diamondError = 0 ∧
      W.protocol.classicalCommunicationCost = 2 * log2 (Fintype.card a : ℝ) := by
  let R : EmbezzlingResource PUnit.{1} PUnit.{1} twoT.{0} twoT.{0} :=
    trivialEmbezzlingResource twoEquiv twoT_card
  let C := forwardInput N R.state
  have hex : ∃ W : ClassicalSimulation C.realization, W.protocol.diamondError = 0 ∧
      W.protocol.classicalCommunicationCost = 2 * log2 (Fintype.card a : ℝ) := by
    let W : ClassicalSimulation C.realization := {
      x := TeleportationTranscript a
      tA := PUnit
      tB := PUnit
      ea := Prod PUnit.{1} a
      eb := Prod PUnit.{1} a
      pa := twoT
      pb := twoT
      protocol := idealTeleportedProtocol R C rfl }
    exact ⟨W, idealTeleportedProtocol_diamondError R C rfl,
      idealTeleportedProtocol_classicalCost R C rfl⟩
  rwa [show C.realization = N from forwardInput_realization N R.state] at hex

/-- The forward classical rate of teleporting the whole input is always feasible. -/
theorem inputTeleportation_achievable (N : Channel a b) :
    N.IsReverseShannonAchievableRate.{0,0,0,0,0,0,0,0,0,0}
      ((2 * log2 (Fintype.card a : ℝ) : ℝ) : EReal) := by
  choose W he hc using fun n ↦ exists_exact_simulation (N.tensorPower n)
  apply achievable_of_eventually_simulable W
  intro β hβ _
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine ⟨W n, (he n).le.trans hβ.le, ?_⟩
  rw [hc n, tensorPower_card, Nat.cast_pow, log2_natCast_pow,
    div_le_iff₀ (Nat.cast_pos.mpr hn)]
  nlinarith [mul_nonneg hβ.le (Nat.cast_nonneg (α := ℝ) n)]

/-- In particular the set defining the cost is nonempty and has a finite upper witness. -/
theorem cost_le_inputTeleportation (N : Channel a b) :
    N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} ≤
      ((2 * log2 (Fintype.card a : ℝ) : ℝ) : EReal) :=
  sInf_le (inputTeleportation_achievable N)

/-- Exact operational cost of the identity, including the one-dimensional case. -/
theorem idChannel_cost (a : Type) [Fintype a] [DecidableEq a] [Nonempty a] :
    (Channel.idChannel a).reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} =
      ((2 * log2 (Fintype.card a : ℝ) : ℝ) : EReal) :=
  le_antisymm (cost_le_inputTeleportation _) two_log_card_le_idChannel_cost

end

end QIT.ReverseShannonCapacity
