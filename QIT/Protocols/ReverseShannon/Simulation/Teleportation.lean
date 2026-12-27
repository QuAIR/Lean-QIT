/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Simulation.AugmentedResource

/-!
# Reverse Shannon simulation — Teleportation
-/

@[expose] public section

open QIT
open scoped ComplexOrder MatrixOrder BigOperators

noncomputable section

universe u v w x y z s t m n o p

namespace QIT.ReverseShannonSimulation
open TeleportationSimulation

/-- Right-slice form of a tensor product of matrix maps. -/
theorem kron_apply_slice_right_general
    {a₀ : Type u} {b₀ : Type v} {a₁ : Type w} {b₁ : Type x}
    [Fintype a₀] [DecidableEq a₀] [Fintype b₀] [DecidableEq b₀]
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    (Φ : MatrixMap a₀ b₀) (Ψ : MatrixMap a₁ b₁) (X : CMatrix (Prod a₀ a₁))
    (x₀ y₀ : b₀) (x₁ y₁ : b₁) :
    MatrixMap.kron Φ Ψ X (x₀, x₁) (y₀, y₁) =
      Ψ (fun j j' => Φ (fun i i' => X (i, j) (i', j')) x₀ y₀) x₁ y₁ := by
  unfold MatrixMap.kron
  rw [MatrixMap.map_eq_sum_single Ψ
    (fun j j' => Φ (fun i i' => X (i, j) (i', j')) x₀ y₀)]
  simp only [Matrix.sum_apply]
  have hΦ : ∀ j j',
      Φ (fun i i' => X (i, j) (i', j')) x₀ y₀ =
        ∑ i : a₀, ∑ i' : a₀,
          X (i, j) (i', j') * Φ (Matrix.single i i' (1 : Complex)) x₀ y₀ := by
    intro j j'
    have h := congrFun
      (congrFun (MatrixMap.map_eq_sum_single Φ (fun i i' => X (i, j) (i', j'))) x₀)
      y₀
    simpa [Matrix.sum_apply] using h
  simp_rw [hΦ]
  simp [Finset.sum_mul, mul_assoc]
  rfl

section Protocol
variable {a : Type u} {b : Type v} {q : Type x} {tA : Type z} {tB : Type s}
variable {ea : Type t} {eb : Type m} {pa : Type o} {pb : Type p}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
variable [Fintype q] [DecidableEq q] [Nonempty q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]

/-- Regroup Alice's protocol input into the original circuit input and the
Alice half of the teleportation resource. -/
def teleportedAliceInputEquiv (a : Type u) (ea : Type t) (q : Type x) :
    Prod a (Prod ea q) ≃ Prod (Prod a ea) q where
  toFun z := ((z.1, z.2.1), z.2.2)
  invFun z := (z.1.1, (z.1.2, z.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Put the message and Alice's teleportation half together for the Bell
measurement, leaving Alice's original spectator on the right. -/
def teleportedBellInputEquiv (q : Type x) (tA : Type z) :
    Prod (Prod q tA) q ≃ Prod (Prod q q) tA where
  toFun z := ((z.1.1, z.2), z.1.2)
  invFun z := ((z.1.1, z.2), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bob's unit wire and augmented resource, regrouped as the reconstructed
message and his original circuit resource. -/
def teleportedBobInputEquiv (q : Type x) (eb : Type m) :
    Prod PUnit.{x + 1} (Prod eb q) ≃ Prod q eb where
  toFun z := (z.2.2, z.2.1)
  invFun z := (PUnit.unit, (z.2, z.1))
  left_inv z := by cases z.1; rfl
  right_inv _ := rfl

/-- Alice's fixed channel before the Bell instrument. -/
def teleportedAlicePre (C : ForwardQuantumMessageCircuit a b q tA tB ea eb) :
    Channel (Prod a (Prod ea q)) (Prod (Prod q q) tA) :=
  (Channel.reindex (teleportedBellInputEquiv q tA)).comp
    ((C.alice.prod (Channel.idChannel q)).comp
      (Channel.reindex (teleportedAliceInputEquiv a ea q)))

/-- Alice's branch instrument: original Alice operation followed by the Bell
measurement, with her original spectator preserved. -/
def teleportedAliceInstrument (C : ForwardQuantumMessageCircuit a b q tA tB ea eb) :
    FiniteInstrument (Prod a (Prod ea q)) (Prod PUnit.{x + 1} tA)
      (TeleportationTranscript q) :=
  ((teleportationBellInstrument q).prodIdRight (R := tA)).precompChannel
    (teleportedAlicePre C)

/-- Bob applies the Weyl correction and then the original Bob operation. -/
def teleportedBobChannel (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (result : TeleportationTranscript q) :
    Channel (Prod PUnit.{x + 1} (Prod eb q)) (Prod b tB) :=
  C.bob.comp (((teleportationCorrection q result).prod
    (Channel.idChannel eb)).comp
      (Channel.reindex (teleportedBobInputEquiv q eb)))

omit [Nonempty a] in
theorem idealAugmentedResource_state_eq (R : EmbezzlingResource ea eb pa pb)
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (hR : C.resource = R.state) :
    (idealAugmentedResource R q).state = idealTeleportationResource C := by
  rw [idealAugmentedResource_state, idealTeleportationResource, hR]

/-- The genuine one-shot reverse-Shannon protocol associated with a forward
circuit and an input embezzling resource. -/
def idealTeleportedProtocol (R : EmbezzlingResource ea eb pa pb)
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (hR : C.resource = R.state) :
    ReverseShannonOneShotProtocol C.realization (TeleportationTranscript q)
      PUnit.{x + 1} tA tB (Prod ea q) (Prod eb q) pa pb where
  resource := idealAugmentedResource R q
  aliceInstrument := teleportedAliceInstrument C
  bobChannel := teleportedBobChannel C
  realization := teleportedChannel C (idealTeleportationResource C)
  realization_map := by
    intro X
    rw [show (idealAugmentedResource R q).state.state.matrix =
      (idealTeleportationResource C).state.matrix from by
        rw [idealAugmentedResource_state_eq R C hR]]
    rw [teleportedChannel_eq_wiring_comp]
    unfold teleportedWiring
    simp only [Channel.comp, LinearMap.comp_apply, pureResourceAttachChannel_map,
      Channel.prod]
    rw [teleportationLOCC_toChannel_map]
    rw [MatrixMap.kron_sum_right_apply]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro result _
    simp only [teleportedBobChannel, teleportedAliceInstrument, teleportedAlicePre,
      FiniteInstrument.precompChannel_branch, FiniteInstrument.prodIdRight_branch,
      Channel.comp, Channel.traceOutRight,
      MatrixMap.partialTraceB, LinearMap.coe_mk, AddHom.coe_mk]
    ext i j
    simp only [QIT.partialTraceB, MatrixMap.kron_idChannel_apply_slice,
      MatrixMap.kron_idChannel_left_apply_slice, Channel.reindex_map_submatrix,
      Matrix.submatrix_apply]
    apply Finset.sum_congr rfl
    intro tb _
    apply Finset.sum_congr rfl
    intro ta _
    simp only [Channel.prod, teleportationBellInstrument_branch]
    simp only [LinearMap.comp]
    simp only [Channel.reindex_map_submatrix]
    simp only [teleportationResourceRegroupEquiv, teleportationGadgetInputEquiv,
      teleportationGadgetOutputEquiv, reverseShannonResourceAttachEquiv,
      reverseShannonBobRegroupEquiv, teleportedAliceInputEquiv,
      teleportedBellInputEquiv, teleportedBobInputEquiv, Equiv.coe_fn_symm_mk]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, MatrixMap.kron_idChannel_apply_slice,
      Matrix.submatrix_apply]
    apply congrArg (fun M : CMatrix (Prod q eb) => C.bob.map M (i, tb) (j, tb))
    ext z z'
    rcases z with ⟨qb, eb0⟩
    rcases z' with ⟨qb', eb0'⟩
    simp only [MatrixMap.kron_idChannel_apply_slice]
    erw [kron_apply_slice_right_general]
    apply congrArg
      (fun M : CMatrix q => (teleportationCorrection q result).map M qb qb')
    funext qa qa'
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
    change (MatrixMap.traceEffectToUnit ((generalizedBellPOVM q).effects result)) _
        PUnit.unit PUnit.unit =
      (MatrixMap.traceEffectToUnit ((generalizedBellPOVM q).effects result)) _
        PUnit.unit PUnit.unit
    apply congrArg
      (fun M : CMatrix (Prod q q) =>
        (MatrixMap.traceEffectToUnit ((generalizedBellPOVM q).effects result))
          M PUnit.unit PUnit.unit)
    funext u u'
    erw [MatrixMap.kron_idChannel_apply_slice]
    apply congrArg
      (fun M : CMatrix (Prod a ea) => C.alice.map M (u.1, ta) (u'.1, ta))
    funext v v'
    rfl

omit [Nonempty a] in
/-- The induced channel of the genuine protocol is exactly the original
forward-circuit realization. -/
theorem idealTeleportedProtocol_inducedChannel
    (R : EmbezzlingResource ea eb pa pb)
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (hR : C.resource = R.state) :
    (idealTeleportedProtocol R C hR).inducedChannel = C.realization := by
  change teleportedChannel C (idealTeleportationResource C) = C.realization
  exact teleportedChannel_ideal_eq_original C

/-- The full unhalved diamond norm of a channel against itself is zero. -/
theorem diamondNorm_self (E : Channel a b) : Channel.diamondNorm E E = 0 := by
  apply le_antisymm
  · apply Channel.diamondNorm_le_of_inputReferenceBound
    intro ω
    simp
  · exact Channel.diamondNorm_nonneg E E

/-- The constructed protocol simulates its target with zero full diamond
error. -/
theorem idealTeleportedProtocol_diamondError
    (R : EmbezzlingResource ea eb pa pb)
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (hR : C.resource = R.state) :
    (idealTeleportedProtocol R C hR).diamondError = 0 := by
  change Channel.diamondNorm
    (teleportedChannel C (idealTeleportationResource C)) C.realization = 0
  rw [teleportedChannel_ideal_eq_original]
  exact diamondNorm_self C.realization

omit [Nonempty a] in
/-- The auxiliary quantum wire is trivial, so its computed cost is zero. -/
theorem idealTeleportedProtocol_quantumCost
    (R : EmbezzlingResource ea eb pa pb)
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (hR : C.resource = R.state) :
    (idealTeleportedProtocol R C hR).quantumCommunicationCost = 0 := by
  change log2 (Fintype.card PUnit.{x + 1} : ℝ) = 0
  simp [log2]

omit [Nonempty a] in
/-- The Bell transcript costs exactly twice the logarithm of the original
quantum message rank. -/
theorem idealTeleportedProtocol_classicalCost
    (R : EmbezzlingResource ea eb pa pb)
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (hR : C.resource = R.state) :
    (idealTeleportedProtocol R C hR).classicalCommunicationCost =
      2 * log2 (Fintype.card q : ℝ) := by
  change log2 (Fintype.card (TeleportationTranscript q) : ℝ) = _
  exact teleportationClassicalCost_eq q

omit [Nonempty a] in
/-- The protocol exposes the accuracy of the genuine augmented resource. -/
theorem idealTeleportedProtocol_embezzlingAccuracy
    (R : EmbezzlingResource ea eb pa pb)
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (hR : C.resource = R.state) :
    (idealTeleportedProtocol R C hR).embezzlingAccuracy = R.accuracy := rfl

end Protocol

section Composition
variable {a : Type u} {ap : Type v} {r : Type w} {q : Type x}
variable {tA : Type z} {tB : Type s} {ea : Type t} {eb : Type m}
variable {pa : Type o} {pb : Type p}
variable [Fintype a] [DecidableEq a] [Nonempty a]
  [Fintype ap] [DecidableEq ap] [Nonempty ap]
variable [Fintype r] [DecidableEq r] [Fintype q] [DecidableEq q] [Nonempty q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable {ψ : PureVector (Prod (Prod a ap) r)} {weight : ℝ}

/-- The state-splitting channel after attaching its resource and discarding
Alice's kept output, which is the well-typed A1 target. -/
def StateSplittingProtocol.discardedRealization
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    Channel (Prod a ap) ap :=
  ((Channel.traceOutLeft a ap).comp P.realization).comp
    (StateSplittingProtocol.attachResource P)

/-- A3: a genuine reverse-Shannon protocol whose target is the composed A1
channel.  All physical fields and the realization proof come from A2. -/
def StateSplittingProtocol.toReverseShannonProtocol
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    ReverseShannonOneShotProtocol (StateSplittingProtocol.discardedRealization P)
      (TeleportationTranscript q) PUnit.{x + 1} (Prod a tA) tB
      (Prod ea q) (Prod eb q) pa pb :=
  let Q := idealTeleportedProtocol P.resource
    (StateSplittingProtocol.toForwardCircuit P) rfl
  { resource := Q.resource
    aliceInstrument := Q.aliceInstrument
    bobChannel := Q.bobChannel
    realization := Q.realization
    realization_map := Q.realization_map }

omit [Nonempty ap] in
/-- The A3 protocol induces exactly the resource-attached, Alice-discarded
state-splitting realization. -/
theorem StateSplittingProtocol.toReverseShannonProtocol_inducedChannel
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    (StateSplittingProtocol.toReverseShannonProtocol P).inducedChannel = (StateSplittingProtocol.discardedRealization P) := by
  change teleportedChannel (StateSplittingProtocol.toForwardCircuit P)
    (idealTeleportationResource (StateSplittingProtocol.toForwardCircuit P)) = _
  rw [teleportedChannel_ideal_eq_original]
  exact StateSplittingProtocol.toForwardCircuit_realization P

/-- The composed A3 protocol has zero full unhalved diamond error against its
computed target. -/
theorem StateSplittingProtocol.toReverseShannonProtocol_diamondError
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    (StateSplittingProtocol.toReverseShannonProtocol P).diamondError = 0 := by
  change Channel.diamondNorm
    (teleportedChannel (StateSplittingProtocol.toForwardCircuit P)
      (idealTeleportationResource (StateSplittingProtocol.toForwardCircuit P)))
    (StateSplittingProtocol.discardedRealization P) = 0
  rw [teleportedChannel_ideal_eq_original,
    StateSplittingProtocol.toForwardCircuit_realization]
  exact diamondNorm_self (StateSplittingProtocol.discardedRealization P)

omit [Nonempty ap] in
/-- A3 has no auxiliary quantum communication. -/
theorem StateSplittingProtocol.toReverseShannonProtocol_quantumCost
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    (StateSplittingProtocol.toReverseShannonProtocol P).quantumCommunicationCost = 0 := by
  change log2 (Fintype.card PUnit.{x + 1} : ℝ) = 0
  simp [log2]

omit [Nonempty ap] in
/-- A3 sends only the two-outcome Bell transcript. -/
theorem StateSplittingProtocol.toReverseShannonProtocol_classicalCost
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    (StateSplittingProtocol.toReverseShannonProtocol P).classicalCommunicationCost =
      2 * log2 (Fintype.card q : ℝ) := by
  change log2 (Fintype.card (TeleportationTranscript q) : ℝ) = _
  exact teleportationClassicalCost_eq q

end Composition
end QIT.ReverseShannonSimulation
