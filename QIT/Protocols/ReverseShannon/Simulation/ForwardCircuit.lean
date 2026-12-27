/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.FiniteBlock
public import QIT.Protocols.ReverseShannon.Teleportation
public import QIT.Protocols.ReverseShannon.Basic
public import QIT.Protocols.StateSplitting.Core

/-!
# Reverse Shannon simulation — Forward Circuit
-/

@[expose] public section

open QIT
open scoped ComplexOrder MatrixOrder BigOperators

noncomputable section

universe u v w x y z s t m n o p

namespace QIT.ReverseShannonSimulation

open TeleportationSimulation

section A1

variable {a : Type u} {ap : Type v} {r : Type w} {q : Type x}
variable {tA : Type y} {tB : Type z} {ea : Type m} {eb : Type n}
variable {pa : Type o} {pb : Type p}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype ap] [DecidableEq ap]
variable [Fintype r] [DecidableEq r] [Fintype q] [DecidableEq q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable {ψ : PureVector (Prod (Prod a ap) r)} {weight : ℝ}

def ssAliceOutputEquiv (a : Type u) (q : Type x) (tA : Type y) :
    Prod (Prod a q) tA ≃ Prod q (Prod a tA) where
  toFun x := (x.1.2, (x.1.1, x.2))
  invFun x := ((x.2.1, x.1), x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def ssAttachEquiv (a : Type u) (ap : Type v) (ea : Type m) (eb : Type n) :
    Prod (Prod a ap) (Prod ea eb) ≃ Prod (Prod (Prod a ap) ea) eb where
  toFun x := ((x.1, x.2.1), x.2.2)
  invFun x := (x.1.1, (x.1.2, x.2))
  left_inv _ := rfl
  right_inv _ := rfl

def StateSplittingProtocol.toForwardCircuit
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    ForwardQuantumMessageCircuit (Prod a ap) ap q (Prod a tA) tB ea eb where
  resource := P.resource.state
  alice := (Channel.reindex (ssAliceOutputEquiv a q tA)).comp P.aliceOperation
  bob := P.bobOperation

def StateSplittingProtocol.attachResource
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    Channel (Prod a ap) (Prod (Prod (Prod a ap) ea) eb) :=
  (Channel.reindex (ssAttachEquiv a ap ea eb)).comp
    (pureResourceAttachChannel (Prod a ap) P.resource.state)

theorem StateSplittingProtocol.toForwardCircuit_resource
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    (StateSplittingProtocol.toForwardCircuit P).resource = P.resource.state := rfl

theorem StateSplittingProtocol.toForwardCircuit_bob
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    (StateSplittingProtocol.toForwardCircuit P).bob = P.bobOperation := rfl

theorem StateSplittingProtocol.attachResource_map
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight)
    (X : CMatrix (Prod a ap)) :
    (StateSplittingProtocol.attachResource P).map X =
      (Matrix.kronecker X P.resource.state.state.matrix).submatrix
        (ssAttachEquiv a ap ea eb).symm (ssAttachEquiv a ap ea eb).symm := by
  unfold StateSplittingProtocol.attachResource
  simp only [Channel.comp, LinearMap.comp_apply, Channel.reindex_map_submatrix,
    pureResourceAttachChannel_map]

/-- The three register relabelings around the forward wire collapse to the
state-splitting Bob regrouping. -/
def ssWireRegroupEquiv (a : Type u) (q : Type x) (tA : Type y) (eb : Type n) :
    Prod (Prod (Prod a q) tA) eb ≃ Prod (Prod q eb) (Prod a tA) :=
  (((ssAliceOutputEquiv a q tA).prodCongr (Equiv.refl eb)).trans
    (preGadgetEquiv q (Prod a tA) eb)).trans (postGadgetEquiv q (Prod a tA) eb)

theorem ssWireRegroupEquiv_eq (a : Type u) (q : Type x) (tA : Type y) (eb : Type n) :
    ssWireRegroupEquiv a q tA eb = stateSplittingBobRegroupEquiv a q tA eb := by
  apply Equiv.ext
  rintro ⟨⟨⟨a0, q0⟩, t0⟩, e0⟩
  rfl

theorem ssAttachEquiv_eq_reverseShannon (a : Type u) (ap : Type v)
    (ea : Type m) (eb : Type n) :
    ssAttachEquiv a ap ea eb = reverseShannonResourceAttachEquiv (Prod a ap) ea eb := by
  apply Equiv.ext
  rintro ⟨⟨a0, ap0⟩, ⟨ea0, eb0⟩⟩
  rfl

/-- Reindexing commutes with the three-wire regrouping. -/
theorem forward_wire_reindex
    (a : Type u) (q : Type x) (tA : Type y) (eb : Type n)
    [Fintype a] [DecidableEq a] [Fintype q] [DecidableEq q]
    [Fintype tA] [DecidableEq tA] [Fintype eb] [DecidableEq eb] :
    (Channel.reindex (postGadgetEquiv q (Prod a tA) eb)).comp
      ((Channel.reindex (preGadgetEquiv q (Prod a tA) eb)).comp
        ((Channel.reindex (ssAliceOutputEquiv a q tA)).prod
          (Channel.idChannel eb))) =
      Channel.reindex (stateSplittingBobRegroupEquiv a q tA eb) := by
  rw [qr_prod_reindex_id_left]
  rw [← fqswChannel_comp_assoc]
  rw [← qr_reindex_trans, ← qr_reindex_trans]
  rw [← ssWireRegroupEquiv_eq]
  rfl

/-- Version with the remaining input channel left explicit. -/
theorem forward_wire_reindex_comp
    {α : Type s} [Fintype α] [DecidableEq α]
    (a : Type u) (q : Type x) (tA : Type y) (eb : Type n)
    [Fintype a] [DecidableEq a] [Fintype q] [DecidableEq q]
    [Fintype tA] [DecidableEq tA] [Fintype eb] [DecidableEq eb]
    (A : Channel α (Prod (Prod (Prod a q) tA) eb)) :
    (Channel.reindex (postGadgetEquiv q (Prod a tA) eb)).comp
      ((Channel.reindex (preGadgetEquiv q (Prod a tA) eb)).comp
        (((Channel.reindex (ssAliceOutputEquiv a q tA)).prod
          (Channel.idChannel eb)).comp A)) =
      (Channel.reindex (stateSplittingBobRegroupEquiv a q tA eb)).comp A := by
  calc
    _ = ((Channel.reindex (postGadgetEquiv q (Prod a tA) eb)).comp
        ((Channel.reindex (preGadgetEquiv q (Prod a tA) eb)).comp
          ((Channel.reindex (ssAliceOutputEquiv a q tA)).prod
            (Channel.idChannel eb)))).comp A := by
          simp only [fqswChannel_comp_assoc]
    _ = _ := by rw [forward_wire_reindex]

/-- Discarding Bob's trash, Alice's spectator, and Alice's kept output in the
forward organization is the same discard as in the state-splitting formula. -/
theorem stateSplitting_discard_reindex
    (a : Type u) (ap : Type v) (tA : Type y) (tB : Type z)
    [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap]
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB] :
    (Channel.traceOutLeft a ap).comp
      ((Channel.traceOutLeft (Prod tB tA) (Prod a ap)).comp
        (Channel.reindex (stateSplittingFinalEquiv ap tB a tA))) =
      (Channel.traceOutRight ap tB).comp
        (Channel.traceOutRight (Prod ap tB) (Prod a tA)) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro Y
  ext i j
  simp only [Channel.comp, LinearMap.comp_apply, Channel.traceOutLeft,
    Channel.traceOutRight, Channel.reindex_map_submatrix,
    MatrixMap.partialTraceA, MatrixMap.partialTraceB, LinearMap.coe_mk,
    AddHom.coe_mk, QIT.partialTraceA, QIT.partialTraceB, Matrix.submatrix_apply]
  simp only [stateSplittingFinalEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Version with the remaining input channel left explicit. -/
theorem stateSplitting_discard_reindex_comp
    {α : Type s} [Fintype α] [DecidableEq α]
    (a : Type u) (ap : Type v) (tA : Type y) (tB : Type z)
    [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap]
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    (A : Channel α (Prod (Prod ap tB) (Prod a tA))) :
    (Channel.traceOutLeft a ap).comp
      ((Channel.traceOutLeft (Prod tB tA) (Prod a ap)).comp
        ((Channel.reindex (stateSplittingFinalEquiv ap tB a tA)).comp A)) =
      (Channel.traceOutRight ap tB).comp
        ((Channel.traceOutRight (Prod ap tB) (Prod a tA)).comp A) := by
  calc
    _ = ((Channel.traceOutLeft a ap).comp
        ((Channel.traceOutLeft (Prod tB tA) (Prod a ap)).comp
          (Channel.reindex (stateSplittingFinalEquiv ap tB a tA)))).comp A := by
          simp only [fqswChannel_comp_assoc]
    _ = _ := by
      rw [stateSplitting_discard_reindex]
      simp only [fqswChannel_comp_assoc]

theorem StateSplittingProtocol.toForwardCircuit_realization
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    (StateSplittingProtocol.toForwardCircuit P).realization =
      ((Channel.traceOutLeft a ap).comp P.realization).comp
        (StateSplittingProtocol.attachResource P) := by
  have hreal : P.realization =
      (Channel.traceOutLeft (Prod tB tA) (Prod a ap)).comp
        ((Channel.reindex (stateSplittingFinalEquiv ap tB a tA)).comp
          ((P.bobOperation.prod (Channel.idChannel (Prod a tA))).comp
            ((Channel.reindex (stateSplittingBobRegroupEquiv a q tA eb)).comp
              (P.aliceOperation.prod (Channel.idChannel eb))))) := by
    rw [Channel.mk.injEq]
    apply LinearMap.ext
    intro M
    exact P.realization_map M
  rw [hreal]
  unfold ForwardQuantumMessageCircuit.realization preGadget postGadget
    StateSplittingProtocol.toForwardCircuit StateSplittingProtocol.attachResource
  rw [qr_prod_comp_id_right]
  simp only [fqswChannel_comp_assoc]
  rw [forward_wire_reindex_comp]
  rw [ssAttachEquiv_eq_reverseShannon]
  rw [stateSplitting_discard_reindex_comp]

end A1

section Cost
variable {q : Type y} [Fintype q] [DecidableEq q] [Nonempty q]

theorem teleported_quantumCommunicationCost_eq_zero :
    log2 (Fintype.card PUnit.{y + 1} : ℝ) = 0 := by
  simp [log2]

omit [DecidableEq q] [Nonempty q] in
theorem teleported_classicalCommunicationCost_eq :
    log2 (Fintype.card (TeleportationTranscript q) : ℝ) =
      teleportationClassicalCost q := rfl

omit [DecidableEq q] [Nonempty q] in
theorem teleported_classicalCommunicationCost_eq_two :
    log2 (Fintype.card (TeleportationTranscript q) : ℝ) =
      2 * log2 (Fintype.card q : ℝ) := teleportationClassicalCost_eq q

end Cost
end QIT.ReverseShannonSimulation
