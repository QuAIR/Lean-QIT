/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Basic
public import QIT.Protocols.ReverseShannon.Pullback
public import QIT.Protocols.ReverseShannon.DiamondAncilla
public import QIT.Protocols.ReverseShannon.ConverseGadget
public import QIT.Protocols.TeleportationLOCC
public import QIT.Coding.EntanglementAssisted.Asymptotic.Final
public import QIT.Information.Entropy.BinaryEntropy

/-!
# The reverse Shannon asymptotic converse

This module proves the converse half of the quantum reverse Shannon theorem
[BertaChristandlRenner2009Qrst, QRST_v18.tex:597-609]: every asymptotic
one-way simulation of a finite channel `E` whose auxiliary quantum wire has
vanishing normalized cost must spend classical communication at rate at least
the entanglement-assisted classical capacity of `E`.

Structure:
* nonemptyness of the transcript, wire, and resource registers forced by the
  trace-preserving realization;
* the composite classical-transcript code: the entanglement-assisted code's
  encoder and decoder, the simulator's instrument and correction channels, and
  a teleportation gadget that absorbs the quantum wire into
  `2 * log₂ |q|` bits of extra classical transcript;
* the telescoping identity identifying the composite success probability with
  the code's success probability evaluated against the realized channel;
* the diamond-norm error transfer and the per-block Fano bound;
* the asymptotic endpoints `Channel.entanglementAssistedClassicalCapacity_le_*`.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w y z s t m n o uM uEA uEB

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable {x : Type w} {q : Type y} {tA : Type z} {tB : Type s}
variable {ea : Type t} {eb : Type m} {pa : Type n} {pb : Type o}
variable [Fintype x] [Fintype q] [DecidableEq q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable {E : Channel a b} {k : ℕ}

/-! ## Nonemptyness of the protocol registers -/

namespace ReverseShannonOneShotProtocol

/-- Matrices on an empty finite system form a subsingleton. -/
private theorem subsingleton_cmatrix_of_isEmpty {α : Type*} [IsEmpty α] :
    Subsingleton (CMatrix α) :=
  ⟨fun _A _B => Matrix.ext fun i => (IsEmpty.false i).elim⟩

/-- The partial trace of the zero matrix is zero. -/
private theorem partialTraceB_zero {c : Type*} [Fintype c] {d : Type*} [Fintype d] :
    QIT.partialTraceB (a := c) (b := d) (0 : CMatrix (Prod c d)) = 0 := by
  ext i i'
  simp [QIT.partialTraceB]

/-- The classical transcript register of a simulation protocol is nonempty:
with an empty transcript the realization would annihilate every input. -/
theorem nonempty_outcome [Nonempty a]
    (P : ReverseShannonOneShotProtocol (E.tensorPower k) x q tA tB ea eb pa pb) :
    Nonempty x := by
  by_contra hne
  have hx : IsEmpty x := not_nonempty_iff.mp hne
  have hzero : P.realization.map (1 : CMatrix (TensorPower a k)) = 0 := by
    rw [P.realization_map]
    exact Finset.sum_eq_zero fun xx _ => (hx.false xx).elim
  have htr := P.realization.tracePreserving (1 : CMatrix (TensorPower a k))
  rw [hzero, Matrix.trace_zero, Matrix.trace_one] at htr
  have : Nonempty (TensorPower a k) := tensorPower_nonempty_of_nonempty k
  exact (Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)) htr.symm

/-- The quantum wire of a simulation protocol is nonempty: with an empty wire
the instrument outputs live on an empty system and the realization would
annihilate every input. -/
theorem nonempty_wire [Nonempty a]
    (P : ReverseShannonOneShotProtocol (E.tensorPower k) x q tA tB ea eb pa pb) :
    Nonempty q := by
  by_contra hne
  have hq : IsEmpty q := not_nonempty_iff.mp hne
  have h1 : IsEmpty (Prod q tA) := ⟨fun p => hq.false p.1⟩
  have h2 : IsEmpty (Prod (Prod q tA) eb) := ⟨fun p => h1.false p.1⟩
  have hsub : Subsingleton (CMatrix (Prod (Prod q tA) eb)) :=
    subsingleton_cmatrix_of_isEmpty
  have hzero : P.realization.map (1 : CMatrix (TensorPower a k)) = 0 := by
    rw [P.realization_map]
    refine Finset.sum_eq_zero fun xx _ => ?_
    have hkron :
        MatrixMap.kron (P.aliceInstrument.branch xx) (Channel.idChannel eb).map
          ((Channel.reindex (reverseShannonResourceAttachEquiv
              (TensorPower a k) ea eb)).map
            (Matrix.kronecker (1 : CMatrix (TensorPower a k))
              P.resource.state.state.matrix)) = 0 :=
      hsub.elim _ _
    rw [hkron]
    simp only [map_zero]
    rw [partialTraceB_zero, partialTraceB_zero]
  have htr := P.realization.tracePreserving (1 : CMatrix (TensorPower a k))
  rw [hzero, Matrix.trace_zero, Matrix.trace_one] at htr
  have : Nonempty (TensorPower a k) := tensorPower_nonempty_of_nonempty k
  exact (Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)) htr.symm

/-- Alice's half of the embezzling resource is nonempty. -/
theorem nonempty_ea
    (P : ReverseShannonOneShotProtocol (E.tensorPower k) x q tA tB ea eb pa pb) :
    Nonempty ea := by
  by_contra hne
  have hea : IsEmpty ea := not_nonempty_iff.mp hne
  have hprod : IsEmpty (Prod ea eb) := ⟨fun p => hea.false p.1⟩
  have hzero : (rankOneMatrix P.resource.state.amp).trace = 0 := by
    rw [Matrix.trace]
    exact Finset.sum_eq_zero fun i _ => (hprod.false i).elim
  have htr := P.resource.state.trace_rankOne_eq_one
  rw [hzero] at htr
  exact zero_ne_one htr

/-- Bob's half of the embezzling resource is nonempty. -/
theorem nonempty_eb
    (P : ReverseShannonOneShotProtocol (E.tensorPower k) x q tA tB ea eb pa pb) :
    Nonempty eb := by
  by_contra hne
  have heb : IsEmpty eb := not_nonempty_iff.mp hne
  have hprod : IsEmpty (Prod ea eb) := ⟨fun p => heb.false p.2⟩
  have hzero : (rankOneMatrix P.resource.state.amp).trace = 0 := by
    rw [Matrix.trace]
    exact Finset.sum_eq_zero fun i _ => (hprod.false i).elim
  have htr := P.resource.state.trace_rankOne_eq_one
  rw [hzero] at htr
  exact zero_ne_one htr

end ReverseShannonOneShotProtocol

namespace EntanglementAssistedClassicalCode

variable {M : Type uM} [Fintype M] [DecidableEq M] [Nonempty M]
variable {EAc : Type uEA} [Fintype EAc] [DecidableEq EAc]
variable {EBc : Type uEB} [Fintype EBc] [DecidableEq EBc]

/-- Alice's shared-state register of an entanglement-assisted code is
nonempty. -/
theorem nonempty_encoderShare (C : EntanglementAssistedClassicalCode E k M EAc EBc) :
    Nonempty EAc := by
  have h := C.sharedState.trace_eq_one
  by_contra hne
  have hA : IsEmpty EAc := not_nonempty_iff.mp hne
  have hprod : IsEmpty (Prod EAc EBc) := ⟨fun p => hA.false p.1⟩
  have hzero : C.sharedState.matrix.trace = 0 := by
    rw [Matrix.trace]
    exact Finset.sum_eq_zero fun i _ => (hprod.false i).elim
  rw [hzero] at h
  exact zero_ne_one h

/-- Bob's shared-state register of an entanglement-assisted code is
nonempty. -/
theorem nonempty_decoderShare (C : EntanglementAssistedClassicalCode E k M EAc EBc) :
    Nonempty EBc := by
  have h := C.sharedState.trace_eq_one
  by_contra hne
  have hB : IsEmpty EBc := not_nonempty_iff.mp hne
  have hprod : IsEmpty (Prod EAc EBc) := ⟨fun p => hB.false p.2⟩
  have hzero : C.sharedState.matrix.trace = 0 := by
    rw [Matrix.trace]
    exact Finset.sum_eq_zero fun i _ => (hprod.false i).elim
  rw [hzero] at h
  exact zero_ne_one h

end EntanglementAssistedClassicalCode

/-! ## The composite classical-transcript code -/

namespace ReverseShannonConverse

variable {M : Type uM} [Fintype M] [DecidableEq M] [Nonempty M]
variable {EAc : Type uEA} [Fintype EAc] [DecidableEq EAc]
variable {EBc : Type uEB} [Fintype EBc] [DecidableEq EBc]
variable [Nonempty q]
variable (C : EntanglementAssistedClassicalCode E k M EAc EBc)
variable (P : ReverseShannonOneShotProtocol (E.tensorPower k) x q tA tB ea eb pa pb)

/-- Regroup Alice's composite lab to expose the code share for encoding. -/
private def aliceRegroupIn (EAc : Type uEA) (ea : Type t) (q : Type y) :
    Prod (Prod EAc ea) q ≃ Prod EAc (Prod ea q) where
  toFun x := (x.1.1, (x.1.2, x.2))
  invFun x := ((x.1, x.2.1), x.2.2)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Regroup the encoded systems to the instrument's input grouping. -/
private def aliceRegroupMid (An : Type u) (ea : Type t) (q : Type y) :
    Prod An (Prod ea q) ≃ Prod (Prod An ea) q where
  toFun x := ((x.1, x.2.1), x.2.2)
  invFun x := (x.1.1, (x.1.2, x.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Regroup the instrument output so the wire meets Alice's teleportation
half for the Bell measurement. -/
private def aliceBellRegroup (q : Type y) (tA : Type z) :
    Prod (Prod q tA) q ≃ Prod (Prod q q) tA where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Regroup Bob's composite lab so the wire meets his embezzling half for the
outcome-conditioned correction. -/
private def bobRegroupIn (EBc : Type uEB) (eb : Type m) (q : Type y) :
    Prod (Prod EBc eb) q ≃ Prod (Prod q eb) EBc where
  toFun x := ((x.2, x.1.2), x.1.1)
  invFun x := ((x.2, x.1.2), x.1.1)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Regroup Bob's correction output to expose the trash for the partial
trace. -/
private def bobRegroupOut (Bn : Type v) (tB : Type s) (EBc : Type uEB) :
    Prod (Prod Bn tB) EBc ≃ Prod (Prod Bn EBc) tB where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Regroup the three-way product shared state into the composite labs. -/
private def sharedStateRegroup (EAc : Type uEA) (EBc : Type uEB) (ea : Type t)
    (eb : Type m) (q : Type y) :
    Prod (Prod (Prod EAc EBc) (Prod ea eb)) (Prod q q) ≃
      Prod (Prod (Prod EAc ea) q) (Prod (Prod EBc eb) q) where
  toFun x := (((x.1.1.1, x.1.2.1), x.2.1), ((x.1.1.2, x.1.2.2), x.2.2))
  invFun x := (((x.1.1.1, x.2.1.1), (x.1.1.2, x.2.1.2)), (x.1.2, x.2.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Alice's branch map for transcript outcome `xx`, before the Bell
measurement: encode, regroup, then run the instrument branch with her
teleportation half as a spectator. -/
private def aliceBranchMap (m : M) (xx : x) :
    MatrixMap (Prod (Prod EAc ea) q) (Prod (Prod q tA) q) :=
  (MatrixMap.kron (P.aliceInstrument.branch xx) (Channel.idChannel q).map).comp
    ((Channel.reindex (aliceRegroupMid (TensorPower a k) ea q)).map.comp
      ((MatrixMap.kron (C.encoder m).map
          (Channel.idChannel (Prod ea q)).map).comp
        (Channel.reindex (aliceRegroupIn EAc ea q)).map))

/-- Alice's outcome map for transcript outcome `(xx, ij)`: the instrument
branch, the Bell measurement against her teleportation half, and the trash
discard, landing on the unit system. -/
private def aliceOutcomeMap (m : M) (xi : Prod x (TeleportationOutcome q)) :
    MatrixMap (Prod (Prod EAc ea) q) PUnit.{y + 1} :=
  ((Channel.traceOutLeft tA PUnit.{y + 1}).map.comp
      (Channel.reindex (Equiv.prodComm PUnit.{y + 1} tA)).map).comp
    ((MatrixMap.kron
        (MatrixMap.traceEffectToUnit ((generalizedBellPOVM q).effects xi.2))
        (Channel.idChannel tA).map).comp
      ((Channel.reindex (aliceBellRegroup q tA)).map.comp
        (aliceBranchMap C P m xi.1)))

/-- The composite outcome map is trace-nonincreasing CP. -/
private theorem aliceOutcomeMap_tnicp (m : M) (xi : Prod x (TeleportationOutcome q)) :
    MatrixMap.TraceNonincreasingCP (aliceOutcomeMap C P m xi) := by
  show MatrixMap.TraceNonincreasingCP
    (((Channel.traceOutLeft tA PUnit.{y + 1}).map.comp
        (Channel.reindex (Equiv.prodComm PUnit.{y + 1} tA)).map).comp
      ((MatrixMap.kron
          (MatrixMap.traceEffectToUnit ((generalizedBellPOVM q).effects xi.2))
          (Channel.idChannel tA).map).comp
        ((Channel.reindex (aliceBellRegroup q tA)).map.comp
          ((MatrixMap.kron (P.aliceInstrument.branch xi.1)
              (Channel.idChannel q).map).comp
            ((Channel.reindex (aliceRegroupMid (TensorPower a k) ea q)).map.comp
              ((MatrixMap.kron (C.encoder m).map
                  (Channel.idChannel (Prod ea q)).map).comp
                (Channel.reindex (aliceRegroupIn EAc ea q)).map))))))
  apply MatrixMap.TraceNonincreasingCP.comp
  · apply MatrixMap.TraceNonincreasingCP.comp
    · exact MatrixMap.traceNonincreasingCP_of_tracePreserving
        (Channel.traceOutLeft tA PUnit.{y + 1}).completelyPositive
        (Channel.traceOutLeft tA PUnit.{y + 1}).tracePreserving
    · exact MatrixMap.traceNonincreasingCP_of_tracePreserving
        (Channel.reindex _).completelyPositive
        (Channel.reindex _).tracePreserving
  · apply MatrixMap.TraceNonincreasingCP.comp
    · apply MatrixMap.traceNonincreasingCP_kron_id
      exact MatrixMap.traceEffectToUnit_traceNonincreasingCP
        ((generalizedBellPOVM q).pos xi.2)
        ((generalizedBellPOVM q).effects_le_one xi.2)
    · apply MatrixMap.TraceNonincreasingCP.comp
      · exact MatrixMap.traceNonincreasingCP_of_tracePreserving
          (Channel.reindex _).completelyPositive
          (Channel.reindex _).tracePreserving
      · apply MatrixMap.TraceNonincreasingCP.comp
        · exact MatrixMap.traceNonincreasingCP_kron_id
            (P.aliceInstrument.branchTraceNonincreasingCP xi.1)
        · apply MatrixMap.TraceNonincreasingCP.comp
          · exact MatrixMap.traceNonincreasingCP_of_tracePreserving
              (Channel.reindex _).completelyPositive
              (Channel.reindex _).tracePreserving
          · apply MatrixMap.TraceNonincreasingCP.comp
            · exact MatrixMap.traceNonincreasingCP_kron_id
                (MatrixMap.traceNonincreasingCP_of_tracePreserving
                  (C.encoder m).completelyPositive
                  (C.encoder m).tracePreserving)
            · exact MatrixMap.traceNonincreasingCP_of_tracePreserving
                (Channel.reindex _).completelyPositive
                (Channel.reindex _).tracePreserving

/-- The trace of Alice's Bell-measurement stage, summed over the Bell
outcomes, returns the trace of the branch output: the Bell effects sum to the
identity and the discard stages are trace-preserving. -/
private theorem aliceOutcomeMap_sum_trace_bell (m : M) (xx : x)
    (X : CMatrix (Prod (Prod EAc ea) q)) :
    (∑ ij : TeleportationOutcome q,
        ((aliceOutcomeMap C P m (xx, ij)) X).trace) =
      ((aliceBranchMap C P m xx) X).trace := by
  have hstep : ∀ ij : TeleportationOutcome q,
      ((aliceOutcomeMap C P m (xx, ij)) X).trace =
        ((QIT.partialTraceB (a := Prod q q) (b := tA)
            ((Channel.reindex (aliceBellRegroup q tA)).map
              (aliceBranchMap C P m xx X))) *
          (generalizedBellPOVM q).effects ij).trace := by
    intro ij
    show ((((Channel.traceOutLeft tA PUnit.{y + 1}).map.comp
        (Channel.reindex (Equiv.prodComm PUnit.{y + 1} tA)).map).comp
      ((MatrixMap.kron
          (MatrixMap.traceEffectToUnit ((generalizedBellPOVM q).effects ij))
          (Channel.idChannel tA).map).comp
        ((Channel.reindex (aliceBellRegroup q tA)).map.comp
          (aliceBranchMap C P m xx)))) X).trace = _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    rw [(Channel.traceOutLeft tA PUnit.{y + 1}).tracePreserving,
      (Channel.reindex _).tracePreserving]
    rw [MatrixMap.trace_kron_idChannel_right]
    rw [MatrixMap.traceEffectToUnit_apply_of_posSemidef
      ((generalizedBellPOVM q).pos ij)]
    show (∑ _p : PUnit.{y + 1}, (QIT.partialTraceB (a := Prod q q) (b := tA)
        ((Channel.reindex (aliceBellRegroup q tA)).map
          (aliceBranchMap C P m xx X)) *
      (generalizedBellPOVM q).effects ij).trace) = _
    simp
  calc
    (∑ ij : TeleportationOutcome q,
        ((aliceOutcomeMap C P m (xx, ij)) X).trace) =
        ∑ ij : TeleportationOutcome q,
          ((QIT.partialTraceB (a := Prod q q) (b := tA)
              ((Channel.reindex (aliceBellRegroup q tA)).map
                (aliceBranchMap C P m xx X))) *
            (generalizedBellPOVM q).effects ij).trace :=
      Finset.sum_congr rfl fun ij _ => hstep ij
    _ = ((QIT.partialTraceB (a := Prod q q) (b := tA)
            ((Channel.reindex (aliceBellRegroup q tA)).map
              (aliceBranchMap C P m xx X))) *
          ∑ ij : TeleportationOutcome q, (generalizedBellPOVM q).effects ij).trace := by
        rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = ((aliceBranchMap C P m xx) X).trace := by
        rw [(generalizedBellPOVM q).sum_eq_one, Matrix.mul_one,
          QIT.partialTraceB_trace, (Channel.reindex _).tracePreserving]

/-- The composite outcome maps are trace-total: the sum of the branch traces
over the full transcript is the input trace. -/
private theorem aliceOutcomeMap_sum_trace (m : M)
    (X : CMatrix (Prod (Prod EAc ea) q)) :
    (∑ xi : Prod x (TeleportationOutcome q),
        ((aliceOutcomeMap C P m xi) X).trace) = X.trace := by
  have hbranch : ∀ xx : x, ((aliceBranchMap C P m xx) X).trace =
      ((P.aliceInstrument.branch xx)
        (QIT.partialTraceB (a := Prod (TensorPower a k) ea) (b := q)
          ((Channel.reindex (aliceRegroupMid (TensorPower a k) ea q)).map
            ((MatrixMap.kron (C.encoder m).map
                (Channel.idChannel (Prod ea q)).map).comp
              (Channel.reindex (aliceRegroupIn EAc ea q)).map <| X)))).trace := by
    intro xx
    simp only [aliceBranchMap]
    rw [LinearMap.comp_apply, MatrixMap.trace_kron_idChannel_right,
      LinearMap.comp_apply]
  calc
    (∑ xi : Prod x (TeleportationOutcome q),
        ((aliceOutcomeMap C P m xi) X).trace) =
        ∑ xx : x, ∑ ij : TeleportationOutcome q,
          ((aliceOutcomeMap C P m (xx, ij)) X).trace :=
      Fintype.sum_prod_type (fun xi => ((aliceOutcomeMap C P m xi) X).trace)
    _ = ∑ xx : x, ((aliceBranchMap C P m xx) X).trace :=
      Finset.sum_congr rfl fun xx _ => aliceOutcomeMap_sum_trace_bell C P m xx X
    _ = ∑ xx : x, ((P.aliceInstrument.branch xx)
        (QIT.partialTraceB (a := Prod (TensorPower a k) ea) (b := q)
          ((Channel.reindex (aliceRegroupMid (TensorPower a k) ea q)).map
            ((MatrixMap.kron (C.encoder m).map
                (Channel.idChannel (Prod ea q)).map).comp
              (Channel.reindex (aliceRegroupIn EAc ea q)).map <| X)))).trace :=
      Finset.sum_congr rfl fun xx _ => hbranch xx
    _ = X.trace := by
      rw [← Matrix.trace_sum, ← LinearMap.sum_apply,
        P.aliceInstrument.sum_branch_eq_total,
        P.aliceInstrument.total.tracePreserving, QIT.partialTraceB_trace,
        (Channel.reindex _).tracePreserving]
      rw [LinearMap.comp_apply, MatrixMap.trace_kron_idChannel_right,
        (C.encoder m).tracePreserving, QIT.partialTraceB_trace,
        (Channel.reindex _).tracePreserving]

/-- Alice's composite encoder POVM: the Heisenberg adjoints of the outcome
maps at the unit effect. -/
private def compositeEncoderPOVM (m : M) :
    POVM (Prod x (TeleportationOutcome q)) (Prod (Prod EAc ea) q) where
  effects xi := MatrixMap.krausAdjoint (aliceOutcomeMap_tnicp C P m xi).kraus
    (1 : CMatrix PUnit.{y + 1})
  pos xi := MatrixMap.krausAdjoint_mapsPositive _ _ Matrix.PosSemidef.one
  sum_eq_one := by
    apply MatrixMap.eq_of_trace_mul_eq_trace_mul
    intro X
    rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_one]
    have hborn : ∀ xi : Prod x (TeleportationOutcome q),
        (X * MatrixMap.krausAdjoint (aliceOutcomeMap_tnicp C P m xi).kraus
            (1 : CMatrix PUnit.{y + 1})).trace =
          ((aliceOutcomeMap C P m xi) X).trace := by
      intro xi
      rw [← MatrixMap.ofKraus_trace_duality,
        (aliceOutcomeMap_tnicp C P m xi).ofKraus_kraus, Matrix.mul_one]
    rw [Finset.sum_congr rfl fun xi _ => hborn xi]
    exact aliceOutcomeMap_sum_trace C P m X

/-- Bob's composite pipeline channel: correct the teleportation half, run the
outcome-conditioned correction channel with the code share as spectator, and
discard the trash. -/
private def bobPipeline (xx : x) (ij : TeleportationOutcome q) :
    Channel (Prod (Prod EBc eb) q) (Prod (TensorPower b k) EBc) :=
  (Channel.traceOutRight (Prod (TensorPower b k) EBc) tB).comp
    ((Channel.reindex (bobRegroupOut (TensorPower b k) tB EBc)).comp
      (((P.bobChannel xx).prod (Channel.idChannel EBc)).comp
        ((Channel.reindex (bobRegroupIn EBc eb q)).comp
          ((Channel.idChannel (Prod EBc eb)).prod
            (teleportationCorrection q ij)))))

/-- Bob's composite decoder POVM: the code decoder pulled back through the
correction pipeline. -/
private def compositeDecoderPOVM (xi : Prod x (TeleportationOutcome q)) :
    POVM M (Prod (Prod EBc eb) q) :=
  C.decoder.pullbackChannel (bobPipeline P xi.1 xi.2)

/-- The composite shared state: the code's shared state, the embezzling
resource, and the teleportation resource, regrouped into the two labs. -/
private def compositeSharedState :
    State (Prod (Prod (Prod EAc ea) q) (Prod (Prod EBc eb) q)) :=
  ((C.sharedState.prod P.resource.state.state).prod
      (teleportationEntanglementResource q).state).reindex
    (sharedStateRegroup EAc EBc ea eb q)

/-- The composite classical-transcript code at one blocklength. -/
private def compositeTranscriptCode [DecidableEq x] [Nonempty x] :
    ClassicalTranscriptCode M (Prod x (TeleportationOutcome q))
      (Prod (Prod EAc ea) q) (Prod (Prod EBc eb) q) where
  sharedState := compositeSharedState C P
  encoder := compositeEncoderPOVM C P
  decoder := compositeDecoderPOVM C P

/-! ## The per-summand adjoint form -/

/-- Per-transcript Born summand after the two Heisenberg-adjoint moves: the
composite encoder effect moves onto Alice's outcome map and the pulled-back
decoder effect moves onto Bob's pipeline channel. -/
private theorem composite_summand_adjoint [Nonempty EBc] [Nonempty eb]
    (m : M) (xi : Prod x (TeleportationOutcome q)) :
    ((compositeSharedState C P).matrix *
      Matrix.kronecker ((compositeEncoderPOVM C P m).effects xi)
        ((compositeDecoderPOVM C P xi).effects m)).trace =
    ((MatrixMap.kron (Channel.idChannel PUnit.{y + 1}).map
        (bobPipeline P xi.1 xi.2).map
        ((MatrixMap.kron (aliceOutcomeMap C P m xi)
            (Channel.idChannel (Prod (Prod EBc eb) q)).map)
          (compositeSharedState C P).matrix)) *
      Matrix.kronecker (1 : CMatrix PUnit.{y + 1})
        (C.decoder.effects m)).trace := by
  show ((compositeSharedState C P).matrix * Matrix.kronecker
      (MatrixMap.krausAdjoint (aliceOutcomeMap_tnicp C P m xi).kraus
        (1 : CMatrix PUnit.{y + 1}))
      (MatrixMap.krausAdjoint (bobPipeline P xi.1 xi.2).krausFamily
        (C.decoder.effects m))).trace = _
  rw [MatrixMap.trace_mul_kronecker_krausAdjoint_eq _
      (compositeSharedState C P).matrix (1 : CMatrix PUnit.{y + 1}) _]
  rw [(aliceOutcomeMap_tnicp C P m xi).ofKraus_kraus]
  rw [MatrixMap.trace_mul_kronecker_krausAdjoint_right_eq _
      _ (1 : CMatrix PUnit.{y + 1}) (C.decoder.effects m)]
  rw [(bobPipeline P xi.1 xi.2).ofKraus_krausFamily]

/-! ## The realized channel as a sum of transcript branches -/

/-- Attaching the embezzling resource to a block input, as a linear map. -/
private def attachResourceMap :
    MatrixMap (TensorPower a k) (Prod (TensorPower a k) (Prod ea eb)) where
  toFun X := Matrix.kronecker X P.resource.state.state.matrix
  map_add' X Y := by
    ext i j
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, add_mul]
  map_smul' c X := by
    ext i j
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, mul_assoc]

/-- The per-transcript summand of the realization channel: Alice's branch and
Bob's correction composed with the resource attachment, as a matrix map. -/
private def bobSummandMap (xx : x) :
    MatrixMap (TensorPower a k) (TensorPower b k) :=
  (MatrixMap.partialTraceB (TensorPower b k) tB).comp
    ((MatrixMap.partialTraceB (Prod (TensorPower b k) tB) tA).comp
      ((MatrixMap.kron (P.bobChannel xx).map (Channel.idChannel tA).map).comp
        ((Channel.reindex (reverseShannonBobRegroupEquiv q tA eb)).map.comp
          ((MatrixMap.kron (P.aliceInstrument.branch xx)
              (Channel.idChannel eb).map).comp
            ((Channel.reindex (reverseShannonResourceAttachEquiv
                (TensorPower a k) ea eb)).map.comp
              (attachResourceMap P))))))

omit [Nonempty q] in
/-- The realization channel is the sum of its transcript branches. -/
private theorem realization_eq_sum_bobSummand :
    P.realization.map = ∑ xx : x, bobSummandMap P xx := by
  apply LinearMap.ext
  intro X
  rw [P.realization_map X, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun xx _ => ?_
  rfl

/-- Trace of a Kronecker product, restated for the `Matrix.kronecker`
spelling used throughout QIT. -/
private theorem trace_kronecker' {c : Type*} [Fintype c] {d : Type*} [Fintype d]
    (A : CMatrix c) (B : CMatrix d) :
    (Matrix.kronecker A B).trace = A.trace * B.trace :=
  Matrix.trace_kronecker A B

/-- Product of Kronecker products, restated for the `Matrix.kronecker`
spelling used throughout QIT. -/
private theorem mul_kronecker_mul' {l m_ n_ l' m' n' : Type*} [Fintype m_]
    [Fintype m'] (A : Matrix l m_ ℂ) (B : Matrix m_ n_ ℂ) (A' : Matrix l' m' ℂ)
    (B' : Matrix m' n' ℂ) :
    Matrix.kronecker (A * B) (A' * B') =
      Matrix.kronecker A A' * Matrix.kronecker B B' :=
  Matrix.mul_kronecker_mul A B A' B'

omit [Fintype x] [Nonempty q] in
/-- Product tests against the unit system collapse. -/
private theorem trace_kronecker_one_punit_mul {c : Type v} [Fintype c]
    [DecidableEq c] (Y D : CMatrix c) :
    (Matrix.kronecker (1 : CMatrix PUnit.{y + 1}) Y *
      Matrix.kronecker (1 : CMatrix PUnit.{y + 1}) D).trace = (Y * D).trace := by
  rw [← mul_kronecker_mul', Matrix.one_mul, trace_kronecker']
  simp [Matrix.trace_one]

/-! ## Register plumbing for the telescoping identity -/

/-- Reindexing along the trivial equivalence is the identity map. -/
private theorem reindex_refl_map {c : Type v} [Fintype c] [DecidableEq c]
    (X : CMatrix c) : (Channel.reindex (Equiv.refl c)).map X = X := by
  rw [Channel.reindex_map_submatrix]
  ext i j
  rfl

/-- Regroup the encoded code share and the embezzling resource so the
instrument branch sees its input on the left and Bob's shares are idle on the
right. -/
private def encOutRegroup (An : Type u) (EBc : Type uEB) (ea : Type t)
    (eb : Type m) :
    Prod (Prod An EBc) (Prod ea eb) ≃ Prod (Prod An ea) (Prod EBc eb) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Regroup the instrument branch output and Bob's idle shares to expose the
quantum wire on the far right. -/
private def wirePreRegroup (q : Type y) (tA : Type z) (r : Type*) :
    Prod (Prod q tA) r ≃ Prod (Prod tA r) q where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun x := ((x.2, x.1.1), x.1.2)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Align the Bell-measurement and wire-correction layers to the teleportation
gadget grouping: the spectator (trash and Bob's idle shares) on the left, the
Bell pair and the wire on the right. -/
private def gadgetInEquiv (q : Type y) (tA : Type z) (r : Type*) :
    Prod (Prod (Prod q q) tA) (Prod r q) ≃
      Prod (Prod tA r) (Prod (Prod q q) q) where
  toFun x := ((x.1.2, x.2.1), (x.1.1, x.2.2))
  invFun x := ((x.2.1, x.1.1), (x.1.2, x.2.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Align the teleportation gadget output back to the chain grouping. -/
private def gadgetOutEquiv (q : Type y) (tA : Type z) (r : Type*) :
    Prod (Prod tA r) (Prod PUnit.{y + 1} q) ≃
      Prod (Prod PUnit.{y + 1} tA) (Prod r q) where
  toFun x := ((x.2.1, x.1.1), (x.1.2, x.2.2))
  invFun x := ((x.1.2, x.2.1), (x.1.1, x.2.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- The pre-gadget state on the spectator-plus-wire registers: Alice's encoder
and instrument branch applied to the code share and her embezzling half,
regrouped to expose the quantum wire. -/
private def wirePreState (m : M) (xx : x) :
    CMatrix (Prod (Prod tA (Prod EBc eb)) q) :=
  (Channel.reindex (wirePreRegroup q tA (Prod EBc eb))).map
    (MatrixMap.kron (P.aliceInstrument.branch xx)
        (Channel.idChannel (Prod EBc eb)).map
      ((Channel.reindex (encOutRegroup (TensorPower a k) EBc ea eb)).map
        (MatrixMap.kron
          (MatrixMap.kron (C.encoder m).map (Channel.idChannel EBc).map)
          (Channel.idChannel (Prod ea eb)).map
          (Matrix.kronecker C.sharedState.matrix
            P.resource.state.state.matrix))))

/-- The Bell-measurement and wire-correction summands collapse to the
one-way-LOCC teleportation channel. -/
private theorem sum_bell_correction :
    (∑ ij : TeleportationOutcome q,
      MatrixMap.kron
        (MatrixMap.traceEffectToUnit ((generalizedBellPOVM q).effects ij))
        (teleportationCorrection q ij).map) =
      (teleportationLOCC q).toChannel.map :=
  (teleportationLOCC_toChannel_map q).symm

/-- The Kronecker map with an identity right factor, applied to a product
matrix unit, splits entrywise into the left map and a delta on the right
factor. -/
private theorem kron_single_left_entry {c₁ : Type u} {c₂ : Type v} {c₃ : Type w}
    [Fintype c₁] [DecidableEq c₁] [Fintype c₂] [DecidableEq c₂]
    [Fintype c₃] [DecidableEq c₃] (Φ : MatrixMap c₁ c₂)
    (i i' : Prod c₁ c₃) (bd bd' : Prod c₂ c₃) :
    MatrixMap.kron Φ (Channel.idChannel c₃).map (Matrix.single i i' (1 : ℂ)) bd bd' =
      Φ (Matrix.single i.1 i'.1 (1 : ℂ)) bd.1 bd'.1 *
        (if i.2 = bd.2 ∧ i'.2 = bd'.2 then (1 : ℂ) else 0) := by
  rw [← Prod.mk.eta (p := i), ← Prod.mk.eta (p := i'),
    single_prod_eq_kronecker_single, MatrixMap.kron_apply_kronecker,
    Channel.idChannel_map_apply]
  rw [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.single_apply]

/-- The Kronecker map with an identity left factor, applied to a product
matrix unit, splits entrywise into a delta on the left factor and the right
map. -/
private theorem kron_single_right_entry {c₁ : Type u} {c₂ : Type v} {c₃ : Type w}
    [Fintype c₁] [DecidableEq c₁] [Fintype c₂] [DecidableEq c₂]
    [Fintype c₃] [DecidableEq c₃] (Ψ : MatrixMap c₂ c₃)
    (j j' : Prod c₁ c₂) (bd bd' : Prod c₁ c₃) :
    MatrixMap.kron (Channel.idChannel c₁).map Ψ (Matrix.single j j' (1 : ℂ)) bd bd' =
      (if j.1 = bd.1 ∧ j'.1 = bd'.1 then (1 : ℂ) else 0) *
        Ψ (Matrix.single j.2 j'.2 (1 : ℂ)) bd.2 bd'.2 := by
  rw [← Prod.mk.eta (p := j), ← Prod.mk.eta (p := j'),
    single_prod_eq_kronecker_single, MatrixMap.kron_apply_kronecker,
    Channel.idChannel_map_apply]
  rw [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.single_apply]

/-- The Kronecker map applied to a product matrix unit splits entrywise into
the two factor entries. -/
private theorem kron_single_pair_entry {c₁ : Type u} {c₂ : Type v} {c₃ : Type w}
    {c₄ : Type u} [Fintype c₁] [DecidableEq c₁] [Fintype c₂] [DecidableEq c₂]
    [Fintype c₃] [DecidableEq c₃] [Fintype c₄] [DecidableEq c₄]
    (Φ : MatrixMap c₁ c₂) (Ψ : MatrixMap c₃ c₄)
    (g g' : Prod c₁ c₃) (bd bd' : Prod c₂ c₄) :
    MatrixMap.kron Φ Ψ (Matrix.single g g' (1 : ℂ)) bd bd' =
      Φ (Matrix.single g.1 g'.1 (1 : ℂ)) bd.1 bd'.1 *
        Ψ (Matrix.single g.2 g'.2 (1 : ℂ)) bd.2 bd'.2 := by
  rw [← Prod.mk.eta (p := g), ← Prod.mk.eta (p := g'),
    single_prod_eq_kronecker_single, MatrixMap.kron_apply_kronecker,
    Matrix.kronecker, Matrix.kroneckerMap_apply]

omit [DecidableEq q] [DecidableEq tA] [Nonempty q] in
/-- Reorder ten nested finite sums into the order needed for the
teleportation-gadget shuffle: the four summed registers with delta constraints
go to the inside (reversed, so the innermost sum meets the outermost
ite-condition), the surviving six stay outside. -/
private theorem sum_ten_gadget_permute {r : Type*} [Fintype r]
    (f : r → q → r → q → q → q → tA → q → q → tA → ℂ) :
    (∑ E : r, ∑ w : q, ∑ E' : r, ∑ w' : q,
        ∑ i₁ : q, ∑ i₂ : q, ∑ t : tA, ∑ i₁' : q, ∑ i₂' : q, ∑ t' : tA,
          f E w E' w' i₁ i₂ t i₁' i₂' t') =
      ∑ i₁ : q, ∑ i₂ : q, ∑ w : q, ∑ i₁' : q, ∑ i₂' : q, ∑ w' : q,
        ∑ t' : tA, ∑ t : tA, ∑ E' : r, ∑ E : r,
          f E w E' w' i₁ i₂ t i₁' i₂' t' := by
  classical
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  conv_rhs =>
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
  let e : (((((((((r × q) × r) × q) × q) × q) × tA) × q) × q) × tA) ≃
      (((((((((q × q) × q) × q) × q) × q) × tA) × tA) × r) × r) := {
    toFun := fun t =>
      (((((((((t.1.1.1.1.1.2, t.1.1.1.1.2), t.1.1.1.1.1.1.1.1.2),
        t.1.1.2), t.1.2), t.1.1.1.1.1.1.2), t.2), t.1.1.1.2),
        t.1.1.1.1.1.1.1.2), t.1.1.1.1.1.1.1.1.1)
    invFun := fun s =>
      (((((((((s.2, s.1.1.1.1.1.1.1.2), s.1.2), s.1.1.1.1.2),
        s.1.1.1.1.1.1.1.1.1), s.1.1.1.1.1.1.1.1.2), s.1.1.2),
        s.1.1.1.1.1.1.2), s.1.1.1.1.1.2), s.1.1.1.2)
    left_inv := by
      intro t
      rcases t with ⟨⟨⟨⟨⟨⟨⟨⟨⟨E, w⟩, E'⟩, w'⟩, i₁⟩, i₂⟩, t0⟩, i₁'⟩, i₂'⟩, t0'⟩
      rfl
    right_inv := by
      intro s
      rcases s with ⟨⟨⟨⟨⟨⟨⟨⟨⟨i₁, i₂⟩, w⟩, i₁'⟩, i₂'⟩, w'⟩, t0'⟩, t0⟩, E'⟩, E⟩
      rfl }
  simpa [e] using
    (Finset.sum_equiv e (s := Finset.univ) (t := Finset.univ)
      (fun _ => by simp)
      (fun t _ => by
        rcases t with ⟨⟨⟨⟨⟨⟨⟨⟨⟨E, w⟩, E'⟩, w'⟩, i₁⟩, i₂⟩, t0⟩, i₁'⟩, i₂'⟩, t0'⟩
        rfl))

omit [DecidableEq q] [DecidableEq tA] [Nonempty q] in
/-- Reverse the innermost four of ten nested finite sums, so that the
innermost sum meets the outermost ite-condition in the shuffle collapse. -/
private theorem sum_ten_gadget_permute_right {r : Type*} [Fintype r]
    (f : q → q → q → q → q → q → tA → r → tA → r → ℂ) :
    (∑ g₁ : q, ∑ g₂ : q, ∑ w : q, ∑ g₁' : q, ∑ g₂' : q, ∑ w' : q,
        ∑ u₁ : tA, ∑ u₂ : r, ∑ u₁' : tA, ∑ u₂' : r,
          f g₁ g₂ w g₁' g₂' w' u₁ u₂ u₁' u₂') =
      ∑ g₁ : q, ∑ g₂ : q, ∑ w : q, ∑ g₁' : q, ∑ g₂' : q, ∑ w' : q,
        ∑ u₂' : r, ∑ u₁' : tA, ∑ u₂ : r, ∑ u₁ : tA,
          f g₁ g₂ w g₁' g₂' w' u₁ u₂ u₁' u₂' := by
  classical
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_prod_type']
  conv_rhs =>
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
  let e : (((((((((q × q) × q) × q) × q) × q) × tA) × r) × tA) × r) ≃
      (((((((((q × q) × q) × q) × q) × q) × r) × tA) × r) × tA) := {
    toFun := fun t =>
      (((((((((t.1.1.1.1.1.1.1.1.1, t.1.1.1.1.1.1.1.1.2), t.1.1.1.1.1.1.1.2),
        t.1.1.1.1.1.1.2), t.1.1.1.1.1.2), t.1.1.1.1.2), t.2), t.1.2),
        t.1.1.2), t.1.1.1.2)
    invFun := fun s =>
      (((((((((s.1.1.1.1.1.1.1.1.1, s.1.1.1.1.1.1.1.1.2), s.1.1.1.1.1.1.1.2),
        s.1.1.1.1.1.1.2), s.1.1.1.1.1.2), s.1.1.1.1.2), s.2), s.1.2),
        s.1.1.2), s.1.1.1.2)
    left_inv := by
      intro t
      rcases t with ⟨⟨⟨⟨⟨⟨⟨⟨⟨g₁, g₂⟩, w⟩, g₁'⟩, g₂'⟩, w'⟩, u₁⟩, u₂⟩, u₁'⟩, u₂'⟩
      rfl
    right_inv := by
      intro s
      rcases s with ⟨⟨⟨⟨⟨⟨⟨⟨⟨g₁, g₂⟩, w⟩, g₁'⟩, g₂'⟩, w'⟩, u₂'⟩, u₁'⟩, u₂⟩, u₁⟩
      rfl }
  simpa [e] using
    (Finset.sum_equiv e (s := Finset.univ) (t := Finset.univ)
      (fun _ => by simp)
      (fun t _ => by
        rcases t with ⟨⟨⟨⟨⟨⟨⟨⟨⟨g₁, g₂⟩, w⟩, g₁'⟩, g₂'⟩, w'⟩, u₁⟩, u₂⟩, u₁'⟩, u₂'⟩
        rfl))

omit [Nonempty q] in
/-- The Bell-measurement/wire-correction shuffle: a Kronecker product of an
Alice-side map (paired with the trash identity) and a wire-correction map
(paired with the spectator identity) equals the gadget-regrouped Kronecker of
the spectator identity with the paired Alice/wire maps. Entrywise, both sides
collapse through the same delta constraints. -/
private theorem kron_bell_correction_shuffle
    {r : Type*} [Fintype r] [DecidableEq r]
    (Φ : MatrixMap (Prod q q) PUnit.{y + 1}) (Ψ : MatrixMap q q)
    (X : CMatrix (Prod (Prod (Prod q q) tA) (Prod r q))) :
    MatrixMap.kron (MatrixMap.kron Φ (Channel.idChannel tA).map)
        (MatrixMap.kron (Channel.idChannel r).map Ψ) X =
      (Channel.reindex (gadgetOutEquiv q tA r)).map
        (MatrixMap.kron (Channel.idChannel (Prod tA r)).map
          (MatrixMap.kron Φ Ψ)
          ((Channel.reindex (gadgetInEquiv q tA r)).map X)) := by
  ext bd bd'
  obtain ⟨⟨p, t⟩, ⟨E, w⟩⟩ := bd
  obtain ⟨⟨p', t'⟩, ⟨E', w'⟩⟩ := bd'
  show (∑ j : Prod r q, ∑ j' : Prod r q, ∑ i : Prod (Prod q q) tA,
      ∑ i' : Prod (Prod q q) tA,
      X (i, j) (i', j') *
        (MatrixMap.kron Φ (Channel.idChannel tA).map) (Matrix.single i i' 1) (p, t) (p', t') *
        (MatrixMap.kron (Channel.idChannel r).map Ψ) (Matrix.single j j' 1) (E, w) (E', w')) = _
  simp_rw [kron_single_left_entry, kron_single_right_entry]
  simp only [Fintype.sum_prod_type]
  rw [sum_ten_gadget_permute (fun E0 w0 E0' w0' i₁ i₂ t0 i₁' i₂' t0' =>
    X (((i₁, i₂), t0), (E0, w0)) (((i₁', i₂'), t0'), (E0', w0')) *
      (Φ (Matrix.single (i₁, i₂) (i₁', i₂') 1) p p' *
        (if t0 = t ∧ t0' = t' then 1 else 0)) *
      ((if E0 = E ∧ E0' = E' then 1 else 0) *
        Ψ (Matrix.single w0 w0' 1) w w'))]
  simp only [ite_and, mul_ite, ite_mul, mul_zero, zero_mul, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  -- the right-hand side, as a standalone computation (keeps defeq checks small)
  have hRHS : (Channel.reindex (gadgetOutEquiv q tA r)).map
      (MatrixMap.kron (Channel.idChannel (Prod tA r)).map (MatrixMap.kron Φ Ψ)
        ((Channel.reindex (gadgetInEquiv q tA r)).map X))
        ((p, t), (E, w)) ((p', t'), (E', w')) =
      ∑ g₁ : q, ∑ g₂ : q, ∑ w0 : q, ∑ g₁' : q, ∑ g₂' : q, ∑ w0' : q,
        X (((g₁, g₂), t), (E, w0)) (((g₁', g₂'), t'), (E', w0')) *
          (Φ (Matrix.single (g₁, g₂) (g₁', g₂') 1) p p' *
            Ψ (Matrix.single w0 w0' 1) w w') := by
    rw [Channel.reindex_map_submatrix, Matrix.submatrix_apply]
    have hOut : (gadgetOutEquiv q tA r).symm ((p, t), (E, w)) = ((t, E), (p, w)) := rfl
    have hOut' : (gadgetOutEquiv q tA r).symm ((p', t'), (E', w')) =
        ((t', E'), (p', w')) := rfl
    rw [hOut, hOut']
    show (∑ g : Prod (Prod q q) q, ∑ g' : Prod (Prod q q) q,
        ∑ u : Prod tA r, ∑ u' : Prod tA r,
        ((Channel.reindex (gadgetInEquiv q tA r)).map X) (u, g) (u', g') *
          (Channel.idChannel (Prod tA r)).map (Matrix.single u u' 1) (t, E) (t', E') *
          (MatrixMap.kron Φ Ψ) (Matrix.single g g' 1) (p, w) (p', w')) = _
    simp only [Channel.idChannel_map_apply, Matrix.single_apply, kron_single_pair_entry,
      Channel.reindex_map_submatrix, Matrix.submatrix_apply]
    have hIn : ∀ (u : Prod tA r) (g : Prod (Prod q q) q),
        (gadgetInEquiv q tA r).symm (u, g) = ((g.1, u.1), (u.2, g.2)) := fun _ _ => rfl
    simp_rw [hIn]
    simp only [Fintype.sum_prod_type]
    rw [sum_ten_gadget_permute_right (fun g₁ g₂ w0 g₁' g₂' w0' u₁ u₂ u₁' u₂' =>
      X (((g₁, g₂), u₁), (u₂, w0)) (((g₁', g₂'), u₁'), (u₂', w0')) *
        (if (u₁, u₂) = (t, E) ∧ (u₁', u₂') = (t', E') then 1 else 0) *
        (Φ (Matrix.single (g₁, g₂) (g₁', g₂') 1) p p' *
          Ψ (Matrix.single w0 w0' 1) w w'))]
    simp only [Prod.mk.injEq]
    simp only [ite_and, mul_ite, ite_mul, mul_zero, zero_mul, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hRHS]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  ring

/-! ## The pre-gadget state repackaging -/

/-- Exchange the middle two of four registers. -/
private def midWireShuffle (A : Type*) (R : Type*) (Q₁ : Type*) (Q₂ : Type*) :
    Prod (Prod A R) (Prod Q₁ Q₂) ≃ Prod (Prod A Q₁) (Prod R Q₂) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
  left_inv := by intro x; rfl
  right_inv := by intro y; rfl

/-- Regroup the encoded composite state so the encoder's output share meets
Alice's embezzling half and the quantum wire. -/
private def encOutShuffle (An : Type u) (EBc : Type uEB) (ea : Type t)
    (eb : Type m) (q : Type y) :
    Prod (Prod (Prod An ea) (Prod EBc eb)) (Prod q q) ≃
      Prod (Prod An (Prod ea q)) (Prod (Prod EBc eb) q) where
  toFun x := ((x.1.1.1, (x.1.1.2, x.2.1)), (x.1.2, x.2.2))
  invFun y := (((y.1.1, y.1.2.1), y.2.1), (y.1.2.2, y.2.2))
  left_inv := by intro x; rfl
  right_inv := by intro y; rfl

/-- Alice's pre-encoder regrouping of the three-way shared state: the
composite-lab grouping followed by the encoder-input regrouping. -/
private def alicePreEncRegroup (EAc : Type uEA) (EBc : Type uEB) (ea : Type t)
    (eb : Type m) (q : Type y) :
    Prod (Prod (Prod EAc EBc) (Prod ea eb)) (Prod q q) ≃
      Prod (Prod EAc (Prod ea q)) (Prod (Prod EBc eb) q) :=
  (sharedStateRegroup EAc EBc ea eb q).trans
    (Equiv.prodCongr (aliceRegroupIn EAc ea q)
      (Equiv.refl (Prod (Prod EBc eb) q)))

/-- The encoded-state regrouping matching `alicePreEncRegroup`: Bob's share
moves out of the encoded product, then the middle exchange. -/
private def encPostRegroup (An : Type u) (EBc : Type uEB) (ea : Type t)
    (eb : Type m) (q : Type y) :
    Prod (Prod (Prod An EBc) (Prod ea eb)) (Prod q q) ≃
      Prod (Prod An (Prod ea q)) (Prod (Prod EBc eb) q) :=
  (Equiv.prodCongr (encOutRegroup An EBc ea eb) (Equiv.refl (Prod q q))).trans
    (encOutShuffle An EBc ea eb q)

/-- The full pre-gadget input regrouping, from the Bell-measurement and
wire-correction grouping to the spectator-plus-gadget grouping. -/
private def gadgetPackInEquiv (q : Type y) (tA : Type z) (r : Type*) :
    Prod (Prod (Prod q q) tA) (Prod r q) ≃
      Prod (Prod tA r) (Prod q (Prod q q)) :=
  (gadgetInEquiv q tA r).trans
    (Equiv.prodCongr (Equiv.refl (Prod tA r))
      (teleportationLOCCInputEquiv q).symm)

/-- A left-factor reindex tensored with an identity channel is a product
reindex. -/
private theorem kron_reindex_idChannel_map {c : Type u} {d : Type v} {e' : Type w}
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype e']
    [DecidableEq e'] (e : c ≃ d) :
    MatrixMap.kron (Channel.reindex e).map (Channel.idChannel e').map =
      (Channel.reindex (Equiv.prodCongr e (Equiv.refl e'))).map := by
  have hG : (Channel.idChannel e').map =
      (Channel.reindex (Equiv.refl e')).map := by
    ext Y
    rw [Channel.idChannel_map_apply, reindex_refl_map]
  ext X
  rw [Channel.reindex_map_prodCongr, hG]

/-- A right-factor reindex tensored with an identity channel is a product
reindex. -/
private theorem kron_idChannel_reindex_map {c : Type u} {d : Type v} {e' : Type w}
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype e']
    [DecidableEq e'] (e : c ≃ d) :
    MatrixMap.kron (Channel.idChannel e').map (Channel.reindex e).map =
      (Channel.reindex (Equiv.prodCongr (Equiv.refl e') e)).map := by
  have hG : (Channel.idChannel e').map =
      (Channel.reindex (Equiv.refl e')).map := by
    ext Y
    rw [Channel.idChannel_map_apply, reindex_refl_map]
  ext X
  rw [Channel.reindex_map_prodCongr, hG]

/-- Moving a matrix map out of the left Kronecker factor tensors it with the
identity channel. -/
private theorem kronecker_map_left_eq_kron {c : Type u} {d : Type v} {e' : Type w}
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype e']
    [DecidableEq e'] (F : MatrixMap c d) (X : CMatrix c) (Y : CMatrix e') :
    Matrix.kronecker (F X) Y =
      MatrixMap.kron F (Channel.idChannel e').map (Matrix.kronecker X Y) := by
  rw [MatrixMap.kron_apply_kronecker, Channel.idChannel_map_apply]

/-- Reindexing the left factor of a Kronecker product is a product reindex. -/
private theorem kronecker_reindex_left {c : Type u} {d : Type v} {e' : Type w}
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype e']
    [DecidableEq e'] (e : c ≃ d) (X : CMatrix c) (Y : CMatrix e') :
    Matrix.kronecker ((Channel.reindex e).map X) Y =
      (Channel.reindex (Equiv.prodCongr e (Equiv.refl e'))).map
        (Matrix.kronecker X Y) := by
  rw [Channel.reindex_map_submatrix, Channel.reindex_map_submatrix]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
    Prod.map]

omit [Nonempty q] in
/-- The encoder layer shuffles past Alice's pre-encoding regrouping: applying
the encoder with the embezzling-and-wire identity on the composite-lab
grouping of the shared state equals applying it with Bob's shares idle on
the right, up to the encoded-side regrouping. Entrywise, both sides collapse
through the same delta constraints. -/
private theorem kron_encoder_layer_shuffle
    (Φ : MatrixMap EAc (TensorPower a k))
    (Z : CMatrix (Prod (Prod (Prod EAc EBc) (Prod ea eb)) (Prod q q))) :
    MatrixMap.kron (MatrixMap.kron Φ (Channel.idChannel (Prod ea q)).map)
        (Channel.idChannel (Prod (Prod EBc eb) q)).map
        ((Channel.reindex (alicePreEncRegroup EAc EBc ea eb q)).map Z) =
      (Channel.reindex (encPostRegroup (TensorPower a k) EBc ea eb q)).map
        (MatrixMap.kron
          (MatrixMap.kron (MatrixMap.kron Φ (Channel.idChannel EBc).map)
            (Channel.idChannel (Prod ea eb)).map)
          (Channel.idChannel (Prod q q)).map Z) := by
  set F := (Channel.reindex (alicePreEncRegroup EAc EBc ea eb q)).map Z with hF
  ext bd bd'
  obtain ⟨⟨an, eav, qA⟩, ⟨ebc, ebv⟩, qB⟩ := bd
  obtain ⟨⟨an', eav', qA'⟩, ⟨ebc', ebv'⟩, qB'⟩ := bd'
  show (∑ j : Prod (Prod EBc eb) q, ∑ j' : Prod (Prod EBc eb) q,
      ∑ i : Prod EAc (Prod ea q), ∑ i' : Prod EAc (Prod ea q),
      F (i, j) (i', j') *
        (MatrixMap.kron Φ (Channel.idChannel (Prod ea q)).map)
          (Matrix.single i i' (1 : ℂ)) (an, (eav, qA)) (an', (eav', qA')) *
        (Channel.idChannel (Prod (Prod EBc eb) q)).map
          (Matrix.single j j' (1 : ℂ)) ((ebc, ebv), qB)
            ((ebc', ebv'), qB')) = _
  simp only [kron_single_left_entry, Channel.idChannel_map_apply,
    Matrix.single_apply]
  simp only [ite_and, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Fintype.sum_prod_type]
  simp only [Prod.mk.injEq]
  simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  -- the right-hand side, as a standalone computation (keeps defeq checks small)
  have hRHS : (Channel.reindex (encPostRegroup (TensorPower a k) EBc ea eb q)).map
      (MatrixMap.kron
        (MatrixMap.kron (MatrixMap.kron Φ (Channel.idChannel EBc).map)
          (Channel.idChannel (Prod ea eb)).map)
        (Channel.idChannel (Prod q q)).map Z)
      ((an, (eav, qA)), ((ebc, ebv), qB))
      ((an', (eav', qA')), ((ebc', ebv'), qB')) =
    ∑ i₁ : EAc, ∑ i₁' : EAc,
      Z (((i₁, ebc), (eav, ebv)), (qA, qB))
        (((i₁', ebc'), (eav', ebv')), (qA', qB')) *
        Φ (Matrix.single i₁ i₁' (1 : ℂ)) an an' := by
    rw [Channel.reindex_map_submatrix, Matrix.submatrix_apply]
    have hE1 : (encPostRegroup (TensorPower a k) EBc ea eb q).symm
        ((an, (eav, qA)), ((ebc, ebv), qB)) =
        (((an, ebc), (eav, ebv)), (qA, qB)) := rfl
    have hE1' : (encPostRegroup (TensorPower a k) EBc ea eb q).symm
        ((an', (eav', qA')), ((ebc', ebv'), qB')) =
        (((an', ebc'), (eav', ebv')), (qA', qB')) := rfl
    rw [hE1, hE1']
    show (∑ j : Prod q q, ∑ j' : Prod q q,
        ∑ i : Prod (Prod EAc EBc) (Prod ea eb),
        ∑ i' : Prod (Prod EAc EBc) (Prod ea eb),
        Z (i, j) (i', j') *
          (MatrixMap.kron (MatrixMap.kron Φ (Channel.idChannel EBc).map)
            (Channel.idChannel (Prod ea eb)).map)
            (Matrix.single i i' (1 : ℂ)) ((an, ebc), (eav, ebv))
              ((an', ebc'), (eav', ebv')) *
          (Channel.idChannel (Prod q q)).map
            (Matrix.single j j' (1 : ℂ)) (qA, qB) (qA', qB')) = _
    simp only [kron_single_left_entry, Channel.idChannel_map_apply,
      Matrix.single_apply]
    simp only [ite_and, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp only [Fintype.sum_prod_type]
    simp only [Prod.mk.injEq]
    simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [hRHS]
  simp only [hF, Channel.reindex_map_submatrix, Matrix.submatrix_apply]
  have hE0 : ∀ i₁ : EAc, (alicePreEncRegroup EAc EBc ea eb q).symm
      ((i₁, (eav, qA)), ((ebc, ebv), qB)) =
      (((i₁, ebc), (eav, ebv)), (qA, qB)) := fun _ => rfl
  have hE0' : ∀ i₁' : EAc, (alicePreEncRegroup EAc EBc ea eb q).symm
      ((i₁', (eav', qA')), ((ebc', ebv'), qB')) =
      (((i₁', ebc'), (eav', ebv')), (qA', qB')) := fun _ => rfl
  simp_rw [hE0, hE0']

omit [Nonempty q] in
/-- The instrument-branch layer shuffles past the middle-exchange regrouping:
applying the branch with the wire identity on the regrouped state equals
applying it with Bob's shares idle on the right, up to the output
middle-exchange. Entrywise, both sides collapse through the same delta
constraints. -/
private theorem kron_branch_layer_shuffle
    (Φ : MatrixMap (Prod (TensorPower a k) ea) (Prod q tA))
    (Z : CMatrix (Prod (Prod (Prod (TensorPower a k) ea) (Prod EBc eb))
      (Prod q q))) :
    MatrixMap.kron (MatrixMap.kron Φ (Channel.idChannel q).map)
        (Channel.idChannel (Prod (Prod EBc eb) q)).map
        ((Channel.reindex (midWireShuffle (Prod (TensorPower a k) ea)
          (Prod EBc eb) q q)).map Z) =
      (Channel.reindex (midWireShuffle (Prod q tA) (Prod EBc eb) q q)).map
        (MatrixMap.kron (MatrixMap.kron Φ (Channel.idChannel (Prod EBc eb)).map)
          (Channel.idChannel (Prod q q)).map Z) := by
  set F := (Channel.reindex (midWireShuffle (Prod (TensorPower a k) ea)
    (Prod EBc eb) q q)).map Z with hF
  ext bd bd'
  obtain ⟨⟨⟨w0, t0⟩, qA⟩, ⟨ebc, ebv⟩, qB⟩ := bd
  obtain ⟨⟨⟨w0', t0'⟩, qA'⟩, ⟨ebc', ebv'⟩, qB'⟩ := bd'
  show (∑ j : Prod (Prod EBc eb) q, ∑ j' : Prod (Prod EBc eb) q,
      ∑ i : Prod (Prod (TensorPower a k) ea) q,
      ∑ i' : Prod (Prod (TensorPower a k) ea) q,
      F (i, j) (i', j') *
        (MatrixMap.kron Φ (Channel.idChannel q).map)
          (Matrix.single i i' (1 : ℂ)) ((w0, t0), qA) ((w0', t0'), qA') *
        (Channel.idChannel (Prod (Prod EBc eb) q)).map
          (Matrix.single j j' (1 : ℂ)) ((ebc, ebv), qB)
            ((ebc', ebv'), qB')) = _
  simp only [kron_single_left_entry, Channel.idChannel_map_apply,
    Matrix.single_apply]
  simp only [ite_and, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  -- the right-hand side, as a standalone computation (keeps defeq checks small)
  have hRHS : (Channel.reindex (midWireShuffle (Prod q tA) (Prod EBc eb) q q)).map
      (MatrixMap.kron (MatrixMap.kron Φ (Channel.idChannel (Prod EBc eb)).map)
        (Channel.idChannel (Prod q q)).map Z)
      (((w0, t0), qA), ((ebc, ebv), qB)) (((w0', t0'), qA'), ((ebc', ebv'), qB')) =
    ∑ iₐ : TensorPower a k, ∑ i_b : ea,
      ∑ iₐ' : TensorPower a k, ∑ i_b' : ea,
      Z (((iₐ, i_b), (ebc, ebv)), (qA, qB))
        (((iₐ', i_b'), (ebc', ebv')), (qA', qB')) *
        Φ (Matrix.single (iₐ, i_b) (iₐ', i_b') (1 : ℂ)) (w0, t0) (w0', t0') := by
    rw [Channel.reindex_map_submatrix, Matrix.submatrix_apply]
    have hE1 : (midWireShuffle (Prod q tA) (Prod EBc eb) q q).symm
        (((w0, t0), qA), ((ebc, ebv), qB)) =
        (((w0, t0), (ebc, ebv)), (qA, qB)) := rfl
    have hE1' : (midWireShuffle (Prod q tA) (Prod EBc eb) q q).symm
        (((w0', t0'), qA'), ((ebc', ebv'), qB')) =
        (((w0', t0'), (ebc', ebv')), (qA', qB')) := rfl
    rw [hE1, hE1']
    show (∑ j : Prod q q, ∑ j' : Prod q q,
        ∑ i : Prod (Prod (TensorPower a k) ea) (Prod EBc eb),
        ∑ i' : Prod (Prod (TensorPower a k) ea) (Prod EBc eb),
        Z (i, j) (i', j') *
          (MatrixMap.kron Φ (Channel.idChannel (Prod EBc eb)).map)
            (Matrix.single i i' (1 : ℂ)) ((w0, t0), (ebc, ebv))
              ((w0', t0'), (ebc', ebv')) *
          (Channel.idChannel (Prod q q)).map
            (Matrix.single j j' (1 : ℂ)) (qA, qB) (qA', qB')) = _
    simp only [kron_single_left_entry, Channel.idChannel_map_apply,
      Matrix.single_apply]
    simp only [ite_and, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp only [Fintype.sum_prod_type]
    simp only [Prod.mk.injEq]
    simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [hRHS]
  simp only [hF, Channel.reindex_map_submatrix, Matrix.submatrix_apply]
  have hE0 : ∀ i₁ : Prod (TensorPower a k) ea,
      (midWireShuffle (Prod (TensorPower a k) ea) (Prod EBc eb) q q).symm
        ((i₁, qA), ((ebc, ebv), qB)) =
      ((i₁, (ebc, ebv)), (qA, qB)) := fun _ => rfl
  have hE0' : ∀ i₁' : Prod (TensorPower a k) ea,
      (midWireShuffle (Prod (TensorPower a k) ea) (Prod EBc eb) q q).symm
        ((i₁', qA'), ((ebc', ebv'), qB')) =
      ((i₁', (ebc', ebv')), (qA', qB')) := fun _ => rfl
  simp_rw [hE0, hE0']

omit [Nonempty q] in
/-- The two-step regrouping after the encoded layer folds into the
middle-exchange form expected by the branch-layer shuffle. -/
private theorem reindex_aliceRegroupMid_encPostRegroup
    (Y : CMatrix (Prod (Prod (Prod (TensorPower a k) EBc) (Prod ea eb))
      (Prod q q))) :
    (Channel.reindex (Equiv.prodCongr (aliceRegroupMid (TensorPower a k) ea q)
        (Equiv.refl (Prod (Prod EBc eb) q)))).map
      ((Channel.reindex (encPostRegroup (TensorPower a k) EBc ea eb q)).map Y) =
    (Channel.reindex (midWireShuffle (Prod (TensorPower a k) ea) (Prod EBc eb)
        q q)).map
      ((Channel.reindex (Equiv.prodCongr (encOutRegroup (TensorPower a k) EBc
        ea eb) (Equiv.refl (Prod q q)))).map Y) := by
  rw [← Channel.reindex_map_trans, ← Channel.reindex_map_trans]
  have heqv : (encPostRegroup (TensorPower a k) EBc ea eb q).trans
      (Equiv.prodCongr (aliceRegroupMid (TensorPower a k) ea q)
        (Equiv.refl (Prod (Prod EBc eb) q))) =
      (Equiv.prodCongr (encOutRegroup (TensorPower a k) EBc ea eb)
        (Equiv.refl (Prod q q))).trans
      (midWireShuffle (Prod (TensorPower a k) ea) (Prod EBc eb) q q) := by
    apply Equiv.ext
    rintro ⟨⟨⟨an, ebc⟩, ⟨eav, ebv⟩⟩, ⟨qA, qB⟩⟩
    rfl
  rw [heqv]

omit [Nonempty q] in
/-- The outer regrouping past the gadget agrees with the spectator-append
regrouping of the pre-gadget state. -/
private theorem reindex_gadgetPackIn_outer
    (Y : CMatrix (Prod (Prod (Prod q tA) (Prod EBc eb)) (Prod q q))) :
    (Channel.reindex (gadgetPackInEquiv q tA (Prod EBc eb))).map
      ((Channel.reindex (Equiv.prodCongr (aliceBellRegroup q tA)
          (Equiv.refl (Prod (Prod EBc eb) q)))).map
        ((Channel.reindex (midWireShuffle (Prod q tA) (Prod EBc eb) q q)).map
          Y)) =
    (Channel.reindex (teleportationSpectatorAppendEquiv (Prod tA (Prod EBc eb))
        q)).map
      ((Channel.reindex (Equiv.prodCongr (wirePreRegroup q tA (Prod EBc eb))
        (Equiv.refl (Prod q q)))).map Y) := by
  rw [← Channel.reindex_map_trans, ← Channel.reindex_map_trans,
    ← Channel.reindex_map_trans]
  have heqv : (midWireShuffle (Prod q tA) (Prod EBc eb) q q).trans
      ((Equiv.prodCongr (aliceBellRegroup q tA)
          (Equiv.refl (Prod (Prod EBc eb) q))).trans
        (gadgetPackInEquiv q tA (Prod EBc eb))) =
      (Equiv.prodCongr (wirePreRegroup q tA (Prod EBc eb))
        (Equiv.refl (Prod q q))).trans
      (teleportationSpectatorAppendEquiv (Prod tA (Prod EBc eb)) q) := by
    apply Equiv.ext
    rintro ⟨⟨⟨w0, t0⟩, ⟨ebc, ebv⟩⟩, ⟨qA, qB⟩⟩
    rfl
  rw [heqv]

/-- The pre-gadget state repackaging: Alice's pre-Bell pipeline applied to the
composite shared state, regrouped into the spectator-plus-gadget grouping,
equals the teleportation resource appended to the pre-gadget state. -/
private theorem reindex_gadgetPackIn_kron_preState (m : M) (xx : x) :
    (Channel.reindex (gadgetPackInEquiv q tA (Prod EBc eb))).map
      (MatrixMap.kron
        ((Channel.reindex (aliceBellRegroup q tA)).map.comp
          (aliceBranchMap C P m xx))
        (Channel.idChannel (Prod (Prod EBc eb) q)).map
        (compositeSharedState C P).matrix) =
    MatrixMap.kron (Channel.idChannel (Prod tA (Prod EBc eb))).map
        (teleportationAppendResourceChannel q).map
      (wirePreState C P m xx) := by
  rw [Channel.kron_idChannel_teleportationAppendResource_apply]
  have hΩ : (compositeSharedState C P).matrix =
      (Channel.reindex (sharedStateRegroup EAc EBc ea eb q)).map
        (Matrix.kronecker (Matrix.kronecker C.sharedState.matrix
            P.resource.state.state.matrix)
          (teleportationEntanglementResource q).state.matrix) := by
    rw [Channel.reindex_map_submatrix]
    rfl
  rw [hΩ]
  have hidBO : (Channel.idChannel (Prod (Prod EBc eb) q)).map.comp
      (Channel.idChannel (Prod (Prod EBc eb) q)).map =
      (Channel.idChannel (Prod (Prod EBc eb) q)).map := by
    rw [Channel.idChannel_map_eq_id]
    exact LinearMap.id_comp _
  have hs1 : ∀ X : CMatrix (Prod (Prod (Prod EAc ea) q) (Prod (Prod EBc eb) q)),
      MatrixMap.kron ((Channel.reindex (aliceBellRegroup q tA)).map.comp
          (aliceBranchMap C P m xx))
        (Channel.idChannel (Prod (Prod EBc eb) q)).map X =
      MatrixMap.kron (Channel.reindex (aliceBellRegroup q tA)).map
        (Channel.idChannel (Prod (Prod EBc eb) q)).map
        (MatrixMap.kron (aliceBranchMap C P m xx)
          (Channel.idChannel (Prod (Prod EBc eb) q)).map X) := by
    intro X
    rw [MatrixMap.kron_comp_apply_general, hidBO]
  have hs2 : ∀ X : CMatrix (Prod (Prod (Prod EAc ea) q) (Prod (Prod EBc eb) q)),
      MatrixMap.kron (aliceBranchMap C P m xx)
        (Channel.idChannel (Prod (Prod EBc eb) q)).map X =
      MatrixMap.kron (MatrixMap.kron (P.aliceInstrument.branch xx)
          (Channel.idChannel q).map)
        (Channel.idChannel (Prod (Prod EBc eb) q)).map
        (MatrixMap.kron ((Channel.reindex (aliceRegroupMid (TensorPower a k) ea q)).map.comp
            ((MatrixMap.kron (C.encoder m).map (Channel.idChannel (Prod ea q)).map).comp
              (Channel.reindex (aliceRegroupIn EAc ea q)).map))
          (Channel.idChannel (Prod (Prod EBc eb) q)).map X) := by
    intro X
    show MatrixMap.kron ((MatrixMap.kron (P.aliceInstrument.branch xx)
          (Channel.idChannel q).map).comp _)
        (Channel.idChannel (Prod (Prod EBc eb) q)).map X = _
    rw [MatrixMap.kron_comp_apply_general, hidBO]
  have hs3 : ∀ X : CMatrix (Prod (Prod (Prod EAc ea) q) (Prod (Prod EBc eb) q)),
      MatrixMap.kron ((Channel.reindex (aliceRegroupMid (TensorPower a k) ea q)).map.comp
          ((MatrixMap.kron (C.encoder m).map (Channel.idChannel (Prod ea q)).map).comp
            (Channel.reindex (aliceRegroupIn EAc ea q)).map))
        (Channel.idChannel (Prod (Prod EBc eb) q)).map X =
      MatrixMap.kron (Channel.reindex (aliceRegroupMid (TensorPower a k) ea q)).map
        (Channel.idChannel (Prod (Prod EBc eb) q)).map
        (MatrixMap.kron ((MatrixMap.kron (C.encoder m).map
            (Channel.idChannel (Prod ea q)).map).comp
          (Channel.reindex (aliceRegroupIn EAc ea q)).map)
          (Channel.idChannel (Prod (Prod EBc eb) q)).map X) := by
    intro X
    rw [MatrixMap.kron_comp_apply_general, hidBO]
  have hs4 : ∀ X : CMatrix (Prod (Prod (Prod EAc ea) q) (Prod (Prod EBc eb) q)),
      MatrixMap.kron ((MatrixMap.kron (C.encoder m).map
            (Channel.idChannel (Prod ea q)).map).comp
          (Channel.reindex (aliceRegroupIn EAc ea q)).map)
        (Channel.idChannel (Prod (Prod EBc eb) q)).map X =
      MatrixMap.kron (MatrixMap.kron (C.encoder m).map (Channel.idChannel (Prod ea q)).map)
        (Channel.idChannel (Prod (Prod EBc eb) q)).map
        (MatrixMap.kron (Channel.reindex (aliceRegroupIn EAc ea q)).map
          (Channel.idChannel (Prod (Prod EBc eb) q)).map X) := by
    intro X
    rw [MatrixMap.kron_comp_apply_general, hidBO]
  rw [hs1, hs2, hs3, hs4]
  rw [kron_reindex_idChannel_map (aliceBellRegroup q tA),
    kron_reindex_idChannel_map (aliceRegroupMid (TensorPower a k) ea q),
    kron_reindex_idChannel_map (aliceRegroupIn EAc ea q)]
  rw [← Channel.reindex_map_trans (sharedStateRegroup EAc EBc ea eb q)
    (Equiv.prodCongr (aliceRegroupIn EAc ea q) (Equiv.refl (Prod (Prod EBc eb) q)))
    (Matrix.kronecker (Matrix.kronecker C.sharedState.matrix
      P.resource.state.state.matrix)
      (teleportationEntanglementResource q).state.matrix)]
  rw [show (sharedStateRegroup EAc EBc ea eb q).trans
      (Equiv.prodCongr (aliceRegroupIn EAc ea q)
        (Equiv.refl (Prod (Prod EBc eb) q))) =
      alicePreEncRegroup EAc EBc ea eb q from rfl]
  rw [kron_encoder_layer_shuffle (C.encoder m).map]
  rw [reindex_aliceRegroupMid_encPostRegroup]
  rw [kron_branch_layer_shuffle (P.aliceInstrument.branch xx)]
  rw [reindex_gadgetPackIn_outer]
  simp only [wirePreState]
  rw [kronecker_reindex_left (wirePreRegroup q tA (Prod EBc eb))]
  rw [kronecker_map_left_eq_kron (MatrixMap.kron (P.aliceInstrument.branch xx)
    (Channel.idChannel (Prod EBc eb)).map)]
  rw [kronecker_reindex_left (encOutRegroup (TensorPower a k) EBc ea eb)]
  rw [kronecker_map_left_eq_kron (MatrixMap.kron (MatrixMap.kron (C.encoder m).map
    (Channel.idChannel EBc).map) (Channel.idChannel (Prod ea eb)).map)]

/-! ## The teleportation-gadget collapse -/

/-- Alice's post-measurement layer: discard the trash register, keeping the
unit system. -/
private def alicePostMap : MatrixMap (Prod PUnit.{y + 1} tA) PUnit.{y + 1} :=
  (Channel.traceOutLeft tA PUnit.{y + 1}).map.comp
    (Channel.reindex (Equiv.prodComm PUnit.{y + 1} tA)).map

/-- Alice's Bell-measurement layer for teleportation outcome `ij`. -/
private def aliceBellLayerMap (ij : TeleportationOutcome q) :
    MatrixMap (Prod (Prod q q) tA) (Prod PUnit.{y + 1} tA) :=
  MatrixMap.kron
    (MatrixMap.traceEffectToUnit ((generalizedBellPOVM q).effects ij))
    (Channel.idChannel tA).map

/-- Alice's pre-Bell pipeline: encode, regroup, and run the instrument branch
with her teleportation half as a spectator. -/
private def alicePreMap (m : M) (xx : x) :
    MatrixMap (Prod (Prod EAc ea) q) (Prod (Prod q q) tA) :=
  (Channel.reindex (aliceBellRegroup q tA)).map.comp (aliceBranchMap C P m xx)

/-- The outcome map splits into the pre-Bell, Bell-measurement, and post
layers. -/
private theorem aliceOutcomeMap_eq_layers (m : M) (xx : x)
    (ij : TeleportationOutcome q) :
    aliceOutcomeMap C P m (xx, ij) =
      alicePostMap.comp ((aliceBellLayerMap ij).comp (alicePreMap C P m xx)) :=
  rfl

/-- Bob's correction-free pipeline suffix: everything after the
outcome-conditioned wire correction. -/
private def bobPipelineSuffix (xx : x) :
    Channel (Prod (Prod EBc eb) q) (Prod (TensorPower b k) EBc) :=
  (Channel.traceOutRight (Prod (TensorPower b k) EBc) tB).comp
    ((Channel.reindex (bobRegroupOut (TensorPower b k) tB EBc)).comp
      (((P.bobChannel xx).prod (Channel.idChannel EBc)).comp
        (Channel.reindex (bobRegroupIn EBc eb q))))

/-- The pipeline splits at the wire-correction layer. -/
private theorem bobPipeline_eq_suffix (xx : x) (ij : TeleportationOutcome q) :
    bobPipeline P xx ij = (bobPipelineSuffix P xx).comp
      ((Channel.idChannel (Prod EBc eb)).prod (teleportationCorrection q ij)) := by
  rw [Channel.mk.injEq]
  show ((Channel.traceOutRight (Prod (TensorPower b k) EBc) tB).map.comp
      ((Channel.reindex (bobRegroupOut (TensorPower b k) tB EBc)).map.comp
        ((MatrixMap.kron (P.bobChannel xx).map (Channel.idChannel EBc).map).comp
          ((Channel.reindex (bobRegroupIn EBc eb q)).map.comp
            (MatrixMap.kron (Channel.idChannel (Prod EBc eb)).map
              (teleportationCorrection q ij).map))))) =
    ((Channel.traceOutRight (Prod (TensorPower b k) EBc) tB).map.comp
      ((Channel.reindex (bobRegroupOut (TensorPower b k) tB EBc)).map.comp
        ((MatrixMap.kron (P.bobChannel xx).map (Channel.idChannel EBc).map).comp
          (Channel.reindex (bobRegroupIn EBc eb q)).map))).comp
      (MatrixMap.kron (Channel.idChannel (Prod EBc eb)).map
        (teleportationCorrection q ij).map)
  simp only [LinearMap.comp_assoc]

/-- The post-gadget output regrouping: from the spectator-plus-wire grouping
back to the Bell-measurement and wire-correction grouping. -/
private def gadgetPostEquiv (q : Type y) (tA : Type z) (r : Type*) :
    Prod (Prod tA r) q ≃ Prod (Prod PUnit.{y + 1} tA) (Prod r q) :=
  (Equiv.prodCongr (Equiv.refl (Prod tA r))
    (teleportationLOCCOutputEquiv q).symm).trans (gadgetOutEquiv q tA r)

omit [Nonempty q] in
/-- The gadget output regrouping factors through the collapsed-wire
regrouping. -/
private theorem gadgetOutEquiv_eq_prodCongr_trans (q : Type y) (tA : Type z)
    (r : Type*) [Fintype r] [DecidableEq r] :
    gadgetOutEquiv q tA r =
      (Equiv.prodCongr (Equiv.refl (Prod tA r))
        (teleportationLOCCOutputEquiv q)).trans (gadgetPostEquiv q tA r) := by
  apply Equiv.ext
  rintro ⟨⟨t0, r0⟩, ⟨u0, w0⟩⟩
  rfl

/-- The per-outcome Born summand repackaged into the teleportation-gadget
form: Alice's Bell-measurement layer and Bob's correction layer pair up on
the gadget input, with the correction-free suffixes outside. -/
private theorem outcome_summand_gadget_form (m : M) (xx : x)
    (ij : TeleportationOutcome q) :
    MatrixMap.kron (Channel.idChannel PUnit.{y + 1}).map (bobPipeline P xx ij).map
      (MatrixMap.kron (aliceOutcomeMap C P m (xx, ij))
        (Channel.idChannel (Prod (Prod EBc eb) q)).map
        (compositeSharedState C P).matrix) =
    MatrixMap.kron (Channel.idChannel PUnit.{y + 1}).map
      (bobPipelineSuffix P xx).map
      (MatrixMap.kron alicePostMap (Channel.idChannel (Prod (Prod EBc eb) q)).map
        ((Channel.reindex (gadgetOutEquiv q tA (Prod EBc eb))).map
          (MatrixMap.kron (Channel.idChannel (Prod tA (Prod EBc eb))).map
            (MatrixMap.kron
              (MatrixMap.traceEffectToUnit ((generalizedBellPOVM q).effects ij))
              (teleportationCorrection q ij).map)
            ((Channel.reindex (gadgetInEquiv q tA (Prod EBc eb))).map
              (MatrixMap.kron (alicePreMap C P m xx)
                (Channel.idChannel (Prod (Prod EBc eb) q)).map
                (compositeSharedState C P).matrix))))) := by
  have hidP : (Channel.idChannel PUnit.{y + 1}).map.comp
      (Channel.idChannel PUnit.{y + 1}).map =
      (Channel.idChannel PUnit.{y + 1}).map := by
    rw [Channel.idChannel_map_eq_id]
    exact LinearMap.id_comp _
  have hidBO : (Channel.idChannel (Prod (Prod EBc eb) q)).map.comp
      (Channel.idChannel (Prod (Prod EBc eb) q)).map =
      (Channel.idChannel (Prod (Prod EBc eb) q)).map := by
    rw [Channel.idChannel_map_eq_id]
    exact LinearMap.id_comp _
  have hbp : (bobPipeline P xx ij).map =
      (bobPipelineSuffix P xx).map.comp
        (MatrixMap.kron (Channel.idChannel (Prod EBc eb)).map
          (teleportationCorrection q ij).map) := by
    rw [bobPipeline_eq_suffix P xx ij]
    rfl
  have hA1 : MatrixMap.kron
      (alicePostMap.comp ((aliceBellLayerMap ij).comp (alicePreMap C P m xx)))
      (Channel.idChannel (Prod (Prod EBc eb) q)).map
      (compositeSharedState C P).matrix =
    MatrixMap.kron alicePostMap (Channel.idChannel (Prod (Prod EBc eb) q)).map
      (MatrixMap.kron ((aliceBellLayerMap ij).comp (alicePreMap C P m xx))
        (Channel.idChannel (Prod (Prod EBc eb) q)).map
        (compositeSharedState C P).matrix) := by
    rw [MatrixMap.kron_comp_apply_general, hidBO]
  have hA2 : MatrixMap.kron ((aliceBellLayerMap ij).comp (alicePreMap C P m xx))
      (Channel.idChannel (Prod (Prod EBc eb) q)).map
      (compositeSharedState C P).matrix =
    MatrixMap.kron (aliceBellLayerMap ij)
      (Channel.idChannel (Prod (Prod EBc eb) q)).map
      (MatrixMap.kron (alicePreMap C P m xx)
        (Channel.idChannel (Prod (Prod EBc eb) q)).map
        (compositeSharedState C P).matrix) := by
    rw [MatrixMap.kron_comp_apply_general, hidBO]
  have hB : ∀ Y : CMatrix (Prod PUnit.{y + 1} (Prod (Prod EBc eb) q)),
      MatrixMap.kron (Channel.idChannel PUnit.{y + 1}).map
        ((bobPipelineSuffix P xx).map.comp
          (MatrixMap.kron (Channel.idChannel (Prod EBc eb)).map
            (teleportationCorrection q ij).map)) Y =
      MatrixMap.kron (Channel.idChannel PUnit.{y + 1}).map
        (bobPipelineSuffix P xx).map
        (MatrixMap.kron (Channel.idChannel PUnit.{y + 1}).map
          (MatrixMap.kron (Channel.idChannel (Prod EBc eb)).map
            (teleportationCorrection q ij).map) Y) := by
    intro Y
    rw [MatrixMap.kron_comp_apply_general, hidP]
  have hSwap : ∀ Z : CMatrix (Prod (Prod PUnit.{y + 1} tA) (Prod (Prod EBc eb) q)),
      MatrixMap.kron (Channel.idChannel PUnit.{y + 1}).map
        (MatrixMap.kron (Channel.idChannel (Prod EBc eb)).map
          (teleportationCorrection q ij).map)
        (MatrixMap.kron alicePostMap (Channel.idChannel (Prod (Prod EBc eb) q)).map Z) =
      MatrixMap.kron alicePostMap (Channel.idChannel (Prod (Prod EBc eb) q)).map
        (MatrixMap.kron (Channel.idChannel (Prod PUnit.{y + 1} tA)).map
          (MatrixMap.kron (Channel.idChannel (Prod EBc eb)).map
            (teleportationCorrection q ij).map) Z) := by
    intro Z
    rw [MatrixMap.kron_comp_apply_general]
    conv_rhs => rw [MatrixMap.kron_comp_apply_general]
    simp only [Channel.idChannel_map_eq_id, LinearMap.comp_id, LinearMap.id_comp]
  have hPair : ∀ Z : CMatrix (Prod (Prod (Prod q q) tA) (Prod (Prod EBc eb) q)),
      MatrixMap.kron (Channel.idChannel (Prod PUnit.{y + 1} tA)).map
        (MatrixMap.kron (Channel.idChannel (Prod EBc eb)).map
          (teleportationCorrection q ij).map)
        (MatrixMap.kron (aliceBellLayerMap ij)
          (Channel.idChannel (Prod (Prod EBc eb) q)).map Z) =
      MatrixMap.kron (aliceBellLayerMap ij)
        (MatrixMap.kron (Channel.idChannel (Prod EBc eb)).map
          (teleportationCorrection q ij).map) Z := by
    intro Z
    rw [MatrixMap.kron_comp_apply_general]
    simp only [Channel.idChannel_map_eq_id, LinearMap.comp_id, LinearMap.id_comp]
  rw [aliceOutcomeMap_eq_layers C P m xx ij, hbp, hA1, hA2, hB, hSwap, hPair]
  unfold aliceBellLayerMap
  rw [kron_bell_correction_shuffle]

/-- Summing the per-outcome gadget form over the Bell outcome collapses the
outcome-dependent layer pair into the one-way-LOCC teleportation channel. -/
private theorem sum_outcome_gadget_form (m : M) (xx : x) :
    ∑ ij : TeleportationOutcome q,
      MatrixMap.kron (Channel.idChannel PUnit.{y + 1}).map
        (bobPipeline P xx ij).map
        (MatrixMap.kron (aliceOutcomeMap C P m (xx, ij))
          (Channel.idChannel (Prod (Prod EBc eb) q)).map
          (compositeSharedState C P).matrix) =
    MatrixMap.kron (Channel.idChannel PUnit.{y + 1}).map
      (bobPipelineSuffix P xx).map
      (MatrixMap.kron alicePostMap
        (Channel.idChannel (Prod (Prod EBc eb) q)).map
        ((Channel.reindex (gadgetOutEquiv q tA (Prod EBc eb))).map
          (MatrixMap.kron (Channel.idChannel (Prod tA (Prod EBc eb))).map
            (teleportationLOCC q).toChannel.map
            ((Channel.reindex (gadgetInEquiv q tA (Prod EBc eb))).map
              (MatrixMap.kron (alicePreMap C P m xx)
                (Channel.idChannel (Prod (Prod EBc eb) q)).map
                (compositeSharedState C P).matrix))))) := by
  refine (Finset.sum_congr rfl (fun ij _ =>
    outcome_summand_gadget_form C P m xx ij)).trans ?_
  rw [← map_sum, ← map_sum, ← map_sum, ← MatrixMap.kron_sum_right_apply,
    sum_bell_correction]

/-- The gadget output regrouping collapses the teleportation LOCC against the
appended resource, leaving the pre-gadget state regrouped by the collapsed-wire
equivalence. -/
private theorem gadgetOut_telLOCC_collapse (m : M) (xx : x) :
    (Channel.reindex (gadgetOutEquiv q tA (Prod EBc eb))).map
      (MatrixMap.kron (Channel.idChannel (Prod tA (Prod EBc eb))).map
        (teleportationLOCC q).toChannel.map
        ((Channel.reindex (gadgetInEquiv q tA (Prod EBc eb))).map
          (MatrixMap.kron (alicePreMap C P m xx)
            (Channel.idChannel (Prod (Prod EBc eb) q)).map
            (compositeSharedState C P).matrix))) =
    (Channel.reindex (gadgetPostEquiv q tA (Prod EBc eb))).map
      (wirePreState C P m xx) := by
  have hIn : gadgetInEquiv q tA (Prod EBc eb) =
      (gadgetPackInEquiv q tA (Prod EBc eb)).trans
        (Equiv.prodCongr (Equiv.refl (Prod tA (Prod EBc eb)))
          (teleportationLOCCInputEquiv q)) := by
    apply Equiv.ext
    rintro ⟨⟨⟨g₁, g₂⟩, t0⟩, ⟨u0, w0⟩⟩
    rfl
  have hidS : (Channel.idChannel (Prod tA (Prod EBc eb))).map.comp
      (Channel.idChannel (Prod tA (Prod EBc eb))).map =
      (Channel.idChannel (Prod tA (Prod EBc eb))).map := by
    rw [Channel.idChannel_map_eq_id]
    exact LinearMap.id_comp _
  have hMergeIn : ∀ Z : CMatrix (Prod (Prod tA (Prod EBc eb)) (Prod q (Prod q q))),
      MatrixMap.kron (Channel.idChannel (Prod tA (Prod EBc eb))).map
        (teleportationLOCC q).toChannel.map
        (MatrixMap.kron (Channel.idChannel (Prod tA (Prod EBc eb))).map
          (Channel.reindex (teleportationLOCCInputEquiv q)).map Z) =
      MatrixMap.kron (Channel.idChannel (Prod tA (Prod EBc eb))).map
        ((teleportationLOCC q).toChannel.map.comp
          (Channel.reindex (teleportationLOCCInputEquiv q)).map) Z := by
    intro Z
    rw [MatrixMap.kron_comp_apply_general, hidS]
  have hMergeOut : ∀ Z : CMatrix (Prod (Prod tA (Prod EBc eb)) (Prod q (Prod q q))),
      MatrixMap.kron (Channel.idChannel (Prod tA (Prod EBc eb))).map
        (Channel.reindex (teleportationLOCCOutputEquiv q)).map
        (MatrixMap.kron (Channel.idChannel (Prod tA (Prod EBc eb))).map
          ((teleportationLOCC q).toChannel.map.comp
            (Channel.reindex (teleportationLOCCInputEquiv q)).map) Z) =
      MatrixMap.kron (Channel.idChannel (Prod tA (Prod EBc eb))).map
        ((Channel.reindex (teleportationLOCCOutputEquiv q)).map.comp
          ((teleportationLOCC q).toChannel.map.comp
            (Channel.reindex (teleportationLOCCInputEquiv q)).map)) Z := by
    intro Z
    rw [MatrixMap.kron_comp_apply_general, hidS]
  unfold alicePreMap
  rw [gadgetOutEquiv_eq_prodCongr_trans q tA (Prod EBc eb),
    Channel.reindex_map_trans, hIn, Channel.reindex_map_trans,
    reindex_gadgetPackIn_kron_preState C P m xx,
    ← kron_idChannel_reindex_map, ← kron_idChannel_reindex_map,
    hMergeIn, hMergeOut]
  show (Channel.reindex (gadgetPostEquiv q tA (Prod EBc eb))).map
      (MatrixMap.kron (Channel.idChannel (Prod tA (Prod EBc eb))).map
        ((Channel.reindex (teleportationLOCCOutputEquiv q)).comp
          ((teleportationLOCC q).toChannel.comp
            (Channel.reindex (teleportationLOCCInputEquiv q)))).map
        (MatrixMap.kron (Channel.idChannel (Prod tA (Prod EBc eb))).map
          (teleportationAppendResourceChannel q).map
          (wirePreState C P m xx))) =
    (Channel.reindex (gadgetPostEquiv q tA (Prod EBc eb))).map
      (wirePreState C P m xx)
  rw [Channel.kron_idChannel_teleportationGadget_collapse_apply]

/-! ## The unit-system factorization and the state alignment -/

/-- The left unit-system product equivalence, at a generic universe. -/
private def punitProdGen (c : Type*) : Prod PUnit.{y + 1} c ≃ c where
  toFun x := x.2
  invFun x := (PUnit.unit, x)
  left_inv := by intro x; cases x.1; rfl
  right_inv := by intro x; rfl

omit [Nonempty q] in
/-- Attaching a trivial left unit system to a matrix is a reindex, at a
generic universe. -/
private theorem kronecker_one_punit_eq_reindex_gen {c : Type*} [Fintype c]
    [DecidableEq c] (Y : CMatrix c) :
    Matrix.kronecker (1 : CMatrix PUnit.{y + 1}) Y =
      (Channel.reindex (punitProdGen c).symm).map Y := by
  rw [Channel.reindex_map_submatrix]
  ext ⟨u, i⟩ ⟨u', i'⟩
  cases u
  cases u'
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, punitProdGen]

/-- Reindexing along the trivial equivalence is the identity map, at a
generic universe. -/
private theorem reindex_refl_map_gen {c : Type*} [Fintype c] [DecidableEq c]
    (X : CMatrix c) : (Channel.reindex (Equiv.refl c)).map X = X := by
  rw [Channel.reindex_map_submatrix]
  ext i j
  rfl

/-- A Kronecker map with an identity right factor distributes over a
composition in the left factor. -/
private theorem kron_comp_left_distrib {c₁ : Type u} {c₂ : Type v}
    {c₃ : Type*} {d : Type w} [Fintype c₁] [DecidableEq c₁] [Fintype c₂]
    [DecidableEq c₂] [Fintype c₃] [DecidableEq c₃] [Fintype d]
    [DecidableEq d] (F : MatrixMap c₂ c₃) (G : MatrixMap c₁ c₂)
    (X : CMatrix (Prod c₁ d)) :
    MatrixMap.kron (F.comp G) (Channel.idChannel d).map X =
      MatrixMap.kron F (Channel.idChannel d).map
        (MatrixMap.kron G (Channel.idChannel d).map X) := by
  have hid : (Channel.idChannel d).map.comp (Channel.idChannel d).map =
      (Channel.idChannel d).map := by
    rw [Channel.idChannel_map_eq_id]
    exact LinearMap.id_comp _
  rw [MatrixMap.kron_comp_apply_general, hid]

omit [Nonempty q] in
/-- Tracing Alice's trash commutes with Bob's correction channel. -/
private theorem partialTraceB_comp_kron_bobChannel (xx : x) :
    (MatrixMap.partialTraceB (Prod (TensorPower b k) tB) tA).comp
      (MatrixMap.kron (P.bobChannel xx).map (Channel.idChannel tA).map) =
    (P.bobChannel xx).map.comp
      (MatrixMap.partialTraceB (Prod q eb) tA) := by
  apply LinearMap.ext
  intro V
  simp only [LinearMap.comp_apply, MatrixMap.partialTraceB_apply]
  exact MatrixMap.partialTraceB_kron_idChannel_right (P.bobChannel xx).map V

omit [Nonempty q] in
/-- Tracing Alice's trash before Bob's channel equals tracing it after, when
the code share is the idle Kronecker factor. -/
private theorem partialTraceB_kron_bobChannel_idEBc_comm (xx : x)
    (V : CMatrix (Prod (Prod (Prod q eb) tA) EBc)) :
    MatrixMap.kron (MatrixMap.partialTraceB (Prod (TensorPower b k) tB) tA)
        (Channel.idChannel EBc).map
      (MatrixMap.kron (MatrixMap.kron (P.bobChannel xx).map
          (Channel.idChannel tA).map)
        (Channel.idChannel EBc).map V) =
    MatrixMap.kron (P.bobChannel xx).map (Channel.idChannel EBc).map
      (MatrixMap.kron (MatrixMap.partialTraceB (Prod q eb) tA)
        (Channel.idChannel EBc).map V) := by
  have hidEBc : (Channel.idChannel EBc).map.comp (Channel.idChannel EBc).map =
      (Channel.idChannel EBc).map := by
    rw [Channel.idChannel_map_eq_id]
    exact LinearMap.id_comp _
  rw [MatrixMap.kron_comp_apply_general, hidEBc,
    partialTraceB_comp_kron_bobChannel P xx, MatrixMap.kron_comp_apply_general,
    hidEBc]

/-- Left-nested Kronecker factors flatten across the associator: a double
Kronecker with the idle factors split equals the flat Kronecker over the
associated grouping, up to reindex. -/
private theorem kron_left_nested_reindex_assoc {c : Type u} {d' : Type v}
    {d : Type w} {e : Type z} [Fintype c] [DecidableEq c] [Fintype d']
    [DecidableEq d'] [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    (Φ : MatrixMap c d') (X : CMatrix (Prod (Prod c d) e)) :
    MatrixMap.kron (MatrixMap.kron Φ (Channel.idChannel d).map)
        (Channel.idChannel e).map X =
      (Channel.reindex (Equiv.prodAssoc d' d e).symm).map
        (MatrixMap.kron Φ (Channel.idChannel (Prod d e)).map
          ((Channel.reindex (Equiv.prodAssoc c d e)).map X)) := by
  ext i j
  obtain ⟨⟨c0, d0⟩, e0⟩ := i
  obtain ⟨⟨c0', d0'⟩, e0'⟩ := j
  rw [MatrixMap.kron_idChannel_apply_slice]
  have h2 : MatrixMap.kron Φ (Channel.idChannel d).map
      (fun i i' => X (i, ((c0, d0), e0).2) (i', ((c0', d0'), e0').2))
        ((c0, d0), e0).1 ((c0', d0'), e0').1 =
      Φ (fun i i' => X ((i, d0), e0) ((i', d0'), e0')) c0 c0' :=
    MatrixMap.kron_idChannel_apply_slice _ _ _ _
  rw [h2]
  rw [Channel.reindex_map_submatrix, Matrix.submatrix_apply]
  have hOut : (Equiv.prodAssoc d' d e).symm.symm ((c0, d0), e0) =
      (c0, (d0, e0)) := rfl
  have hOut' : (Equiv.prodAssoc d' d e).symm.symm ((c0', d0'), e0') =
      (c0', (d0', e0')) := rfl
  rw [hOut, hOut']
  have h3 : MatrixMap.kron Φ (Channel.idChannel (Prod d e)).map
      ((Channel.reindex (Equiv.prodAssoc c d e)).map X)
        (c0, (d0, e0)) (c0', (d0', e0')) =
      Φ (fun i i' => (Channel.reindex (Equiv.prodAssoc c d e)).map X
        (i, (d0, e0)) (i', (d0', e0'))) c0 c0' :=
    MatrixMap.kron_idChannel_apply_slice _ _ _ _
  rw [h3]
  rw [Channel.reindex_map_submatrix]
  simp only [Matrix.submatrix_apply]
  have hIn : ∀ k : c, (Equiv.prodAssoc c d e).symm (k, (d0, e0)) =
      ((k, d0), e0) := fun _ => rfl
  have hIn' : ∀ k' : c, (Equiv.prodAssoc c d e).symm (k', (d0', e0')) =
      ((k', d0'), e0') := fun _ => rfl
  simp_rw [hIn, hIn']

/-- A Kronecker map's idle register pair can flip across a product reindex. -/
private theorem kron_idle_flip {c : Type u} {d' : Type v} [Fintype c]
    [DecidableEq c] [Fintype d'] [DecidableEq d'] (Φ : MatrixMap c d')
    (U : CMatrix (Prod c (Prod eb EBc))) :
    MatrixMap.kron Φ (Channel.idChannel (Prod EBc eb)).map
      ((Channel.reindex (Equiv.prodCongr (Equiv.refl c)
          (Equiv.prodComm eb EBc))).map U) =
    (Channel.reindex (Equiv.prodCongr (Equiv.refl d')
        (Equiv.prodComm eb EBc))).map
      (MatrixMap.kron Φ (Channel.idChannel (Prod eb EBc)).map U) := by
  have hcomp1 : Φ.comp (Channel.idChannel c).map = Φ := by
    rw [Channel.idChannel_map_eq_id]
    exact LinearMap.comp_id _
  have hcomp2 : (Channel.idChannel (Prod EBc eb)).map.comp
      (Channel.reindex (Equiv.prodComm eb EBc)).map =
      (Channel.reindex (Equiv.prodComm eb EBc)).map := by
    rw [Channel.idChannel_map_eq_id]
    exact LinearMap.id_comp _
  have hcomp3 : (Channel.idChannel d').map.comp Φ = Φ := by
    rw [Channel.idChannel_map_eq_id]
    exact LinearMap.id_comp _
  have hcomp4 : (Channel.reindex (Equiv.prodComm eb EBc)).map.comp
      (Channel.idChannel (Prod eb EBc)).map =
      (Channel.reindex (Equiv.prodComm eb EBc)).map := by
    rw [Channel.idChannel_map_eq_id]
    exact LinearMap.comp_id _
  have hL : MatrixMap.kron Φ (Channel.idChannel (Prod EBc eb)).map
      ((Channel.reindex (Equiv.prodCongr (Equiv.refl c)
          (Equiv.prodComm eb EBc))).map U) =
    MatrixMap.kron Φ (Channel.reindex (Equiv.prodComm eb EBc)).map U := by
    rw [Channel.reindex_map_prodCongr]
    have hR : (Channel.reindex (Equiv.refl c)).map =
        (Channel.idChannel c).map := by
      ext Y
      rw [reindex_refl_map_gen, Channel.idChannel_map_apply]
    rw [hR, MatrixMap.kron_comp_apply_general, hcomp1, hcomp2]
  have hR2 : (Channel.reindex (Equiv.prodCongr (Equiv.refl d')
      (Equiv.prodComm eb EBc))).map
      (MatrixMap.kron Φ (Channel.idChannel (Prod eb EBc)).map U) =
    MatrixMap.kron Φ (Channel.reindex (Equiv.prodComm eb EBc)).map U := by
    rw [Channel.reindex_map_prodCongr]
    have hR : (Channel.reindex (Equiv.refl d')).map =
        (Channel.idChannel d').map := by
      ext Y
      rw [reindex_refl_map_gen, Channel.idChannel_map_apply]
    rw [hR, MatrixMap.kron_comp_apply_general, hcomp3, hcomp4]
  exact hL.trans hR2.symm

omit [Nonempty q] in
/-- The encoded composite state regrouped with the resource attached equals
the encoded channel-input state with the resource attached to its input
factor, up to the register shuffle. Entrywise both sides are the same product
of a channel-input entry and a resource entry. -/
private theorem reindex_encOutRegroup_attach_eq_prodFlip (m : M) :
    (Channel.reindex (encOutRegroup (TensorPower a k) EBc ea eb)).map
      (Matrix.kronecker
        (MatrixMap.kron (C.encoder m).map (Channel.idChannel EBc).map
          C.sharedState.matrix)
        P.resource.state.state.matrix) =
    (Channel.reindex (Equiv.prodCongr (Equiv.refl (Prod (TensorPower a k) ea))
        (Equiv.prodComm eb EBc))).map
      ((Channel.reindex (Equiv.prodAssoc (Prod (TensorPower a k) ea) eb
          EBc)).map
        (MatrixMap.kron (Channel.reindex
            (reverseShannonResourceAttachEquiv (TensorPower a k) ea eb)).map
          (Channel.idChannel EBc).map
          (MatrixMap.kron (attachResourceMap P) (Channel.idChannel EBc).map
            (MatrixMap.kron (C.encoder m).map (Channel.idChannel EBc).map
              C.sharedState.matrix)))) := by
  ext idx idx'
  obtain ⟨⟨an, ea0⟩, ⟨ebc, eb0⟩⟩ := idx
  obtain ⟨⟨an', ea0'⟩, ⟨ebc', eb0'⟩⟩ := idx'
  rw [Channel.reindex_map_submatrix, Matrix.submatrix_apply]
  have hE : (encOutRegroup (TensorPower a k) EBc ea eb).symm
      ((an, ea0), (ebc, eb0)) = ((an, ebc), (ea0, eb0)) := rfl
  have hE' : (encOutRegroup (TensorPower a k) EBc ea eb).symm
      ((an', ea0'), (ebc', eb0')) = ((an', ebc'), (ea0', eb0')) := rfl
  rw [hE, hE']
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [Channel.reindex_map_submatrix, Matrix.submatrix_apply]
  have hF : (Equiv.prodCongr (Equiv.refl (Prod (TensorPower a k) ea))
      (Equiv.prodComm eb EBc)).symm ((an, ea0), (ebc, eb0)) =
      ((an, ea0), (eb0, ebc)) := rfl
  have hF' : (Equiv.prodCongr (Equiv.refl (Prod (TensorPower a k) ea))
      (Equiv.prodComm eb EBc)).symm ((an', ea0'), (ebc', eb0')) =
      ((an', ea0'), (eb0', ebc')) := rfl
  rw [hF, hF']
  rw [Channel.reindex_map_submatrix, Matrix.submatrix_apply]
  have hA : (Equiv.prodAssoc (Prod (TensorPower a k) ea) eb EBc).symm
      ((an, ea0), (eb0, ebc)) = (((an, ea0), eb0), ebc) := rfl
  have hA' : (Equiv.prodAssoc (Prod (TensorPower a k) ea) eb EBc).symm
      ((an', ea0'), (eb0', ebc')) = (((an', ea0'), eb0'), ebc') := rfl
  rw [hA, hA']
  rw [kron_reindex_idChannel_map (reverseShannonResourceAttachEquiv
    (TensorPower a k) ea eb)]
  rw [Channel.reindex_map_submatrix, Matrix.submatrix_apply]
  have hR : (Equiv.prodCongr (reverseShannonResourceAttachEquiv
      (TensorPower a k) ea eb) (Equiv.refl EBc)).symm
      (((an, ea0), eb0), ebc) = ((an, (ea0, eb0)), ebc) := rfl
  have hR' : (Equiv.prodCongr (reverseShannonResourceAttachEquiv
      (TensorPower a k) ea eb) (Equiv.refl EBc)).symm
      (((an', ea0'), eb0'), ebc') = ((an', (ea0', eb0')), ebc') := rfl
  rw [hR, hR']
  rw [MatrixMap.kron_idChannel_apply_slice (attachResourceMap P) _ _ _]
  rfl

/-- Bob's output regrouping turns the right partial trace into a Kronecker
partial trace. -/
private theorem partialTraceB_reindex_bobRegroupOut
    (Y : CMatrix (Prod (Prod (TensorPower b k) tB) EBc)) :
    MatrixMap.partialTraceB (Prod (TensorPower b k) EBc) tB
      ((Channel.reindex (bobRegroupOut (TensorPower b k) tB EBc)).map Y) =
    MatrixMap.kron (MatrixMap.partialTraceB (TensorPower b k) tB)
      (Channel.idChannel EBc).map Y := by
  ext i i'
  obtain ⟨bn, ebc⟩ := i
  obtain ⟨bn', ebc'⟩ := i'
  rw [MatrixMap.partialTraceB_apply]
  simp only [QIT.partialTraceB]
  rw [Channel.reindex_map_submatrix]
  simp only [Matrix.submatrix_apply]
  have hB : ∀ tb : tB, (bobRegroupOut (TensorPower b k) tB EBc).symm
      ((bn, ebc), tb) = ((bn, tb), ebc) := fun _ => rfl
  have hB' : ∀ tb : tB, (bobRegroupOut (TensorPower b k) tB EBc).symm
      ((bn', ebc'), tb) = ((bn', tb), ebc') := fun _ => rfl
  simp_rw [hB, hB']
  rw [MatrixMap.kron_idChannel_apply_slice]
  rfl

omit [Nonempty q] in
/-- Bob's correction-free suffix applied to a state is the trash-first
Kronecker partial trace of Bob's channel applied to the regrouped input. -/
private theorem bobPipelineSuffix_map_eq_kron_partialTraceB (xx : x)
    (Y : CMatrix (Prod (Prod EBc eb) q)) :
    (bobPipelineSuffix P xx).map Y =
      MatrixMap.kron (MatrixMap.partialTraceB (TensorPower b k) tB)
        (Channel.idChannel EBc).map
        (MatrixMap.kron (P.bobChannel xx).map (Channel.idChannel EBc).map
          ((Channel.reindex (bobRegroupIn EBc eb q)).map Y)) := by
  show MatrixMap.partialTraceB (Prod (TensorPower b k) EBc) tB
      ((Channel.reindex (bobRegroupOut (TensorPower b k) tB EBc)).map
        (MatrixMap.kron (P.bobChannel xx).map (Channel.idChannel EBc).map
          ((Channel.reindex (bobRegroupIn EBc eb q)).map Y))) =
    MatrixMap.kron (MatrixMap.partialTraceB (TensorPower b k) tB)
      (Channel.idChannel EBc).map
      (MatrixMap.kron (P.bobChannel xx).map (Channel.idChannel EBc).map
        ((Channel.reindex (bobRegroupIn EBc eb q)).map Y))
  rw [partialTraceB_reindex_bobRegroupOut]

omit [Nonempty q] in
/-- A Kronecker map with a trivial left unit-system factor factors through
the unit-product reindex. -/
private theorem kron_idP_eq_reindex_punitProdGen {c : Type*} {d : Type*}
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Ψ : MatrixMap c d) (X : CMatrix (Prod PUnit.{y + 1} c)) :
    MatrixMap.kron (Channel.idChannel PUnit.{y + 1}).map Ψ X =
      (Channel.reindex (punitProdGen d).symm).map
        (Ψ ((Channel.reindex (punitProdGen c)).map X)) := by
  have hid1 : (Channel.idChannel PUnit.{y + 1}).map (1 : CMatrix PUnit.{y + 1}) =
      1 := Channel.idChannel_map_apply _
  have hX : X = (Channel.reindex (punitProdGen c).symm).map
      ((Channel.reindex (punitProdGen c)).map X) := by
    rw [← Channel.reindex_map_trans, Equiv.self_trans_symm, reindex_refl_map_gen]
  conv_lhs =>
    rw [hX, ← kronecker_one_punit_eq_reindex_gen,
      MatrixMap.kron_apply_kronecker, hid1]
  rw [kronecker_one_punit_eq_reindex_gen]

omit [Nonempty q] in
/-- Alice's trash trace through the collapsed-wire regrouping aligns with the
summand's trash-first form: entrywise, both sides are the same sum over the
trash register of the regrouped branch state. -/
private theorem bobSummand_preState_trace_align
    (U : CMatrix (Prod (Prod q tA) (Prod eb EBc))) :
    (Channel.reindex (bobRegroupIn EBc eb q)).map
      ((Channel.reindex (punitProdGen (Prod (Prod EBc eb) q))).map
        (MatrixMap.kron (Channel.traceOutLeft tA PUnit.{y + 1}).map
          (Channel.idChannel (Prod (Prod EBc eb) q)).map
          ((Channel.reindex (Equiv.prodCongr (Equiv.prodComm PUnit.{y + 1} tA)
              (Equiv.refl (Prod (Prod EBc eb) q)))).map
            ((Channel.reindex (gadgetPostEquiv q tA (Prod EBc eb))).map
              ((Channel.reindex (wirePreRegroup q tA (Prod EBc eb))).map
                ((Channel.reindex (Equiv.prodCongr (Equiv.refl (Prod q tA))
                    (Equiv.prodComm eb EBc))).map U)))))) =
    MatrixMap.kron (MatrixMap.partialTraceB (Prod q eb) tA)
        (Channel.idChannel EBc).map
      ((Channel.reindex (Equiv.prodCongr (reverseShannonBobRegroupEquiv q tA eb)
          (Equiv.refl EBc))).map
        ((Channel.reindex (Equiv.prodAssoc (Prod q tA) eb EBc).symm).map U)) := by
  ext bd bd'
  obtain ⟨⟨q0, eb0⟩, ebc⟩ := bd
  obtain ⟨⟨q0', eb0'⟩, ebc'⟩ := bd'
  rw [Channel.reindex_map_submatrix, Matrix.submatrix_apply]
  have hB : (bobRegroupIn EBc eb q).symm ((q0, eb0), ebc) =
      ((ebc, eb0), q0) := rfl
  have hB' : (bobRegroupIn EBc eb q).symm ((q0', eb0'), ebc') =
      ((ebc', eb0'), q0') := rfl
  rw [hB, hB']
  rw [Channel.reindex_map_submatrix, Matrix.submatrix_apply]
  have hP : (punitProdGen (Prod (Prod EBc eb) q)).symm ((ebc, eb0), q0) =
      (PUnit.unit, ((ebc, eb0), q0)) := rfl
  have hP' : (punitProdGen (Prod (Prod EBc eb) q)).symm ((ebc', eb0'), q0') =
      (PUnit.unit, ((ebc', eb0'), q0')) := rfl
  rw [hP, hP']
  rw [MatrixMap.kron_idChannel_apply_slice]
  show (∑ t0 : tA, ((Channel.reindex (Equiv.prodCongr
        (Equiv.prodComm PUnit.{y + 1} tA)
        (Equiv.refl (Prod (Prod EBc eb) q)))).map
      ((Channel.reindex (gadgetPostEquiv q tA (Prod EBc eb))).map
        ((Channel.reindex (wirePreRegroup q tA (Prod EBc eb))).map
          ((Channel.reindex (Equiv.prodCongr (Equiv.refl (Prod q tA))
              (Equiv.prodComm eb EBc))).map U))))
      ((t0, PUnit.unit), ((ebc, eb0), q0))
      ((t0, PUnit.unit), ((ebc', eb0'), q0'))) =
    MatrixMap.kron (MatrixMap.partialTraceB (Prod q eb) tA)
        (Channel.idChannel EBc).map
      ((Channel.reindex (Equiv.prodCongr (reverseShannonBobRegroupEquiv q tA eb)
          (Equiv.refl EBc))).map
        ((Channel.reindex (Equiv.prodAssoc (Prod q tA) eb EBc).symm).map U))
      ((q0, eb0), ebc) ((q0', eb0'), ebc')
  rw [Channel.reindex_map_submatrix]
  simp only [Matrix.submatrix_apply]
  have hC : ∀ t0 : tA, (Equiv.prodCongr (Equiv.prodComm PUnit.{y + 1} tA)
      (Equiv.refl (Prod (Prod EBc eb) q))).symm
      ((t0, PUnit.unit), ((ebc, eb0), q0)) =
      ((PUnit.unit, t0), ((ebc, eb0), q0)) := fun _ => rfl
  have hC' : ∀ t0 : tA, (Equiv.prodCongr (Equiv.prodComm PUnit.{y + 1} tA)
      (Equiv.refl (Prod (Prod EBc eb) q))).symm
      ((t0, PUnit.unit), ((ebc', eb0'), q0')) =
      ((PUnit.unit, t0), ((ebc', eb0'), q0')) := fun _ => rfl
  simp_rw [hC, hC']
  rw [Channel.reindex_map_submatrix]
  simp only [Matrix.submatrix_apply]
  have hG : ∀ t0 : tA, (gadgetPostEquiv q tA (Prod EBc eb)).symm
      ((PUnit.unit, t0), ((ebc, eb0), q0)) = ((t0, (ebc, eb0)), q0) :=
    fun _ => rfl
  have hG' : ∀ t0 : tA, (gadgetPostEquiv q tA (Prod EBc eb)).symm
      ((PUnit.unit, t0), ((ebc', eb0'), q0')) = ((t0, (ebc', eb0')), q0') :=
    fun _ => rfl
  simp_rw [hG, hG']
  rw [Channel.reindex_map_submatrix]
  simp only [Matrix.submatrix_apply]
  have hW : ∀ t0 : tA, (wirePreRegroup q tA (Prod EBc eb)).symm
      ((t0, (ebc, eb0)), q0) = ((q0, t0), (ebc, eb0)) := fun _ => rfl
  have hW' : ∀ t0 : tA, (wirePreRegroup q tA (Prod EBc eb)).symm
      ((t0, (ebc', eb0')), q0') = ((q0', t0), (ebc', eb0')) := fun _ => rfl
  simp_rw [hW, hW']
  rw [Channel.reindex_map_submatrix]
  simp only [Matrix.submatrix_apply]
  have hF : ∀ t0 : tA, (Equiv.prodCongr (Equiv.refl (Prod q tA))
      (Equiv.prodComm eb EBc)).symm ((q0, t0), (ebc, eb0)) =
      ((q0, t0), (eb0, ebc)) := fun _ => rfl
  have hF' : ∀ t0 : tA, (Equiv.prodCongr (Equiv.refl (Prod q tA))
      (Equiv.prodComm eb EBc)).symm ((q0', t0), (ebc', eb0')) =
      ((q0', t0), (eb0', ebc')) := fun _ => rfl
  simp_rw [hF, hF']
  rw [MatrixMap.kron_idChannel_apply_slice]
  show (∑ t0 : tA, U ((q0, t0), (eb0, ebc)) ((q0', t0), (eb0', ebc'))) =
    ∑ t0 : tA, ((Channel.reindex (Equiv.prodCongr
        (reverseShannonBobRegroupEquiv q tA eb) (Equiv.refl EBc))).map
      ((Channel.reindex (Equiv.prodAssoc (Prod q tA) eb EBc).symm).map U))
      (((q0, eb0), t0), ebc) (((q0', eb0'), t0), ebc')
  rw [Channel.reindex_map_submatrix]
  simp only [Matrix.submatrix_apply]
  have hR : ∀ t0 : tA, (Equiv.prodCongr (reverseShannonBobRegroupEquiv q tA eb)
      (Equiv.refl EBc)).symm (((q0, eb0), t0), ebc) =
      (((q0, t0), eb0), ebc) := fun _ => rfl
  have hR' : ∀ t0 : tA, (Equiv.prodCongr (reverseShannonBobRegroupEquiv q tA eb)
      (Equiv.refl EBc)).symm (((q0', eb0'), t0), ebc') =
      (((q0', t0), eb0'), ebc') := fun _ => rfl
  simp_rw [hR, hR']
  rw [Channel.reindex_map_submatrix]
  simp only [Matrix.submatrix_apply]
  have hA : ∀ t0 : tA, (Equiv.prodAssoc (Prod q tA) eb EBc).symm.symm
      (((q0, t0), eb0), ebc) = ((q0, t0), (eb0, ebc)) := fun _ => rfl
  have hA' : ∀ t0 : tA, (Equiv.prodAssoc (Prod q tA) eb EBc).symm.symm
      (((q0', t0), eb0'), ebc') = ((q0', t0), (eb0', ebc')) := fun _ => rfl
  simp_rw [hA, hA']

omit [Nonempty q] in
/-- The channel-input summand tensored with the code-share identity expands
into the trash-first Kronecker form: the Kronecker distributes over the
summand's composition and Alice's trash trace commutes past Bob's channel. -/
private theorem bobSummand_kron_idEBc_eq_trace_form (m : M) (xx : x) :
    MatrixMap.kron (bobSummandMap P xx) (Channel.idChannel EBc).map
      (MatrixMap.kron (C.encoder m).map (Channel.idChannel EBc).map
        C.sharedState.matrix) =
    MatrixMap.kron (MatrixMap.partialTraceB (TensorPower b k) tB)
      (Channel.idChannel EBc).map
      (MatrixMap.kron (P.bobChannel xx).map (Channel.idChannel EBc).map
        (MatrixMap.kron (MatrixMap.partialTraceB (Prod q eb) tA)
          (Channel.idChannel EBc).map
          ((Channel.reindex (Equiv.prodCongr
              (reverseShannonBobRegroupEquiv q tA eb)
              (Equiv.refl EBc))).map
            ((Channel.reindex (Equiv.prodAssoc (Prod q tA) eb EBc).symm).map
              (MatrixMap.kron (P.aliceInstrument.branch xx)
                (Channel.idChannel (Prod eb EBc)).map
                ((Channel.reindex (Equiv.prodAssoc (Prod (TensorPower a k) ea) eb
                    EBc)).map
                  (MatrixMap.kron
                    (Channel.reindex (reverseShannonResourceAttachEquiv
                      (TensorPower a k) ea eb)).map
                    (Channel.idChannel EBc).map
                    (MatrixMap.kron (attachResourceMap P)
                      (Channel.idChannel EBc).map
                      (MatrixMap.kron (C.encoder m).map
                        (Channel.idChannel EBc).map
                        C.sharedState.matrix))))))))) := by
  unfold bobSummandMap
  rw [kron_comp_left_distrib, kron_comp_left_distrib, kron_comp_left_distrib,
    kron_comp_left_distrib, kron_comp_left_distrib, kron_comp_left_distrib]
  rw [partialTraceB_kron_bobChannel_idEBc_comm P xx]
  rw [kron_reindex_idChannel_map (reverseShannonBobRegroupEquiv q tA eb)]
  rw [kron_left_nested_reindex_assoc]

omit [Nonempty q] in
/-- The gadget-collapsed outcome sum factors through the trivial unit system:
Bob's correction-free suffix contracts to the trash-first Kronecker form of
the channel-input summand. -/
private theorem gadget_collapse_eq_trace_form (m : M) (xx : x) :
    MatrixMap.kron (Channel.idChannel PUnit.{y + 1}).map
      (bobPipelineSuffix P xx).map
      (MatrixMap.kron alicePostMap
        (Channel.idChannel (Prod (Prod EBc eb) q)).map
        ((Channel.reindex (gadgetPostEquiv q tA (Prod EBc eb))).map
          (wirePreState C P m xx))) =
    (Channel.reindex (punitProdGen (Prod (TensorPower b k) EBc)).symm).map
      (MatrixMap.kron (MatrixMap.partialTraceB (TensorPower b k) tB)
        (Channel.idChannel EBc).map
        (MatrixMap.kron (P.bobChannel xx).map (Channel.idChannel EBc).map
          (MatrixMap.kron (MatrixMap.partialTraceB (Prod q eb) tA)
            (Channel.idChannel EBc).map
            ((Channel.reindex (Equiv.prodCongr
                (reverseShannonBobRegroupEquiv q tA eb)
                (Equiv.refl EBc))).map
              ((Channel.reindex (Equiv.prodAssoc (Prod q tA) eb EBc).symm).map
                (MatrixMap.kron (P.aliceInstrument.branch xx)
                  (Channel.idChannel (Prod eb EBc)).map
                  ((Channel.reindex (Equiv.prodAssoc (Prod (TensorPower a k) ea)
                      eb EBc)).map
                    (MatrixMap.kron
                      (Channel.reindex (reverseShannonResourceAttachEquiv
                        (TensorPower a k) ea eb)).map
                      (Channel.idChannel EBc).map
                      (MatrixMap.kron (attachResourceMap P)
                        (Channel.idChannel EBc).map
                        (MatrixMap.kron (C.encoder m).map
                          (Channel.idChannel EBc).map
                          C.sharedState.matrix)))))))))) := by
  rw [kron_idP_eq_reindex_punitProdGen]
  rw [bobPipelineSuffix_map_eq_kron_partialTraceB P xx]
  unfold alicePostMap
  rw [kron_comp_left_distrib]
  rw [kron_reindex_idChannel_map (Equiv.prodComm PUnit.{y + 1} tA)]
  unfold wirePreState
  rw [MatrixMap.kron_apply_kronecker, Channel.idChannel_map_apply]
  rw [reindex_encOutRegroup_attach_eq_prodFlip]
  rw [kron_idle_flip]
  rw [bobSummand_preState_trace_align]

/-- The per-transcript outcome sum collapses to the channel-input summand:
the teleportation gadget is absorbed and Bob's decode pipeline contracts to
the realization summand on the encoded input, tensored with the trivial unit
system. -/
private theorem outcome_sum_eq_bobSummand_kronecker (m : M) (xx : x) :
    ∑ ij : TeleportationOutcome q,
      MatrixMap.kron (Channel.idChannel PUnit.{y + 1}).map
        (bobPipeline P xx ij).map
        (MatrixMap.kron (aliceOutcomeMap C P m (xx, ij))
          (Channel.idChannel (Prod (Prod EBc eb) q)).map
          (compositeSharedState C P).matrix) =
    Matrix.kronecker (1 : CMatrix PUnit.{y + 1})
      (MatrixMap.kron (bobSummandMap P xx) (Channel.idChannel EBc).map
        (C.channelInputState m).matrix) := by
  rw [sum_outcome_gadget_form C P m xx, gadgetOut_telLOCC_collapse C P m xx,
    kronecker_one_punit_eq_reindex_gen]
  have hX : (C.channelInputState m).matrix =
      MatrixMap.kron (C.encoder m).map (Channel.idChannel EBc).map
        C.sharedState.matrix := rfl
  rw [hX, bobSummand_kron_idEBc_eq_trace_form C P m xx,
    gadget_collapse_eq_trace_form C P m xx]

/-- The composite code's per-message success probability telescopes to the
Born-rule score of the decoder's accept effect against the *simulated* output
state: the channel the entanglement-assisted code sees when the realization
stands in for the `k`-fold tensor power. -/
private theorem compositeTranscriptCode_successProbability_eq [DecidableEq x]
    [Nonempty x] (m : M) :
    (compositeTranscriptCode C P).successProbability m =
      (((P.realization.prod (Channel.idChannel EBc)).map
          (C.channelInputState m).matrix * (C.decoder.effects m)).trace.re) := by
  have : Nonempty EBc := C.nonempty_decoderShare
  have : Nonempty eb := P.nonempty_eb
  have hshared : (compositeTranscriptCode C P).sharedState =
      compositeSharedState C P := rfl
  have henc : (compositeTranscriptCode C P).encoder =
      compositeEncoderPOVM C P := rfl
  have hdec : (compositeTranscriptCode C P).decoder =
      compositeDecoderPOVM C P := rfl
  rw [ClassicalTranscriptCode.successProbability_eq_sum_trace_mul_effects
    (compositeTranscriptCode C P) m]
  rw [Matrix.mul_sum, Matrix.trace_sum, hshared, henc, hdec]
  simp_rw [composite_summand_adjoint C P]
  rw [Fintype.sum_prod_type]
  have hmaster : ∀ xx : x, (∑ ij : TeleportationOutcome q,
      ((MatrixMap.kron (Channel.idChannel PUnit.{y + 1}).map
          (bobPipeline P (xx, ij).1 (xx, ij).2).map
          (MatrixMap.kron (aliceOutcomeMap C P m (xx, ij))
            (Channel.idChannel (Prod (Prod EBc eb) q)).map
            (compositeSharedState C P).matrix)) *
        Matrix.kronecker (1 : CMatrix PUnit.{y + 1})
          (C.decoder.effects m)).trace) =
    ((MatrixMap.kron (bobSummandMap P xx) (Channel.idChannel EBc).map
        (C.channelInputState m).matrix) * (C.decoder.effects m)).trace := by
    intro xx
    rw [← Matrix.trace_sum, ← Finset.sum_mul]
    show ((∑ ij : TeleportationOutcome q, MatrixMap.kron
        (Channel.idChannel PUnit.{y + 1}).map (bobPipeline P xx ij).map
        (MatrixMap.kron (aliceOutcomeMap C P m (xx, ij))
          (Channel.idChannel (Prod (Prod EBc eb) q)).map
          (compositeSharedState C P).matrix)) *
      Matrix.kronecker (1 : CMatrix PUnit.{y + 1})
        (C.decoder.effects m)).trace =
      ((MatrixMap.kron (bobSummandMap P xx) (Channel.idChannel EBc).map
        (C.channelInputState m).matrix) * (C.decoder.effects m)).trace
    rw [outcome_sum_eq_bobSummand_kronecker C P m xx,
      trace_kronecker_one_punit_mul]
  rw [Finset.sum_congr rfl fun xx _ => hmaster xx]
  rw [← Matrix.trace_sum, ← Finset.sum_mul]
  rw [← MatrixMap.kron_sum_left_apply, ← realization_eq_sum_bobSummand]
  rfl

/-- The composite code's per-message error is at most the entanglement-assisted
code's error plus half the simulation's diamond-norm gap: the ancilla bridge
transfers the decoder's effect-score gap to the unhalved diamond value. -/
private theorem compositeTranscriptCode_error_le [DecidableEq x] [Nonempty x]
    [Nonempty a] (m : M) :
    (compositeTranscriptCode C P).error m ≤
      C.error m + P.diamondError / 2 := by
  have : Nonempty EBc := C.nonempty_decoderShare
  have : Nonempty eb := P.nonempty_eb
  have : Nonempty (TensorPower a k) := tensorPower_nonempty_of_nonempty k
  have hbridge := Channel.abs_trace_re_mul_effect_sub_le_half_diamondNorm
    P.realization (E.tensorPower k) (C.channelInputState m)
    (Matrix.nonneg_iff_posSemidef.mpr (C.decoder.pos m)) (C.decoder.effects_le_one m)
  rw [← compositeTranscriptCode_successProbability_eq C P m] at hbridge
  have hEA : (((E.tensorPower k).prod (Channel.idChannel EBc)).map
      (C.channelInputState m).matrix * (C.decoder.effects m)).trace.re =
      C.successProbability m := by
    unfold EntanglementAssistedClassicalCode.successProbability
    unfold EntanglementAssistedClassicalCode.outputState
    rw [POVM.prob_eq_trace_re]
    rfl
  rw [hEA] at hbridge
  have hδ : Channel.diamondNorm P.realization (E.tensorPower k) =
      P.diamondError := rfl
  rw [hδ] at hbridge
  have hmain := abs_le.mp hbridge
  unfold ClassicalTranscriptCode.error EntanglementAssistedClassicalCode.error
  linarith [hmain.1]

/-- The per-block transcript budget: composing an entanglement-assisted code
of maximal error `ε` with the one-shot simulation of diamond error `δ`
transfers the Fano bound to the composite transcript, whose classical cost is
the transcript register and whose quantum wire costs two Bell-outcome
logarithms. -/
private theorem compositeTranscriptCode_fano_bound [DecidableEq x] [Nonempty x]
    [Nonempty a] {ε : ℝ} (hC : C.maxErrorAtMost ε) (hε0 : 0 ≤ ε)
    (hε1 : ε + P.diamondError / 2 ≤ 1) :
    (1 - ε - P.diamondError / 2) * log2 (Fintype.card M : ℝ) -
      binaryEntropyBits (ε + P.diamondError / 2) ≤
    P.classicalCommunicationCost + 2 * P.quantumCommunicationCost := by
  have : Nonempty EBc := C.nonempty_decoderShare
  have : Nonempty eb := P.nonempty_eb
  have hδ0 := P.diamondError_nonneg
  have hmax : (compositeTranscriptCode C P).maxErrorAtMost
      (ε + P.diamondError / 2) := by
    intro m
    have h := hC m
    linarith [compositeTranscriptCode_error_le C P m]
  have hfano := ClassicalTranscriptCode.fano_log_card_le_transcript
    (compositeTranscriptCode C P) hmax (by linarith) hε1
  have hTO : log2 (Fintype.card (TeleportationOutcome q) : ℝ) =
      2 * log2 (Fintype.card q : ℝ) :=
    teleportationClassicalCommunication_eq_two_log2 q
  have hlogX : log2 (Fintype.card (Prod x (TeleportationOutcome q)) : ℝ) =
      P.classicalCommunicationCost + 2 * P.quantumCommunicationCost := by
    rw [Fintype.card_prod, Nat.cast_mul]
    have hxne : (Fintype.card x : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt Fintype.card_pos
    have hTone : (Fintype.card (TeleportationOutcome q) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt Fintype.card_pos
    rw [log2_mul hxne hTone, hTO]
    rfl
  rw [hlogX] at hfano
  have hswap : (1 - ε - P.diamondError / 2) * log2 (Fintype.card M : ℝ) =
      (1 - (ε + P.diamondError / 2)) * log2 (Fintype.card M : ℝ) := by ring
  rw [hswap]
  exact hfano

end ReverseShannonConverse

/-! ## Asymptotic converse endpoints

The per-block Fano bound, normalized by the blocklength, compares the
achievable entanglement-assisted rate `R` against the normalized classical
and quantum costs of every asymptotic simulation sequence.  Taking the limit
superior and discharging the quantum-wire limsup by the achievability
constraint yields the per-sequence converse; the cost form follows by taking
the infimum over achievable rates. -/

namespace Channel

variable {xf : ℕ → Type w} {qf : ℕ → Type y} {tAf : ℕ → Type z} {tBf : ℕ → Type s}
variable {eaf : ℕ → Type t} {ebf : ℕ → Type m} {paf : ℕ → Type n} {pbf : ℕ → Type o}
variable [∀ k, Fintype (xf k)] [∀ k, Fintype (qf k)] [∀ k, DecidableEq (qf k)]
variable [∀ k, Fintype (tAf k)] [∀ k, DecidableEq (tAf k)]
variable [∀ k, Fintype (tBf k)] [∀ k, DecidableEq (tBf k)]
variable [∀ k, Fintype (eaf k)] [∀ k, DecidableEq (eaf k)]
variable [∀ k, Fintype (ebf k)] [∀ k, DecidableEq (ebf k)]
variable [∀ k, Fintype (paf k)] [∀ k, DecidableEq (paf k)] [∀ k, Nonempty (paf k)]
variable [∀ k, Fintype (pbf k)] [∀ k, DecidableEq (pbf k)]
variable [Nonempty a]
variable (S : ReverseShannonSimulationSequence E xf qf tAf tBf eaf ebf paf pbf)

/-- The eventual normalized per-block bound: for every entanglement-assisted
achievable rate `R` and every positive `ε < 1`, `δ`, sufficiently large
blocks satisfy the Fano transfer inequality against the normalized classical
cost plus twice the normalized quantum-wire cost. -/
private theorem eventual_per_block_cost_bound {R ε δ : ℝ}
    (hR : E.IsAchievableEntanglementAssistedClassicalRate R) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hδ : 0 < δ) :
    ∀ᶠ n in Filter.atTop, (1 - ε - S.error n / 2) * (R - δ) -
        binaryEntropyBits (ε + S.error n / 2) / (n : ℝ) ≤
      S.classicalCommunicationCostAt n + 2 * S.quantumCommunicationCostAt n := by
  classical
  obtain ⟨N0, hN0⟩ := hR δ hδ ε hε0
  have hpos : (0 : ℝ) < 2 * (1 - ε) := by linarith
  have hev2 : ∀ᶠ n in Filter.atTop, S.error n < 2 * (1 - ε) :=
    (S.error_tendsto_zero.eventually (Iio_mem_nhds hpos)).mono
      fun n hn => Set.mem_Iio.mp hn
  refine ((Filter.eventually_ge_atTop N0).and hev2).and
    (Filter.eventually_ge_atTop 1) |>.mono fun n hn => ?_
  obtain ⟨⟨hN0n, herr⟩, hn1⟩ := hn
  have hne : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have h1' : 0 < n := by omega
    exact_mod_cast h1'
  obtain ⟨M, instM, instDM, instNM, EA, instEA, instDEA, EB, instEB, instDEB,
    C, hrate, herrC⟩ := hN0 n hN0n
  let : Fintype M := instM
  let : DecidableEq M := instDM
  let : Nonempty M := instNM
  let : Fintype EA := instEA
  let : DecidableEq EA := instDEA
  let : Fintype EB := instEB
  let : DecidableEq EB := instDEB
  have hxn : Nonempty (xf n) := (S.protocol n).nonempty_outcome
  have hqn : Nonempty (qf n) := (S.protocol n).nonempty_wire
  have herr' : (S.protocol n).diamondError < 2 * (1 - ε) := herr
  have h2ε : ε + (S.protocol n).diamondError / 2 ≤ 1 := by linarith
  have hfano := ReverseShannonConverse.compositeTranscriptCode_fano_bound C
    (S.protocol n) herrC hε0.le h2ε
  have hcc : (S.protocol n).classicalCommunicationCost =
      log2 (Fintype.card (xf n) : ℝ) := rfl
  have hqc : (S.protocol n).quantumCommunicationCost =
      log2 (Fintype.card (qf n) : ℝ) := rfl
  rw [hcc, hqc] at hfano
  have hrateM : entanglementAssistedMessageRate M n =
      log2 (Fintype.card M : ℝ) / (n : ℝ) := by
    unfold entanglementAssistedMessageRate
    rw [ite_eq_right hne]
  have hrateC : C.rate = entanglementAssistedMessageRate M n := rfl
  have hge : (R - δ) * (n : ℝ) ≤ log2 (Fintype.card M : ℝ) := by
    rw [hrateC, hrateM] at hrate
    exact (le_div_iff₀ hnpos).mp hrate
  have hfac : 0 ≤ 1 - ε - (S.protocol n).diamondError / 2 := by linarith
  have hstep : (1 - ε - (S.protocol n).diamondError / 2) * ((R - δ) * (n : ℝ)) ≤
      (1 - ε - (S.protocol n).diamondError / 2) * log2 (Fintype.card M : ℝ) :=
    mul_le_mul_of_nonneg_left hge hfac
  have hmain : (1 - ε - (S.protocol n).diamondError / 2) * ((R - δ) * (n : ℝ)) -
        binaryEntropyBits (ε + (S.protocol n).diamondError / 2) ≤
      log2 (Fintype.card (xf n) : ℝ) + 2 * log2 (Fintype.card (qf n) : ℝ) := by
    linarith [hfano, hstep]
  have hdiv := div_le_div_of_nonneg_right hmain hnpos.le
  rw [sub_div] at hdiv
  have hkey : (1 - ε - (S.protocol n).diamondError / 2) * ((R - δ) * (n : ℝ)) /
      (n : ℝ) = (1 - ε - (S.protocol n).diamondError / 2) * (R - δ) := by
    rw [mul_div_assoc, mul_comm (R - δ) (n : ℝ),
      mul_div_cancel_left₀ (R - δ) (ne_of_gt hnpos)]
  rw [hkey, add_div, mul_div_assoc] at hdiv
  have hcAt : S.classicalCommunicationCostAt n =
      log2 (Fintype.card (xf n) : ℝ) / (n : ℝ) := by
    unfold ReverseShannonSimulationSequence.classicalCommunicationCostAt
    rw [ite_eq_right hne]
  have hqAt : S.quantumCommunicationCostAt n =
      log2 (Fintype.card (qf n) : ℝ) / (n : ℝ) := by
    unfold ReverseShannonSimulationSequence.quantumCommunicationCostAt
    rw [ite_eq_right hne]
  rw [hcAt, hqAt]
  exact hdiv

/-- The normalized left-hand side of the per-block bound tends to
`(1 - ε) * (R - δ)`: the simulation error vanishes, the binary-entropy
penalty is bounded by one and vanishes after dividing by the blocklength. -/
private theorem tendsto_normalized_lhs {R ε δ : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    Filter.Tendsto (fun n : ℕ => (1 - ε - S.error n / 2) * (R - δ) -
        binaryEntropyBits (ε + S.error n / 2) / (n : ℝ)) Filter.atTop
      (nhds ((1 - ε) * (R - δ))) := by
  have hT2 : Filter.Tendsto (fun n : ℕ => S.error n / 2) Filter.atTop
      (nhds 0) := by
    have h := S.error_tendsto_zero.div_const 2
    rw [zero_div] at h
    exact h
  have hconst : Filter.Tendsto (fun _ : ℕ => (1 : ℝ) - ε) Filter.atTop
      (nhds (1 - ε)) := tendsto_const_nhds
  have hA1 : Filter.Tendsto (fun n : ℕ => 1 - ε - S.error n / 2) Filter.atTop
      (nhds (1 - ε)) := by
    have h := hconst.sub hT2
    rw [sub_zero] at h
    exact h
  have hA : Filter.Tendsto (fun n : ℕ => (1 - ε - S.error n / 2) * (R - δ))
      Filter.atTop (nhds ((1 - ε) * (R - δ))) :=
    hA1.mul tendsto_const_nhds
  have h12 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop
      (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpos2 : (0 : ℝ) < 2 * (1 - ε) := by linarith
  have hev2 : ∀ᶠ n in Filter.atTop, S.error n < 2 * (1 - ε) :=
    (S.error_tendsto_zero.eventually (Iio_mem_nhds hpos2)).mono
      fun n hn => Set.mem_Iio.mp hn
  have hnn : ∀ᶠ n in Filter.atTop,
      0 ≤ binaryEntropyBits (ε + S.error n / 2) / (n : ℝ) := by
    refine (hev2.and (Filter.eventually_ge_atTop 1)).mono fun n hn => ?_
    obtain ⟨herr, h1⟩ := hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have h1' : 0 < n := by omega
      exact_mod_cast h1'
    have herr0 : 0 ≤ S.error n := (S.protocol n).diamondError_nonneg
    have harg0 : 0 ≤ ε + S.error n / 2 := by linarith
    have harg1 : ε + S.error n / 2 ≤ 1 := by linarith [herr]
    have hbe : 0 ≤ binaryEntropyBits (ε + S.error n / 2) :=
      binaryEntropy_nonneg harg0 harg1
    exact div_nonneg hbe hnpos.le
  have hle : ∀ᶠ n in Filter.atTop,
      binaryEntropyBits (ε + S.error n / 2) / (n : ℝ) ≤ 1 / (n : ℝ) := by
    refine (Filter.eventually_ge_atTop 1).mono fun n hn => ?_
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have h1' : 0 < n := by omega
      exact_mod_cast h1'
    have hbe : binaryEntropyBits (ε + S.error n / 2) ≤ 1 :=
      binaryEntropy_le_one _
    exact div_le_div_of_nonneg_right hbe hnpos.le
  have hB : Filter.Tendsto (fun n : ℕ =>
      binaryEntropyBits (ε + S.error n / 2) / (n : ℝ)) Filter.atTop
      (nhds 0) :=
    squeeze_zero' hnn hle h12
  have hfin := hA.sub hB
  rw [sub_zero] at hfin
  exact hfin

/-- The `EReal` form of the per-sequence converse: under the vanishing
quantum-wire constraint, the limit superior of the normalized classical cost
dominates every order-`(1 - ε) (R - δ)` approximation of an achievable rate. -/
private theorem coe_normalized_lhs_le_classicalCommunicationLimsup
    (hq : S.quantumCommunicationLimsup ≤ 0) {R ε δ : ℝ}
    (hR : E.IsAchievableEntanglementAssistedClassicalRate R) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hδ : 0 < δ) :
    (((1 - ε) * (R - δ) : ℝ) : EReal) ≤ S.classicalCommunicationLimsup := by
  classical
  have hA := eventual_per_block_cost_bound S hR hε0 hε1 hδ
  have hB := tendsto_normalized_lhs S hε0 hε1 (R := R) (δ := δ)
  have hAcoe : ∀ᶠ n in Filter.atTop,
      (↑((1 - ε - S.error n / 2) * (R - δ) -
          binaryEntropyBits (ε + S.error n / 2) / (n : ℝ)) : EReal) ≤
        (↑(S.classicalCommunicationCostAt n) : EReal) +
          (↑(S.quantumCommunicationCostAt n) : EReal) +
          (↑(S.quantumCommunicationCostAt n) : EReal) := by
    refine hA.mono fun n hn => ?_
    have hn' : (1 - ε - S.error n / 2) * (R - δ) -
          binaryEntropyBits (ε + S.error n / 2) / (n : ℝ) ≤
        S.classicalCommunicationCostAt n + S.quantumCommunicationCostAt n +
          S.quantumCommunicationCostAt n := by
      linarith [hn]
    have h1 := EReal.coe_le_coe_iff.mpr hn'
    simp only [EReal.coe_add] at h1
    exact h1
  have hnnq : ∀ n : ℕ, 0 ≤ S.quantumCommunicationCostAt n := by
    intro n
    have hqn : Nonempty (qf n) := (S.protocol n).nonempty_wire
    have hcpos : 0 < Fintype.card (qf n) := Fintype.card_pos
    have hc1 : 1 ≤ Fintype.card (qf n) := Nat.succ_le_of_lt hcpos
    have hc : (1 : ℝ) ≤ (Fintype.card (qf n) : ℝ) := by exact_mod_cast hc1
    have hlog : 0 ≤ Real.log (Fintype.card (qf n) : ℝ) := Real.log_nonneg hc
    have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos one_lt_two)
    have hx : 0 ≤ log2 (Fintype.card (qf n) : ℝ) := by
      unfold log2
      exact div_nonneg hlog hlog2
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    unfold ReverseShannonSimulationSequence.quantumCommunicationCostAt
    split
    · exact le_rfl
    · exact div_nonneg hx hn0
  have hnnqE : ∀ᶠ n in Filter.atTop,
      ((0 : ℝ) : EReal) ≤ (↑(S.quantumCommunicationCostAt n) : EReal) :=
    Filter.Eventually.of_forall fun n => EReal.coe_le_coe_iff.mpr (hnnq n)
  have hconst : Filter.limsup (fun _ : ℕ => ((0 : ℝ) : EReal)) Filter.atTop ≤
      Filter.limsup (fun n : ℕ => (↑(S.quantumCommunicationCostAt n) : EReal))
        Filter.atTop :=
    Filter.limsup_le_limsup hnnqE
  have hconsteq : Filter.limsup (fun _ : ℕ => ((0 : ℝ) : EReal)) Filter.atTop =
      0 := by
    have hte : Filter.Tendsto (fun _ : ℕ => ((0 : ℝ) : EReal)) Filter.atTop
        (nhds (((0 : ℝ) : EReal))) := tendsto_const_nhds
    have hlim := hte.limsup_eq
    rw [EReal.coe_zero] at hlim
    exact hlim
  have hnnL : 0 ≤ S.quantumCommunicationLimsup := by
    rw [hconsteq] at hconst
    exact hconst
  have hqL : S.quantumCommunicationLimsup = 0 := le_antisymm hq hnnL
  have hqL' : Filter.limsup
      (fun n : ℕ => (↑(S.quantumCommunicationCostAt n) : EReal))
      Filter.atTop = 0 := hqL
  have hsum_in : Filter.limsup (fun n : ℕ =>
        (↑(S.classicalCommunicationCostAt n) : EReal) +
          (↑(S.quantumCommunicationCostAt n) : EReal)) Filter.atTop ≤
      Filter.limsup (fun n : ℕ => (↑(S.classicalCommunicationCostAt n) : EReal))
        Filter.atTop +
        Filter.limsup (fun n : ℕ => (↑(S.quantumCommunicationCostAt n) : EReal))
          Filter.atTop := by
    simpa only [Pi.add_def] using
      EReal.limsup_add_le
        (u := fun n : ℕ => (↑(S.classicalCommunicationCostAt n) : EReal))
        (v := fun n : ℕ => (↑(S.quantumCommunicationCostAt n) : EReal))
        (f := Filter.atTop)
        (Or.inr (by rw [hqL']; simp))
        (Or.inr (by rw [hqL']; simp))
  have hsum_out : Filter.limsup (fun n : ℕ =>
        (↑(S.classicalCommunicationCostAt n) : EReal) +
          (↑(S.quantumCommunicationCostAt n) : EReal) +
          (↑(S.quantumCommunicationCostAt n) : EReal)) Filter.atTop ≤
      Filter.limsup (fun n : ℕ =>
          (↑(S.classicalCommunicationCostAt n) : EReal) +
          (↑(S.quantumCommunicationCostAt n) : EReal)) Filter.atTop +
        Filter.limsup (fun n : ℕ => (↑(S.quantumCommunicationCostAt n) : EReal))
          Filter.atTop := by
    simpa only [Pi.add_def] using
      EReal.limsup_add_le
        (u := fun n : ℕ => (↑(S.classicalCommunicationCostAt n) : EReal) +
          (↑(S.quantumCommunicationCostAt n) : EReal))
        (v := fun n : ℕ => (↑(S.quantumCommunicationCostAt n) : EReal))
        (f := Filter.atTop)
        (Or.inr (by rw [hqL']; simp))
        (Or.inr (by rw [hqL']; simp))
  have hchain : Filter.limsup (fun n : ℕ =>
        (↑(S.classicalCommunicationCostAt n) : EReal) +
          (↑(S.quantumCommunicationCostAt n) : EReal) +
          (↑(S.quantumCommunicationCostAt n) : EReal)) Filter.atTop ≤
      Filter.limsup (fun n : ℕ => (↑(S.classicalCommunicationCostAt n) : EReal))
        Filter.atTop := by
    have h := hsum_out.trans (add_le_add hsum_in le_rfl)
    rw [hqL'] at h
    simpa only [add_zero] using h
  have hlim : Filter.limsup (fun n : ℕ =>
        (↑((1 - ε - S.error n / 2) * (R - δ) -
          binaryEntropyBits (ε + S.error n / 2) / (n : ℝ)) : EReal))
        Filter.atTop = (((1 - ε) * (R - δ) : ℝ) : EReal) :=
    (EReal.tendsto_coe.mpr hB).limsup_eq
  have hL : Filter.limsup (fun n : ℕ =>
        (↑((1 - ε - S.error n / 2) * (R - δ) -
          binaryEntropyBits (ε + S.error n / 2) / (n : ℝ)) : EReal))
        Filter.atTop ≤
      Filter.limsup (fun n : ℕ =>
        (↑(S.classicalCommunicationCostAt n) : EReal) +
          (↑(S.quantumCommunicationCostAt n) : EReal) +
          (↑(S.quantumCommunicationCostAt n) : EReal)) Filter.atTop :=
    Filter.limsup_le_limsup hAcoe
  rw [← hlim]
  exact hL.trans hchain

/-- The per-sequence reverse Shannon converse: every asymptotic simulation
sequence whose auxiliary quantum wire has nonpositive normalized limit cost
spreads classical communication at rate at least the entanglement-assisted
classical capacity of the simulated channel. -/
theorem entanglementAssistedClassicalCapacity_le_classicalCommunicationLimsup
    [Nonempty b] (hq : S.quantumCommunicationLimsup ≤ 0) :
    (E.entanglementAssistedClassicalCapacity : EReal) ≤
      S.classicalCommunicationLimsup := by
  classical
  have hcap :=
    (E.entanglementAssisted_capacity_and_strongConverseCapacity_eq_information_of_sandwichedLimit).1
  rw [hcap]
  have hR : E.IsAchievableEntanglementAssistedClassicalRate
      E.entanglementAssistedInformation :=
    E.entanglementAssistedInformation_isAchievable_of_oneShotPetzLowerBound
  have h22 : Filter.Tendsto (fun j : ℕ => (j : ℝ) + 2) Filter.atTop
      Filter.atTop :=
    Filter.tendsto_atTop_mono
      (fun j => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hw : Filter.Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 2)) Filter.atTop
      (nhds 0) :=
    tendsto_const_nhds.div_atTop h22
  have hconst1 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) :=
    tendsto_const_nhds
  have h1m : Filter.Tendsto (fun j : ℕ => 1 - 1 / ((j : ℝ) + 2)) Filter.atTop
      (nhds 1) := by
    have h := hconst1.sub hw
    rw [sub_zero] at h
    exact h
  have hconstI : Filter.Tendsto (fun _ : ℕ => E.entanglementAssistedInformation)
      Filter.atTop (nhds E.entanglementAssistedInformation) := tendsto_const_nhds
  have hIm : Filter.Tendsto (fun j : ℕ =>
      E.entanglementAssistedInformation - 1 / ((j : ℝ) + 2)) Filter.atTop
      (nhds E.entanglementAssistedInformation) := by
    have h := hconstI.sub hw
    rw [sub_zero] at h
    exact h
  have hy : Filter.Tendsto (fun j : ℕ => (1 - 1 / ((j : ℝ) + 2)) *
      (E.entanglementAssistedInformation - 1 / ((j : ℝ) + 2))) Filter.atTop
      (nhds E.entanglementAssistedInformation) := by
    have h := h1m.mul hIm
    rw [one_mul] at h
    exact h
  have hyE : Filter.Tendsto (fun j : ℕ => (↑((1 - 1 / ((j : ℝ) + 2)) *
      (E.entanglementAssistedInformation - 1 / ((j : ℝ) + 2))) : EReal))
      Filter.atTop (nhds (↑E.entanglementAssistedInformation : EReal)) :=
    EReal.tendsto_coe.mpr hy
  have hbound : ∀ j : ℕ, (↑((1 - 1 / ((j : ℝ) + 2)) *
        (E.entanglementAssistedInformation - 1 / ((j : ℝ) + 2))) : EReal) ≤
      S.classicalCommunicationLimsup := by
    intro j
    have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hεj0 : 0 < 1 / ((j : ℝ) + 2) := div_pos zero_lt_one hj2
    have hεj1 : 1 / ((j : ℝ) + 2) < 1 := by
      have hjx : (1 : ℝ) < (j : ℝ) + 2 := by
        have hnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      rw [div_lt_iff₀ hj2]
      simpa using hjx
    exact coe_normalized_lhs_le_classicalCommunicationLimsup S hq hR hεj0
      hεj1 hεj0
  exact le_of_tendsto' hyE hbound

/-- The reverse Shannon classical communication cost of a channel dominates
its entanglement-assisted classical capacity: the converse half of the
quantum reverse Shannon theorem in cost form. -/
theorem entanglementAssistedClassicalCapacity_le_reverseShannonClassicalCost
    [Nonempty b] (E : Channel a b) :
    (E.entanglementAssistedClassicalCapacity : EReal) ≤
      E.reverseShannonClassicalCost.{u, v, w, y, z, s, t, m, n, o} := by
  refine le_sInf ?_
  intro r hr
  obtain ⟨x, hfx, q, hfq, hdq, tA, hftA, hdtA, tB, hftB, hdtB,
    ea, hfea, hdea, eb, hfeb, hdeb, pa, hfpa, hdpa, hnpa,
    pb, hfpb, hdpb, S', hcle, hq⟩ := hr
  let : ∀ k, Fintype (x k) := hfx
  let : ∀ k, Fintype (q k) := hfq
  let : ∀ k, DecidableEq (q k) := hdq
  let : ∀ k, Fintype (tA k) := hftA
  let : ∀ k, DecidableEq (tA k) := hdtA
  let : ∀ k, Fintype (tB k) := hftB
  let : ∀ k, DecidableEq (tB k) := hdtB
  let : ∀ k, Fintype (ea k) := hfea
  let : ∀ k, DecidableEq (ea k) := hdea
  let : ∀ k, Fintype (eb k) := hfeb
  let : ∀ k, DecidableEq (eb k) := hdeb
  let : ∀ k, Fintype (pa k) := hfpa
  let : ∀ k, DecidableEq (pa k) := hdpa
  let : ∀ k, Nonempty (pa k) := hnpa
  let : ∀ k, Fintype (pb k) := hfpb
  let : ∀ k, DecidableEq (pb k) := hdpb
  exact (entanglementAssistedClassicalCapacity_le_classicalCommunicationLimsup
    (E := E) S' hq).trans hcle

end Channel

end

end QIT
