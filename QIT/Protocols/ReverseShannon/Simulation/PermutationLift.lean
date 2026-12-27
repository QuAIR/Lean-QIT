/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Simulation.SeedResource
public import QIT.Protocols.ReverseShannon.Symmetrization

/-!
# Reverse Shannon simulation — Permutation Lift
-/

@[expose] public section

open QIT
open scoped ComplexOrder MatrixOrder BigOperators

noncomputable section

namespace QIT.ReverseShannonPermutation

universe u v w y z s t m o p l

/-! ### Shared-seed lift: definitions and entry formulas -/

section LiftDefs

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable {n : ℕ}
variable {L : Type l} [Fintype L] [DecidableEq L]
variable {x : Type w} {q : Type y} {tA : Type z} {tB : Type s}
variable {ea : Type t} {eb : Type m} {pa : Type o} {pb : Type p}
variable [Fintype x] [Fintype q] [DecidableEq q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable {E : Channel (TensorPower a n) (TensorPower b n)}
variable (P : ReverseShannonOneShotProtocol E x q tA tB ea eb pa pb)

/-- Regroup `A × (S × L)` as `(A × S) × L`. -/
def liftAssocEquiv (A : Type u) (S : Type v) (L : Type l) :
    Prod A (Prod S L) ≃ Prod (Prod A S) L where
  toFun z := ((z.1, z.2.1), z.2.2)
  invFun z := (z.1.1, (z.1.2, z.2))
  left_inv _ := rfl
  right_inv _ := rfl

variable (w : L → ℝ) (hw : ∀ l, 0 ≤ w l) (hsum : ∑ l, w l = 1)
variable (actA actB : L → Equiv.Perm (Fin n))

/-- The genuine embezzling resource augmented by the pure shared seed. -/
def liftResource :
    EmbezzlingResource (Prod ea L) (Prod eb L) pa pb :=
  seedAugmentedResource P.resource (seedVector w hw hsum)

/-- Alice's classical seed measurement followed by the label-dependent input
permutation, reindexed to the lifted input layout. -/
def liftAlicePre :
    Channel (Prod (TensorPower a n) (Prod ea L)) (Prod (TensorPower a n) ea) :=
  (permControlledChannel (a := a) (S := ea) n actA).comp
    (Channel.reindex (liftAssocEquiv (TensorPower a n) ea L))

/-- Alice's lifted instrument: apply `liftAlicePre`, then the base instrument. -/
def liftAliceInstrument :
    FiniteInstrument (Prod (TensorPower a n) (Prod ea L)) (Prod q tA) x :=
  P.aliceInstrument.precompChannel (liftAlicePre actA)

/-- Bob's incoming seed dephasing and regrouping. -/
def liftBobPre : Channel (Prod q (Prod eb L)) (Prod (Prod q eb) L) :=
  ((Channel.idChannel (Prod q eb)).prod basisDephasingChannel).comp
    (Channel.reindex (liftAssocEquiv q eb L))

/-- Bob's lifted channel: dephase and regroup his seed half, run the base Bob
channel, then apply the label-dependent output permutation. -/
def liftBobChannel (res : x) :
    Channel (Prod q (Prod eb L)) (Prod (TensorPower b n) tB) :=
  (permControlledChannel (a := b) (S := tB) n actB).comp
    (((P.bobChannel res).prod (Channel.idChannel L)).comp
      liftBobPre)

/-- The convex mixture of the input- and output-permuted base realizations. -/
def liftRealization : Channel (TensorPower a n) (TensorPower b n) :=
  Channel.convexMixture
    (fun l : L =>
      (permutationChannel (a := b) n (actB l)).comp
        (P.realization.comp (permutationChannel (a := a) n (actA l))))
    w hw hsum

/-! ### Base and lifted steps -/

/-- Attaching the base resource and running Alice's instrument branch. -/
def baseAliceStep (res : x) (Y : CMatrix (TensorPower a n)) :
    CMatrix (Prod (Prod q tA) eb) :=
  MatrixMap.kron (P.aliceInstrument.branch res) (Channel.idChannel eb).map
    ((Channel.reindex (reverseShannonResourceAttachEquiv (TensorPower a n) ea eb)).map
      (Matrix.kronecker Y P.resource.state.state.matrix))

/-- Running Bob's channel and regrouping the base intermediate output. -/
def baseBobStep (res : x) (Ym : CMatrix (Prod (Prod q tA) eb)) :
    CMatrix (Prod (Prod (TensorPower b n) tB) tA) :=
  MatrixMap.kron (P.bobChannel res).map (Channel.idChannel tA).map
    ((Channel.reindex (reverseShannonBobRegroupEquiv q tA eb)).map Ym)

/-- One transcript branch of the base realization. -/
def baseRealizationTerm (res : x) (Y : CMatrix (TensorPower a n)) :
    CMatrix (TensorPower b n) :=
  partialTraceB (a := TensorPower b n) (b := tB)
    (partialTraceB (a := Prod (TensorPower b n) tB) (b := tA)
      (baseBobStep P res (baseAliceStep P res Y)))

/-- Attaching the lifted resource and running Alice's lifted branch. -/
def liftedAliceStep (res : x) (X : CMatrix (TensorPower a n)) :
    CMatrix (Prod (Prod q tA) (Prod eb L)) :=
  MatrixMap.kron ((liftAliceInstrument P actA).branch res)
    (Channel.idChannel (Prod eb L)).map
      ((Channel.reindex
        (reverseShannonResourceAttachEquiv (TensorPower a n) (Prod ea L) (Prod eb L))).map
        (Matrix.kronecker X (liftResource P w hw hsum).state.state.matrix))

/-- Running the lifted Bob channel and regrouping the lifted intermediate. -/
def liftedBobStep (res : x) (M : CMatrix (Prod (Prod q tA) (Prod eb L))) :
    CMatrix (Prod (Prod (TensorPower b n) tB) tA) :=
  MatrixMap.kron ((liftBobChannel P actB res).map) (Channel.idChannel tA).map
    ((Channel.reindex (reverseShannonBobRegroupEquiv q tA (Prod eb L))).map M)

/-- One transcript branch of the lifted realization. -/
def liftedRealizationTerm (res : x) (X : CMatrix (TensorPower a n)) :
    CMatrix (TensorPower b n) :=
  partialTraceB (a := TensorPower b n) (b := tB)
    (partialTraceB (a := Prod (TensorPower b n) tB) (b := tA)
      (liftedBobStep P actB res
        (liftedAliceStep P w hw hsum actA res X)))

end LiftDefs

end QIT.ReverseShannonPermutation
