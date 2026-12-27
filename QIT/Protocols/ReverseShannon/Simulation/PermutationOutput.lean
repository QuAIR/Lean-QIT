/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Simulation.PermutationBlocks

/-!
# Reverse Shannon simulation — Permutation Output
-/

@[expose] public section

open QIT
open scoped ComplexOrder MatrixOrder BigOperators

noncomputable section

namespace QIT.ReverseShannonPermutation

universe u v w y z s t m o p l

/-! ### Matrix entry lemmas for Bob's lifted step -/

section LiftBobEntry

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
variable (actA actB : L → Equiv.Perm (Fin n))

/-- Bob's seed dephasing is invisible on the diagonal: the lifted Bob channel
reads its input only at equal seed labels and applies the label-dependent
output permutation. -/
theorem liftBobChannel_map_apply
    (res : x) (G : CMatrix (Prod q (Prod eb L)))
    (out out' : Prod (TensorPower b n) tB) :
    (liftBobChannel P actB res).map G out out' =
      ∑ l : L,
        (P.bobChannel res).map
          (fun (z : Prod q eb) (z' : Prod q eb) => G (z.1, (z.2, l)) (z'.1, (z'.2, l)))
          (permEquiv (a := b) n (actB l) out.1, out.2)
          (permEquiv (a := b) n (actB l) out'.1, out'.2) := by
  unfold liftBobChannel liftBobPre
  show permControlledMap (a := b) (S := tB) n actB
      (MatrixMap.kron (P.bobChannel res).map (Channel.idChannel L).map
        (MatrixMap.kron (Channel.idChannel (Prod q eb)).map basisDephasingMap
          ((Channel.reindex (liftAssocEquiv q eb L)).map G))) out out' = _
  rw [permControlledMap_apply_entry]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hinner : (fun (i i' : Prod q eb) =>
      MatrixMap.kron (Channel.idChannel (Prod q eb)).map basisDephasingMap
        ((Channel.reindex (liftAssocEquiv q eb L)).map G) (i, l) (i', l)) =
      fun (z : Prod q eb) (z' : Prod q eb) => G (z.1, (z.2, l)) (z'.1, (z'.2, l)) := by
    funext i i'
    rw [MatrixMap.kron_idChannel_left_apply_slice]
    have hd : basisDephasingMap
        (fun (j j' : L) =>
          ((Channel.reindex (liftAssocEquiv q eb L)).map G) ((i, l).1, j) ((i', l).1, j'))
        (i, l).2 (i', l).2 =
      ((Channel.reindex (liftAssocEquiv q eb L)).map G) ((i, l).1, l) ((i', l).1, l) :=
      (basisDephasingMap_apply _ l l).trans (by rw [ite_eq_left rfl])
    rw [hd]
    rw [Channel.reindex_map_submatrix]
    simp [liftAssocEquiv, Matrix.submatrix_apply]
  rw [MatrixMap.kron_idChannel_apply_slice]
  exact matrixMap_congr_entry (P.bobChannel res).map hinner _ _

/-- Entry formula for the base Bob step: Bob's channel is applied to the
regrouped intermediate matrix sliced at Alice's trash label. -/
theorem baseBobStep_apply
    (res : x) (Ym : CMatrix (Prod (Prod q tA) eb))
    (bo bo' : TensorPower b n) (tbo tbo' : tB) (tao tao' : tA) :
    baseBobStep P res Ym ((bo, tbo), tao) ((bo', tbo'), tao') =
      (P.bobChannel res).map
        (fun (z : Prod q eb) (z' : Prod q eb) => Ym ((z.1, tao), z.2) ((z'.1, tao'), z'.2))
        (bo, tbo) (bo', tbo') := by
  unfold baseBobStep
  rw [MatrixMap.kron_idChannel_apply_slice]
  rw [Channel.reindex_map_submatrix]
  simp [reverseShannonBobRegroupEquiv, Matrix.submatrix_apply]

/-- Entry formula for the lifted Bob step on an arbitrary intermediate matrix. -/
theorem liftedBobStep_apply
    (res : x) (M : CMatrix (Prod (Prod q tA) (Prod eb L)))
    (bo bo' : TensorPower b n) (tbo tbo' : tB) (tao tao' : tA) :
    liftedBobStep P actB res M ((bo, tbo), tao) ((bo', tbo'), tao') =
      ∑ l : L,
        (P.bobChannel res).map
          (fun (z : Prod q eb) (z' : Prod q eb) => M ((z.1, tao), (z.2, l)) ((z'.1, tao'), (z'.2, l)))
          (permEquiv (a := b) n (actB l) bo, tbo)
          (permEquiv (a := b) n (actB l) bo', tbo') := by
  unfold liftedBobStep
  rw [MatrixMap.kron_idChannel_apply_slice]
  refine Eq.trans (liftBobChannel_map_apply P actB res
    (fun (i : Prod q (Prod eb L)) (i' : Prod q (Prod eb L)) =>
      ((Channel.reindex (reverseShannonBobRegroupEquiv q tA (Prod eb L))).map M)
        (i, tao) (i', tao')) (bo, tbo) (bo', tbo')) ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  have hfun : (fun (z : Prod q eb) (z' : Prod q eb) =>
      ((Channel.reindex (reverseShannonBobRegroupEquiv q tA (Prod eb L))).map M)
        ((z.1, (z.2, l)), tao) ((z'.1, (z'.2, l)), tao')) =
      fun (z : Prod q eb) (z' : Prod q eb) => M ((z.1, tao), (z.2, l)) ((z'.1, tao'), (z'.2, l)) := by
    funext z z'
    rw [Channel.reindex_map_submatrix]
    simp [reverseShannonBobRegroupEquiv, Matrix.submatrix_apply]
  exact matrixMap_congr_entry (P.bobChannel res).map hfun _ _

end LiftBobEntry

end QIT.ReverseShannonPermutation
