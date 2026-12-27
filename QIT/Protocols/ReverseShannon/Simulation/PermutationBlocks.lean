/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Simulation.PermutationLift

/-!
# Reverse Shannon simulation — Permutation Blocks
-/

@[expose] public section

open QIT
open scoped ComplexOrder MatrixOrder BigOperators

noncomputable section

namespace QIT.ReverseShannonPermutation

universe u v w y z s t m o p l

/-! ### Matrix entry lemmas for the seeded resource and Alice steps -/

section SeedState

variable {ea : Type t} {eb : Type m} {pa : Type o} {pb : Type p}
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable {L : Type l} [Fintype L] [DecidableEq L]

theorem seedAugmentedVector_state_matrix_apply
    (R : EmbezzlingResource ea eb pa pb) (ψ : PureVector (Prod L L))
    (eA : ea) (lA : L) (eB : eb) (lB : L)
    (eA' : ea) (lA' : L) (eB' : eb) (lB' : L) :
    (seedAugmentedVector R ψ).state.matrix ((eA, lA), (eB, lB))
        ((eA', lA'), (eB', lB')) =
      R.state.state.matrix (eA, eB) (eA', eB') *
        ψ.state.matrix (lA, lB) (lA', lB') := by
  unfold seedAugmentedVector
  rw [PureVector.reindex_state, State.reindex_matrix]
  simp only [Matrix.submatrix_apply]
  rw [PureVector.prod_state]
  change (R.state.state.prod ψ.state).matrix
      ((embezzlingTargetEquiv ea eb L L).symm ((eA, lA), (eB, lB)))
      ((embezzlingTargetEquiv ea eb L L).symm ((eA', lA'), (eB', lB'))) = _
  rw [State.prod]
  simp [embezzlingTargetEquiv, Matrix.kronecker, Matrix.kroneckerMap_apply]

end SeedState

/-! ### Entry-level helpers for pushing matrix maps through finite sums

A goal of the form `M i j = …` with `M : CMatrix` is not type-correct under the
`implicit` transparency used by `rw`/`simp` abstraction, so matrix-level lemmas
such as `map_sum` cannot be rewritten on such goals.  The helpers below apply
them in term mode (default transparency) and expose entry-level equalities. -/

section EntryHelpers

variable {α : Type u} {β : Type v} {ι : Type w}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]

/-- Pushing a matrix map through a finite sum, entry form. -/
theorem matrixMap_apply_sum (A : MatrixMap α β) (F : ι → CMatrix α) (i j : β) :
    A (∑ l, F l) i j = ∑ l, A (F l) i j := by
  refine Eq.trans (congrFun (congrFun (map_sum A F Finset.univ) i) j) ?_
  rw [Matrix.sum_apply]

/-- Pushing a scalar out of a matrix map, entry form. -/
theorem matrixMap_apply_smul (A : MatrixMap α β) (c : ℂ) (Y : CMatrix α) (i j : β) :
    A (c • Y) i j = c * A Y i j := by
  refine Eq.trans (congrFun (congrFun (LinearMap.map_smul A c Y) i) j) ?_
  rw [Matrix.smul_apply, smul_eq_mul]

omit [Fintype α] [DecidableEq α] in
/-- Entry form of distributing a scalar through a finite sum of matrices. -/
theorem matrix_sum_smul_apply (c : ι → ℂ) (F : ι → CMatrix α) (i j : α) :
    (∑ l, c l • F l) i j = ∑ l, c l * F l i j := by
  refine Eq.trans (congrFun (Finset.sum_apply i Finset.univ
    (fun l => c l • F l)) j) ?_
  refine Eq.trans (Finset.sum_apply j Finset.univ (fun l => (c l • F l) i)) ?_
  exact Finset.sum_congr rfl fun l _ => by rw [Matrix.smul_apply, smul_eq_mul]

/-- Congruence of a matrix map applied to equal inputs, entry form. -/
theorem matrixMap_congr_entry (A : MatrixMap α β) {Y Z : CMatrix α} (h : Y = Z) (i j : β) :
    A Y i j = A Z i j :=
  congrFun (congrFun (congrArg (fun T : CMatrix α => A T) h) i) j

omit [Fintype α] [DecidableEq α] in
/-- Pushing an application of a finite sum of matrices to two indices inside
the sum. -/
theorem matrix_sum_apply (F : ι → CMatrix α) (i j : α) :
    (∑ l, F l) i j = ∑ l, F l i j := by
  refine Eq.trans (congrFun (Finset.sum_apply i Finset.univ F) j) ?_
  refine Eq.trans (Finset.sum_apply j Finset.univ (fun l => F l i)) ?_
  rfl

end EntryHelpers

section LiftEntry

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
variable (w : L → ℝ) (hw : ∀ l, 0 ≤ w l) (hsum : ∑ l, w l = 1)
variable (actA actB : L → Equiv.Perm (Fin n))

theorem liftResource_state_matrix_apply
    (eA : ea) (lA : L) (eB : eb) (lB : L)
    (eA' : ea) (lA' : L) (eB' : eb) (lB' : L) :
    (liftResource P w hw hsum).state.state.matrix ((eA, lA), (eB, lB))
        ((eA', lA'), (eB', lB')) =
      P.resource.state.state.matrix (eA, eB) (eA', eB') *
        (seedVector w hw hsum).state.matrix (lA, lB) (lA', lB') := by
  unfold liftResource
  exact seedAugmentedVector_state_matrix_apply P.resource (seedVector w hw hsum)
    eA lA eB lB eA' lA' eB' lB'

theorem liftAlicePre_map_apply
    (W : CMatrix (Prod (TensorPower a n) (Prod ea L)))
    (out out' : Prod (TensorPower a n) ea) :
    (liftAlicePre (a := a) (ea := ea) (L := L) (n := n) actA).map W out out' =
      ∑ l : L, W (permEquiv (a := a) n (actA l) out.1, (out.2, l))
                (permEquiv (a := a) n (actA l) out'.1, (out'.2, l)) := by
  unfold liftAlicePre
  change permControlledMap (a := a) (S := ea) n actA
      ((Channel.reindex (liftAssocEquiv (TensorPower a n) ea L)).map W) out out' = _
  rw [permControlledMap_apply_entry]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Channel.reindex_map_submatrix]
  simp [liftAssocEquiv, Matrix.submatrix_apply]

/-- Entry formula for the resource-attached base Alice step: the branch is
applied to the input-resource product sliced at Bob's resource label. -/
theorem baseAliceStep_apply
    (res : x) (Y : CMatrix (TensorPower a n))
    (qo : q) (tao : tA) (eo : eb) (qo' : q) (tao' : tA) (eo' : eb) :
    baseAliceStep P res Y ((qo, tao), eo) ((qo', tao'), eo') =
      P.aliceInstrument.branch res
        (fun (z : Prod (TensorPower a n) ea) (z' : Prod (TensorPower a n) ea) =>
          Y z.1 z'.1 * P.resource.state.state.matrix (z.2, eo) (z'.2, eo'))
        (qo, tao) (qo', tao') := by
  unfold baseAliceStep
  rw [MatrixMap.kron_idChannel_apply_slice]
  have hslice :
      (fun (z : Prod (TensorPower a n) ea) (z' : Prod (TensorPower a n) ea) =>
        ((Channel.reindex
            (reverseShannonResourceAttachEquiv (TensorPower a n) ea eb)).map
          (Matrix.kronecker Y P.resource.state.state.matrix)) (z, eo) (z', eo')) =
      (fun (z : Prod (TensorPower a n) ea) (z' : Prod (TensorPower a n) ea) =>
        Y z.1 z'.1 * P.resource.state.state.matrix (z.2, eo) (z'.2, eo')) := by
    funext z z'
    rw [Channel.reindex_map_submatrix]
    simp [reverseShannonResourceAttachEquiv, Matrix.submatrix_apply,
      Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [hslice]

/-- Entry formula for the sliced lifted resource-attachment matrix. -/
private theorem liftedAttachSlice_apply
    (X : CMatrix (TensorPower a n))
    (eo : eb) (lB : L) (eo' : eb) (lB' : L)
    (u u' : TensorPower a n) (e e' : ea) (l : L) :
    ((Channel.reindex
        (reverseShannonResourceAttachEquiv (TensorPower a n) (Prod ea L) (Prod eb L))).map
      (Matrix.kronecker X (liftResource P w hw hsum).state.state.matrix))
        ((u, (e, l)), (eo, lB)) ((u', (e', l)), (eo', lB')) =
      X u u' * P.resource.state.state.matrix (e, eo) (e', eo') *
        (seedVector w hw hsum).state.matrix (l, lB) (l, lB') := by
  rw [Channel.reindex_map_submatrix]
  simp only [Matrix.submatrix_apply, reverseShannonResourceAttachEquiv,
    Equiv.coe_fn_symm_mk, Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [liftResource_state_matrix_apply, mul_assoc]

/-- Entry-level form: Alice's lifted pre-channel turns the sliced lifted
attachment into the seed-weighted sum of permuted base attachments. -/
private theorem liftAlicePre_attachSlice_apply
    (X : CMatrix (TensorPower a n))
    (eo : eb) (lB : L) (eo' : eb) (lB' : L)
    (z z' : Prod (TensorPower a n) ea) :
    (liftAlicePre (a := a) (ea := ea) (L := L) (n := n) actA).map
      (fun (i : Prod (TensorPower a n) (Prod ea L))
          (i' : Prod (TensorPower a n) (Prod ea L)) =>
        ((Channel.reindex
            (reverseShannonResourceAttachEquiv (TensorPower a n) (Prod ea L) (Prod eb L))).map
          (Matrix.kronecker X (liftResource P w hw hsum).state.state.matrix))
            (i, (eo, lB)) (i', (eo', lB'))) z z' =
    ∑ l : L,
      ((permutationChannel (a := a) n (actA l)).map X) z.1 z'.1 *
        P.resource.state.state.matrix (z.2, eo) (z'.2, eo') *
        (seedVector w hw hsum).state.matrix (l, lB) (l, lB') := by
  refine Eq.trans (liftAlicePre_map_apply (a := a) (ea := ea) (L := L) (n := n) actA _ z z')
    (Finset.sum_congr rfl fun l _ => ?_)
  simp only [liftedAttachSlice_apply, permutationChannel_map_apply]

/-- Matrix-level form of `liftAlicePre_attachSlice_apply`. -/
private theorem liftAlicePre_attachSlice
    (X : CMatrix (TensorPower a n))
    (eo : eb) (lB : L) (eo' : eb) (lB' : L) :
    (liftAlicePre (a := a) (ea := ea) (L := L) (n := n) actA).map
      (fun (z : Prod (TensorPower a n) (Prod ea L))
          (z' : Prod (TensorPower a n) (Prod ea L)) =>
        ((Channel.reindex
            (reverseShannonResourceAttachEquiv (TensorPower a n) (Prod ea L) (Prod eb L))).map
          (Matrix.kronecker X (liftResource P w hw hsum).state.state.matrix))
            (z, (eo, lB)) (z', (eo', lB'))) =
    ∑ l : L,
      fun (z : Prod (TensorPower a n) ea) (z' : Prod (TensorPower a n) ea) =>
        ((permutationChannel (a := a) n (actA l)).map X) z.1 z'.1 *
          P.resource.state.state.matrix (z.2, eo) (z'.2, eo') *
          (seedVector w hw hsum).state.matrix (l, lB) (l, lB') := by
  apply Matrix.ext
  intro z z'
  simp only [Finset.sum_apply]
  exact liftAlicePre_attachSlice_apply P w hw hsum actA X eo lB eo' lB' z z'

theorem liftedAliceStep_apply
    (res : x) (X : CMatrix (TensorPower a n))
    (qo : q) (tao : tA) (eo : eb) (lB : L)
    (qo' : q) (tao' : tA) (eo' : eb) (lB' : L) :
    liftedAliceStep P w hw hsum actA res X ((qo, tao), (eo, lB))
        ((qo', tao'), (eo', lB')) =
      ∑ l : L,
        (seedVector w hw hsum).state.matrix (l, lB) (l, lB') *
          baseAliceStep P res ((permutationChannel (a := a) n (actA l)).map X)
            ((qo, tao), eo) ((qo', tao'), eo') := by
  have h1 : P.aliceInstrument.branch res
      ((liftAlicePre (a := a) (ea := ea) (L := L) (n := n) actA).map
        (fun (i : Prod (TensorPower a n) (Prod ea L))
            (i' : Prod (TensorPower a n) (Prod ea L)) =>
          ((Channel.reindex
              (reverseShannonResourceAttachEquiv (TensorPower a n) (Prod ea L) (Prod eb L))).map
            (Matrix.kronecker X (liftResource P w hw hsum).state.state.matrix))
              (i, (eo, lB)) (i', (eo', lB')))) (qo, tao) (qo', tao') =
      P.aliceInstrument.branch res
        (∑ l : L,
          fun (z : Prod (TensorPower a n) ea) (z' : Prod (TensorPower a n) ea) =>
            ((permutationChannel (a := a) n (actA l)).map X) z.1 z'.1 *
              P.resource.state.state.matrix (z.2, eo) (z'.2, eo') *
              (seedVector w hw hsum).state.matrix (l, lB) (l, lB')) (qo, tao) (qo', tao') :=
    congrArg (fun Y : CMatrix (Prod (TensorPower a n) ea) =>
        P.aliceInstrument.branch res Y (qo, tao) (qo', tao'))
      (liftAlicePre_attachSlice P w hw hsum actA X eo lB eo' lB')
  have hstart : liftedAliceStep P w hw hsum actA res X ((qo, tao), (eo, lB))
        ((qo', tao'), (eo', lB')) =
      P.aliceInstrument.branch res
        ((liftAlicePre (a := a) (ea := ea) (L := L) (n := n) actA).map
          (fun (i : Prod (TensorPower a n) (Prod ea L))
              (i' : Prod (TensorPower a n) (Prod ea L)) =>
            ((Channel.reindex
                (reverseShannonResourceAttachEquiv (TensorPower a n) (Prod ea L) (Prod eb L))).map
              (Matrix.kronecker X (liftResource P w hw hsum).state.state.matrix))
                (i, (eo, lB)) (i', (eo', lB')))) (qo, tao) (qo', tao') := by
    unfold liftedAliceStep liftAliceInstrument
    rw [MatrixMap.kron_idChannel_apply_slice]
    simp only [FiniteInstrument.precompChannel_branch]
    rfl
  rw [hstart, h1]
  refine Eq.trans (matrixMap_apply_sum (P.aliceInstrument.branch res)
    (fun l : L =>
      fun (z : Prod (TensorPower a n) ea) (z' : Prod (TensorPower a n) ea) =>
        ((permutationChannel (a := a) n (actA l)).map X) z.1 z'.1 *
          P.resource.state.state.matrix (z.2, eo) (z'.2, eo') *
          (seedVector w hw hsum).state.matrix (l, lB) (l, lB')) (qo, tao) (qo', tao')) ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  have hscalar :
      (fun (z : Prod (TensorPower a n) ea) (z' : Prod (TensorPower a n) ea) =>
        ((permutationChannel (a := a) n (actA l)).map X) z.1 z'.1 *
          P.resource.state.state.matrix (z.2, eo) (z'.2, eo') *
          (seedVector w hw hsum).state.matrix (l, lB) (l, lB')) =
      (seedVector w hw hsum).state.matrix (l, lB) (l, lB') •
        (fun (z : Prod (TensorPower a n) ea) (z' : Prod (TensorPower a n) ea) =>
          ((permutationChannel (a := a) n (actA l)).map X) z.1 z'.1 *
            P.resource.state.state.matrix (z.2, eo) (z'.2, eo')) := by
    funext z z'
    show ((permutationChannel (a := a) n (actA l)).map X) z.1 z'.1 *
        P.resource.state.state.matrix (z.2, eo) (z'.2, eo') *
        (seedVector w hw hsum).state.matrix (l, lB) (l, lB') =
      (seedVector w hw hsum).state.matrix (l, lB) (l, lB') *
        (((permutationChannel (a := a) n (actA l)).map X) z.1 z'.1 *
          P.resource.state.state.matrix (z.2, eo) (z'.2, eo'))
    ring
  refine Eq.trans (matrixMap_congr_entry (P.aliceInstrument.branch res) hscalar
    (qo, tao) (qo', tao')) ?_
  refine Eq.trans (matrixMap_apply_smul (P.aliceInstrument.branch res)
    ((seedVector w hw hsum).state.matrix (l, lB) (l, lB'))
    (fun (z : Prod (TensorPower a n) ea) (z' : Prod (TensorPower a n) ea) =>
      ((permutationChannel (a := a) n (actA l)).map X) z.1 z'.1 *
        P.resource.state.state.matrix (z.2, eo) (z'.2, eo')) (qo, tao) (qo', tao')) ?_
  rw [baseAliceStep_apply P res ((permutationChannel (a := a) n (actA l)).map X)
    qo tao eo qo' tao' eo']

end LiftEntry

end QIT.ReverseShannonPermutation
