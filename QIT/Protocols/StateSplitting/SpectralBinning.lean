/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Util.Matrix.SpectralProjector
public import QIT.Measurements.Projective
public import QIT.States.Purification.ReferenceIsometry
public import QIT.OneShot.MaxInformation.Mixtures
public import QIT.OneShot.MaxInformation.EntropyBound
public import QIT.OneShot.MaxInformation.Registers
public import QIT.OneShot.SmoothEndpoint.Normalized
public import QIT.Information.Entropy.Log2Lemmas
public import QIT.Util.Matrix.KroneckerNorm
public import QIT.Coding.Quantum.BlowingUp.Geometry
public import QIT.States.Purification.Conditioning
public import QIT.States.TraceNorm.Variational

/-!
# Coherent dyadic spectral binning for quantum state splitting

This module constructs the disjoint dyadic spectral partition, its coherent
outcome flag, normalized positive branches, the charged support truncation,
and the scalar communication-cost estimates used by QRST.  For genuinely
subnormalized pure inputs the retained vector is rescaled by `1 - p_discarded`,
not by retained mass alone; this retains the generalized-fidelity trace-defect
term.  The destructive flagged channel is kept separate from the coherent
isometry and is used only for max-information data processing.
[BertaChristandlRenner2009Qrst, QRST_v18.tex:414-466].
-/

@[expose] public section


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- Multiplication of spectral predicate projectors selects the conjunction of
their predicates. -/
theorem spectralPredicateProjector_mul_and
    (H : CMatrix a) (hH : H.IsHermitian) (p q : a → Prop)
    [DecidablePred p] [DecidablePred q] :
    spectralPredicateProjector H hH p * spectralPredicateProjector H hH q =
      spectralPredicateProjector H hH (fun i => p i ∧ q i) := by
  classical
  let U : CMatrix a := hH.eigenvectorUnitary
  let Dp : CMatrix a := Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0)
  let Dq : CMatrix a := Matrix.diagonal (fun i => if q i then (1 : ℂ) else 0)
  have hU : star U * U = 1 := by
    simp [U, Unitary.coe_star_mul_self hH.eigenvectorUnitary]
  have hD : Dp * Dq =
      Matrix.diagonal (fun i => if p i ∧ q i then (1 : ℂ) else 0) := by
    rw [show Dp * Dq =
        Matrix.diagonal (fun i =>
          (if p i then (1 : ℂ) else 0) * if q i then (1 : ℂ) else 0) by
      exact Matrix.diagonal_mul_diagonal _ _]
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hp : p i <;> by_cases hq : q i <;> simp [hp, hq]
    · simp [Matrix.diagonal, hij]
  unfold spectralPredicateProjector
  change (U * Dp * star U) * (U * Dq * star U) =
    U * Matrix.diagonal (fun i => if p i ∧ q i then (1 : ℂ) else 0) * star U
  calc
    (U * Dp * star U) * (U * Dq * star U) =
        U * Dp * (star U * U) * Dq * star U := by
      noncomm_ring
    _ = U * Dp * 1 * Dq * star U := by rw [hU]
    _ = U * (Dp * Dq) * star U := by noncomm_ring
    _ = U * Matrix.diagonal (fun i => if p i ∧ q i then (1 : ℂ) else 0) * star U := by
      rw [hD]

/-- Pointwise-equivalent spectral predicates define the same projector,
independently of their decidability instances. -/
theorem spectralPredicateProjector_congr
    (H : CMatrix a) (hH : H.IsHermitian) (p q : a → Prop)
    [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, p i ↔ q i) :
    spectralPredicateProjector H hH p = spectralPredicateProjector H hH q := by
  classical
  unfold spectralPredicateProjector
  simp [hpq]

/-- Disjoint spectral predicates have orthogonal projectors. -/
theorem spectralPredicateProjector_mul_eq_zero_of_disjoint
    (H : CMatrix a) (hH : H.IsHermitian) (p q : a → Prop)
    [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, p i → ¬ q i) :
    spectralPredicateProjector H hH p * spectralPredicateProjector H hH q = 0 := by
  classical
  rw [spectralPredicateProjector_mul_and]
  calc
    spectralPredicateProjector H hH (fun i => p i ∧ q i) =
        spectralPredicateProjector H hH (fun _ => False) :=
      spectralPredicateProjector_congr H hH _ _ (by
        intro i
        constructor
        · intro h
          exact False.elim (hpq i h.1 h.2)
        · intro h
          exact False.elim h)
    _ = 0 := by
      unfold spectralPredicateProjector
      simp

/-- A finite family of spectral predicates with exactly one true member at
every eigenbasis index resolves the identity. -/
theorem spectralPredicateProjector_sum_eq_one_of_unique
    {y : Type v} [Fintype y]
    (H : CMatrix a) (hH : H.IsHermitian) (p : y → a → Prop)
    [inst : ∀ outcome, DecidablePred (p outcome)]
    (hp : ∀ i, ∃! outcome, p outcome i) :
    ∑ outcome, spectralPredicateProjector H hH (p outcome) = 1 := by
  classical
  let U : CMatrix a := hH.eigenvectorUnitary
  let D : y → CMatrix a := fun outcome =>
    Matrix.diagonal (fun i => if p outcome i then (1 : ℂ) else 0)
  have hsumD : ∑ outcome, D outcome = (1 : CMatrix a) := by
    ext i j
    by_cases hij : i = j
    · subst j
      obtain ⟨outcome, houtcome, hunique⟩ := hp i
      rw [Matrix.sum_apply]
      simp only [D, Matrix.diagonal_apply, Matrix.one_apply, ite_true]
      change (∑ other, if p other i then (1 : ℂ) else 0) = 1
      rw [Finset.sum_eq_single outcome]
      · simp [houtcome]
      · intro other _ hother
        have hnot : ¬ p other i := by
          intro htrue
          exact hother (hunique other htrue)
        simp [hnot]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ outcome))
    · rw [Matrix.sum_apply]
      rw [show (1 : CMatrix a) i j = 0 by simp [hij]]
      exact Finset.sum_eq_zero fun outcome _ => by
        simpa [D] using
          (Matrix.diagonal_apply_ne
            (fun k => if p outcome k then (1 : ℂ) else 0) hij)
  change ∑ outcome, U * D outcome * star U = 1
  calc
    ∑ outcome, U * D outcome * star U =
        (∑ outcome, U * D outcome) * star U := by
      rw [Finset.sum_mul]
    _ = (U * ∑ outcome, D outcome) * star U := by
      rw [Matrix.mul_sum]
    _ = (U * 1) * star U := by rw [hsumD]
    _ = U * star U := by simp
    _ = 1 := by simp [U]

/-- A spectral predicate and its negation resolve the identity. -/
theorem spectralPredicateProjector_add_not
    (H : CMatrix a) (hH : H.IsHermitian) (p : a → Prop) [DecidablePred p] :
    spectralPredicateProjector H hH p +
      spectralPredicateProjector H hH (fun i => ¬ p i) = 1 := by
  have hcompl := spectralPredicateProjector_compl H hH p
  rw [← hcompl]
  abel

/-- Retained and discarded spectral predicates resolve the identity. -/
theorem spectralPredicateProjector_retained_add_tail
    (H : CMatrix a) (hH : H.IsHermitian)
    (retained tail : a → Prop) [DecidablePred retained] [DecidablePred tail]
    (htail : ∀ i, tail i ↔ ¬ retained i) :
    spectralPredicateProjector H hH retained +
      spectralPredicateProjector H hH tail = 1 := by
  classical
  rw [spectralPredicateProjector_congr H hH tail (fun i => ¬ retained i) htail]
  exact spectralPredicateProjector_add_not H hH retained

/-- Exactly one true outcome at every eigenbasis index makes distinct spectral
predicate projectors orthogonal. -/
theorem spectralPredicateProjector_mul_eq_zero_of_ne_of_unique
    {y : Type v} [Fintype y]
    (H : CMatrix a) (hH : H.IsHermitian) (p : y → a → Prop)
    [inst : ∀ outcome, DecidablePred (p outcome)]
    (hp : ∀ i, ∃! outcome, p outcome i)
    {left right : y} (hne : left ≠ right) :
    spectralPredicateProjector H hH (p left) *
      spectralPredicateProjector H hH (p right) = 0 := by
  apply spectralPredicateProjector_mul_eq_zero_of_disjoint
  intro i hleft hright
  obtain ⟨outcome, _, hunique⟩ := hp i
  exact hne ((hunique left hleft).trans (hunique right hright).symm)

namespace ProjectiveMeasurement

/-- The projective measurement induced by an exactly-one spectral predicate
family. -/
def ofSpectralPredicates
    {y : Type v} [Fintype y]
    (H : CMatrix a) (hH : H.IsHermitian) (p : y → a → Prop)
    [inst : ∀ outcome, DecidablePred (p outcome)]
    (hp : ∀ i, ∃! outcome, p outcome i) : ProjectiveMeasurement y a where
  effects := fun outcome => spectralPredicateProjector H hH (p outcome)
  isHermitian := fun outcome => spectralPredicateProjector_isHermitian H hH (p outcome)
  idempotent := fun outcome => spectralPredicateProjector_idempotent H hH (p outcome)
  orthogonal := fun _left _right hne =>
    spectralPredicateProjector_mul_eq_zero_of_ne_of_unique H hH p hp hne
  sum_eq_one := spectralPredicateProjector_sum_eq_one_of_unique H hH p hp

@[simp]
theorem ofSpectralPredicates_effects
    {y : Type v} [Fintype y]
    (H : CMatrix a) (hH : H.IsHermitian) (p : y → a → Prop)
    [inst : ∀ outcome, DecidablePred (p outcome)]
    (hp : ∀ i, ∃! outcome, p outcome i) (outcome : y) :
    (ofSpectralPredicates H hH p hp).effects outcome =
      spectralPredicateProjector H hH (p outcome) :=
  rfl

end ProjectiveMeasurement

end

end QIT


/-!
# Coherent flags for arbitrary finite projective measurements

The isometry `W` below keeps the measured system and appends the outcome as a
coherent flag.  Its output entry `(x, i)` on input `z` is `P.effects i x z`.
-/

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section

namespace ProjectiveMeasurement

variable {y : Type u} {a : Type v}
variable [Fintype y] [DecidableEq y] [Fintype a] [DecidableEq a]

variable (P : ProjectiveMeasurement y a)

/-- The matrix which stacks the projective effects and tags each block by its
outcome.  No rank-one hypothesis on the effects is needed. -/
def coherentFlagMatrix : Matrix (Prod a y) a ℂ :=
  fun xi z => P.effects xi.2 xi.1 z

omit [DecidableEq y] in
@[simp]
theorem coherentFlagMatrix_apply (x z : a) (i : y) :
    P.coherentFlagMatrix (x, i) z = P.effects i x z :=
  rfl

/-- The coherent flag matrix is an isometry.  Hermitianness turns its Gram
entries into products of effects, idempotence collapses each diagonal block,
and completeness collapses the sum over outcomes. -/
def coherentFlagIsometry : ReferenceIsometry a (Prod a y) where
  matrix := P.coherentFlagMatrix
  isometry := by
    classical
    ext z t
    have hstar (i : y) (x : a) : star (P.effects i x z) = P.effects i z x := by
      have h := congrFun (congrFun (P.isHermitian i) z) x
      simpa [Matrix.conjTranspose_apply] using h
    calc
      (Matrix.conjTranspose P.coherentFlagMatrix * P.coherentFlagMatrix) z t =
          ∑ i : y, ∑ x : a, P.effects i z x * P.effects i x t := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
        simp [Matrix.conjTranspose_apply, hstar]
      _ = ∑ i : y, (P.effects i * P.effects i) z t := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_apply]
      _ = (∑ i : y, P.effects i) z t := by
        simp [P.idempotent, Matrix.sum_apply]
      _ = (1 : CMatrix a) z t := by rw [P.sum_eq_one]

@[simp]
theorem coherentFlagIsometry_matrix (x z : a) (i : y) :
    P.coherentFlagIsometry.matrix (x, i) z = P.effects i x z :=
  rfl

/-- The packaged isometry satisfies the defining column-orthonormality
identity. -/
theorem coherentFlagIsometry_isometry :
    Matrix.conjTranspose P.coherentFlagIsometry.matrix *
      P.coherentFlagIsometry.matrix = 1 :=
  P.coherentFlagIsometry.isometry

omit [DecidableEq y] in
/-- On an arbitrary amplitude vector, the `i`-flagged output block is exactly
the action of the `i`-th projective effect. -/
theorem coherentFlagMatrix_mulVec (ψ : a → Complex) (x : a) (i : y) :
    P.coherentFlagMatrix.mulVec ψ (x, i) =
      ∑ z : a, P.effects i x z * ψ z := by
  rfl

/-- Pure-vector action with a spectator system: the flagged block is the
corresponding projective effect applied to the measured amplitudes. -/
theorem coherentFlagIsometry_applyPureVector_amp
    {s : Type w} [Fintype s] [DecidableEq s]
    (Ψ : PureVector (Prod a s)) (x : a) (i : y) (z : s) :
    (P.coherentFlagIsometry.applyPureVector Ψ).amp ((x, i), z) =
      ∑ t : a, P.effects i x t * Ψ.amp (t, z) := by
  change (∑ t : a, P.effects i x t * Ψ.amp (t, z)) = _
  rfl

omit [DecidableEq y] in
/-- Different coherent flag blocks have zero cross Gram matrix.  This is the
entrywise form of projective orthogonality for the stacked matrix. -/
theorem coherentFlagMatrix_cross_orthogonal {i j : y} (hij : i ≠ j) (z t : a) :
    (∑ x : a, star (P.coherentFlagMatrix (x, i) z) *
      P.coherentFlagMatrix (x, j) t) = 0 := by
  have hstar (x : a) : star (P.effects i x z) = P.effects i z x := by
    have h := congrFun (congrFun (P.isHermitian i) z) x
    simpa [Matrix.conjTranspose_apply] using h
  calc
    (∑ x : a, star (P.coherentFlagMatrix (x, i) z) *
        P.coherentFlagMatrix (x, j) t) =
        (P.effects i * P.effects j) z t := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [coherentFlagMatrix_apply]
      rw [hstar x]
    _ = 0 := by simp [P.orthogonal i j hij]

/-- Concrete two-outcome control: the `false`- and `true`-flagged blocks have
vanishing off-diagonal Gram entries for every pair of input basis indices. -/
theorem coherentFlagMatrix_bool_offDiagonal
    (P : ProjectiveMeasurement Bool a) (z t : a) :
    (∑ x : a, star (P.coherentFlagMatrix (x, false) z) *
      P.coherentFlagMatrix (x, true) t) = 0 :=
  P.coherentFlagMatrix_cross_orthogonal (by simp) z t

/-- The Kraus block which records outcome `i` while applying the `i`-th
projective effect. -/
def flaggedBlock (i : y) : Matrix (Prod a y) a ℂ :=
  fun xj z => if xj.2 = i then P.effects i xj.1 z else 0

@[simp]
theorem flaggedBlock_apply (i : y) (xj : Prod a y) (z : a) :
    P.flaggedBlock i xj z = if xj.2 = i then P.effects i xj.1 z else 0 :=
  rfl

/-- The coherent flag matrix is the sum of its outcome-recording Kraus
blocks.  The channel below sums the blocks incoherently instead. -/
theorem sum_flaggedBlock (xj : Prod a y) (z : a) :
    (∑ i : y, P.flaggedBlock i xj z) = P.coherentFlagMatrix xj z := by
  classical
  simp [flaggedBlock, coherentFlagMatrix]

/-- The outcome-recording Kraus family satisfies the trace-preservation
completeness identity. -/
theorem flaggedBlock_krausAdjoint_one :
    MatrixMap.krausAdjoint P.flaggedBlock (1 : CMatrix (Prod a y)) = 1 := by
  classical
  have hstar (i : y) (x z : a) :
      (starRingEnd ℂ) (P.effects i x z) = P.effects i z x := by
    have h := congrFun (congrFun (P.isHermitian i) z) x
    simpa [Matrix.conjTranspose_apply] using h
  ext z t
  simp only [MatrixMap.krausAdjoint, Matrix.mul_one, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  calc
    (∑ i : y, ∑ x : Prod a y,
        star (P.flaggedBlock i x z) * P.flaggedBlock i x t) =
        ∑ i : y, ∑ x : a, P.effects i z x * P.effects i x t := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      simp [flaggedBlock]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hstar i x z]
    _ = ∑ i : y, (P.effects i * P.effects i) z t := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
    _ = (∑ i : y, P.effects i) z t := by
      simp [P.idempotent, Matrix.sum_apply]
    _ = (1 : CMatrix a) z t := by rw [P.sum_eq_one]

/-- The destructive channel which records a projective outcome.  It is used
only for data processing; `coherentFlagIsometry` is the distinct single-sum
isometry which retains cross-outcome coherence. -/
def flaggedPinchingMap : MatrixMap a (Prod a y) :=
  MatrixMap.ofKraus P.flaggedBlock

/-- The outcome-recording channel is completely positive. -/
theorem flaggedPinchingMap_isCompletelyPositive :
    MatrixMap.IsCompletelyPositive P.flaggedPinchingMap :=
  MatrixMap.ofKraus_completelyPositive P.flaggedBlock

/-- The outcome-recording channel preserves trace. -/
theorem flaggedPinchingMap_isTracePreserving :
    MatrixMap.IsTracePreserving P.flaggedPinchingMap :=
  MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one P.flaggedBlock
    P.flaggedBlock_krausAdjoint_one

/-- The destructive outcome-recording projective channel. -/
def flaggedPinchingChannel : Channel a (Prod a y) where
  map := P.flaggedPinchingMap
  completelyPositive := P.flaggedPinchingMap_isCompletelyPositive
  tracePreserving := P.flaggedPinchingMap_isTracePreserving
  mapsPositive := MatrixMap.ofKraus_mapsPositive P.flaggedBlock

/-- Entrywise action of the destructive flagged channel: cross-label blocks
vanish and each diagonal label block is the corresponding projective
compression. -/
theorem flaggedPinchingChannel_map_apply (X : CMatrix a)
    (x z : a) (i j : y) :
    P.flaggedPinchingChannel.map X (x, i) (z, j) =
      if i = j then (P.effects i * X * P.effects j) x z else 0 := by
  classical
  have hstar (k : y) (s t : a) :
      (starRingEnd ℂ) (P.effects k s t) = P.effects k t s := by
    have h := congrFun (congrFun (P.isHermitian k) t) s
    simpa [Matrix.conjTranspose_apply] using h
  by_cases hij : i = j
  · subst j
    simp [flaggedPinchingChannel, flaggedPinchingMap, MatrixMap.ofKraus,
      Matrix.sum_apply, Matrix.mul_apply, flaggedBlock, Matrix.conjTranspose_apply,
      hstar, Finset.sum_mul, mul_assoc]
  · simp [flaggedPinchingChannel, flaggedPinchingMap, MatrixMap.ofKraus,
      Matrix.sum_apply, Matrix.mul_apply, flaggedBlock, hij]

variable {b : Type w} [Fintype b] [DecidableEq b]

/-- A projective effect extended by the identity on a reference system. -/
def jointEffect (P : ProjectiveMeasurement y a) (i : y) : CMatrix (Prod a b) :=
  Matrix.kronecker (P.effects i) (1 : CMatrix b)

omit [DecidableEq y] [Fintype b] [DecidableEq b] in
/-- Joint projective effects are positive semidefinite. -/
theorem jointEffect_posSemidef [Fintype b] [DecidableEq b]
    (P : ProjectiveMeasurement y a) (i : y) :
    (P.jointEffect (b := b) i).PosSemidef :=
  (P.effect_posSemidef i).kronecker Matrix.PosSemidef.one

/-- The unnormalized joint branch selected by one projective outcome. -/
def jointBranchMatrix (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) (i : y) : CMatrix (Prod a b) :=
  P.jointEffect i * ρ.matrix * P.jointEffect i

omit [DecidableEq y] in
/-- Joint branch matrices are positive semidefinite. -/
theorem jointBranchMatrix_posSemidef (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) (i : y) :
    (P.jointBranchMatrix ρ i).PosSemidef := by
  have h := ρ.pos.mul_mul_conjTranspose_same (P.jointEffect (b := b) i)
  simpa only [jointBranchMatrix, (P.jointEffect_posSemidef i).isHermitian.eq] using h

/-- The computed probability weight of a joint projective branch. -/
def jointBranchWeight (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) (i : y) : ℝ :=
  (P.jointBranchMatrix ρ i).trace.re

omit [DecidableEq y] in
/-- Branch weights are nonnegative. -/
theorem jointBranchWeight_nonneg (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) (i : y) :
    0 ≤ P.jointBranchWeight ρ i :=
  (Complex.nonneg_iff.mp (P.jointBranchMatrix_posSemidef ρ i).trace_nonneg).1

/-- Normalized positive projective branches, with the zero matrix as the
zero-weight placeholder.  The totalized inverse is multiplied by zero in the
latter case, so no nonzero zero-weight state is manufactured. -/
def jointBranch (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) (i : y) :
    SubnormalizedState (Prod a b) where
  matrix := (((P.jointBranchWeight ρ i)⁻¹ : ℝ) : ℂ) • P.jointBranchMatrix ρ i
  pos := (P.jointBranchMatrix_posSemidef ρ i).smul (by
    exact_mod_cast (inv_nonneg.mpr (P.jointBranchWeight_nonneg ρ i)))
  trace_le_one := by
    have him : (P.jointBranchMatrix ρ i).trace.im = 0 :=
      (Complex.nonneg_iff.mp (P.jointBranchMatrix_posSemidef ρ i).trace_nonneg).2.symm
    have htrace : (P.jointBranchMatrix ρ i).trace =
        (P.jointBranchWeight ρ i : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa using him
    by_cases hi : P.jointBranchWeight ρ i = 0
    · simp [hi]
    · rw [Matrix.trace_smul, htrace, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hi]
      norm_num

omit [DecidableEq y] in
@[simp]
theorem jointBranch_matrix (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) (i : y) :
    (P.jointBranch ρ i).matrix =
      (((P.jointBranchWeight ρ i)⁻¹ : ℝ) : ℂ) • P.jointBranchMatrix ρ i :=
  rfl

omit [DecidableEq y] in
/-- A positive branch has trace one. -/
theorem jointBranch_trace_re_of_pos (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) {i : y}
    (hi : 0 < P.jointBranchWeight ρ i) :
    (P.jointBranch ρ i).matrix.trace.re = 1 := by
  have him : (P.jointBranchMatrix ρ i).trace.im = 0 :=
    (Complex.nonneg_iff.mp (P.jointBranchMatrix_posSemidef ρ i).trace_nonneg).2.symm
  have htrace : (P.jointBranchMatrix ρ i).trace =
      (P.jointBranchWeight ρ i : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using him
  rw [jointBranch_matrix, Matrix.trace_smul, htrace, smul_eq_mul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hi)]
  norm_num

omit [DecidableEq y] in
/-- The weighted normalized branch is exactly the original compression,
including the zero-weight case. -/
theorem weight_smul_jointBranch (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) (i : y) :
    (P.jointBranchWeight ρ i : ℂ) • (P.jointBranch ρ i).matrix =
      P.jointBranchMatrix ρ i := by
  rw [jointBranch_matrix, smul_smul]
  by_cases hi : P.jointBranchWeight ρ i = 0
  · have him : (P.jointBranchMatrix ρ i).trace.im = 0 :=
      (Complex.nonneg_iff.mp (P.jointBranchMatrix_posSemidef ρ i).trace_nonneg).2.symm
    have hz : (P.jointBranchMatrix ρ i).trace = 0 := by
      apply Complex.ext
      · exact hi
      · simpa using him
    have hzero : P.jointBranchMatrix ρ i = 0 :=
      (Matrix.PosSemidef.trace_eq_zero_iff
        (P.jointBranchMatrix_posSemidef ρ i)).mp hz
    simp [hi, hzero]
  · rw [← Complex.ofReal_mul, mul_inv_cancel₀ hi, Complex.ofReal_one, one_smul]

omit [DecidableEq y] in
/-- Extended projective effects are idempotent. -/
theorem jointEffect_idempotent (P : ProjectiveMeasurement y a) (i : y) :
    P.jointEffect (b := b) i * P.jointEffect i = P.jointEffect i := by
  simp only [jointEffect, Matrix.kronecker]
  rw [← Matrix.mul_kronecker_mul, P.idempotent]
  simp

omit [DecidableEq y] [Fintype b] in
/-- The extended projective effects resolve the identity. -/
theorem sum_jointEffect (P : ProjectiveMeasurement y a) :
    (∑ i : y, P.jointEffect (b := b) i) = 1 := by
  ext ⟨x, r⟩ ⟨z, s⟩
  rw [Matrix.sum_apply]
  change (∑ i : y, P.effects i x z * (1 : CMatrix b) r s) = _
  have hsum : (∑ i : y, P.effects i x z) = (1 : CMatrix a) x z := by
    rw [← Matrix.sum_apply, P.sum_eq_one]
  rw [← Finset.sum_mul, hsum]
  by_cases hxz : x = z <;> by_cases hrs : r = s <;>
    simp [Matrix.one_apply, hxz, hrs]

/-- The projective measurement extended by the identity on a reference
system. -/
def jointMeasurement (P : ProjectiveMeasurement y a) :
    ProjectiveMeasurement y (Prod a b) where
  effects := P.jointEffect
  isHermitian := fun i => (P.jointEffect_posSemidef i).isHermitian
  idempotent := P.jointEffect_idempotent
  orthogonal := by
    intro i j hij
    simp only [jointEffect, Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, P.orthogonal i j hij]
    simp
  sum_eq_one := P.sum_jointEffect

omit [DecidableEq y] in
/-- Branch weights sum to the original state's trace. -/
theorem sum_jointBranchWeight (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) :
    (∑ i : y, P.jointBranchWeight ρ i) = ρ.matrix.trace.re := by
  have htp := (P.jointMeasurement (b := b)).pinchingMap_isTracePreserving ρ.matrix
  rw [pinchingMap_apply] at htp
  change (∑ i : y, P.jointBranchMatrix ρ i).trace = ρ.matrix.trace at htp
  change (∑ i : y, (P.jointBranchMatrix ρ i).trace.re) = ρ.matrix.trace.re
  calc
    (∑ i : y, (P.jointBranchMatrix ρ i).trace.re) =
        (∑ i : y, (P.jointBranchMatrix ρ i).trace).re := by simp
    _ = (∑ i : y, P.jointBranchMatrix ρ i).trace.re := by
      rw [Matrix.trace_sum]
    _ = ρ.matrix.trace.re := congrArg Complex.re htp

omit [DecidableEq y] in
/-- The weighted normalized branch traces sum to the branch weights. -/
theorem sum_jointBranchWeight_mul_trace (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) :
    (∑ i : y, P.jointBranchWeight ρ i * (P.jointBranch ρ i).matrix.trace.re) =
      ∑ i : y, P.jointBranchWeight ρ i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : P.jointBranchWeight ρ i = 0
  · simp [hi]
  · have hi_pos : 0 < P.jointBranchWeight ρ i :=
      lt_of_le_of_ne (P.jointBranchWeight_nonneg ρ i) (Ne.symm hi)
    rw [P.jointBranch_trace_re_of_pos ρ hi_pos, mul_one]

omit [DecidableEq y] in
/-- The computed weighted branch family satisfies the `flaggedState` trace
constraint without an additional premise. -/
theorem jointBranchWeightedTrace_le_one (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) :
    (∑ i : y, P.jointBranchWeight ρ i * (P.jointBranch ρ i).matrix.trace.re) ≤ 1 := by
  rw [P.sum_jointBranchWeight_mul_trace, P.sum_jointBranchWeight]
  exact ρ.trace_le_one

/-- The classical-outcome flagged state computed from a projective
measurement and a joint subnormalized state. -/
def jointFlaggedState (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) :
    SubnormalizedState (Prod (Prod a y) b) :=
  SubnormalizedState.flaggedState (P.jointBranchWeight ρ) (P.jointBranch ρ)
    (P.jointBranchWeight_nonneg ρ) (P.jointBranchWeightedTrace_le_one ρ)

/-- Every positive computed branch has max-information bounded by the
computed flagged state. -/
theorem maxInformationE_jointBranch_le_jointFlaggedState
    [Nonempty b] (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) {i : y}
    (hi : 0 < P.jointBranchWeight ρ i) :
    (P.jointBranch ρ i).maxInformationE ≤ (P.jointFlaggedState ρ).maxInformationE :=
  SubnormalizedState.maxInformationE_positiveBranch_le_flaggedState
    (P.jointBranchWeight ρ) (P.jointBranch ρ)
    (P.jointBranchWeight_nonneg ρ) (P.jointBranchWeightedTrace_le_one ρ) hi

end ProjectiveMeasurement

end

end QIT


open scoped ComplexOrder MatrixOrder

namespace QIT

noncomputable section

namespace SpectralBinning

/-- The number of retained dyadic bins for a transmitted system of dimension
`d`.  A separate tail outcome collects the discarded eigenvalues. -/
def spectralBinCount (d : ℕ) : ℕ := Nat.ceil (2 * log2 (d : ℝ))

/-- The small-eigenvalue threshold, written with base-two real powers so that
its logarithm and dyadic comparisons are direct. -/
def dyadicThreshold (d : ℕ) : ℝ := (2 : ℝ) ^ (-2 * log2 (d : ℝ))

/-- Assign every real eigenvalue candidate a unique retained-or-tail outcome.
For `0 ≤ λ ≤ 1` and `d ≥ 2`, `dyadicOutcome_spec` below identifies this computed
choice with the source's corrected half-open dyadic intervals. -/
def dyadicOutcome (d : ℕ) (lam : ℝ) : Fin (spectralBinCount d + 1) :=
  if h : lam ≤ dyadicThreshold d then
    ⟨spectralBinCount d, Nat.lt_succ_self _⟩
  else
    ⟨min (Nat.floor (-log2 lam)) (spectralBinCount d - 1), by
      have hbound : min (Nat.floor (-log2 lam)) (spectralBinCount d - 1) ≤
          spectralBinCount d := by omega
      exact Nat.lt_succ_of_le hbound⟩

/-- Spectral predicates obtained from the computed unique outcome. -/
def dyadicBinPredicate (d : ℕ) (i : Fin (spectralBinCount d + 1)) (lam : ℝ) : Prop :=
  i = dyadicOutcome d lam

/-- Every real candidate has exactly one computed dyadic outcome. -/
theorem dyadicBinPredicate_unique (d : ℕ) (lam : ℝ) :
    ∃! i, dyadicBinPredicate d i lam := by
  refine ⟨dyadicOutcome d lam, rfl, ?_⟩
  intro i hi
  exact hi

@[simp]
theorem dyadicOutcome_tail (d : ℕ) {lam : ℝ} (h : lam ≤ dyadicThreshold d) :
    dyadicOutcome d lam = ⟨spectralBinCount d, Nat.lt_succ_self _⟩ := by
  simp [dyadicOutcome, h]

@[simp]
theorem dyadicOutcome_retained (d : ℕ) {lam : ℝ} (h : ¬ lam ≤ dyadicThreshold d) :
    dyadicOutcome d lam =
      ⟨min (Nat.floor (-log2 lam)) (spectralBinCount d - 1), by
        have hbound : min (Nat.floor (-log2 lam)) (spectralBinCount d - 1) ≤
            spectralBinCount d := by omega
        exact Nat.lt_succ_of_le hbound⟩ := by
  simp [dyadicOutcome, h]

/-- Base-two logarithm is at least one on dimensions at least two. -/
theorem one_le_log2_of_two_le {d : ℕ} (hd : 2 ≤ d) : 1 ≤ log2 (d : ℝ) := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h := log2_mono_of_pos (by norm_num : (0 : ℝ) < 2) hd'
  simpa only [log2_two] using h

/-- There are at least two retained bins outside the dimension-one case. -/
theorem two_le_spectralBinCount {d : ℕ} (hd : 2 ≤ d) :
    2 ≤ spectralBinCount d := by
  have hlog := one_le_log2_of_two_le hd
  have hreal : (2 : ℝ) ≤ (spectralBinCount d : ℝ) := by
    calc
      (2 : ℝ) ≤ 2 * log2 (d : ℝ) := by linarith
      _ ≤ (Nat.ceil (2 * log2 (d : ℝ)) : ℝ) := Nat.le_ceil _
  exact_mod_cast hreal

/-- The last retained index is exactly the source's `ceil (2 log d - 1)`. -/
theorem spectralBinCount_sub_one_eq_ceil_sub_one (d : ℕ) :
    spectralBinCount d - 1 = Nat.ceil (2 * log2 (d : ℝ) - 1) := by
  rw [Nat.ceil_sub_one]
  rfl

/-- The threshold is the inverse square of the dimension. -/
theorem dyadicThreshold_eq_rpow {d : ℕ} (hd : 0 < d) :
    dyadicThreshold d = (d : ℝ) ^ (-2 : ℝ) := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  unfold dyadicThreshold
  rw [show -2 * log2 (d : ℝ) = log2 (d : ℝ) * (-2 : ℝ) by ring,
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact congrArg (fun x : ℝ => x ^ (-2 : ℝ)) (rpow_two_log2_pos hd')

/-- The threshold is strictly positive. -/
theorem dyadicThreshold_pos (d : ℕ) : 0 < dyadicThreshold d := by
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- The last retained bin has upper endpoint at most twice its lower endpoint. -/
theorem dyadicUpper_last_le_two_threshold {d : ℕ} (hd : 2 ≤ d) :
    (2 : ℝ) ^ (-((spectralBinCount d - 1 : ℕ) : ℝ)) ≤
      2 * dyadicThreshold d := by
  have hcount := two_le_spectralBinCount hd
  have hlog := one_le_log2_of_two_le hd
  have hceil : 2 * log2 (d : ℝ) ≤ (spectralBinCount d : ℝ) := by
    exact Nat.le_ceil _
  have hcast : ((spectralBinCount d - 1 : ℕ) : ℝ) + 1 =
      (spectralBinCount d : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ spectralBinCount d)
  have hexponent : -((spectralBinCount d - 1 : ℕ) : ℝ) ≤
      1 - 2 * log2 (d : ℝ) := by
    linarith
  calc
    (2 : ℝ) ^ (-((spectralBinCount d - 1 : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (1 - 2 * log2 (d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent
    _ = 2 * (2 : ℝ) ^ (-2 * log2 (d : ℝ)) := by
      rw [show (1 : ℝ) - 2 * log2 (d : ℝ) = 1 + (-2 * log2 (d : ℝ)) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    _ = 2 * dyadicThreshold d := rfl

/-- The retained count is bounded by `2 log₂ d + 1`. -/
theorem spectralBinCount_le {d : ℕ} (hd : 2 ≤ d) :
    (spectralBinCount d : ℝ) ≤ 2 * log2 (d : ℝ) + 1 := by
  have hlog := one_le_log2_of_two_le hd
  have hnonneg : 0 ≤ 2 * log2 (d : ℝ) := by linarith
  exact (Nat.ceil_lt_add_one hnonneg).le

/-- The retained count has the linear bound needed for the log-log overhead. -/
theorem spectralBinCount_le_four_log2 {d : ℕ} (hd : 2 ≤ d) :
    (spectralBinCount d : ℝ) ≤ 4 * log2 (d : ℝ) := by
  have hlog := one_le_log2_of_two_le hd
  have hcount := spectralBinCount_le hd
  linarith

/-- Base-two logarithm of four. -/
theorem log2_four : log2 (4 : ℝ) = 2 := by
  have h := log2_two_pow_nat 2
  norm_num at h ⊢
  exact h

/-- The retained-label overhead is at most `log₂ log₂ d + 2`. -/
theorem log2_spectralBinCount_le {d : ℕ} (hd : 2 ≤ d) :
    log2 (spectralBinCount d : ℝ) ≤ log2 (log2 (d : ℝ)) + 2 := by
  have hlog := one_le_log2_of_two_le hd
  have hcount_pos : (0 : ℝ) < (spectralBinCount d : ℝ) := by
    have := two_le_spectralBinCount hd
    exact_mod_cast (by omega : 0 < spectralBinCount d)
  have hbound : log2 (spectralBinCount d : ℝ) ≤ log2 (4 * log2 (d : ℝ)) :=
    log2_mono_of_pos hcount_pos (spectralBinCount_le_four_log2 hd)
  have hlog_pos : (0 : ℝ) < log2 (d : ℝ) := by linarith
  rw [log2_mul (by norm_num : (4 : ℝ) ≠ 0) hlog_pos.ne', log2_four] at hbound
  linarith

/-- The computed dyadic outcome satisfies the corrected source intervals:
ordinary retained bins are half-open dyadic shells, the last retained bin uses
the inverse-square cutoff, and the tail contains exactly the discarded mass. -/
theorem dyadicOutcome_spec {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    if (dyadicOutcome d lam).val < spectralBinCount d - 1 then
      (2 : ℝ) ^ (-(((dyadicOutcome d lam).val + 1 : ℕ) : ℝ)) < lam ∧
        lam ≤ (2 : ℝ) ^ (-((dyadicOutcome d lam).val : ℝ))
    else if (dyadicOutcome d lam).val = spectralBinCount d - 1 then
      dyadicThreshold d < lam ∧
        lam ≤ (2 : ℝ) ^ (-((spectralBinCount d - 1 : ℕ) : ℝ))
    else
      0 ≤ lam ∧ lam ≤ dyadicThreshold d := by
  classical
  have hcount := two_le_spectralBinCount hd
  by_cases htail : lam ≤ dyadicThreshold d
  · rw [dyadicOutcome_tail d htail]
    have hnotlt : ¬ spectralBinCount d < spectralBinCount d - 1 := by omega
    have hnoteq : ¬ spectralBinCount d = spectralBinCount d - 1 := by omega
    simp [hnotlt, hnoteq, hlam0, htail]
  · have hpos : 0 < lam :=
      (dyadicThreshold_pos d).trans (lt_of_not_ge htail)
    have hlog_nonneg : 0 ≤ -log2 lam := by
      have hanti := neg_log2_antitone_of_pos hpos hlam1
      simpa only [log2_one, neg_zero] using hanti
    rw [dyadicOutcome_retained d htail]
    by_cases hordinary : Nat.floor (-log2 lam) < spectralBinCount d - 1
    · simp only [min_eq_left hordinary.le, hordinary, ite_true]
      have hfloor : ((Nat.floor (-log2 lam) : ℕ) : ℝ) ≤ -log2 lam :=
        Nat.floor_le hlog_nonneg
      have hfloor1 : -log2 lam < ((Nat.floor (-log2 lam) : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      constructor
      · have hexponent :
            -(((Nat.floor (-log2 lam) + 1 : ℕ) : ℝ)) < log2 lam := by
          rw [Nat.cast_add, Nat.cast_one]
          linarith
        calc
          (2 : ℝ) ^ (-(((Nat.floor (-log2 lam) + 1 : ℕ) : ℝ))) <
              (2 : ℝ) ^ log2 lam :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexponent
          _ = lam := rpow_two_log2_pos hpos
      · have hexponent :
            log2 lam ≤ -((Nat.floor (-log2 lam) : ℕ) : ℝ) := by
          linarith
        calc
          lam = (2 : ℝ) ^ log2 lam := (rpow_two_log2_pos hpos).symm
          _ ≤ (2 : ℝ) ^ (-((Nat.floor (-log2 lam) : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent
    · have hlast : spectralBinCount d - 1 ≤ Nat.floor (-log2 lam) :=
        Nat.le_of_not_gt hordinary
      simp only [min_eq_right hlast, lt_irrefl, ite_false, ite_true]
      constructor
      · exact lt_of_not_ge htail
      · have hfloor : ((Nat.floor (-log2 lam) : ℕ) : ℝ) ≤ -log2 lam :=
          Nat.floor_le hlog_nonneg
        have hlast' : ((spectralBinCount d - 1 : ℕ) : ℝ) ≤
            ((Nat.floor (-log2 lam) : ℕ) : ℝ) := by
          exact_mod_cast hlast
        have hexponent : log2 lam ≤ -((spectralBinCount d - 1 : ℕ) : ℝ) := by
          linarith
        calc
          lam = (2 : ℝ) ^ log2 lam := (rpow_two_log2_pos hpos).symm
          _ ≤ (2 : ℝ) ^ (-((spectralBinCount d - 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent

/-- Base-two logarithm is nonnegative on arguments at least one. -/
theorem log2_nonneg_of_one_le {x : ℝ} (hx : 1 ≤ x) : 0 ≤ log2 x := by
  have h := log2_mono_of_pos (by norm_num : (0 : ℝ) < 1) hx
  simpa only [log2_one] using h

/-- The logarithmic dimension overhead is used only in the nontrivial
`d ≥ 2` branch.  Dimension one has an explicit zero-overhead construction. -/
def spectralLogLogOverhead (d : ℕ) : ℝ :=
  if 2 ≤ d then log2 (log2 (d : ℝ)) else 0

/-- The transmitted retained-label overhead, with a separate one-label,
zero-overhead dimension-one branch. -/
def spectralIndexOverhead (d : ℕ) : ℝ :=
  if 2 ≤ d then log2 (spectralBinCount d : ℝ) else 0

@[simp]
theorem spectralLogLogOverhead_one : spectralLogLogOverhead 1 = 0 := by
  simp [spectralLogLogOverhead]

@[simp]
theorem spectralIndexOverhead_one : spectralIndexOverhead 1 = 0 := by
  simp [spectralIndexOverhead]

/-- The retained-label overhead is nonnegative in both dimension branches. -/
theorem spectralIndexOverhead_nonneg (d : ℕ) : 0 ≤ spectralIndexOverhead d := by
  by_cases hd : 2 ≤ d
  · simp only [spectralIndexOverhead, hd, ite_true]
    apply log2_nonneg_of_one_le
    have hcount := two_le_spectralBinCount hd
    exact_mod_cast (by omega : 1 ≤ spectralBinCount d)
  · simp [spectralIndexOverhead, hd]

/-- The log-log estimate applies only to the nontrivial dimension branch. -/
theorem spectralIndexOverhead_le {d : ℕ} (hd : 2 ≤ d) :
    spectralIndexOverhead d ≤ spectralLogLogOverhead d + 2 := by
  simp only [spectralIndexOverhead, spectralLogLogOverhead, hd, ite_true]
  exact log2_spectralBinCount_le hd

end SpectralBinning

end

end QIT


namespace QIT.SpectralBinning

noncomputable section

/-- The quantum communication charged to one normalized spectral branch.
The natural-number ceiling is part of the operational cost, not an external
entropy profile. -/
def branchQuantumCost (h0 hconditional epsilon : ℝ) : ℕ :=
  Nat.ceil ((h0 - hconditional) / 2 + 2 * log2 (1 / epsilon))

open scoped _root_.Classical in
/-- Maximum cost over a finite collection of positive branches.  An empty
positive-branch collection has zero cost; otherwise the real-valued index
register overhead is added after taking the natural-number maximum. -/
def positiveBranchCost {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (indexOverhead : ℝ) : ℝ :=
  if _h : Nonempty ι then ((Finset.univ.sup q : ℕ) : ℝ) + indexOverhead else 0

/-- A uniform real upper bound controls the finite positive-branch maximum,
including the explicit empty-collection case. -/
theorem positiveBranchCost_le {ι : Type*} [Fintype ι] (q : ι → ℕ)
    {bound indexOverhead : ℝ} (hq : ∀ i, (q i : ℝ) ≤ bound)
    (hbound : 0 ≤ bound) (hindex : 0 ≤ indexOverhead) :
    positiveBranchCost q indexOverhead ≤ bound + indexOverhead := by
  classical
  by_cases hι : Nonempty ι
  · rw [positiveBranchCost, dite_eq_left hι]
    obtain ⟨i, _hi, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ
      (Finset.univ_nonempty_iff.mpr hι) q
    rw [hmax]
    exact add_le_add (hq i) le_rfl
  · rw [positiveBranchCost, dite_eq_right hι]
    exact add_nonneg hbound hindex

/-- If `x ≤ bound` and the bound is nonnegative, then `ceil x` is at most
`bound + 1`, without requiring the unrounded argument itself to be
nonnegative. -/
theorem natCeil_le_add_one_of_le {x bound : ℝ}
    (hx : x ≤ bound) (hbound : 0 ≤ bound) :
    (Nat.ceil x : ℝ) ≤ bound + 1 := by
  by_cases hx0 : 0 ≤ x
  · exact (Nat.ceil_lt_add_one hx0).le.trans (by linarith)
  · have hxle : x ≤ 0 := le_of_not_ge hx0
    rw [Nat.ceil_eq_zero.mpr hxle]
    norm_num
    linarith

/-- The entropy-spread and max-information comparison bounds round a branch
cost to at most `I_max/2 + 2 log(1/ε) + 3/2`. -/
theorem branchQuantumCost_le {h0 hmin hconditional branchInfo epsilon : ℝ}
    (hspread : h0 ≤ hmin + 1)
    (hinfo : hmin - hconditional ≤ branchInfo)
    (hbranchInfo : 0 ≤ branchInfo)
    (hpenalty : 0 ≤ 2 * log2 (1 / epsilon)) :
    (branchQuantumCost h0 hconditional epsilon : ℝ) ≤
      branchInfo / 2 + 2 * log2 (1 / epsilon) + 3 / 2 := by
  have harg : (h0 - hconditional) / 2 + 2 * log2 (1 / epsilon) ≤
      branchInfo / 2 + 2 * log2 (1 / epsilon) + 1 / 2 := by
    linarith
  have hbound : 0 ≤ branchInfo / 2 + 2 * log2 (1 / epsilon) + 1 / 2 := by
    linarith
  have hceil := natCeil_le_add_one_of_le harg hbound
  unfold branchQuantumCost
  linarith

/-- Combine all positive-branch bounds, the retained-index overhead, and the
source's relaxed additive constant. -/
theorem positiveBranchCost_le_maxInformation
    {ι : Type*} [Fintype ι]
    (h0 hmin hconditional branchInfo : ι → ℝ)
    {globalInfo epsilon indexOverhead loglogDim : ℝ}
    (hspread : ∀ i, h0 i ≤ hmin i + 1)
    (hinfo : ∀ i, hmin i - hconditional i ≤ branchInfo i)
    (hbranchInfo : ∀ i, 0 ≤ branchInfo i)
    (hbranch_le : ∀ i, branchInfo i ≤ globalInfo)
    (hglobalInfo : 0 ≤ globalInfo)
    (hpenalty : 0 ≤ 2 * log2 (1 / epsilon))
    (hindex : 0 ≤ indexOverhead)
    (hindex_le : indexOverhead ≤ loglogDim + 2) :
    positiveBranchCost
      (fun i => branchQuantumCost (h0 i) (hconditional i) epsilon)
      indexOverhead ≤
        globalInfo / 2 + 2 * log2 (1 / epsilon) + 4 + loglogDim := by
  have hbranch : ∀ i,
      (branchQuantumCost (h0 i) (hconditional i) epsilon : ℝ) ≤
        globalInfo / 2 + 2 * log2 (1 / epsilon) + 3 / 2 := by
    intro i
    calc
      (branchQuantumCost (h0 i) (hconditional i) epsilon : ℝ) ≤
          branchInfo i / 2 + 2 * log2 (1 / epsilon) + 3 / 2 :=
        branchQuantumCost_le (hspread i) (hinfo i) (hbranchInfo i) hpenalty
      _ ≤ globalInfo / 2 + 2 * log2 (1 / epsilon) + 3 / 2 := by
        linarith [hbranch_le i]
  have hbound : 0 ≤ globalInfo / 2 + 2 * log2 (1 / epsilon) + 3 / 2 := by
    linarith
  have hcost := positiveBranchCost_le _ hbranch hbound hindex
  linarith

end

end QIT.SpectralBinning


open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

namespace EntropySpread

/-- Every eigenvalue of a positive semidefinite matrix is bounded by its
operator norm. -/
theorem eigenvalue_le_opNorm {M : CMatrix a} (hM : M.PosSemidef) (i : a) :
    hM.isHermitian.eigenvalues i ≤ ‖M‖ := by
  rw [QIT.Matrix.IsHermitian.norm_eq_eigenvalue_norm hM.isHermitian]
  have h := norm_le_pi_norm (fun j => ((hM.isHermitian.eigenvalues j : ℝ) : ℂ)) i
  simpa [Complex.norm_real, Real.norm_of_nonneg (hM.eigenvalues_nonneg i)] using h

/-- A nonnegative uniform bound on the eigenvalues of a positive semidefinite
matrix bounds its operator norm. -/
theorem opNorm_le_of_eigenvalues_le {M : CMatrix a} (hM : M.PosSemidef)
    {upper : ℝ} (hupper : 0 ≤ upper)
    (heig : ∀ i, hM.isHermitian.eigenvalues i ≤ upper) :
    ‖M‖ ≤ upper := by
  rw [QIT.Matrix.IsHermitian.norm_eq_eigenvalue_norm hM.isHermitian]
  apply (pi_norm_le_iff_of_nonneg hupper).mpr
  intro i
  simpa [Complex.norm_real, Real.norm_of_nonneg (hM.eigenvalues_nonneg i)] using heig i

/-- The rank times a lower bound on the nonzero spectrum is at most the trace.
Only the nonzero eigenvalues contribute to the sum. -/
theorem rank_mul_lower_le_trace {M : CMatrix a} (hM : M.PosSemidef)
    {lower : ℝ}
    (heig : ∀ i, 0 < hM.isHermitian.eigenvalues i →
      lower ≤ hM.isHermitian.eigenvalues i) :
    (M.rank : ℝ) * lower ≤ M.trace.re := by
  classical
  have hsum : M.trace.re = ∑ i, hM.isHermitian.eigenvalues i := by
    have h := congrArg Complex.re hM.isHermitian.trace_eq_sum_eigenvalues
    norm_num at h
    exact h
  rw [hsum]
  calc
    (M.rank : ℝ) * lower =
        ∑ i : a, if 0 < hM.isHermitian.eigenvalues i then lower else 0 := by
      rw [QIT.Matrix.rank_eq_card_psdSupportIndex M hM]
      change ((Fintype.card {i : a // 0 < hM.isHermitian.eigenvalues i} : ℕ) : ℝ) *
        lower = _
      rw [Fintype.card_subtype]
      simp [Finset.sum_ite, mul_comm]
    _ ≤ ∑ i, hM.isHermitian.eigenvalues i := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : 0 < hM.isHermitian.eigenvalues i
      · simpa [hi] using heig i hi
      · have hi0 : hM.isHermitian.eigenvalues i = 0 :=
          le_antisymm (le_of_not_gt hi) (hM.eigenvalues_nonneg i)
        simp [hi0]
    _ = ∑ i, hM.isHermitian.eigenvalues i := rfl

/-- A product bound implies the corresponding base-two logarithm bound, with
both arguments assumed positive so that no `log 0` convention is invoked. -/
theorem log2_le_neg_log2_add_one_of_mul_le_two {r lam : ℝ}
    (hr : 0 < r) (hlam : 0 < lam) (hmul : r * lam ≤ 2) :
    log2 r ≤ -log2 lam + 1 := by
  have hlog := log2_mono_of_pos (mul_pos hr hlam) hmul
  rw [log2_mul hr.ne' hlam.ne', log2_two] at hlog
  linarith

/-- For a trace-one positive semidefinite matrix, if every nonzero eigenvalue
lies strictly above `lower` and at most `upper`, with `upper ≤ 2 * lower`,
then rank times the largest eigenvalue (the operator norm) is at most two. -/
theorem rank_mul_opNorm_le_two {M : CMatrix a} (hM : M.PosSemidef)
    (htrace : M.trace.re = 1) {lower upper : ℝ} (hlower : 0 < lower)
    (hupper : upper ≤ 2 * lower)
    (hspec : ∀ i, hM.isHermitian.eigenvalues i ≠ 0 →
      lower < hM.isHermitian.eigenvalues i ∧
        hM.isHermitian.eigenvalues i ≤ upper) :
    (M.rank : ℝ) * ‖M‖ ≤ 2 := by
  have hMne : M ≠ 0 := by
    intro hzero
    rw [hzero] at htrace
    simp at htrace
  let i0 : psdSupportIndex M hM :=
    Classical.choice (psdSupportIndex_nonempty_of_ne_zero hM hMne)
  have hi0 : hM.isHermitian.eigenvalues i0.1 ≠ 0 := ne_of_gt i0.2
  have hlower_upper : lower < upper :=
    ((hspec i0.1 hi0).1.trans_le (hspec i0.1 hi0).2)
  have hupper_pos : 0 < upper := hlower.trans hlower_upper
  have hnorm_upper : ‖M‖ ≤ upper := by
    apply opNorm_le_of_eigenvalues_le hM hupper_pos.le
    intro i
    by_cases hi : hM.isHermitian.eigenvalues i = 0
    · simpa [hi] using hupper_pos.le
    · exact (hspec i hi).2
  have hrank_lower : (M.rank : ℝ) * lower ≤ 1 := by
    rw [← htrace]
    exact rank_mul_lower_le_trace hM (fun i hi => (hspec i hi.ne').1.le)
  calc
    (M.rank : ℝ) * ‖M‖ ≤ (M.rank : ℝ) * (2 * lower) := by
      exact mul_le_mul_of_nonneg_left (hnorm_upper.trans hupper) (by positivity)
    _ = 2 * ((M.rank : ℝ) * lower) := by ring
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hrank_lower (by norm_num)
    _ = 2 := by norm_num

/-- Quotient form of the rank bound: the rank is at most twice the reciprocal
of the largest eigenvalue. -/
theorem rank_le_two_div_opNorm {M : CMatrix a} (hM : M.PosSemidef)
    (htrace : M.trace.re = 1) {lower upper : ℝ} (hlower : 0 < lower)
    (hupper : upper ≤ 2 * lower)
    (hspec : ∀ i, hM.isHermitian.eigenvalues i ≠ 0 →
      lower < hM.isHermitian.eigenvalues i ∧
        hM.isHermitian.eigenvalues i ≤ upper) :
    (M.rank : ℝ) ≤ 2 / ‖M‖ := by
  have hMne : M ≠ 0 := by
    intro hzero
    rw [hzero] at htrace
    simp at htrace
  have hnorm : 0 < ‖M‖ := norm_pos_iff.mpr hMne
  exact (le_div_iff₀ hnorm).mpr
    (rank_mul_opNorm_le_two hM htrace hlower hupper hspec)

/-- Scale-invariant entropy-spread inequality for a trace-one positive
semidefinite matrix: `log₂ rank ρ ≤ -log₂ ‖ρ‖ + 1`. -/
theorem log2_rank_le_neg_log2_opNorm_add_one {M : CMatrix a} (hM : M.PosSemidef)
    (htrace : M.trace.re = 1) {lower upper : ℝ} (hlower : 0 < lower)
    (hupper : upper ≤ 2 * lower)
    (hspec : ∀ i, hM.isHermitian.eigenvalues i ≠ 0 →
      lower < hM.isHermitian.eigenvalues i ∧
        hM.isHermitian.eigenvalues i ≤ upper) :
    log2 (M.rank : ℝ) ≤ -log2 ‖M‖ + 1 := by
  have hMne : M ≠ 0 := by
    intro hzero
    rw [hzero] at htrace
    simp at htrace
  have hrankNat : 0 < M.rank := by
    rw [QIT.Matrix.rank_eq_card_psdSupportIndex M hM]
    exact Fintype.card_pos_iff.mpr (psdSupportIndex_nonempty_of_ne_zero hM hMne)
  have hrank : 0 < (M.rank : ℝ) := by exact_mod_cast hrankNat
  have hnorm : 0 < ‖M‖ := norm_pos_iff.mpr hMne
  exact log2_le_neg_log2_add_one_of_mul_le_two hrank hnorm
    (rank_mul_opNorm_le_two hM htrace hlower hupper hspec)

end EntropySpread

namespace SubnormalizedState

/-- `H₀` is at most one bit above minus the logarithm of the largest
eigenvalue when the nonzero spectrum has multiplicative spread at most two. -/
theorem H0_le_neg_log2_opNorm_add_one_of_spread
    (ρ : SubnormalizedState a) (htrace : ρ.matrix.trace.re = 1)
    {lower upper : ℝ} (hlower : 0 < lower) (hupper : upper ≤ 2 * lower)
    (hspec : ∀ i, ρ.pos.isHermitian.eigenvalues i ≠ 0 →
      lower < ρ.pos.isHermitian.eigenvalues i ∧
        ρ.pos.isHermitian.eigenvalues i ≤ upper) :
    ρ.H0 ≤ ((-log2 ‖ρ.matrix‖ + 1 : ℝ) : EReal) := by
  have hρ : ρ.matrix ≠ 0 := by
    intro hzero
    rw [hzero] at htrace
    simp at htrace
  rw [H0_eq_log2_rank_of_ne_zero hρ]
  exact EReal.coe_le_coe_iff.mpr
    (EntropySpread.log2_rank_le_neg_log2_opNorm_add_one
      ρ.pos htrace hlower hupper hspec)

end SubnormalizedState

namespace State

/-- Normalized-state form of the entropy-spread bound, using the existing
`SubnormalizedState.H0` on the canonical embedding. -/
theorem toSubnormalized_H0_le_neg_log2_opNorm_add_one_of_spread
    (ρ : State a) {lower upper : ℝ} (hlower : 0 < lower)
    (hupper : upper ≤ 2 * lower)
    (hspec : ∀ i, ρ.pos.isHermitian.eigenvalues i ≠ 0 →
      lower < ρ.pos.isHermitian.eigenvalues i ∧
        ρ.pos.isHermitian.eigenvalues i ≤ upper) :
    ρ.toSubnormalized.H0 ≤ ((-log2 ‖ρ.matrix‖ + 1 : ℝ) : EReal) := by
  exact SubnormalizedState.H0_le_neg_log2_opNorm_add_one_of_spread
    ρ.toSubnormalized (by simpa using ρ.trace_re_eq_one) hlower hupper hspec

/-- Left-marginal form of the normalized-state entropy-spread bound. -/
theorem marginalA_toSubnormalized_H0_le_neg_log2_opNorm_add_one_of_spread
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) {lower upper : ℝ} (hlower : 0 < lower)
    (hupper : upper ≤ 2 * lower)
    (hspec : ∀ i, ρ.marginalA.pos.isHermitian.eigenvalues i ≠ 0 →
      lower < ρ.marginalA.pos.isHermitian.eigenvalues i ∧
        ρ.marginalA.pos.isHermitian.eigenvalues i ≤ upper) :
    ρ.marginalA.toSubnormalized.H0 ≤
      ((-log2 ‖ρ.marginalA.matrix‖ + 1 : ℝ) : EReal) := by
  exact toSubnormalized_H0_le_neg_log2_opNorm_add_one_of_spread
    ρ.marginalA hlower hupper hspec

end State

end

end QIT


open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QIT

universe u v

noncomputable section

namespace State

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The unconditional min-entropy of a normalized finite-dimensional state,
`H_min(A)_ρ = -log₂ ‖ρ_A‖∞`. -/
def minEntropy (ρ : State a) : ℝ :=
  -QIT.log2 ‖ρ.matrix‖

/-- The operator norm of a normalized state's density matrix is positive. -/
theorem matrix_opNorm_pos (ρ : State a) : 0 < ‖ρ.matrix‖ :=
  norm_pos_iff.mpr ρ.density_matrix_ne_zero

/-- Fixed-side feasible-exponent shift underlying the source-direction
max-information bound.  A scale `lam` for `D_max(ρ_AB ‖ ρ_A ⊗ σ_B)` yields the
conditional-min feasible exponent `H_min(A) - lam` for the same `σ_B`. -/
theorem conditionalMinEntropyFeasible_of_maxRelativeEntropyFeasible
    (ρ : State (Prod a b)) (σ : State b) (lam : ℝ)
    (h : ρ.toSubnormalized.maxRelativeEntropyFeasible
      ((ρ.toSubnormalized.marginalA.prod σ.toSubnormalized).matrix) lam) :
    ConditionalMinEntropyFeasible (a := a) ρ σ (ρ.marginalA.minEntropy - lam) := by
  have hnormpos : 0 < ‖ρ.marginalA.matrix‖ := ρ.marginalA.matrix_opNorm_pos
  have hrpow : Real.rpow 2 (-(ρ.marginalA.minEntropy - lam)) =
      Real.rpow 2 lam * ‖ρ.marginalA.matrix‖ := by
    rw [show -(ρ.marginalA.minEntropy - lam) =
        lam + QIT.log2 ‖ρ.marginalA.matrix‖ by
      simp only [minEntropy]
      ring]
    change (2 : ℝ) ^ (lam + QIT.log2 ‖ρ.marginalA.matrix‖) = _
    have hlog : (2 : ℝ) ^ QIT.log2 ‖ρ.marginalA.matrix‖ = ‖ρ.marginalA.matrix‖ :=
      QIT.rpow_two_log2_pos hnormpos
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), hlog, Real.rpow_eq_pow]
  change ρ.matrix ≤ (Real.rpow 2 lam : ℂ) •
    Matrix.kronecker ρ.marginalA.matrix σ.matrix at h
  rw [ConditionalMinEntropyFeasible, hrpow]
  have hmarg : ρ.marginalA.matrix ≤ (‖ρ.marginalA.matrix‖ : ℂ) • (1 : CMatrix a) :=
    cMatrix_le_norm_smul_one _ ρ.marginalA.pos
  have hkron : Matrix.kronecker ρ.marginalA.matrix σ.matrix ≤
      Matrix.kronecker ((‖ρ.marginalA.matrix‖ : ℂ) • (1 : CMatrix a)) σ.matrix :=
    kronecker_mono_left hmarg σ.pos
  have hscaled := cMatrix_ofReal_smul_le_smul
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) lam) hkron
  calc
    ρ.matrix ≤ (Real.rpow 2 lam : ℂ) •
        Matrix.kronecker ρ.marginalA.matrix σ.matrix := h
    _ ≤ (Real.rpow 2 lam : ℂ) •
        Matrix.kronecker ((‖ρ.marginalA.matrix‖ : ℂ) • (1 : CMatrix a)) σ.matrix := hscaled
    _ = ((Real.rpow 2 lam * ‖ρ.marginalA.matrix‖ : ℝ) : ℂ) •
        State.identityTensorStateMatrix (a := a) σ := by
      change (Real.rpow 2 lam : ℂ) •
          Matrix.kronecker ((‖ρ.marginalA.matrix‖ : ℂ) • (1 : CMatrix a)) σ.matrix =
        ((Real.rpow 2 lam * ‖ρ.marginalA.matrix‖ : ℝ) : ℂ) •
          Matrix.kronecker (1 : CMatrix a) σ.matrix
      simp only [Matrix.kronecker]
      rw [Matrix.smul_kronecker, smul_smul, ← Complex.ofReal_mul]

/-- For each fixed normalized side state, the min-entropy difference is a lower
bound for the corresponding max-information candidate. -/
theorem minEntropy_sub_conditionalMinEntropy_le_maxInformationCandidateE
    (ρ : State (Prod a b)) (σ : State b) :
    ((ρ.marginalA.minEntropy - ρ.conditionalMinEntropy : ℝ) : EReal) ≤
      ρ.toSubnormalized.maxInformationCandidateE σ := by
  change ((ρ.marginalA.minEntropy - ρ.conditionalMinEntropy : ℝ) : EReal) ≤
    ρ.toSubnormalized.maxRelativeEntropyE
      ((ρ.toSubnormalized.marginalA.prod σ.toSubnormalized).matrix)
  apply SubnormalizedState.le_maxRelativeEntropyE
  intro lam hlam
  have hfeas := conditionalMinEntropyFeasible_of_maxRelativeEntropyFeasible ρ σ lam hlam
  have hmem : ρ.marginalA.minEntropy - lam ∈
      ρ.conditionalMinEntropyFeasibleExponentValueSet (a := a) := ⟨σ, hfeas⟩
  have hle : ρ.marginalA.minEntropy - lam ≤ ρ.conditionalMinEntropy := by
    rw [State.conditionalMinEntropy_eq]
    exact le_csSup (ρ.conditionalMinEntropyFeasibleExponentValueSet_bddAbove (a := a)) hmem
  exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- Source-direction lower bound for max-information, obtained by taking the
supremum of the fixed-side candidate bounds without optimizer attainment. -/
theorem minEntropy_sub_conditionalMinEntropy_le_maxInformationE
    (ρ : State (Prod a b)) :
    (ρ.marginalA.minEntropy : EReal) - (ρ.conditionalMinEntropy : EReal) ≤
      ρ.toSubnormalized.maxInformationE := by
  let : Nonempty b := ⟨(Classical.choice ρ.nonempty).2⟩
  rw [← EReal.coe_sub]
  apply SubnormalizedState.le_maxInformationE
  intro σ
  exact minEntropy_sub_conditionalMinEntropy_le_maxInformationCandidateE ρ σ

end State

end

end QIT


open scoped ComplexOrder MatrixOrder

open Matrix

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- The amplitude obtained by retaining the image of `K` and dividing by the
square root of the normalizer `Z`. -/
def projectedNormalizedAmplitude (K : CMatrix a) (ψ : a → ℂ) (Z : ℝ) : a → ℂ :=
  (((Real.sqrt Z)⁻¹ : ℝ) : ℂ) • K.mulVec ψ

omit [DecidableEq a] in
private theorem rankOneMatrix_ofReal_smul_trace_re (c : ℝ) (v : a → ℂ) :
    (rankOneMatrix ((c : ℂ) • v)).trace.re =
      c ^ 2 * (rankOneMatrix v).trace.re := by
  simp [rankOneMatrix_trace, dotProduct, Finset.mul_sum, mul_assoc,
    mul_left_comm, mul_comm, Complex.mul_re]
  ring_nf

omit [Fintype a] [DecidableEq a] in
private theorem rankOneMatrix_eq_zero_iff_aux (v : a → ℂ) :
    rankOneMatrix v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hdiag := congrFun (congrFun h i) i
    simp [rankOneMatrix_apply] at hdiag
    exact hdiag
  · intro h
    ext i j
    simp [rankOneMatrix_apply, h]

omit [DecidableEq a] in
/-- The trace of the normalized retained rank-one matrix is `U / Z`. -/
theorem projectedNormalizedAmplitude_trace_re
    (ψ : a → ℂ) (K : CMatrix a) {U Z : ℝ}
    (hU : (rankOneMatrix (K.mulVec ψ)).trace.re = U) (hZ : 0 < Z) :
    (rankOneMatrix (projectedNormalizedAmplitude K ψ Z)).trace.re = U / Z := by
  rw [projectedNormalizedAmplitude, rankOneMatrix_ofReal_smul_trace_re, hU,
    inv_pow, Real.sq_sqrt hZ.le]
  ring

private theorem generalizedFidelity_ofStateScale_aux
    (rho sigma : State a) {t u : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (SubnormalizedState.ofStateScale rho t ht0 ht1).generalizedFidelity
        (SubnormalizedState.ofStateScale sigma u hu0 hu1) =
      (Real.sqrt (t * u) * Real.sqrt (rho.squaredFidelity sigma) +
        Real.sqrt ((1 - t) * (1 - u))) ^ 2 := by
  rw [SubnormalizedState.generalizedFidelity_eq]
  rw [SubnormalizedState.ofStateScale_matrix,
    SubnormalizedState.ofStateScale_matrix]
  have hρ : rho.matrix.trace.re = 1 := by
    rw [rho.trace_eq_one]
    norm_num
  have hσ : sigma.matrix.trace.re = 1 := by
    rw [sigma.trace_eq_one]
    norm_num
  have hsqrtρ :
      psdSqrt (t • rho.matrix) = ((Real.sqrt t : ℝ) : ℂ) • rho.sqrtMatrix := by
    simpa [State.sqrtMatrix] using
      (psdSqrt_real_smul (M := rho.matrix) ht0 rho.pos)
  have hsqrtσ :
      psdSqrt (u • sigma.matrix) = ((Real.sqrt u : ℝ) : ℂ) • sigma.sqrtMatrix := by
    simpa [State.sqrtMatrix] using
      (psdSqrt_real_smul (M := sigma.matrix) hu0 sigma.pos)
  have hproduct :
      psdSqrt (t • rho.matrix) * psdSqrt (u • sigma.matrix) =
        (((Real.sqrt t * Real.sqrt u : ℝ) : ℂ) •
          (rho.sqrtMatrix * sigma.sqrtMatrix)) := by
    rw [hsqrtρ, hsqrtσ]
    ext i j
    simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc, mul_left_comm]
  have htrho : (trace (t • rho.matrix)).re = t := by
    simp [hρ]
  have htsigma : (trace (u • sigma.matrix)).re = u := by
    simp [hσ]
  have hnorm : traceNorm (rho.sqrtMatrix * sigma.sqrtMatrix) =
      Real.sqrt (rho.squaredFidelity sigma) := by
    rw [State.squaredFidelity_eq_traceNorm_sqrtMatrix_mul_sqrtMatrix_sq]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (traceNorm_nonneg _)]
  rw [hproduct, traceNorm_real_smul_eq
    (mul_nonneg (Real.sqrt_nonneg t) (Real.sqrt_nonneg u)), htrho, htsigma,
    hnorm]
  have htu : 0 ≤ t * u := mul_nonneg ht0 hu0
  have hmissing : 0 ≤ (1 - t) * (1 - u) :=
    mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hu1)
  have hsq_t : (Real.sqrt t * Real.sqrt u) ^ 2 = t * u := by
    rw [mul_pow, Real.sq_sqrt ht0, Real.sq_sqrt hu0]
  have hsq_missing : (Real.sqrt (1 - t) * Real.sqrt (1 - u)) ^ 2 =
      (1 - t) * (1 - u) := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht1),
      Real.sq_sqrt (sub_nonneg.mpr hu1)]
  rw [Real.sqrt_mul ht0, Real.sqrt_mul (sub_nonneg.mpr ht1)]

private theorem generalizedFidelity_zero_matrix_right
    (ρ τ : SubnormalizedState a) (hτ : τ.matrix = 0) :
    ρ.generalizedFidelity τ = 1 - ρ.matrix.trace.re := by
  have hτzero : τ.matrix.trace.re = 0 := by
    rw [hτ]
    simp
  rw [SubnormalizedState.generalizedFidelity_eq, hτzero, hτ]
  simp
  exact Real.sq_sqrt (sub_nonneg.mpr ρ.trace_le_one)

private theorem ofStateScale_normalize_matrix_eq
    (v : a → ℂ) {t : ℝ} (ht : (rankOneMatrix v).trace.re = t)
    (htpos : 0 < t) (ht1 : t ≤ 1) :
    (SubnormalizedState.ofStateScale
      (PureVector.normalize v (by rwa [ht])).state t htpos.le ht1).matrix =
        rankOneMatrix v := by
  rw [SubnormalizedState.ofStateScale_matrix, PureVector.normalize_state_matrix, ht]
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, rankOneMatrix_apply]
  have htne : t ≠ 0 := ne_of_gt htpos
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast htne
  change (t : ℂ) * (((t⁻¹ : ℝ) : ℂ) * (v i * star (v j))) = v i * star (v j)
  rw [← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ htne, Complex.ofReal_one, one_mul]

omit [DecidableEq a] in
private theorem projected_overlap
    (ψ : a → ℂ) (K : CMatrix a) (hK : K.IsHermitian) (hKK : K * K = K) :
    star ψ ⬝ᵥ K.mulVec ψ = (rankOneMatrix (K.mulVec ψ)).trace := by
  have h := hermitian_mulVec_dotProduct K hK ψ (K.mulVec ψ)
  rw [Matrix.mulVec_mulVec, hKK] at h
  rw [← h, rankOneMatrix_trace, dotProduct_comm]
  rfl

private theorem projected_mass_le
    (ψ : a → ℂ) (K : CMatrix a) (hK : K.IsHermitian) (hKK : K * K = K) :
    (rankOneMatrix (K.mulVec ψ)).trace.re ≤ (rankOneMatrix ψ).trace.re := by
  let v : a → ℂ := K.mulVec ψ
  let w : a → ℂ := (1 - K).mulVec ψ
  have hdecomp : v + w = ψ := by
    dsimp [v, w]
    rw [← Matrix.add_mulVec]
    simp
  have hcompl : K * (1 - K) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hKK, sub_self]
  have hort : star v ⬝ᵥ w = 0 := by
    calc
      star v ⬝ᵥ w = star ψ ⬝ᵥ K.mulVec w := by
        exact hermitian_mulVec_dotProduct K hK ψ w
      _ = star ψ ⬝ᵥ (K * (1 - K)).mulVec ψ := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hcompl]; simp
  have htrace := rankOneMatrix_trace_add_of_orthogonal v w hort
  rw [hdecomp] at htrace
  have hre := congrArg Complex.re htrace
  have hw0 : 0 ≤ (rankOneMatrix w).trace.re :=
    (Matrix.PosSemidef.trace_nonneg (rankOneMatrix_pos w)).1
  change (rankOneMatrix ψ).trace.re =
    (rankOneMatrix v).trace.re + (rankOneMatrix w).trace.re at hre
  dsimp [v] at hre ⊢
  linarith

/-- Exact generalized fidelity after deleting the spectral tail selected by an
orthogonal projector. The source and truncated states may both be
subnormalized; in particular, the trace-defect term is retained. -/
theorem generalizedFidelity_projectedNormalizedAmplitude
    (ρ τ : SubnormalizedState a) (ψ : a → ℂ) (K : CMatrix a)
    (hK : K.IsHermitian) (hKK : K * K = K) {t U p Z : ℝ}
    (hρ : ρ.matrix = rankOneMatrix ψ)
    (hτ : τ.matrix = rankOneMatrix (projectedNormalizedAmplitude K ψ Z))
    (ht : (rankOneMatrix ψ).trace.re = t)
    (hU : (rankOneMatrix (K.mulVec ψ)).trace.re = U)
    (hp : p = t - U) (hZ : Z = 1 - p) (hZpos : 0 < Z) :
    ρ.generalizedFidelity τ = Z := by
  have ht0 : 0 ≤ t := by
    rw [← ht]
    exact (Matrix.PosSemidef.trace_nonneg (rankOneMatrix_pos ψ)).1
  have ht1 : t ≤ 1 := by
    rw [← ht, ← hρ]
    exact ρ.trace_le_one
  have hU0 : 0 ≤ U := by
    rw [← hU]
    exact (Matrix.PosSemidef.trace_nonneg (rankOneMatrix_pos (K.mulVec ψ))).1
  have hUcomplex : (rankOneMatrix (K.mulVec ψ)).trace = (U : ℂ) := by
    apply Complex.ext
    · exact hU
    · exact (Matrix.PosSemidef.trace_nonneg
        (rankOneMatrix_pos (K.mulVec ψ))).2.symm
  have hUle : U ≤ t := by
    rw [← ht, ← hU]
    exact projected_mass_le ψ K hK hKK
  have hwtrace :
      (rankOneMatrix (projectedNormalizedAmplitude K ψ Z)).trace.re = U / Z :=
    projectedNormalizedAmplitude_trace_re ψ K hU hZpos
  have hs0 : 0 ≤ U / Z := div_nonneg hU0 hZpos.le
  have hs1 : U / Z ≤ 1 := by
    rw [← hwtrace, ← hτ]
    exact τ.trace_le_one
  by_cases hUzero : U = 0
  · have hvtrace : (rankOneMatrix (K.mulVec ψ)).trace = 0 := by
      apply Complex.ext
      · rw [hU, hUzero]
        rfl
      · exact (Matrix.PosSemidef.trace_nonneg
          (rankOneMatrix_pos (K.mulVec ψ))).2.symm
    have hvzero : K.mulVec ψ = 0 :=
      (rankOneMatrix_eq_zero_iff_aux (K.mulVec ψ)).mp
        ((Matrix.PosSemidef.trace_eq_zero_iff
          (rankOneMatrix_pos (K.mulVec ψ))).mp hvtrace)
    have hτmatzero : τ.matrix = 0 := by
      rw [hτ, projectedNormalizedAmplitude, hvzero]
      simp [rankOneMatrix]
    rw [generalizedFidelity_zero_matrix_right ρ τ hτmatzero]
    have hρtrace : ρ.matrix.trace.re = t := by rw [hρ, ht]
    rw [hρtrace, hZ, hp, hUzero]
    ring
  · have hUpos : 0 < U := lt_of_le_of_ne hU0 (Ne.symm hUzero)
    have htpos : 0 < t := lt_of_lt_of_le hUpos hUle
    have hspos : 0 < U / Z := div_pos hUpos hZpos
    let Ψ : PureVector a := PureVector.normalize ψ (by rwa [ht])
    let w : a → ℂ := projectedNormalizedAmplitude K ψ Z
    let Φ : PureVector a := PureVector.normalize w (by rwa [show
      (rankOneMatrix w).trace.re = U / Z from hwtrace])
    have hρscale :
        ρ = SubnormalizedState.ofStateScale Ψ.state t ht0 ht1 := by
      apply SubnormalizedState.ext
      rw [hρ]
      exact (ofStateScale_normalize_matrix_eq ψ ht htpos ht1).symm
    have hτscale :
        τ = SubnormalizedState.ofStateScale Φ.state (U / Z) hs0 hs1 := by
      apply SubnormalizedState.ext
      rw [hτ]
      exact (ofStateScale_normalize_matrix_eq w hwtrace hspos hs1).symm
    have hoverlap :
        star Ψ.amp ⬝ᵥ w =
          ((U / (Real.sqrt t * Real.sqrt Z) : ℝ) : ℂ) := by
      dsimp [Ψ, w, projectedNormalizedAmplitude, PureVector.normalize]
      rw [ht]
      change star (((((Real.sqrt t)⁻¹ : ℝ) : ℂ) • ψ)) ⬝ᵥ
        (((((Real.sqrt Z)⁻¹ : ℝ) : ℂ) • K.mulVec ψ)) = _
      rw [star_smul, smul_dotProduct, dotProduct_smul,
        projected_overlap ψ K hK hKK, hUcomplex]
      simp [div_eq_mul_inv, smul_eq_mul, mul_left_comm, mul_comm]
    have hFraw := PureVector.squaredFidelity_normalize_of_real
      Ψ w (by rwa [show (rankOneMatrix w).trace.re = U / Z from hwtrace])
      (U / (Real.sqrt t * Real.sqrt Z)) hoverlap
    have hF : Ψ.state.squaredFidelity Φ.state = U / t := by
      rw [hFraw, hwtrace]
      have htne : t ≠ 0 := ne_of_gt htpos
      have hUne : U ≠ 0 := ne_of_gt hUpos
      have hZne : Z ≠ 0 := ne_of_gt hZpos
      have hrtne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr htpos)
      have hrZne : Real.sqrt Z ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hZpos)
      field_simp [htne, hUne, hZne, hrtne, hrZne]
      nlinarith [Real.sq_sqrt ht0, Real.sq_sqrt hZpos.le]
    rw [hρscale, hτscale, generalizedFidelity_ofStateScale_aux, hF]
    have hZne : Z ≠ 0 := ne_of_gt hZpos
    have hrtne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr htpos)
    have hrZne : Real.sqrt Z ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hZpos)
    have hA : Real.sqrt (t * (U / Z)) * Real.sqrt (U / t) = U / Real.sqrt Z := by
      rw [Real.sqrt_mul ht0, Real.sqrt_div hU0, Real.sqrt_div hU0]
      field_simp [hrtne, hrZne]
      nlinarith [Real.sq_sqrt hU0]
    have hdefect : 1 - U / Z = (1 - t) / Z := by
      have hnumdef : Z - U = 1 - t := by
        rw [hZ, hp]
        ring
      calc
        1 - U / Z = (Z - U) / Z := by
          field_simp [hZne]
        _ = (1 - t) / Z := by rw [hnumdef]
    have hB : Real.sqrt ((1 - t) * (1 - U / Z)) =
        (1 - t) / Real.sqrt Z := by
      rw [Real.sqrt_mul (sub_nonneg.mpr ht1), hdefect,
        Real.sqrt_div (sub_nonneg.mpr ht1)]
      field_simp [hrZne]
      nlinarith [Real.sq_sqrt (sub_nonneg.mpr ht1)]
    rw [hA, hB, ← add_div]
    have hnum : U + (1 - t) = Z := by
      rw [hZ, hp]
      ring
    rw [hnum]
    have hZsqrt : Z / Real.sqrt Z = Real.sqrt Z := by
      apply (div_eq_iff hrZne).2
      nlinarith [Real.sq_sqrt hZpos.le]
    rw [hZsqrt, Real.sq_sqrt hZpos.le]

/-- The purified distance after deleting the projected spectral tail is exactly
`sqrt p`, where `p` is the discarded mass. -/
theorem purifiedDistance_projectedNormalizedAmplitude
    (ρ τ : SubnormalizedState a) (ψ : a → ℂ) (K : CMatrix a)
    (hK : K.IsHermitian) (hKK : K * K = K) {t U p Z : ℝ}
    (hρ : ρ.matrix = rankOneMatrix ψ)
    (hτ : τ.matrix = rankOneMatrix (projectedNormalizedAmplitude K ψ Z))
    (ht : (rankOneMatrix ψ).trace.re = t)
    (hU : (rankOneMatrix (K.mulVec ψ)).trace.re = U)
    (hp : p = t - U) (hZ : Z = 1 - p) (hZpos : 0 < Z) :
    ρ.purifiedDistance τ = Real.sqrt p := by
  rw [SubnormalizedState.purifiedDistance_eq,
    generalizedFidelity_projectedNormalizedAmplitude ρ τ ψ K hK hKK hρ hτ ht hU
      hp hZ hZpos]
  congr 1
  rw [hZ]
  ring

end

end QIT


namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

attribute [local instance] Classical.propDecidable

namespace SpectralBinning

/-- The final dyadic outcome, which collects the discarded eigenvalues. -/
def dyadicTailOutcome (d : ℕ) : Fin (spectralBinCount d + 1) :=
  ⟨spectralBinCount d, Nat.lt_succ_self _⟩


/-- For `d ≥ 2`, the computed final outcome selects exactly the eigenvalues at
or below the inverse-square threshold. -/
theorem dyadicOutcome_eq_tail_iff {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} :
    dyadicOutcome d lam = dyadicTailOutcome d ↔ lam ≤ dyadicThreshold d := by
  constructor
  · intro h
    by_cases hcut : lam ≤ dyadicThreshold d
    · exact hcut
    · rw [dyadicOutcome_retained d hcut] at h
      have hval := congrArg Fin.val h
      change min (Nat.floor (-log2 lam)) (spectralBinCount d - 1) =
        spectralBinCount d at hval
      have hmin : min (Nat.floor (-log2 lam)) (spectralBinCount d - 1) ≤
          spectralBinCount d - 1 := min_le_right _ _
      have hcount := two_le_spectralBinCount hd
      omega
  · exact dyadicOutcome_tail d

/-- The dyadic spectral PVM of a Hermitian matrix. -/
def dyadicPVM (H : CMatrix a) (hH : H.IsHermitian) :
    ProjectiveMeasurement (Fin (spectralBinCount (Fintype.card a) + 1)) a :=
  ProjectiveMeasurement.ofSpectralPredicates H hH
    (fun outcome i => dyadicBinPredicate (Fintype.card a) outcome (hH.eigenvalues i))
    (fun i => dyadicBinPredicate_unique (Fintype.card a) (hH.eigenvalues i))

@[simp]
theorem dyadicPVM_effects (H : CMatrix a) (hH : H.IsHermitian)
    (outcome : Fin (spectralBinCount (Fintype.card a) + 1)) :
    (dyadicPVM H hH).effects outcome =
      spectralPredicateProjector H hH
        (fun i => dyadicBinPredicate (Fintype.card a) outcome (hH.eigenvalues i)) :=
  rfl

/-- The projector onto the final, discarded dyadic spectral outcome. -/
def dyadicTailProjector (H : CMatrix a) (hH : H.IsHermitian) : CMatrix a :=
  (dyadicPVM H hH).effects (dyadicTailOutcome (Fintype.card a))

/-- The real trace against the discarded spectral projector. -/
def dyadicDiscardedMass (H : CMatrix a) (hH : H.IsHermitian) : ℝ :=
  ((H * dyadicTailProjector H hH).trace).re

/-- Discarded mass is the sum of the actual eigenvalues selected by the final
computed dyadic outcome. -/
theorem dyadicDiscardedMass_eq_sum (H : CMatrix a) (hH : H.IsHermitian) :
    dyadicDiscardedMass H hH =
      ∑ i, if dyadicTailOutcome (Fintype.card a) =
          dyadicOutcome (Fintype.card a) (hH.eigenvalues i)
        then hH.eigenvalues i else 0 := by
  classical
  rw [dyadicDiscardedMass, dyadicTailProjector, dyadicPVM_effects,
    spectralPredicateProjector_trace_mul_re]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : dyadicTailOutcome (Fintype.card a) =
      dyadicOutcome (Fintype.card a) (hH.eigenvalues i)
  · simp [dyadicBinPredicate, hi]
  · simp [dyadicBinPredicate, hi]

/-- Discarded mass is nonnegative for a positive semidefinite matrix. -/
theorem dyadicDiscardedMass_nonneg {H : CMatrix a} (hH : H.PosSemidef) :
    0 ≤ dyadicDiscardedMass H hH.isHermitian := by
  classical
  rw [dyadicDiscardedMass_eq_sum]
  apply Finset.sum_nonneg
  intro i _
  by_cases hi : dyadicTailOutcome (Fintype.card a) =
      dyadicOutcome (Fintype.card a) (hH.isHermitian.eigenvalues i)
  · simp only [hi, ite_true]
    exact hH.eigenvalues_nonneg i
  · simp [hi]

/-- Each eigenvalue selected by the final dyadic outcome is at most `d⁻²`. -/
theorem eigenvalue_le_dimension_rpow_neg_two_of_dyadicTail
    {H : CMatrix a} (hH : H.IsHermitian)
    (hd : 2 ≤ Fintype.card a) {i : a}
    (hi : dyadicTailOutcome (Fintype.card a) =
      dyadicOutcome (Fintype.card a) (hH.eigenvalues i)) :
    hH.eigenvalues i ≤ (Fintype.card a : ℝ) ^ (-2 : ℝ) := by
  rw [← dyadicThreshold_eq_rpow (by omega : 0 < Fintype.card a)]
  exact (dyadicOutcome_eq_tail_iff hd).mp hi.symm

/-- The discarded small-eigenvalue mass is at most `d⁻¹`.  No trace
normalization or nonzero-trace assumption is required. -/
theorem dyadicDiscardedMass_le_dimension_rpow_neg_one
    {H : CMatrix a} (hH : H.PosSemidef) (hd : 2 ≤ Fintype.card a) :
    dyadicDiscardedMass H hH.isHermitian ≤
      (Fintype.card a : ℝ) ^ (-1 : ℝ) := by
  classical
  have hdpos : (0 : ℝ) < (Fintype.card a : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card a)
  rw [dyadicDiscardedMass_eq_sum]
  calc
    (∑ i, if dyadicTailOutcome (Fintype.card a) =
          dyadicOutcome (Fintype.card a) (hH.isHermitian.eigenvalues i)
        then hH.isHermitian.eigenvalues i else 0) ≤
        ∑ _i : a, (Fintype.card a : ℝ) ^ (-2 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : dyadicTailOutcome (Fintype.card a) =
          dyadicOutcome (Fintype.card a) (hH.isHermitian.eigenvalues i)
      · simp only [hi, ite_true]
        exact eigenvalue_le_dimension_rpow_neg_two_of_dyadicTail hH.isHermitian hd hi
      · simp only [hi, ite_false]
        exact Real.rpow_nonneg hdpos.le _
    _ = (Fintype.card a : ℝ) * (Fintype.card a : ℝ) ^ (-2 : ℝ) := by
      simp
    _ = (Fintype.card a : ℝ) ^ (-1 : ℝ) := by
      calc
        (Fintype.card a : ℝ) * (Fintype.card a : ℝ) ^ (-2 : ℝ) =
            (Fintype.card a : ℝ) ^ (1 : ℝ) *
              (Fintype.card a : ℝ) ^ (-2 : ℝ) := by rw [Real.rpow_one]
        _ = (Fintype.card a : ℝ) ^ ((1 : ℝ) + (-2 : ℝ)) :=
          (Real.rpow_add hdpos _ _).symm
        _ = (Fintype.card a : ℝ) ^ (-1 : ℝ) := by norm_num

/-- The square root of discarded mass is at most `d^(-1/2)`. -/
theorem sqrt_dyadicDiscardedMass_le_dimension_rpow_neg_half
    {H : CMatrix a} (hH : H.PosSemidef) (hd : 2 ≤ Fintype.card a) :
    Real.sqrt (dyadicDiscardedMass H hH.isHermitian) ≤
      (Fintype.card a : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hdnonneg : (0 : ℝ) ≤ (Fintype.card a : ℝ) := Nat.cast_nonneg _
  calc
    Real.sqrt (dyadicDiscardedMass H hH.isHermitian) ≤
        Real.sqrt ((Fintype.card a : ℝ) ^ (-1 : ℝ)) :=
      Real.sqrt_le_sqrt (dyadicDiscardedMass_le_dimension_rpow_neg_one hH hd)
    _ = (Fintype.card a : ℝ) ^ (-(1 / 2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hdnonneg]
      congr 1
      ring

/-- The mass bound for a subnormalized state, including its actual weight. -/
theorem subnormalized_discardedMass_le (ρ : SubnormalizedState a)
    (hd : 2 ≤ Fintype.card a) :
    dyadicDiscardedMass ρ.matrix ρ.pos.isHermitian ≤
      (Fintype.card a : ℝ) ^ (-1 : ℝ) :=
  dyadicDiscardedMass_le_dimension_rpow_neg_one ρ.pos hd

/-- The discarded mass of the first marginal of a subnormalized bipartite
state is at most the inverse dimension. -/
theorem marginalA_discardedMass_le {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : SubnormalizedState (Prod a b)) (hd : 2 ≤ Fintype.card a) :
    dyadicDiscardedMass ρ.marginalA.matrix ρ.marginalA.pos.isHermitian ≤
      (Fintype.card a : ℝ) ^ (-1 : ℝ) :=
  subnormalized_discardedMass_le ρ.marginalA hd

/-- The discarded mass of the second marginal of a subnormalized bipartite
state is at most the inverse dimension. -/
theorem marginalB_discardedMass_le {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : SubnormalizedState (Prod a b)) (hd : 2 ≤ Fintype.card b) :
    dyadicDiscardedMass ρ.marginalB.matrix ρ.marginalB.pos.isHermitian ≤
      (Fintype.card b : ℝ) ^ (-1 : ℝ) :=
  subnormalized_discardedMass_le ρ.marginalB hd


end SpectralBinning

end

end QIT



open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section

namespace ProjectiveMeasurement

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

omit [DecidableEq a] in
/-- Compressing a joint matrix by `E ⊗ I` and `F ⊗ I` is entrywise the
compression of each fixed reference slice by `E` and `F`. -/
theorem kronecker_one_compression_apply
    (E F : CMatrix a) (X : CMatrix (Prod a b)) (x z : a) (r s : b) :
    (Matrix.kronecker E (1 : CMatrix b) * X *
      Matrix.kronecker F (1 : CMatrix b)) (x, r) (z, s) =
      (E * Matrix.of (fun x z : a => X (x, r) (z, s)) * F) x z := by
  classical
  simp [Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, ite_mul,
    Finset.sum_mul, mul_assoc]

variable {y : Type w} [Fintype y] [DecidableEq y]

/-- The computed flagged state has the weighted joint branch in each diagonal
label block and zero in every cross-label block.  `weight_smul_jointBranch`
also covers the zero-weight blocks. -/
theorem jointFlaggedState_matrix_apply
    (P : ProjectiveMeasurement y a) (ρ : SubnormalizedState (Prod a b))
    (x z : a) (r s : b) (i j : y) :
    (P.jointFlaggedState ρ).matrix ((x, i), r) ((z, j), s) =
      if i = j then P.jointBranchMatrix ρ i (x, r) (z, s) else 0 := by
  classical
  change (Classical.blockDiagonal
    (fun k => (P.jointBranchWeight ρ k : ℂ) • (P.jointBranch ρ k).matrix))
      (i, (x, r)) (j, (z, s)) = _
  have hblocks :
      (fun k => (P.jointBranchWeight ρ k : ℂ) • (P.jointBranch ρ k).matrix) =
        (fun k => P.jointBranchMatrix ρ k) := by
    funext k
    exact P.weight_smul_jointBranch ρ k
  rw [hblocks]
  by_cases hij : i = j
  · subst j
    simpa [Classical.block] using congrFun (congrFun
      (Classical.blockDiagonal_block_self
        (fun k => P.jointBranchMatrix ρ k) i) (x, r)) (z, s)
  · simp only [hij, ite_false]
    simpa [Classical.block] using congrFun (congrFun
      (Classical.blockDiagonal_block_ne
        (fun k => P.jointBranchMatrix ρ k) hij) (x, r)) (z, s)

/-- The destructive flagged pinching channel has the same diagonal compressions
and vanishing cross-label blocks as `jointFlaggedState`. -/
theorem applyChannel_flaggedPinchingChannel_prod_id_matrix_apply
    (P : ProjectiveMeasurement y a) (ρ : SubnormalizedState (Prod a b))
    (x z : a) (r s : b) (i j : y) :
    (ρ.applyChannel
      (P.flaggedPinchingChannel.prod (Channel.idChannel b))).matrix
        ((x, i), r) ((z, j), s) =
      if i = j then P.jointBranchMatrix ρ i (x, r) (z, s) else 0 := by
  change MatrixMap.kron P.flaggedPinchingChannel.map
    (Channel.idChannel b).map ρ.matrix ((x, i), r) ((z, j), s) = _
  rw [MatrixMap.kron_idChannel_apply_slice]
  dsimp only
  refine (P.flaggedPinchingChannel_map_apply
    (Matrix.of (fun x' z' : a => ρ.matrix (x', r) (z', s))) x z i j).trans ?_
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    exact (kronecker_one_compression_apply
      (P.effects i) (P.effects i) ρ.matrix x z r s).symm
  · simp only [hij, ite_false]

/-- The computed flagged state and the destructive flagged-channel output have
exactly the same density matrix. -/
theorem jointFlaggedState_matrix_eq_applyChannel
    (P : ProjectiveMeasurement y a) (ρ : SubnormalizedState (Prod a b)) :
    (P.jointFlaggedState ρ).matrix =
      (ρ.applyChannel
        (P.flaggedPinchingChannel.prod (Channel.idChannel b))).matrix := by
  ext ⟨⟨x, i⟩, r⟩ ⟨⟨z, j⟩, s⟩
  exact (jointFlaggedState_matrix_apply P ρ x z r s i j).trans
    (applyChannel_flaggedPinchingChannel_prod_id_matrix_apply
      P ρ x z r s i j).symm

/-- The computed flagged state is exactly the output of the destructive flagged
pinching channel tensored with the identity on the reference. -/
theorem jointFlaggedState_eq_applyChannel
    (P : ProjectiveMeasurement y a) (ρ : SubnormalizedState (Prod a b)) :
    P.jointFlaggedState ρ =
      ρ.applyChannel (P.flaggedPinchingChannel.prod (Channel.idChannel b)) := by
  exact SubnormalizedState.ext (jointFlaggedState_matrix_eq_applyChannel P ρ)

/-- Every positive joint projective branch has max-information at most that of
the original state. -/
theorem maxInformationE_jointBranch_le
    [Nonempty b] (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) {i : y}
    (hi : 0 < P.jointBranchWeight ρ i) :
    (P.jointBranch ρ i).maxInformationE ≤ ρ.maxInformationE := by
  calc
    (P.jointBranch ρ i).maxInformationE ≤
        (P.jointFlaggedState ρ).maxInformationE :=
      P.maxInformationE_jointBranch_le_jointFlaggedState ρ hi
    _ = (ρ.applyChannel
        (P.flaggedPinchingChannel.prod (Channel.idChannel b))).maxInformationE :=
      congrArg (fun τ : SubnormalizedState (Prod (Prod a y) b) => τ.maxInformationE)
        (jointFlaggedState_eq_applyChannel P ρ)
    _ ≤ ρ.maxInformationE :=
      SubnormalizedState.maxInformationE_applyChannel_prod_id_le
        ρ P.flaggedPinchingChannel

/-- The extended-real supremum over all positive joint branches is bounded by
the original state's max-information; the empty supremum is bottom. -/
theorem iSup_maxInformationE_jointBranch_le
    [Nonempty b] (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) :
    (⨆ i : {i : y // 0 < P.jointBranchWeight ρ i},
      (P.jointBranch ρ i.1).maxInformationE) ≤ ρ.maxInformationE := by
  refine iSup_le ?_
  rintro ⟨i, hi⟩
  exact maxInformationE_jointBranch_le P ρ hi

end ProjectiveMeasurement

end

end QIT


open scoped ComplexOrder MatrixOrder
open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- The normalized retained rank-one state, including the subnormalized
normalizer `Z = 1 - (t - U)`.  Its subnormalization proof uses only the source
trace bound and the retained-mass identity, not the exact-fidelity theorem. -/
def projectedSubnormalizedState
    (ρ : SubnormalizedState a) (ψ : a → ℂ) (K : CMatrix a)
    {t U p Z : ℝ}
    (hρ : ρ.matrix = rankOneMatrix ψ)
    (ht : (rankOneMatrix ψ).trace.re = t)
    (hU : (rankOneMatrix (K.mulVec ψ)).trace.re = U)
    (hp : p = t - U) (hZ : Z = 1 - p) (hZpos : 0 < Z) :
    SubnormalizedState a where
  matrix := rankOneMatrix (projectedNormalizedAmplitude K ψ Z)
  pos := rankOneMatrix_pos _
  trace_le_one := by
    rw [projectedNormalizedAmplitude_trace_re ψ K hU hZpos]
    apply (div_le_one hZpos).mpr
    have ht1 : t ≤ 1 := by
      rw [← ht, ← hρ]
      exact ρ.trace_le_one
    rw [hZ, hp]
    linarith

@[simp]
theorem projectedSubnormalizedState_matrix
    (ρ : SubnormalizedState a) (ψ : a → ℂ) (K : CMatrix a)
    {t U p Z : ℝ}
    (hρ : ρ.matrix = rankOneMatrix ψ)
    (ht : (rankOneMatrix ψ).trace.re = t)
    (hU : (rankOneMatrix (K.mulVec ψ)).trace.re = U)
    (hp : p = t - U) (hZ : Z = 1 - p) (hZpos : 0 < Z) :
    (projectedSubnormalizedState ρ ψ K hρ ht hU hp hZ hZpos).matrix =
      rankOneMatrix (projectedNormalizedAmplitude K ψ Z) :=
  rfl

/-- Exact generalized fidelity for the packaged retained state. -/
theorem generalizedFidelity_projectedSubnormalizedState
    (ρ : SubnormalizedState a) (ψ : a → ℂ) (K : CMatrix a)
    (hK : K.IsHermitian) (hKK : K * K = K) {t U p Z : ℝ}
    (hρ : ρ.matrix = rankOneMatrix ψ)
    (ht : (rankOneMatrix ψ).trace.re = t)
    (hU : (rankOneMatrix (K.mulVec ψ)).trace.re = U)
    (hp : p = t - U) (hZ : Z = 1 - p) (hZpos : 0 < Z) :
    ρ.generalizedFidelity (projectedSubnormalizedState ρ ψ K hρ ht hU hp hZ hZpos) = Z :=
  generalizedFidelity_projectedNormalizedAmplitude
    ρ (projectedSubnormalizedState ρ ψ K hρ ht hU hp hZ hZpos)
    ψ K hK hKK hρ rfl ht hU hp hZ hZpos

/-- Exact purified distance for the packaged retained state. -/
theorem purifiedDistance_projectedSubnormalizedState
    (ρ : SubnormalizedState a) (ψ : a → ℂ) (K : CMatrix a)
    (hK : K.IsHermitian) (hKK : K * K = K) {t U p Z : ℝ}
    (hρ : ρ.matrix = rankOneMatrix ψ)
    (ht : (rankOneMatrix ψ).trace.re = t)
    (hU : (rankOneMatrix (K.mulVec ψ)).trace.re = U)
    (hp : p = t - U) (hZ : Z = 1 - p) (hZpos : 0 < Z) :
    ρ.purifiedDistance (projectedSubnormalizedState ρ ψ K hρ ht hU hp hZ hZpos) =
      Real.sqrt p :=
  purifiedDistance_projectedNormalizedAmplitude
    ρ (projectedSubnormalizedState ρ ψ K hρ ht hU hp hZ hZpos)
    ψ K hK hKK hρ rfl ht hU hp hZ hZpos

/-- Trace of a projected rank-one kernel as a trace against the projector. -/
theorem trace_rankOne_projected_mulVec
    (ψ : a → ℂ) (K : CMatrix a) (hK : K.IsHermitian) (hKK : K * K = K) :
    (rankOneMatrix (K.mulVec ψ)).trace = (rankOneMatrix ψ * K).trace := by
  rw [rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose, hK.eq]
  calc
    (K * rankOneMatrix ψ * K).trace = (K * (rankOneMatrix ψ * K)).trace :=
      congrArg Matrix.trace (Matrix.mul_assoc K (rankOneMatrix ψ) K)
    _ = (rankOneMatrix ψ * K * K).trace := Matrix.trace_mul_comm _ _
    _ = (rankOneMatrix ψ * (K * K)).trace := by rw [Matrix.mul_assoc]
    _ = (rankOneMatrix ψ * K).trace := by rw [hKK]

namespace SpectralBinning

/-- The projector retaining every dyadic outcome except the final tail. -/
def dyadicRetainedProjector (H : CMatrix a) (hH : H.IsHermitian) : CMatrix a :=
  1 - dyadicTailProjector H hH

/-- The retained dyadic projector is Hermitian. -/
theorem dyadicRetainedProjector_isHermitian
    (H : CMatrix a) (hH : H.IsHermitian) :
    (dyadicRetainedProjector H hH).IsHermitian := by
  have hT : (dyadicTailProjector H hH).IsHermitian :=
    (dyadicPVM H hH).isHermitian _
  simp [dyadicRetainedProjector, Matrix.IsHermitian, hT.eq]

/-- The retained dyadic projector is idempotent. -/
theorem dyadicRetainedProjector_idempotent
    (H : CMatrix a) (hH : H.IsHermitian) :
    dyadicRetainedProjector H hH * dyadicRetainedProjector H hH =
      dyadicRetainedProjector H hH := by
  have hTT : dyadicTailProjector H hH * dyadicTailProjector H hH =
      dyadicTailProjector H hH := (dyadicPVM H hH).idempotent _
  unfold dyadicRetainedProjector
  calc
    (1 - dyadicTailProjector H hH) * (1 - dyadicTailProjector H hH) =
        1 - dyadicTailProjector H hH - dyadicTailProjector H hH +
          dyadicTailProjector H hH * dyadicTailProjector H hH := by
      noncomm_ring
    _ = 1 - dyadicTailProjector H hH := by rw [hTT]; abel

/-- The discarded dyadic projector extended by the identity on a spectator. -/
def jointDyadicTailProjector {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : SubnormalizedState (Prod a b)) : CMatrix (Prod a b) :=
  Matrix.kronecker
    (dyadicTailProjector ρ.marginalA.matrix ρ.marginalA.pos.isHermitian)
    (1 : CMatrix b)

/-- The retained dyadic projector extended by the identity on a spectator. -/
def jointDyadicRetainedProjector {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : SubnormalizedState (Prod a b)) : CMatrix (Prod a b) :=
  Matrix.kronecker
    (dyadicRetainedProjector ρ.marginalA.matrix ρ.marginalA.pos.isHermitian)
    (1 : CMatrix b)

/-- The retained joint dyadic projector is Hermitian. -/
theorem jointDyadicRetainedProjector_isHermitian
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : SubnormalizedState (Prod a b)) :
    (jointDyadicRetainedProjector ρ).IsHermitian := by
  have hR := dyadicRetainedProjector_isHermitian
    ρ.marginalA.matrix ρ.marginalA.pos.isHermitian
  change (Matrix.kronecker
    (dyadicRetainedProjector ρ.marginalA.matrix ρ.marginalA.pos.isHermitian)
    (1 : CMatrix b))ᴴ = Matrix.kronecker
      (dyadicRetainedProjector ρ.marginalA.matrix ρ.marginalA.pos.isHermitian)
      (1 : CMatrix b)
  simp only [Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker, hR.eq, Matrix.conjTranspose_one]

/-- The retained joint dyadic projector is idempotent. -/
theorem jointDyadicRetainedProjector_idempotent
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : SubnormalizedState (Prod a b)) :
    jointDyadicRetainedProjector ρ * jointDyadicRetainedProjector ρ =
      jointDyadicRetainedProjector ρ := by
  simp only [jointDyadicRetainedProjector, Matrix.kronecker]
  rw [← Matrix.mul_kronecker_mul, dyadicRetainedProjector_idempotent]
  simp

/-- The retained and discarded joint projectors are complementary. -/
theorem jointDyadicRetainedProjector_eq_one_sub_tail
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : SubnormalizedState (Prod a b)) :
    jointDyadicRetainedProjector ρ = 1 - jointDyadicTailProjector ρ := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [jointDyadicRetainedProjector, jointDyadicTailProjector,
    dyadicRetainedProjector, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

/-- For a rank-one source on `A' × S`, the source trace minus its retained
mass is exactly the discarded mass of the `A'` marginal.  Here `S` is the
explicitly associated spectator `(A × R)` in the state-splitting source. -/
theorem sub_trace_sub_jointRetainedMass_eq_dyadicDiscardedMass
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ) {t U : ℝ}
    (hρ : ρ.matrix = rankOneMatrix ψ)
    (ht : (rankOneMatrix ψ).trace.re = t)
    (hU : (rankOneMatrix ((jointDyadicRetainedProjector ρ).mulVec ψ)).trace.re = U) :
    t - U = dyadicDiscardedMass ρ.marginalA.matrix ρ.marginalA.pos.isHermitian := by
  have htρ : t = ρ.matrix.trace.re := by rw [hρ, ht]
  have hUρ : U = (ρ.matrix * jointDyadicRetainedProjector ρ).trace.re := by
    calc
      U = (rankOneMatrix ((jointDyadicRetainedProjector ρ).mulVec ψ)).trace.re := hU.symm
      _ = (rankOneMatrix ψ * jointDyadicRetainedProjector ρ).trace.re :=
        congrArg Complex.re (trace_rankOne_projected_mulVec ψ _
          (jointDyadicRetainedProjector_isHermitian ρ)
          (jointDyadicRetainedProjector_idempotent ρ))
      _ = (ρ.matrix * jointDyadicRetainedProjector ρ).trace.re := by rw [← hρ]
  rw [jointDyadicRetainedProjector_eq_one_sub_tail, Matrix.mul_sub,
    Matrix.mul_one, Matrix.trace_sub] at hUρ
  rw [htρ, hUρ]
  change ρ.matrix.trace.re - (ρ.matrix.trace - (ρ.matrix * jointDyadicTailProjector ρ).trace).re =
    ((ρ.marginalA.matrix *
      dyadicTailProjector ρ.marginalA.matrix ρ.marginalA.pos.isHermitian).trace).re
  simp only [SubnormalizedState.marginalA_matrix]
  rw [← trace_mul_kronecker_one_right_eq_partialTraceB]
  change ρ.matrix.trace.re - (ρ.matrix.trace - (ρ.matrix * jointDyadicTailProjector ρ).trace).re =
    (ρ.matrix * jointDyadicTailProjector ρ).trace.re
  simp only [Complex.sub_re]
  ring

/-- The subnormalized dyadic normalizer is strictly positive in dimension at
least two, using `p ≤ d⁻¹ ≤ 1/2`. -/
theorem dyadicNormalizer_pos
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : SubnormalizedState (Prod a b)) (hd : 2 ≤ Fintype.card a) :
    0 < 1 - dyadicDiscardedMass ρ.marginalA.matrix ρ.marginalA.pos.isHermitian := by
  have hp := marginalA_discardedMass_le ρ hd
  have hdR : (2 : ℝ) ≤ (Fintype.card a : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (Fintype.card a : ℝ) := by linarith
  have hrpow : (Fintype.card a : ℝ) ^ (-1 : ℝ) = ((Fintype.card a : ℝ)⁻¹) := by
    rw [Real.rpow_neg hdpos.le, Real.rpow_one]
  have hinv : ((Fintype.card a : ℝ)⁻¹) ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hdpos).mpr
    linarith
  rw [hrpow] at hp
  linarith

/-- The packaged state obtained by retaining all non-tail dyadic outcomes on
the first marginal.  The discarded mass is definitionally the mass appearing
in `Z = 1 - p`; positivity of `Z` is proved from the dimension bound. -/
def dyadicTruncatedState
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ) {t U Z : ℝ}
    (hd : 2 ≤ Fintype.card a)
    (hρ : ρ.matrix = rankOneMatrix ψ)
    (ht : (rankOneMatrix ψ).trace.re = t)
    (hU : (rankOneMatrix ((jointDyadicRetainedProjector ρ).mulVec ψ)).trace.re = U)
    (hZ : Z = 1 - dyadicDiscardedMass ρ.marginalA.matrix ρ.marginalA.pos.isHermitian) :
    SubnormalizedState (Prod a b) :=
  projectedSubnormalizedState ρ ψ (jointDyadicRetainedProjector ρ)
    hρ ht hU
      (sub_trace_sub_jointRetainedMass_eq_dyadicDiscardedMass ρ ψ hρ ht hU).symm hZ
      (by rw [hZ]; exact dyadicNormalizer_pos ρ hd)

@[simp]
theorem dyadicTruncatedState_matrix
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ) {t U Z : ℝ}
    (hd : 2 ≤ Fintype.card a)
    (hρ : ρ.matrix = rankOneMatrix ψ)
    (ht : (rankOneMatrix ψ).trace.re = t)
    (hU : (rankOneMatrix ((jointDyadicRetainedProjector ρ).mulVec ψ)).trace.re = U)
    (hZ : Z = 1 - dyadicDiscardedMass ρ.marginalA.matrix ρ.marginalA.pos.isHermitian) :
    (dyadicTruncatedState ρ ψ hd hρ ht hU hZ).matrix =
      rankOneMatrix (projectedNormalizedAmplitude
        (jointDyadicRetainedProjector ρ) ψ Z) :=
  rfl

/-- Exact generalized fidelity of the dyadic truncation, retaining the explicit
subnormalized `Z` correction. -/
theorem generalizedFidelity_dyadicTruncatedState
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ) {t U Z : ℝ}
    (hd : 2 ≤ Fintype.card a)
    (hρ : ρ.matrix = rankOneMatrix ψ)
    (ht : (rankOneMatrix ψ).trace.re = t)
    (hU : (rankOneMatrix ((jointDyadicRetainedProjector ρ).mulVec ψ)).trace.re = U)
    (hZ : Z = 1 - dyadicDiscardedMass ρ.marginalA.matrix ρ.marginalA.pos.isHermitian) :
    ρ.generalizedFidelity (dyadicTruncatedState ρ ψ hd hρ ht hU hZ) = Z := by
  unfold dyadicTruncatedState
  exact generalizedFidelity_projectedSubnormalizedState ρ ψ _
    (jointDyadicRetainedProjector_isHermitian ρ)
    (jointDyadicRetainedProjector_idempotent ρ)
    hρ ht hU
      (sub_trace_sub_jointRetainedMass_eq_dyadicDiscardedMass ρ ψ hρ ht hU).symm
      hZ _

/-- Exact purified distance of the dyadic truncation is the square root of the
marginal's discarded mass, including when the retained mass `U` is zero. -/
theorem purifiedDistance_dyadicTruncatedState
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ) {t U Z : ℝ}
    (hd : 2 ≤ Fintype.card a)
    (hρ : ρ.matrix = rankOneMatrix ψ)
    (ht : (rankOneMatrix ψ).trace.re = t)
    (hU : (rankOneMatrix ((jointDyadicRetainedProjector ρ).mulVec ψ)).trace.re = U)
    (hZ : Z = 1 - dyadicDiscardedMass ρ.marginalA.matrix ρ.marginalA.pos.isHermitian) :
    ρ.purifiedDistance (dyadicTruncatedState ρ ψ hd hρ ht hU hZ) =
      Real.sqrt (dyadicDiscardedMass ρ.marginalA.matrix ρ.marginalA.pos.isHermitian) := by
  unfold dyadicTruncatedState
  exact purifiedDistance_projectedSubnormalizedState ρ ψ _
    (jointDyadicRetainedProjector_isHermitian ρ)
    (jointDyadicRetainedProjector_idempotent ρ)
    hρ ht hU
      (sub_trace_sub_jointRetainedMass_eq_dyadicDiscardedMass ρ ψ hρ ht hU).symm
      hZ _

/-- The dyadic truncation has purified distance at most `d^(-1/2)`. -/
theorem purifiedDistance_dyadicTruncatedState_le_dimension_rpow_neg_half
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ) {t U Z : ℝ}
    (hd : 2 ≤ Fintype.card a)
    (hρ : ρ.matrix = rankOneMatrix ψ)
    (ht : (rankOneMatrix ψ).trace.re = t)
    (hU : (rankOneMatrix ((jointDyadicRetainedProjector ρ).mulVec ψ)).trace.re = U)
    (hZ : Z = 1 - dyadicDiscardedMass ρ.marginalA.matrix ρ.marginalA.pos.isHermitian) :
    ρ.purifiedDistance (dyadicTruncatedState ρ ψ hd hρ ht hU hZ) ≤
      (Fintype.card a : ℝ) ^ (-(1 / 2) : ℝ) := by
  rw [purifiedDistance_dyadicTruncatedState ρ ψ hd hρ ht hU hZ]
  exact sqrt_dyadicDiscardedMass_le_dimension_rpow_neg_half ρ.marginalA.pos hd

/-- The coherent dyadic flag output with its tail block set to zero.  This is
an amplitude vector, not a separately normalized pure vector. -/
def dyadicRetainedCoherentAmplitude
    {b : Type v} [Fintype b] [DecidableEq b]
    (H : CMatrix a) (hH : H.IsHermitian) (Ψ : PureVector (Prod a b)) :
    Prod (Prod a (Fin (spectralBinCount (Fintype.card a) + 1))) b → ℂ :=
  fun xiz =>
    if xiz.1.2 = dyadicTailOutcome (Fintype.card a) then 0
    else ((dyadicPVM H hH).coherentFlagIsometry.applyPureVector Ψ).amp xiz

/-- Every retained coherent output block is the corresponding block of the
coherent isometry `W`. -/
theorem dyadicRetainedCoherentAmplitude_retained
    {b : Type v} [Fintype b] [DecidableEq b]
    (H : CMatrix a) (hH : H.IsHermitian) (Ψ : PureVector (Prod a b))
    (x : a) (i : Fin (spectralBinCount (Fintype.card a) + 1)) (z : b)
    (hi : i ≠ dyadicTailOutcome (Fintype.card a)) :
    dyadicRetainedCoherentAmplitude H hH Ψ ((x, i), z) =
      ∑ y : a, (dyadicPVM H hH).effects i x y * Ψ.amp (y, z) := by
  simp [dyadicRetainedCoherentAmplitude, hi,
    ProjectiveMeasurement.coherentFlagIsometry_applyPureVector_amp]

/-- The discarded tail block of the coherent output vanishes exactly. -/
theorem dyadicRetainedCoherentAmplitude_tail
    {b : Type v} [Fintype b] [DecidableEq b]
    (H : CMatrix a) (hH : H.IsHermitian) (Ψ : PureVector (Prod a b))
    (x : a) (z : b) :
    dyadicRetainedCoherentAmplitude H hH Ψ
      ((x, dyadicTailOutcome (Fintype.card a)), z) = 0 := by
  simp [dyadicRetainedCoherentAmplitude]

/-- Positive dyadic branches obey the same exact weight rescaling as arbitrary
projective branches, including the zero-weight branch as a zero matrix. -/
theorem weight_smul_dyadicJointBranch
    {b : Type v} [Fintype b] [DecidableEq b]
    (H : CMatrix a) (hH : H.IsHermitian)
    (ρ : SubnormalizedState (Prod a b))
    (i : Fin (spectralBinCount (Fintype.card a) + 1)) :
    ((dyadicPVM H hH).jointBranchWeight ρ i : ℂ) •
        ((dyadicPVM H hH).jointBranch ρ i).matrix =
      (dyadicPVM H hH).jointBranchMatrix ρ i :=
  (dyadicPVM H hH).weight_smul_jointBranch ρ i

/-- The explicit reassociation from `A' × (A × R)` to `(A × A') × R`. -/
def stateSplittingAssociation (A A' R : Type*) :
    Prod A' (Prod A R) ≃ Prod (Prod A A') R where
  toFun x := ((x.2.1, x.1), x.2.2)
  invFun x := (x.1.2, (x.1.1, x.2))
  left_inv := by rintro ⟨a', ⟨a, r⟩⟩; rfl
  right_inv := by rintro ⟨⟨a, a'⟩, r⟩; rfl

/-- Reassociate an original state-splitting source amplitude on
`(A × A') × R` so that the dyadic system `A'` is the first factor. -/
def associatedStateSplittingAmplitude {A A' R : Type*}
    (ψ : Prod (Prod A A') R → ℂ) : Prod A' (Prod A R) → ℂ :=
  fun x => ψ (stateSplittingAssociation A A' R x)

@[simp]
theorem associatedStateSplittingAmplitude_apply {A A' R : Type*}
    (ψ : Prod (Prod A A') R → ℂ) (a' : A') (a : A) (r : R) :
    associatedStateSplittingAmplitude ψ (a', (a, r)) = ψ ((a, a'), r) :=
  rfl

/-- The `d^(-1/2)` bound for an original pure rank-one subnormalized source on
`(A × A') × R`, using the explicit association above. -/
theorem purifiedDistance_stateSplittingAssociated_dyadicTruncatedState_le
    {A : Type u} {A' : Type v} {R : Type w}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype R] [DecidableEq R]
    (ρ : SubnormalizedState (Prod A' (Prod A R)))
    (ψ : Prod (Prod A A') R → ℂ) {t U Z : ℝ}
    (hd : 2 ≤ Fintype.card A')
    (hρ : ρ.matrix = rankOneMatrix (associatedStateSplittingAmplitude ψ))
    (ht : (rankOneMatrix (associatedStateSplittingAmplitude ψ)).trace.re = t)
    (hU : (rankOneMatrix ((jointDyadicRetainedProjector ρ).mulVec
      (associatedStateSplittingAmplitude ψ))).trace.re = U)
    (hZ : Z = 1 - dyadicDiscardedMass ρ.marginalA.matrix ρ.marginalA.pos.isHermitian) :
    ρ.purifiedDistance (dyadicTruncatedState ρ
      (associatedStateSplittingAmplitude ψ) hd hρ ht hU hZ) ≤
        (Fintype.card A' : ℝ) ^ (-(1 / 2) : ℝ) :=
  purifiedDistance_dyadicTruncatedState_le_dimension_rpow_neg_half
    ρ (associatedStateSplittingAmplitude ψ) hd hρ ht hU hZ

end SpectralBinning

end

end QIT


namespace QIT

universe u v

noncomputable section

namespace SpectralBinning

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Canonical retained mass of a rank-one source under the computed dyadic
retained projector. -/
def dyadicRetainedMass (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ) : ℝ :=
  (rankOneMatrix ((jointDyadicRetainedProjector ρ).mulVec ψ)).trace.re

/-- Canonical subnormalized normalizer `Z = 1 - p_discarded`. -/
def dyadicNormalizer (ρ : SubnormalizedState (Prod a b)) : ℝ :=
  1 - dyadicDiscardedMass ρ.marginalA.matrix ρ.marginalA.pos.isHermitian

/-- Fully computed dyadic truncation.  The source trace, retained mass, and
normalizer are inferred definitionally; there are no free `t`, `U`, or `Z`
parameters and no external distance or error witnesses. -/
def canonicalDyadicTruncatedState
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ)
    (hd : 2 ≤ Fintype.card a) (hρ : ρ.matrix = rankOneMatrix ψ) :
    SubnormalizedState (Prod a b) :=
  dyadicTruncatedState ρ ψ hd hρ rfl rfl rfl

/-- The canonical construction has the expected retained amplitude and
subnormalized `Z = 1-p` normalization. -/
theorem canonicalDyadicTruncatedState_matrix
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ)
    (hd : 2 ≤ Fintype.card a) (hρ : ρ.matrix = rankOneMatrix ψ) :
    (canonicalDyadicTruncatedState ρ ψ hd hρ).matrix =
      rankOneMatrix (projectedNormalizedAmplitude
        (jointDyadicRetainedProjector ρ) ψ (dyadicNormalizer ρ)) := rfl

/-- Exact generalized fidelity of the fully computed truncation. -/
theorem generalizedFidelity_canonicalDyadicTruncatedState
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ)
    (hd : 2 ≤ Fintype.card a) (hρ : ρ.matrix = rankOneMatrix ψ) :
    ρ.generalizedFidelity (canonicalDyadicTruncatedState ρ ψ hd hρ) =
      dyadicNormalizer ρ := by
  exact generalizedFidelity_dyadicTruncatedState ρ ψ hd hρ rfl rfl rfl

/-- Exact purified distance of the fully computed truncation. -/
theorem purifiedDistance_canonicalDyadicTruncatedState
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ)
    (hd : 2 ≤ Fintype.card a) (hρ : ρ.matrix = rankOneMatrix ψ) :
    ρ.purifiedDistance (canonicalDyadicTruncatedState ρ ψ hd hρ) =
      Real.sqrt (dyadicDiscardedMass ρ.marginalA.matrix ρ.marginalA.pos.isHermitian) := by
  exact purifiedDistance_dyadicTruncatedState ρ ψ hd hρ rfl rfl rfl

/-- The fully computed truncation charges exactly the discarded-small-
eigenvalue error, bounded by `dim(A')^(-1/2)`. -/
theorem purifiedDistance_canonicalDyadicTruncatedState_le
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ)
    (hd : 2 ≤ Fintype.card a) (hρ : ρ.matrix = rankOneMatrix ψ) :
    ρ.purifiedDistance (canonicalDyadicTruncatedState ρ ψ hd hρ) ≤
      (Fintype.card a : ℝ) ^ (-(1 / 2) : ℝ) := by
  exact purifiedDistance_dyadicTruncatedState_le_dimension_rpow_neg_half
    ρ ψ hd hρ rfl rfl rfl

/-- The computed output trace is retained mass divided by the subnormalized
normalizer `Z`, including the zero-retained-mass case. -/
theorem canonicalDyadicTruncatedState_trace_re
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ)
    (hd : 2 ≤ Fintype.card a) (hρ : ρ.matrix = rankOneMatrix ψ) :
    (canonicalDyadicTruncatedState ρ ψ hd hρ).matrix.trace.re =
      dyadicRetainedMass ρ ψ / dyadicNormalizer ρ := by
  rw [canonicalDyadicTruncatedState_matrix]
  exact projectedNormalizedAmplitude_trace_re ψ _ rfl (dyadicNormalizer_pos ρ hd)

end SpectralBinning

end

end QIT


open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

namespace ProjectiveMeasurement

variable {y : Type u} {a : Type v} {b : Type w}
variable [Fintype y] [DecidableEq y] [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b]

/-- A positive joint projective branch, packaged as a normalized state. -/
def jointBranchState (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) {i : y}
    (hi : 0 < P.jointBranchWeight ρ i) : State (Prod a b) where
  matrix := (P.jointBranch ρ i).matrix
  pos := (P.jointBranch ρ i).pos
  trace_eq_one := by
    apply Complex.ext
    · exact P.jointBranch_trace_re_of_pos ρ hi
    · exact (P.jointBranch ρ i).trace_im_zero

omit [DecidableEq y] in
@[simp]
theorem jointBranchState_matrix (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) {i : y}
    (hi : 0 < P.jointBranchWeight ρ i) :
    (P.jointBranchState ρ hi).matrix = (P.jointBranch ρ i).matrix :=
  rfl

omit [DecidableEq y] in
/-- Tracing out the spectator from a joint projective compression gives the
compression of the original left marginal by the same effect. -/
theorem partialTraceB_jointBranchMatrix (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) (i : y) :
    partialTraceB (a := a) (b := b) (P.jointBranchMatrix ρ i) =
      P.effects i * ρ.marginalA.matrix * P.effects i := by
  classical
  ext x z
  simp [jointBranchMatrix, jointEffect, SubnormalizedState.marginalA_matrix,
    partialTraceB, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_comm]

omit [DecidableEq y] in
/-- The normalized positive branch's left marginal is exactly the inverse
branch-weight multiple of the compressed original left marginal. -/
theorem jointBranchState_marginalA_matrix (P : ProjectiveMeasurement y a)
    (ρ : SubnormalizedState (Prod a b)) {i : y}
    (hi : 0 < P.jointBranchWeight ρ i) :
    (P.jointBranchState ρ hi).marginalA.matrix =
      (((P.jointBranchWeight ρ i)⁻¹ : ℝ) : ℂ) •
        (P.effects i * ρ.marginalA.matrix * P.effects i) := by
  rw [State.marginalA_matrix, jointBranchState_matrix, jointBranch_matrix,
    partialTraceB_smul, partialTraceB_jointBranchMatrix]

end ProjectiveMeasurement

namespace DyadicBranchSpread

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- Nonzero eigenvalues of a positive matrix inherit scalar compression bounds.
The left-factor identity identifies their eigenvectors with the retained
support, avoiding any permutation of the spectral eigenvalue list. -/
theorem eigenvalue_bounds_of_left_factor {M P : CMatrix a}
    (hM : M.PosSemidef) (hPM : P * M = M) {lower upper : ℝ}
    (hlower : (lower : ℂ) • P ≤ M)
    (hupper : M ≤ (upper : ℂ) • (1 : CMatrix a))
    (i : a) (hi : hM.isHermitian.eigenvalues i ≠ 0) :
    lower ≤ hM.isHermitian.eigenvalues i ∧
      hM.isHermitian.eigenvalues i ≤ upper := by
  let U : CMatrix a := hM.isHermitian.eigenvectorUnitary
  let D : CMatrix a := Matrix.diagonal (fun j => (hM.isHermitian.eigenvalues j : ℂ))
  let Q : CMatrix a := star U * P * U
  have hspec : M = U * D * star U := by
    simpa [U, D, Function.comp_def, Unitary.conjStarAlgAut_apply]
      using hM.isHermitian.spectral_theorem
  have hUD : star U * M * U = D := by
    calc
      star U * M * U = star U * (U * D * star U) * U := by rw [← hspec]
      _ = (star U * U) * D * (star U * U) := by noncomm_ring
      _ = D := by simp [U]
  have hupper' := star_left_conjugate_le_conjugate hupper U
  have hUone : star U * ((upper : ℂ) • (1 : CMatrix a)) * U =
      (upper : ℂ) • (1 : CMatrix a) := by
    simp [U]
  rw [hUD, hUone] at hupper'
  have hupper_re := (Complex.nonneg_iff.mp
    ((Matrix.le_iff.mp hupper').diag_nonneg (i := i))).1
  have hlower' := star_left_conjugate_le_conjugate hlower U
  have hUQ : star U * ((lower : ℂ) • P) * U = (lower : ℂ) • Q := by
    simp [Q, Matrix.mul_assoc]
  rw [hUD, hUQ] at hlower'
  have hQD : Q * D = D := by
    calc
      Q * D = (star U * P * U) * (star U * M * U) := by rw [hUD]
      _ = star U * P * (U * star U) * M * U := by noncomm_ring
      _ = star U * (P * M) * U := by simp [U, Matrix.mul_assoc]
      _ = star U * M * U := by rw [hPM]
      _ = D := hUD
  have hentry := congrFun (congrFun hQD i) i
  rw [Matrix.mul_diagonal] at hentry
  simp only [D, Matrix.diagonal_apply_eq] at hentry
  have hiC : ((hM.isHermitian.eigenvalues i : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hi
  have hQii : Q i i = 1 := by
    apply mul_right_cancel₀ hiC
    simpa using hentry
  have hlower_re := (Complex.nonneg_iff.mp
    ((Matrix.le_iff.mp hlower').diag_nonneg (i := i))).1
  simp [D, hQii] at hlower_re hupper_re
  exact ⟨by linarith, by linarith⟩

/-- Every eigenvalue of a subnormalized state's matrix is at most one. -/
theorem eigenvalue_le_one_of_subnormalized (ρ : SubnormalizedState a) (i : a) :
    ρ.pos.isHermitian.eigenvalues i ≤ 1 := by
  classical
  have hsum : ρ.matrix.trace.re = ∑ j, ρ.pos.isHermitian.eigenvalues j := by
    have h := congrArg Complex.re ρ.pos.isHermitian.trace_eq_sum_eigenvalues
    norm_num at h
    exact h
  have hsingle : ρ.pos.isHermitian.eigenvalues i ≤
      ∑ j, ρ.pos.isHermitian.eigenvalues j := by
    exact Finset.single_le_sum
      (fun j _ => ρ.pos.eigenvalues_nonneg j) (Finset.mem_univ i)
  rw [← hsum] at hsingle
  exact hsingle.trans ρ.trace_le_one

end DyadicBranchSpread

namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- The entropy-spread bound with a non-strict lower endpoint.  The strict
lower inequality in the older wrapper is not needed for the rank-times-norm
argument. -/
theorem toSubnormalized_H0_le_minEntropy_add_one_of_spread_of_le
    (ρ : State a) {lower upper : ℝ} (hupper : upper ≤ 2 * lower)
    (hspec : ∀ i, ρ.pos.isHermitian.eigenvalues i ≠ 0 →
      lower ≤ ρ.pos.isHermitian.eigenvalues i ∧
        ρ.pos.isHermitian.eigenvalues i ≤ upper) :
    ρ.toSubnormalized.H0 ≤ ((ρ.minEntropy + 1 : ℝ) : EReal) := by
  have hrankNat : 0 < ρ.matrix.rank := by
    rw [QIT.Matrix.rank_eq_card_psdSupportIndex ρ.matrix ρ.pos]
    exact Fintype.card_pos_iff.mpr
      (psdSupportIndex_nonempty_of_ne_zero ρ.pos ρ.density_matrix_ne_zero)
  have hrank : 0 < (ρ.matrix.rank : ℝ) := by exact_mod_cast hrankNat
  have hnorm : 0 < ‖ρ.matrix‖ := ρ.matrix_opNorm_pos
  let i0 : psdSupportIndex ρ.matrix ρ.pos :=
    Classical.choice (psdSupportIndex_nonempty_of_ne_zero ρ.pos ρ.density_matrix_ne_zero)
  have hi0 : ρ.pos.isHermitian.eigenvalues i0.1 ≠ 0 := ne_of_gt i0.2
  have hi0pos : 0 < ρ.pos.isHermitian.eigenvalues i0.1 := i0.2
  have hupper_pos : 0 < upper := hi0pos.trans_le (hspec i0.1 hi0).2
  have hnorm_upper : ‖ρ.matrix‖ ≤ upper := by
    apply EntropySpread.opNorm_le_of_eigenvalues_le ρ.pos hupper_pos.le
    intro i
    by_cases hi : ρ.pos.isHermitian.eigenvalues i = 0
    · simpa [hi] using hupper_pos.le
    · exact (hspec i hi).2
  have hrank_lower : (ρ.matrix.rank : ℝ) * lower ≤ 1 := by
    calc
      (ρ.matrix.rank : ℝ) * lower ≤ ρ.matrix.trace.re :=
        EntropySpread.rank_mul_lower_le_trace ρ.pos
          (fun i hi => (hspec i hi.ne').1)
      _ = 1 := ρ.trace_re_eq_one
  have hmul : (ρ.matrix.rank : ℝ) * ‖ρ.matrix‖ ≤ 2 := by
    calc
      (ρ.matrix.rank : ℝ) * ‖ρ.matrix‖ ≤ (ρ.matrix.rank : ℝ) * (2 * lower) :=
        mul_le_mul_of_nonneg_left (hnorm_upper.trans hupper) (by positivity)
      _ = 2 * ((ρ.matrix.rank : ℝ) * lower) := by ring
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hrank_lower (by norm_num)
      _ = 2 := by norm_num
  have hsubne : ρ.toSubnormalized.matrix ≠ 0 := by
    simpa using ρ.density_matrix_ne_zero
  rw [SubnormalizedState.H0_eq_log2_rank_of_ne_zero hsubne,
    State.toSubnormalized_matrix]
  exact EReal.coe_le_coe_iff.mpr (by
    simpa [State.minEntropy] using
      EntropySpread.log2_le_neg_log2_add_one_of_mul_le_two hrank hnorm hmul)

end State

namespace ProjectiveMeasurement

variable {y : Type u} {a : Type v} {b : Type w}
variable [Fintype y] [DecidableEq y] [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b]

omit [DecidableEq y] in
/-- Compression bounds on the original left marginal give the entropy-spread
bound for a normalized positive joint branch.  Both endpoints are divided by
the actual branch weight. -/
theorem jointBranchState_marginalA_H0_le_minEntropy_add_one_of_compression
    (P : ProjectiveMeasurement y a) (ρ : SubnormalizedState (Prod a b))
    {i : y} (hi : 0 < P.jointBranchWeight ρ i) {lower upper : ℝ}
    (hupper : upper ≤ 2 * lower)
    (hClower : (lower : ℂ) • P.effects i ≤
      P.effects i * ρ.marginalA.matrix * P.effects i)
    (hCupper : P.effects i * ρ.marginalA.matrix * P.effects i ≤
      (upper : ℂ) • (1 : CMatrix a)) :
    (P.jointBranchState ρ hi).marginalA.toSubnormalized.H0 ≤
      (((P.jointBranchState ρ hi).marginalA.minEntropy + 1 : ℝ) : EReal) := by
  have hPM : P.effects i * (P.jointBranchState ρ hi).marginalA.matrix =
      (P.jointBranchState ρ hi).marginalA.matrix := by
    have hPC : P.effects i * (P.effects i * ρ.marginalA.matrix * P.effects i) =
        P.effects i * ρ.marginalA.matrix * P.effects i := by
      calc
        P.effects i * (P.effects i * ρ.marginalA.matrix * P.effects i) =
            (P.effects i * P.effects i) * ρ.marginalA.matrix * P.effects i := by
          noncomm_ring
        _ = P.effects i * ρ.marginalA.matrix * P.effects i := by rw [P.idempotent]
    rw [jointBranchState_marginalA_matrix, Matrix.mul_smul, hPC]
  have hMlower :
      ((lower / P.jointBranchWeight ρ i : ℝ) : ℂ) • P.effects i ≤
        (P.jointBranchState ρ hi).marginalA.matrix := by
    rw [jointBranchState_marginalA_matrix]
    have hs := cMatrix_ofReal_smul_le_smul (inv_nonneg.mpr hi.le) hClower
    rw [smul_smul] at hs
    simpa only [div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv] using hs
  have hMupper : (P.jointBranchState ρ hi).marginalA.matrix ≤
      ((upper / P.jointBranchWeight ρ i : ℝ) : ℂ) • (1 : CMatrix a) := by
    rw [jointBranchState_marginalA_matrix]
    have hs := cMatrix_ofReal_smul_le_smul (inv_nonneg.mpr hi.le) hCupper
    rw [smul_smul] at hs
    simpa only [div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv] using hs
  apply State.toSubnormalized_H0_le_minEntropy_add_one_of_spread_of_le
    (P.jointBranchState ρ hi).marginalA
  · calc
      upper / P.jointBranchWeight ρ i ≤ (2 * lower) / P.jointBranchWeight ρ i :=
        div_le_div_of_nonneg_right hupper hi.le
      _ = 2 * (lower / P.jointBranchWeight ρ i) := by ring
  · intro j hj
    exact DyadicBranchSpread.eigenvalue_bounds_of_left_factor
      (P.jointBranchState ρ hi).marginalA.pos hPM hMlower hMupper j hj

end ProjectiveMeasurement

namespace SpectralBinning

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Every actual positive retained dyadic branch has left-marginal `H₀` at most
one bit above its unconditional min-entropy.  No external spectrum or entropy
profile is assumed; the discarded tail is excluded by the index bound. -/
theorem jointBranchState_marginalA_H0_le_minEntropy_add_one
    (ρ : SubnormalizedState (Prod a b)) (hd : 2 ≤ Fintype.card a)
    {i : Fin (spectralBinCount (Fintype.card a) + 1)}
    (hiRetained : i.val < spectralBinCount (Fintype.card a))
    (hi : 0 < (dyadicPVM ρ.marginalA.matrix
      ρ.marginalA.pos.isHermitian).jointBranchWeight ρ i) :
    ((dyadicPVM ρ.marginalA.matrix ρ.marginalA.pos.isHermitian).jointBranchState
      ρ hi).marginalA.toSubnormalized.H0 ≤
      (((((dyadicPVM ρ.marginalA.matrix ρ.marginalA.pos.isHermitian).jointBranchState
        ρ hi).marginalA.minEntropy) + 1 : ℝ) : EReal) := by
  classical
  by_cases hordinary : i.val < spectralBinCount (Fintype.card a) - 1
  · have hselected (j : a)
        (hj : dyadicBinPredicate (Fintype.card a) i
          (ρ.marginalA.pos.isHermitian.eigenvalues j)) :
        (2 : ℝ) ^ (-(((i.val + 1 : ℕ) : ℝ))) <
            ρ.marginalA.pos.isHermitian.eigenvalues j ∧
          ρ.marginalA.pos.isHermitian.eigenvalues j ≤
            (2 : ℝ) ^ (-((i.val : ℕ) : ℝ)) := by
      have hs := dyadicOutcome_spec hd
        (ρ.marginalA.pos.eigenvalues_nonneg j)
        (DyadicBranchSpread.eigenvalue_le_one_of_subnormalized ρ.marginalA j)
      change i = dyadicOutcome (Fintype.card a)
        (ρ.marginalA.pos.isHermitian.eigenvalues j) at hj
      rw [← hj] at hs
      simpa only [hordinary, ite_true] using hs
    have hspread : (2 : ℝ) ^ (-((i.val : ℕ) : ℝ)) ≤
        2 * (2 : ℝ) ^ (-(((i.val + 1 : ℕ) : ℝ))) := by
      apply le_of_eq
      calc
        (2 : ℝ) ^ (-((i.val : ℕ) : ℝ)) =
            (2 : ℝ) ^ (1 + -(((i.val + 1 : ℕ) : ℝ))) := by
          congr 1
          push_cast
          ring
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(((i.val + 1 : ℕ) : ℝ))) :=
          Real.rpow_add (by norm_num) _ _
        _ = 2 * (2 : ℝ) ^ (-(((i.val + 1 : ℕ) : ℝ))) := by norm_num
    apply ProjectiveMeasurement.jointBranchState_marginalA_H0_le_minEntropy_add_one_of_compression
      (P := dyadicPVM ρ.marginalA.matrix ρ.marginalA.pos.isHermitian) (ρ := ρ)
      (lower := (2 : ℝ) ^ (-(((i.val + 1 : ℕ) : ℝ))))
      (upper := (2 : ℝ) ^ (-((i.val : ℕ) : ℝ))) hi
    · exact hspread
    · rw [dyadicPVM_effects]
      apply spectralPredicateProjector_compress_ge
      intro j hj
      exact (hselected j hj).1.le
    · rw [dyadicPVM_effects]
      apply spectralPredicateProjector_sandwich_le_smul_one _ ρ.marginalA.pos _
        (Real.rpow_nonneg (by norm_num) _)
      intro j hj
      exact (hselected j hj).2
  · have hlast : i.val = spectralBinCount (Fintype.card a) - 1 := by omega
    have hselected (j : a)
        (hj : dyadicBinPredicate (Fintype.card a) i
          (ρ.marginalA.pos.isHermitian.eigenvalues j)) :
        dyadicThreshold (Fintype.card a) < ρ.marginalA.pos.isHermitian.eigenvalues j ∧
          ρ.marginalA.pos.isHermitian.eigenvalues j ≤
            (2 : ℝ) ^ (-(((spectralBinCount (Fintype.card a) - 1 : ℕ) : ℝ))) := by
      have hs := dyadicOutcome_spec hd
        (ρ.marginalA.pos.eigenvalues_nonneg j)
        (DyadicBranchSpread.eigenvalue_le_one_of_subnormalized ρ.marginalA j)
      change i = dyadicOutcome (Fintype.card a)
        (ρ.marginalA.pos.isHermitian.eigenvalues j) at hj
      rw [← hj] at hs
      simpa only [hordinary, hlast, lt_irrefl, ite_false, ite_true] using hs
    apply ProjectiveMeasurement.jointBranchState_marginalA_H0_le_minEntropy_add_one_of_compression
      (P := dyadicPVM ρ.marginalA.matrix ρ.marginalA.pos.isHermitian) (ρ := ρ)
      (lower := dyadicThreshold (Fintype.card a))
      (upper := (2 : ℝ) ^ (-(((spectralBinCount (Fintype.card a) - 1 : ℕ) : ℝ)))) hi
    · exact dyadicUpper_last_le_two_threshold hd
    · rw [dyadicPVM_effects]
      apply spectralPredicateProjector_compress_ge
      intro j hj
      exact (hselected j hj).1.le
    · rw [dyadicPVM_effects]
      apply spectralPredicateProjector_sandwich_le_smul_one _ ρ.marginalA.pos _
        (Real.rpow_nonneg (by norm_num) _)
      intro j hj
      exact (hselected j hj).2

end SpectralBinning

end

end QIT


open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QIT

universe u v

noncomputable section

namespace State

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Every feasible scale for a normalized max-information order candidate is
nonnegative: comparing traces gives `1 ≤ 2^lam`. -/
theorem zero_le_of_maxInformationCandidateFeasible
    (ρ : State (Prod a b)) (σ : State b) {lam : ℝ}
    (h : ρ.toSubnormalized.maxRelativeEntropyFeasible
      ((ρ.toSubnormalized.marginalA.prod σ.toSubnormalized).matrix) lam) :
    0 ≤ lam := by
  have hdiff : (((Real.rpow 2 lam : ℂ) •
      (ρ.toSubnormalized.marginalA.prod σ.toSubnormalized).matrix) -
      ρ.toSubnormalized.matrix).PosSemidef := Matrix.le_iff.mp h
  have htrace_nonneg : 0 ≤ ((((Real.rpow 2 lam : ℂ) •
      (ρ.toSubnormalized.marginalA.prod σ.toSubnormalized).matrix) -
      ρ.toSubnormalized.matrix).trace).re :=
    (Complex.nonneg_iff.mp hdiff.trace_nonneg).1
  have hmarg : ρ.toSubnormalized.marginalA.matrix.trace = 1 := by
    change (partialTraceB (a := a) (b := b) ρ.matrix).trace = 1
    rw [partialTraceB_trace, ρ.trace_eq_one]
  have htrace : ((((Real.rpow 2 lam : ℂ) •
      (ρ.toSubnormalized.marginalA.prod σ.toSubnormalized).matrix) -
      ρ.toSubnormalized.matrix).trace).re = Real.rpow 2 lam - 1 := by
    rw [Matrix.trace_sub, Matrix.trace_smul]
    change ((((Real.rpow 2 lam : ℝ) : ℂ) *
      (Matrix.kronecker ρ.toSubnormalized.marginalA.matrix σ.matrix).trace) -
      ρ.matrix.trace).re = Real.rpow 2 lam - 1
    simp only [Matrix.kronecker]
    rw [Matrix.trace_kronecker, hmarg, σ.trace_eq_one, ρ.trace_eq_one]
    simp
  rw [htrace] at htrace_nonneg
  have hscale : 1 ≤ Real.rpow 2 lam := by linarith
  have hpow : Real.rpow 2 (0 : ℝ) ≤ Real.rpow 2 lam := by
    rw [show Real.rpow 2 (0 : ℝ) = 1 from Real.rpow_zero 2]
    exact hscale
  exact (Real.rpow_le_rpow_left_iff one_lt_two).mp hpow

/-- The max-information of every normalized bipartite state is nonnegative. -/
theorem toSubnormalized_maxInformationE_nonneg (ρ : State (Prod a b)) :
    0 ≤ ρ.toSubnormalized.maxInformationE := by
  let : Nonempty b := ⟨(Classical.choice ρ.nonempty).2⟩
  apply SubnormalizedState.le_maxInformationE ρ.toSubnormalized 0
  intro σ
  apply SubnormalizedState.le_maxRelativeEntropyE ρ.toSubnormalized _ 0
  intro lam hlam
  exact EReal.coe_le_coe_iff.mpr
    (zero_le_of_maxInformationCandidateFeasible ρ σ hlam)

/-- The maximally mixed side state gives a finite max-information candidate.
The proof uses the generalized-inverse spectral formula on the support of the
left marginal; it does not assume that an optimizer is attained. -/
theorem maxInformationCandidateE_maximallyMixed_finite
    (ρ : State (Prod a b)) [Nonempty b] :
    ∃ r : ℝ, ρ.toSubnormalized.maxInformationCandidateE
      (State.maximallyMixed b) = (r : EReal) := by
  have hscale : (ρ.toSubnormalized.marginalA.prod
      (State.maximallyMixed b).toSubnormalized).matrix =
      ((((Fintype.card b : ℝ)⁻¹ : ℝ) : ℂ) •
        Matrix.kronecker ρ.toSubnormalized.marginalA.matrix (1 : CMatrix b)) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [SubnormalizedState.prod, State.maximallyMixed_matrix,
      Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hsupp : Matrix.Supports ρ.toSubnormalized.matrix
      (ρ.toSubnormalized.marginalA.prod
        (State.maximallyMixed b).toSubnormalized).matrix := by
    intro v hv
    apply ρ.toSubnormalized.supports_marginalA_kronecker_one v
    rw [hscale, Matrix.smul_mulVec] at hv
    have hc : ((((Fintype.card b : ℝ)⁻¹ : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact (smul_eq_zero.mp hv).resolve_left hc
  change ∃ r : ℝ, ρ.toSubnormalized.maxRelativeEntropyE
    ((ρ.toSubnormalized.marginalA.prod
      (State.maximallyMixed b).toSubnormalized).matrix) = (r : EReal)
  exact ⟨_, SubnormalizedState.maxRelativeEntropyE_eq_log2_opNorm
    ρ.toSubnormalized
    (ρ.toSubnormalized.marginalA.prod
      (State.maximallyMixed b).toSubnormalized).pos hsupp
    ρ.density_matrix_ne_zero⟩

/-- Normalized max-information is strictly below the extended-real top. -/
theorem toSubnormalized_maxInformationE_lt_top (ρ : State (Prod a b)) :
    ρ.toSubnormalized.maxInformationE < ⊤ := by
  let : Nonempty b := ⟨(Classical.choice ρ.nonempty).2⟩
  obtain ⟨r, hr⟩ := maxInformationCandidateE_maximallyMixed_finite ρ
  exact lt_of_le_of_lt
    ((ρ.toSubnormalized.maxInformationE_le_candidate
      (State.maximallyMixed b)).trans_eq hr) (EReal.coe_lt_top r)

/-- Normalized max-information is not top. -/
theorem toSubnormalized_maxInformationE_ne_top (ρ : State (Prod a b)) :
    ρ.toSubnormalized.maxInformationE ≠ ⊤ :=
  ne_of_lt (toSubnormalized_maxInformationE_lt_top ρ)

/-- Normalized max-information is strictly above the extended-real bottom. -/
theorem toSubnormalized_maxInformationE_bot_lt (ρ : State (Prod a b)) :
    ⊥ < ρ.toSubnormalized.maxInformationE := by
  have hbot : (⊥ : EReal) < 0 := EReal.bot_lt_coe (0 : ℝ)
  exact hbot.trans_le (toSubnormalized_maxInformationE_nonneg ρ)

/-- Normalized max-information is not bottom. -/
theorem toSubnormalized_maxInformationE_ne_bot (ρ : State (Prod a b)) :
    ρ.toSubnormalized.maxInformationE ≠ ⊥ :=
  ne_of_gt (toSubnormalized_maxInformationE_bot_lt ρ)

/-- Real-valued max-information of a normalized bipartite state.  The extended
value is finite and nonnegative, so this totalization loses no information. -/
def maxInformation (ρ : State (Prod a b)) : ℝ :=
  ρ.toSubnormalized.maxInformationE.toReal

/-- The real max-information coerces back to the original extended-real value. -/
theorem coe_maxInformation (ρ : State (Prod a b)) :
    (ρ.maxInformation : EReal) = ρ.toSubnormalized.maxInformationE :=
  EReal.coe_toReal (toSubnormalized_maxInformationE_ne_top ρ)
    (toSubnormalized_maxInformationE_ne_bot ρ)

/-- The real wrapper is definitionally the extended value's real projection. -/
theorem maxInformationE_toReal (ρ : State (Prod a b)) :
    ρ.toSubnormalized.maxInformationE.toReal = ρ.maxInformation :=
  rfl

/-- Real-valued normalized max-information is nonnegative. -/
theorem maxInformation_nonneg (ρ : State (Prod a b)) : 0 ≤ ρ.maxInformation :=
  EReal.toReal_nonneg (toSubnormalized_maxInformationE_nonneg ρ)

/-- Real-valued source-direction lower bound used by the spectral-branch
quantum-cost estimate. -/
theorem minEntropy_sub_conditionalMinEntropy_le_maxInformation
    (ρ : State (Prod a b)) :
    ρ.marginalA.minEntropy - ρ.conditionalMinEntropy ≤ ρ.maxInformation := by
  have h := minEntropy_sub_conditionalMinEntropy_le_maxInformationE ρ
  rw [← EReal.coe_sub] at h
  have hreal := EReal.toReal_le_toReal h
    (EReal.coe_ne_bot (ρ.marginalA.minEntropy - ρ.conditionalMinEntropy))
    (toSubnormalized_maxInformationE_ne_top ρ)
  simpa only [EReal.toReal_coe, maxInformation] using hreal

end State

end

end QIT

namespace QIT.SpectralBinning

noncomputable section

/-- The logarithmic smoothing penalty is nonnegative on the standard domain. -/
theorem two_mul_log2_one_div_nonneg {epsilon : ℝ}
    (hepsilon0 : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) :
    0 ≤ 2 * log2 (1 / epsilon) := by
  have hinv : 1 ≤ 1 / epsilon :=
    (le_div_iff₀ hepsilon0).mpr (by simpa using hepsilon1)
  exact mul_nonneg (by norm_num) (log2_nonneg_of_one_le hinv)

end

end QIT.SpectralBinning


open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QIT

universe u v

noncomputable section

namespace SubnormalizedState

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- For a nonzero subnormalized bipartite state, every feasible scale is
nonnegative.  Taking traces gives `(2^lam - 1) * Tr ρ ≥ 0`. -/
theorem zero_le_of_maxInformationCandidateFeasible_of_matrix_ne_zero
    (ρ : SubnormalizedState (Prod a b)) (hρ : ρ.matrix ≠ 0)
    (σ : State b) {lam : ℝ}
    (h : ρ.maxRelativeEntropyFeasible
      ((ρ.marginalA.prod σ.toSubnormalized).matrix) lam) :
    0 ≤ lam := by
  have htrace_ne : ρ.matrix.trace.re ≠ 0 := by
    intro hre
    have htrace : ρ.matrix.trace = 0 := by
      apply Complex.ext
      · simpa using hre
      · simpa using ρ.trace_im_zero
    exact hρ ((Matrix.PosSemidef.trace_eq_zero_iff ρ.pos).mp htrace)
  have htrace_pos : 0 < ρ.matrix.trace.re :=
    lt_of_le_of_ne ρ.trace_nonneg htrace_ne.symm
  have hdiff : (((Real.rpow 2 lam : ℂ) •
      (ρ.marginalA.prod σ.toSubnormalized).matrix) - ρ.matrix).PosSemidef :=
    Matrix.le_iff.mp h
  have htrace_nonneg : 0 ≤ ((((Real.rpow 2 lam : ℂ) •
      (ρ.marginalA.prod σ.toSubnormalized).matrix) - ρ.matrix).trace).re :=
    (Complex.nonneg_iff.mp hdiff.trace_nonneg).1
  have hmarg : ρ.marginalA.matrix.trace = ρ.matrix.trace := by
    change (partialTraceB (a := a) (b := b) ρ.matrix).trace = ρ.matrix.trace
    rw [partialTraceB_trace]
  have htrace : ((((Real.rpow 2 lam : ℂ) •
      (ρ.marginalA.prod σ.toSubnormalized).matrix) - ρ.matrix).trace).re =
      (Real.rpow 2 lam - 1) * ρ.matrix.trace.re := by
    rw [Matrix.trace_sub, Matrix.trace_smul]
    change ((((Real.rpow 2 lam : ℝ) : ℂ) *
      (Matrix.kronecker ρ.marginalA.matrix σ.matrix).trace) - ρ.matrix.trace).re = _
    simp only [Matrix.kronecker]
    rw [Matrix.trace_kronecker, hmarg, σ.trace_eq_one]
    simp only [mul_one, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, ρ.trace_im_zero]
    ring
  rw [htrace] at htrace_nonneg
  have hscale : 1 ≤ Real.rpow 2 lam := by nlinarith
  have hpow : Real.rpow 2 (0 : ℝ) ≤ Real.rpow 2 lam := by
    rw [show Real.rpow 2 (0 : ℝ) = 1 from Real.rpow_zero 2]
    exact hscale
  exact (Real.rpow_le_rpow_left_iff one_lt_two).mp hpow

/-- A nonzero subnormalized bipartite state has nonnegative max-information.
The zero state is deliberately excluded because its value is bottom. -/
theorem maxInformationE_nonneg_of_matrix_ne_zero
    (ρ : SubnormalizedState (Prod a b)) [Nonempty b] (hρ : ρ.matrix ≠ 0) :
    0 ≤ ρ.maxInformationE := by
  apply SubnormalizedState.le_maxInformationE ρ 0
  intro σ
  apply SubnormalizedState.le_maxRelativeEntropyE ρ _ 0
  intro lam hlam
  exact EReal.coe_le_coe_iff.mpr
    (zero_le_of_maxInformationCandidateFeasible_of_matrix_ne_zero ρ hρ σ hlam)

/-- The finite-dimensional dimension bound makes max-information strictly below
top for every subnormalized state, including zero. -/
theorem maxInformationE_lt_top (ρ : SubnormalizedState (Prod a b))
    [Nonempty a] [Nonempty b] : ρ.maxInformationE < ⊤ :=
  lt_of_le_of_lt (ρ.maxInformationE_le_two_log2_min_card)
    (EReal.coe_lt_top _)

/-- The finite-dimensional dimension bound rules out top. -/
theorem maxInformationE_ne_top (ρ : SubnormalizedState (Prod a b))
    [Nonempty a] [Nonempty b] : ρ.maxInformationE ≠ ⊤ :=
  ne_of_lt (maxInformationE_lt_top ρ)

/-- A nonzero subnormalized bipartite state has max-information above bottom. -/
theorem maxInformationE_bot_lt_of_matrix_ne_zero
    (ρ : SubnormalizedState (Prod a b)) [Nonempty b] (hρ : ρ.matrix ≠ 0) :
    ⊥ < ρ.maxInformationE :=
  (EReal.bot_lt_coe (0 : ℝ)).trans_le (maxInformationE_nonneg_of_matrix_ne_zero ρ hρ)

/-- A nonzero subnormalized bipartite state has non-bottom max-information. -/
theorem maxInformationE_ne_bot_of_matrix_ne_zero
    (ρ : SubnormalizedState (Prod a b)) [Nonempty b] (hρ : ρ.matrix ≠ 0) :
    ρ.maxInformationE ≠ ⊥ :=
  ne_of_gt (maxInformationE_bot_lt_of_matrix_ne_zero ρ hρ)

/-- Real-valued max-information of a nonzero subnormalized bipartite state.
The theorems below specify exactly when this total projection loses no
information. -/
def maxInformationReal (ρ : SubnormalizedState (Prod a b)) : ℝ :=
  ρ.maxInformationE.toReal

/-- The real wrapper coerces back to the extended value for nonzero states. -/
theorem coe_maxInformationReal (ρ : SubnormalizedState (Prod a b))
    [Nonempty a] [Nonempty b] (hρ : ρ.matrix ≠ 0) :
    (ρ.maxInformationReal : EReal) = ρ.maxInformationE :=
  EReal.coe_toReal (maxInformationE_ne_top ρ)
    (maxInformationE_ne_bot_of_matrix_ne_zero ρ hρ)

/-- Real max-information is nonnegative for nonzero subnormalized states. -/
theorem maxInformationReal_nonneg (ρ : SubnormalizedState (Prod a b))
    [Nonempty b] (hρ : ρ.matrix ≠ 0) : 0 ≤ ρ.maxInformationReal :=
  EReal.toReal_nonneg (maxInformationE_nonneg_of_matrix_ne_zero ρ hρ)

end SubnormalizedState

end

end QIT


namespace QIT.SpectralBinning

/-- Taking real parts commutes with the infimum of a nonempty extended-real
set whose elements and infimum are finite. -/
theorem toReal_sInf_image {S : Set EReal} (hS : S.Nonempty)
    (hbot : sInf S ≠ ⊥) (htop : sInf S ≠ ⊤)
    (hxbot : ∀ x ∈ S, x ≠ ⊥) (hxtop : ∀ x ∈ S, x ≠ ⊤) :
    (sInf S).toReal = sInf (EReal.toReal '' S) := by
  have hImage : (EReal.toReal '' S).Nonempty := hS.image _
  have hlower : ∀ y ∈ EReal.toReal '' S, (sInf S).toReal ≤ y := by
    rintro y ⟨x, hx, rfl⟩
    exact EReal.toReal_le_toReal (sInf_le hx) hbot (hxtop x hx)
  have hbd : BddBelow (EReal.toReal '' S) := ⟨(sInf S).toReal, hlower⟩
  apply le_antisymm
  · exact le_csInf hImage hlower
  · apply le_of_forall_gt
    intro y hy
    have hInf : sInf S < (y : EReal) := by
      rw [← EReal.coe_toReal htop hbot]
      exact EReal.coe_lt_coe_iff.mpr hy
    obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt hS hInf
    have hxle : x.toReal ≤ y := EReal.toReal_le_toReal hxy.le
      (hxbot x hx) (EReal.coe_ne_top y)
    have hxlt : x.toReal < y := by
      apply lt_of_le_of_ne hxle
      intro heq
      have hxey : x = (y : EReal) := by
        rw [← EReal.coe_toReal (hxtop x hx) (hxbot x hx), heq]
      exact (ne_of_lt hxy) hxey
    exact (csInf_le hbd ⟨x, hx, rfl⟩).trans_lt hxlt

/-- If every member of a real information set dominates a computed cost by an
affine estimate, the same estimate bounds the two infima.  No minimizer is
required in either set. -/
theorem sInf_le_half_sInf_add_of_forall {C I : Set ℝ} {K : ℝ}
    (hI : I.Nonempty) (hCbd : BddBelow C)
    (h : ∀ x ∈ I, ∃ c ∈ C, c ≤ x / 2 + K) :
    sInf C ≤ sInf I / 2 + K := by
  apply le_of_forall_gt
  intro y hy
  have hInf : sInf I < 2 * (y - K) := by linarith
  obtain ⟨x, hxI, hxy⟩ := exists_lt_of_csInf_lt hI hInf
  obtain ⟨c, hcC, hcle⟩ := h x hxI
  exact (csInf_le hCbd hcC).trans_lt (by linarith)

end QIT.SpectralBinning


namespace QIT

universe u v

noncomputable section

namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- The real support entropy of a normalized state, computed from matrix rank. -/
def H0Real (ρ : State a) : ℝ := log2 (ρ.matrix.rank : ℝ)

/-- The real support entropy coerces to the existing extended-real `H0`. -/
theorem coe_H0Real (ρ : State a) :
    (ρ.H0Real : EReal) = ρ.toSubnormalized.H0 := by
  have hsubne : ρ.toSubnormalized.matrix ≠ 0 := by
    simpa using ρ.density_matrix_ne_zero
  rw [SubnormalizedState.H0_eq_log2_rank_of_ne_zero hsubne,
    State.toSubnormalized_matrix]
  rfl

end State

namespace SpectralBinning

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

open scoped _root_.Classical in
/-- Positive retained dyadic branches; the tail and every zero-weight branch
are excluded by construction. -/
def DyadicPositiveBranch (ρ : SubnormalizedState (Prod a b)) :=
  {i : Fin (spectralBinCount (Fintype.card a)) //
    0 < (dyadicPVM ρ.marginalA.matrix ρ.marginalA.pos.isHermitian).jointBranchWeight
      ρ i.castSucc}

/-- The finite positive-branch subtype has a classical finite enumeration. -/
noncomputable instance dyadicPositiveBranchFintype (ρ : SubnormalizedState (Prod a b)) :
    Fintype (DyadicPositiveBranch ρ) := by
  classical
  unfold DyadicPositiveBranch
  infer_instance

open scoped _root_.Classical in
/-- The communication cost computed from the actual positive retained dyadic
branches.  Every branch cost uses that branch's support rank and conditional
min-entropy; no entropy profile is an input. -/
def dyadicCommunicationCost (ρ : SubnormalizedState (Prod a b)) (epsilon : ℝ) : ℝ :=
  positiveBranchCost
    (fun i : DyadicPositiveBranch ρ =>
      branchQuantumCost
        ((dyadicPVM ρ.marginalA.matrix ρ.marginalA.pos.isHermitian).jointBranchState
          ρ i.2).marginalA.H0Real
        ((dyadicPVM ρ.marginalA.matrix ρ.marginalA.pos.isHermitian).jointBranchState
          ρ i.2).conditionalMinEntropy epsilon)
    (spectralIndexOverhead (Fintype.card a))

/-- The dimension-separated cost: the nontrivial dyadic construction for
`d ≥ 2`, and the separate zero-cost one-label construction otherwise. -/
def spectralCommunicationCost (ρ : SubnormalizedState (Prod a b)) (epsilon : ℝ) : ℝ :=
  if 2 ≤ Fintype.card a then dyadicCommunicationCost ρ epsilon else 0

/-- Positive-branch cost is nonnegative, including the empty collection. -/
theorem positiveBranchCost_nonneg {ι : Type*} [Fintype ι] (q : ι → ℕ)
    {indexOverhead : ℝ} (hindex : 0 ≤ indexOverhead) :
    0 ≤ positiveBranchCost q indexOverhead := by
  classical
  by_cases hι : Nonempty ι
  · rw [positiveBranchCost, dite_eq_left hι]
    positivity
  · rw [positiveBranchCost, dite_eq_right hι]

/-- The computed nontrivial dyadic cost is nonnegative. -/
theorem dyadicCommunicationCost_nonneg (ρ : SubnormalizedState (Prod a b)) (epsilon : ℝ) :
    0 ≤ dyadicCommunicationCost ρ epsilon := by
  classical
  unfold dyadicCommunicationCost
  exact positiveBranchCost_nonneg _ (spectralIndexOverhead_nonneg _)

/-- The dimension-separated computed cost is nonnegative. -/
theorem spectralCommunicationCost_nonneg (ρ : SubnormalizedState (Prod a b)) (epsilon : ℝ) :
    0 ≤ spectralCommunicationCost ρ epsilon := by
  unfold spectralCommunicationCost
  split_ifs
  · exact dyadicCommunicationCost_nonneg ρ epsilon
  · exact le_refl 0

/-- The actual positive dyadic branches convert their entropy spread and the
source-direction max-information comparison into the QRST communication bound. -/
theorem dyadicCommunicationCost_le_maxInformationReal
    [Nonempty a] [Nonempty b] (ρ : SubnormalizedState (Prod a b))
    (hρ : ρ.matrix ≠ 0) (hd : 2 ≤ Fintype.card a) {epsilon : ℝ}
    (hepsilon0 : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) :
    dyadicCommunicationCost ρ epsilon ≤
      ρ.maxInformationReal / 2 + 2 * log2 (1 / epsilon) + 4 +
        spectralLogLogOverhead (Fintype.card a) := by
  classical
  unfold dyadicCommunicationCost
  refine positiveBranchCost_le_maxInformation
    (h0 := fun i : DyadicPositiveBranch ρ =>
      ((dyadicPVM ρ.marginalA.matrix ρ.marginalA.pos.isHermitian).jointBranchState
        ρ i.2).marginalA.H0Real)
    (hmin := fun i : DyadicPositiveBranch ρ =>
      ((dyadicPVM ρ.marginalA.matrix ρ.marginalA.pos.isHermitian).jointBranchState
        ρ i.2).marginalA.minEntropy)
    (hconditional := fun i : DyadicPositiveBranch ρ =>
      ((dyadicPVM ρ.marginalA.matrix ρ.marginalA.pos.isHermitian).jointBranchState
        ρ i.2).conditionalMinEntropy)
    (branchInfo := fun i : DyadicPositiveBranch ρ =>
      ((dyadicPVM ρ.marginalA.matrix ρ.marginalA.pos.isHermitian).jointBranchState
        ρ i.2).maxInformation)
    (globalInfo := ρ.maxInformationReal)
    (epsilon := epsilon)
    (indexOverhead := spectralIndexOverhead (Fintype.card a))
    (loglogDim := spectralLogLogOverhead (Fintype.card a)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have h := jointBranchState_marginalA_H0_le_minEntropy_add_one
      ρ hd i.1.isLt i.2
    rw [← State.coe_H0Real] at h
    exact EReal.coe_le_coe_iff.mp h
  · intro i
    exact State.minEntropy_sub_conditionalMinEntropy_le_maxInformation _
  · intro i
    exact State.maxInformation_nonneg _
  · intro i
    have hE :
        (((((dyadicPVM ρ.marginalA.matrix ρ.marginalA.pos.isHermitian).jointBranchState
          ρ i.2).maxInformation : ℝ)) : EReal) ≤
            (ρ.maxInformationReal : EReal) := by
      rw [State.coe_maxInformation, SubnormalizedState.coe_maxInformationReal _ hρ]
      exact ProjectiveMeasurement.maxInformationE_jointBranch_le _ ρ i.2
    exact EReal.coe_le_coe_iff.mp hE
  · exact SubnormalizedState.maxInformationReal_nonneg ρ hρ
  · exact two_mul_log2_one_div_nonneg hepsilon0 hepsilon1
  · exact spectralIndexOverhead_nonneg _
  · exact spectralIndexOverhead_le hd

/-- The computed cost obeys the source max-information bound in every nonzero
finite dimension.  The `d = 1` case has zero cost and zero log-log overhead;
`log(log 1)` is never evaluated. -/
theorem spectralCommunicationCost_le_maxInformationReal
    [Nonempty a] [Nonempty b] (ρ : SubnormalizedState (Prod a b))
    (hρ : ρ.matrix ≠ 0) {epsilon : ℝ}
    (hepsilon0 : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) :
    spectralCommunicationCost ρ epsilon ≤
      ρ.maxInformationReal / 2 + 2 * log2 (1 / epsilon) + 4 +
        spectralLogLogOverhead (Fintype.card a) := by
  by_cases hd : 2 ≤ Fintype.card a
  · simp only [spectralCommunicationCost, hd, ite_true]
    exact dyadicCommunicationCost_le_maxInformationReal ρ hρ hd hepsilon0 hepsilon1
  · have hcard : Fintype.card a = 1 := by
      have hpos : 0 < Fintype.card a := Fintype.card_pos_iff.mpr inferInstance
      omega
    simp only [spectralCommunicationCost, hd, ite_false]
    have hlog : spectralLogLogOverhead (Fintype.card a) = 0 := by
      rw [hcard]
      exact spectralLogLogOverhead_one
    rw [hlog]
    have hinfo := SubnormalizedState.maxInformationReal_nonneg ρ hρ
    have hpenalty := two_mul_log2_one_div_nonneg hepsilon0 hepsilon1
    linarith

/-- Real candidates appearing in the existing smooth max-information infimum. -/
def smoothInformationValueSet (ρ : SubnormalizedState (Prod a b)) (radius : ℝ) : Set EReal :=
  {v | ∃ τ, ρ.purifiedBall radius τ ∧ v = τ.maxInformationE}

/-- The real image of the smooth-information candidate set. -/
def smoothInformationRealSet (ρ : SubnormalizedState (Prod a b)) (radius : ℝ) : Set ℝ :=
  EReal.toReal '' smoothInformationValueSet ρ radius

/-- Real smooth max-information, with an explicit proof of the nonnegative
radius domain used by the existing extended-real definition. -/
def smoothMaxInformationReal (ρ : SubnormalizedState (Prod a b)) (radius : ℝ)
    (hradius0 : 0 ≤ radius) : ℝ :=
  (ρ.smoothMaxInformationE radius hradius0).toReal

/-- The actual computed costs over the purified-distance smoothing ball. -/
def spectralCommunicationCostSet (ρ : SubnormalizedState (Prod a b))
    (epsilon radius : ℝ) : Set ℝ :=
  {q | ∃ τ, ρ.purifiedBall radius τ ∧ q = spectralCommunicationCost τ epsilon}

/-- Optimized computed communication cost over the marginal smoothing ball.
This is an infimum of actual branch costs, not an entropy profile or an
optimizer-attainment assumption.  It is an abstract marginal-cost bound and does
not assert a same-dimension purification lift of an arbitrary marginal candidate
to a nearby full `AA'R` protocol input. -/
def smoothSpectralCommunicationCost (ρ : SubnormalizedState (Prod a b))
    (epsilon radius : ℝ) : ℝ :=
  sInf (spectralCommunicationCostSet ρ epsilon radius)

/-- The center belongs to the smooth-information value set. -/
theorem smoothInformationValueSet_nonempty (ρ : SubnormalizedState (Prod a b))
    {radius : ℝ} (hradius0 : 0 ≤ radius) :
    (smoothInformationValueSet ρ radius).Nonempty := by
  exact ⟨ρ.maxInformationE, ρ, ρ.purifiedBall_self_of_nonneg hradius0, rfl⟩

/-- Smooth max-information is below top by evaluating the finite-dimensional
bound at the center. -/
theorem smoothInformationValueSet_sInf_lt_top [Nonempty a] [Nonempty b]
    (ρ : SubnormalizedState (Prod a b)) {radius : ℝ} (hradius0 : 0 ≤ radius) :
    sInf (smoothInformationValueSet ρ radius) < ⊤ := by
  apply lt_of_le_of_lt _ (SubnormalizedState.maxInformationE_lt_top ρ)
  apply sInf_le
  exact ⟨ρ, ρ.purifiedBall_self_of_nonneg hradius0, rfl⟩

/-- If smooth max-information is not bottom, every state in its smoothing ball
is nonzero.  A zero candidate would itself force the infimum to bottom. -/
theorem matrix_ne_zero_of_purifiedBall_of_smooth_ne_bot [Nonempty b]
    (ρ : SubnormalizedState (Prod a b)) {radius : ℝ}
    (hbot : sInf (smoothInformationValueSet ρ radius) ≠ ⊥)
    {τ : SubnormalizedState (Prod a b)} (hball : ρ.purifiedBall radius τ) :
    τ.matrix ≠ 0 := by
  intro hτ
  have hmax : τ.maxInformationE = ⊥ := τ.maxInformationE_eq_bot_of_matrix_eq_zero hτ
  have hle : sInf (smoothInformationValueSet ρ radius) ≤ (⊥ : EReal) := by
    apply sInf_le
    exact ⟨τ, hball, hmax.symm⟩
  exact hbot (le_antisymm hle bot_le)

/-- The real smooth-information wrapper is exactly the infimum of the real
candidate image, without optimizer attainment. -/
theorem smoothMaxInformationReal_eq_sInf [Nonempty a] [Nonempty b]
    (ρ : SubnormalizedState (Prod a b)) {radius : ℝ} (hradius0 : 0 ≤ radius)
    (hbot : ρ.smoothMaxInformationE radius hradius0 ≠ ⊥) :
    smoothMaxInformationReal ρ radius hradius0 =
      sInf (smoothInformationRealSet ρ radius) := by
  have hS := smoothInformationValueSet_nonempty ρ hradius0
  have htop : sInf (smoothInformationValueSet ρ radius) ≠ ⊤ :=
    ne_of_lt (smoothInformationValueSet_sInf_lt_top ρ hradius0)
  have hxbot : ∀ x ∈ smoothInformationValueSet ρ radius, x ≠ ⊥ := by
    rintro x ⟨τ, hball, rfl⟩
    exact SubnormalizedState.maxInformationE_ne_bot_of_matrix_ne_zero τ
      (matrix_ne_zero_of_purifiedBall_of_smooth_ne_bot ρ hbot hball)
  have hxtop : ∀ x ∈ smoothInformationValueSet ρ radius, x ≠ ⊤ := by
    rintro x ⟨τ, hball, rfl⟩
    exact SubnormalizedState.maxInformationE_ne_top τ
  exact toReal_sInf_image hS hbot htop hxbot hxtop

/-- The smoothing-ball cost set is bounded below by zero. -/
theorem spectralCommunicationCostSet_bddBelow (ρ : SubnormalizedState (Prod a b))
    (epsilon radius : ℝ) : BddBelow (spectralCommunicationCostSet ρ epsilon radius) := by
  refine ⟨0, ?_⟩
  rintro q ⟨τ, hball, rfl⟩
  exact spectralCommunicationCost_nonneg τ epsilon

/-- The final smooth communication bound: the infimum of actual computed costs
is bounded by the real smooth max-information plus the QRST constants.  The
non-bottom guard is the exact real-valued domain condition; no optimal
smoothing state is assumed to exist. -/
theorem smoothSpectralCommunicationCost_le_smoothMaxInformationReal
    [Nonempty a] [Nonempty b] (ρ : SubnormalizedState (Prod a b))
    {epsilon radius : ℝ} (hepsilon0 : 0 < epsilon) (hepsilon1 : epsilon ≤ 1)
    (hradius0 : 0 ≤ radius)
    (hbot : ρ.smoothMaxInformationE radius hradius0 ≠ ⊥) :
    smoothSpectralCommunicationCost ρ epsilon radius ≤
      smoothMaxInformationReal ρ radius hradius0 / 2 +
        2 * log2 (1 / epsilon) + 4 + spectralLogLogOverhead (Fintype.card a) := by
  have hI : (smoothInformationRealSet ρ radius).Nonempty :=
    (smoothInformationValueSet_nonempty ρ hradius0).image _
  rw [smoothMaxInformationReal_eq_sInf ρ hradius0 hbot]
  unfold smoothSpectralCommunicationCost
  rw [show sInf (smoothInformationRealSet ρ radius) / 2 +
      2 * log2 (1 / epsilon) + 4 + spectralLogLogOverhead (Fintype.card a) =
    sInf (smoothInformationRealSet ρ radius) / 2 +
      (2 * log2 (1 / epsilon) + 4 + spectralLogLogOverhead (Fintype.card a)) by ring]
  apply sInf_le_half_sInf_add_of_forall
    (K := 2 * log2 (1 / epsilon) + 4 + spectralLogLogOverhead (Fintype.card a)) hI
    (spectralCommunicationCostSet_bddBelow ρ epsilon radius)
  rintro x ⟨v, ⟨τ, hball, rfl⟩, rfl⟩
  have hτ : τ.matrix ≠ 0 :=
    matrix_ne_zero_of_purifiedBall_of_smooth_ne_bot ρ hbot hball
  refine ⟨spectralCommunicationCost τ epsilon, ⟨τ, hball, rfl⟩, ?_⟩
  simpa only [SubnormalizedState.maxInformationReal, add_assoc] using
    spectralCommunicationCost_le_maxInformationReal τ hτ hepsilon0 hepsilon1

end SpectralBinning

end

end QIT


namespace QIT

universe u v

noncomputable section

namespace SubnormalizedState

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- Generalized fidelity with the zero subnormalized state is exactly the
source's trace defect. -/
theorem generalizedFidelity_zero (ρ : SubnormalizedState a) :
    ρ.generalizedFidelity (zero a) = 1 - ρ.matrix.trace.re := by
  rw [SubnormalizedState.generalizedFidelity_eq]
  simp [zero, Real.sq_sqrt (sub_nonneg.mpr ρ.trace_le_one)]

/-- Purified distance to the zero state is the square root of the source trace,
including genuinely subnormalized sources. -/
theorem purifiedDistance_zero (ρ : SubnormalizedState a) :
    ρ.purifiedDistance (zero a) = Real.sqrt ρ.matrix.trace.re := by
  rw [SubnormalizedState.purifiedDistance_eq, generalizedFidelity_zero]
  congr 1
  ring

end SubnormalizedState

namespace SpectralBinning

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Below the square-root-trace radius, no zero state lies in the smoothing
ball.  Hence every candidate has nonnegative max-information and the smooth
value is strictly above bottom. -/
theorem smoothMaxInformationE_ne_bot_of_radius_lt_sqrt_trace [Nonempty b]
    (ρ : SubnormalizedState (Prod a b)) {radius : ℝ} (hradius0 : 0 ≤ radius)
    (hradius : radius < Real.sqrt ρ.matrix.trace.re) :
    ρ.smoothMaxInformationE radius hradius0 ≠ ⊥ := by
  apply ne_of_gt ((EReal.bot_lt_coe (0 : ℝ)).trans_le ?_)
  apply le_csInf
  · exact ⟨ρ.maxInformationE, ρ, ρ.purifiedBall_self_of_nonneg hradius0, rfl⟩
  · rintro v ⟨τ, hball, rfl⟩
    apply SubnormalizedState.maxInformationE_nonneg_of_matrix_ne_zero
    intro hτ
    have hzero : τ = SubnormalizedState.zero (Prod a b) :=
      SubnormalizedState.ext (by simpa using hτ)
    rw [SubnormalizedState.purifiedBall_eq, hzero,
      SubnormalizedState.purifiedDistance_zero] at hball
    linarith

/-- The final smooth cost bound on its explicit nonzero-candidate domain.  For
normalized sources the side condition is precisely `radius < 1`. -/
theorem smoothSpectralCommunicationCost_le_of_radius_lt_sqrt_trace
    [Nonempty a] [Nonempty b] (ρ : SubnormalizedState (Prod a b))
    {epsilon radius : ℝ} (hepsilon0 : 0 < epsilon) (hepsilon1 : epsilon ≤ 1)
    (hradius0 : 0 ≤ radius) (hradius : radius < Real.sqrt ρ.matrix.trace.re) :
    smoothSpectralCommunicationCost ρ epsilon radius ≤
      smoothMaxInformationReal ρ radius hradius0 / 2 +
        2 * log2 (1 / epsilon) + 4 + spectralLogLogOverhead (Fintype.card a) :=
  smoothSpectralCommunicationCost_le_smoothMaxInformationReal ρ
    hepsilon0 hepsilon1 hradius0
    (smoothMaxInformationE_ne_bot_of_radius_lt_sqrt_trace ρ hradius0 hradius)

end SpectralBinning

end

end QIT


namespace QIT

universe u v w

noncomputable section

namespace SpectralBinning

variable {A : Type u} {A' : Type v} {R : Type w}
variable [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
variable [Fintype R] [DecidableEq R]

/-- The actual QRST bipartite source `ρ_{A'R}`, obtained by discarding only
Alice's kept register `A` from the associated `AA'R` source. -/
def stateSplittingAPrimeRMarginal
    (ρ : SubnormalizedState (Prod (Prod A A') R)) : SubnormalizedState (Prod A' R) :=
  ρ.applyTraceNonincreasingCP
    (MatrixMap.kron (MatrixMap.partialTraceA A A') (Channel.idChannel R).map)
    (MatrixMap.traceNonincreasingCP_kron_id (a := R)
      MatrixMap.partialTraceA_traceNonincreasingCP)

/-- Entries of the QRST source marginal sum exactly over the discarded kept
register, with the reference left untouched. -/
theorem stateSplittingAPrimeRMarginal_matrix_apply
    (ρ : SubnormalizedState (Prod (Prod A A') R))
    (x z : A') (r s : R) :
    (stateSplittingAPrimeRMarginal ρ).matrix (x, r) (z, s) =
      ∑ q : A, ρ.matrix ((q, x), r) ((q, z), s) := by
  change MatrixMap.kron (MatrixMap.partialTraceA A A')
    (Channel.idChannel R).map ρ.matrix (x, r) (z, s) = _
  rw [MatrixMap.kron_idChannel_apply_slice]
  rfl

/-- Discarding the kept register preserves the total source trace. -/
theorem stateSplittingAPrimeRMarginal_trace
    (ρ : SubnormalizedState (Prod (Prod A A') R)) :
    (stateSplittingAPrimeRMarginal ρ).matrix.trace = ρ.matrix.trace := by
  classical
  rw [Matrix.trace, Fintype.sum_prod_type]
  rw [Matrix.trace, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.diag]
  simp_rw [stateSplittingAPrimeRMarginal_matrix_apply]
  calc
    (∑ x : A', ∑ y : R, ∑ q : A, ρ.matrix ((q, x), y) ((q, x), y)) =
        ∑ x : A', ∑ q : A, ∑ y : R, ρ.matrix ((q, x), y) ((q, x), y) := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = ∑ q : A, ∑ x : A', ∑ y : R, ρ.matrix ((q, x), y) ((q, x), y) :=
      Finset.sum_comm

/-- A nonzero associated `AA'R` source has a nonzero `A'R` marginal. -/
theorem stateSplittingAPrimeRMarginal_matrix_ne_zero
    (ρ : SubnormalizedState (Prod (Prod A A') R)) (hρ : ρ.matrix ≠ 0) :
    (stateSplittingAPrimeRMarginal ρ).matrix ≠ 0 := by
  intro hzero
  have htrace_ne : ρ.matrix.trace.re ≠ 0 := by
    intro hre
    have htrace : ρ.matrix.trace = 0 := by
      apply Complex.ext
      · simpa using hre
      · simpa using ρ.trace_im_zero
    exact hρ ((Matrix.PosSemidef.trace_eq_zero_iff ρ.pos).mp htrace)
  apply htrace_ne
  rw [← stateSplittingAPrimeRMarginal_trace ρ, hzero]
  simp

/-- The computed communication bound for the actual QRST source uses
`I_max(A' : R)`, never `I_max(A' : AR)`. -/
theorem stateSplittingAPrimeRMarginal_communicationCost_le
    [Nonempty A'] [Nonempty R]
    (ρ : SubnormalizedState (Prod (Prod A A') R)) (hρ : ρ.matrix ≠ 0)
    {epsilon : ℝ} (hepsilon0 : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) :
    spectralCommunicationCost (stateSplittingAPrimeRMarginal ρ) epsilon ≤
      (stateSplittingAPrimeRMarginal ρ).maxInformationReal / 2 +
        2 * log2 (1 / epsilon) + 4 + spectralLogLogOverhead (Fintype.card A') :=
  spectralCommunicationCost_le_maxInformationReal _
    (stateSplittingAPrimeRMarginal_matrix_ne_zero ρ hρ) hepsilon0 hepsilon1

/-- Smooth computed communication cost for the actual `A'R` QRST source
marginal, on the explicit square-root-trace domain.  This auxiliary analytic
bound does not supply a nearby full `AA'R` purification or, by itself, an
operational smoothed state-splitting protocol. -/
theorem stateSplittingAPrimeRMarginal_smoothCommunicationCost_le
    [Nonempty A'] [Nonempty R]
    (ρ : SubnormalizedState (Prod (Prod A A') R))
    {epsilon radius : ℝ} (hepsilon0 : 0 < epsilon) (hepsilon1 : epsilon ≤ 1)
    (hradius0 : 0 ≤ radius) (hradius : radius < Real.sqrt ρ.matrix.trace.re) :
    smoothSpectralCommunicationCost (stateSplittingAPrimeRMarginal ρ) epsilon radius ≤
      smoothMaxInformationReal (stateSplittingAPrimeRMarginal ρ) radius hradius0 / 2 +
        2 * log2 (1 / epsilon) + 4 + spectralLogLogOverhead (Fintype.card A') := by
  apply smoothSpectralCommunicationCost_le_of_radius_lt_sqrt_trace
    _ hepsilon0 hepsilon1 hradius0
  rwa [stateSplittingAPrimeRMarginal_trace]

end SpectralBinning

end

end QIT


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u

noncomputable section

namespace SpectralBinning

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- The separate one-label projective measurement used for the trivial
transmitted-system case. -/
def singleOutcomePVM (a : Type u) [Fintype a] [DecidableEq a] :
    ProjectiveMeasurement Unit a where
  effects := fun _ => 1
  isHermitian := fun _ => by simp [Matrix.IsHermitian]
  idempotent := fun _ => Matrix.one_mul _
  orthogonal := by
    intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  sum_eq_one := by simp

/-- The trivial coherent isometry appends the single retained label. -/
def singleOutcomeCoherentIsometry (a : Type u) [Fintype a] [DecidableEq a] :
    ReferenceIsometry a (Prod a Unit) :=
  (singleOutcomePVM a).coherentFlagIsometry

@[simp]
theorem singleOutcomeCoherentIsometry_apply (x z : a) (i : Unit) :
    (singleOutcomeCoherentIsometry a).matrix (x, i) z = (1 : CMatrix a) x z :=
  rfl

/-- Appending the single coherent label and then discarding it recovers every
normalized source state exactly. -/
@[simp]
theorem singleOutcomeCoherentRecovery_applyState (ρ : State a) :
    ((Channel.traceOutRight a Unit).comp
      (Channel.ofReferenceIsometry (singleOutcomeCoherentIsometry a))).applyState ρ = ρ := by
  rw [Channel.applyState_comp, Channel.traceOutRight_applyState]
  apply State.ext
  change partialTraceB
    (MatrixMap.ofReferenceIsometry (singleOutcomeCoherentIsometry a) ρ.matrix) = ρ.matrix
  rw [MatrixMap.ofReferenceIsometry_apply]
  ext x z
  simp [singleOutcomeCoherentIsometry, ProjectiveMeasurement.coherentFlagIsometry,
    ProjectiveMeasurement.coherentFlagMatrix, singleOutcomePVM, partialTraceB,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]

omit [DecidableEq a] in
/-- Dimension one has zero retained-label overhead, by the separate branch of
its definition rather than by evaluating a logarithm at zero. -/
theorem spectralIndexOverhead_of_card_eq_one (ha : Fintype.card a = 1) :
    spectralIndexOverhead (Fintype.card a) = 0 := by
  rw [ha]
  exact spectralIndexOverhead_one

omit [DecidableEq a] in
/-- Dimension one likewise has no log-log overhead. -/
theorem spectralLogLogOverhead_of_card_eq_one (ha : Fintype.card a = 1) :
    spectralLogLogOverhead (Fintype.card a) = 0 := by
  rw [ha]
  exact spectralLogLogOverhead_one

/-- The one-label construction carries zero communication cost. -/
theorem singleOutcome_cost_eq_zero :
    positiveBranchCost (fun _ : Unit => 0) 0 = 0 := by
  simp [positiveBranchCost]

/-- The actual one-label coherent output, after its label is discarded, has zero
purified distance from the normalized input source. -/
theorem singleOutcome_purifiedDistance (ρ : State a) :
    (((Channel.traceOutRight a Unit).comp
      (Channel.ofReferenceIsometry (singleOutcomeCoherentIsometry a))).applyState
        ρ).toSubnormalized.purifiedDistance ρ.toSubnormalized = 0 := by
  rw [singleOutcomeCoherentRecovery_applyState]
  exact SubnormalizedState.purifiedDistance_self ρ.toSubnormalized

end SpectralBinning

end

end QIT


open scoped ComplexOrder MatrixOrder

namespace QIT

noncomputable section

namespace SpectralBinning

/-- The coordinate projective measurement on a finite basis. -/
def coordinatePVM (a : Type*) [Fintype a] [DecidableEq a] :
    ProjectiveMeasurement a a where
  effects := fun i => Matrix.diagonal (fun x => if x = i then (1 : ℂ) else 0)
  isHermitian := by
    intro i
    ext x z
    by_cases hxz : x = z
    · subst z
      simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal, hxz, Ne.symm hxz]
  idempotent := by
    intro i
    rw [Matrix.diagonal_mul_diagonal]
    ext x z
    by_cases hxz : x = z
    · subst z
      by_cases hi : x = i <;> simp [hi]
    · simp [Matrix.diagonal, hxz]
  orthogonal := by
    intro i j hij
    rw [Matrix.diagonal_mul_diagonal]
    ext x z
    by_cases hxz : x = z
    · subst z
      by_cases hxi : x = i
      · subst i
        simp [hij]
      · simp [hxi]
    · simp [Matrix.diagonal, hxz]
  sum_eq_one := by
    ext x z
    rw [Matrix.sum_apply]
    by_cases hxz : x = z
    · subst z
      rw [Finset.sum_eq_single x]
      · simp
      · intro i _ hix
        simp [Matrix.diagonal, Ne.symm hix]
      · simp
    · rw [show (1 : CMatrix a) x z = 0 by simp [hxz]]
      exact Finset.sum_eq_zero fun i _ => by simp [Matrix.diagonal, hxz]

/-- An equal superposition of the two Boolean coordinate vectors. -/
def boolPlus : PureVector Bool where
  amp := fun _ => ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹)
  trace_rankOne_eq_one := by
    have hc : (((((Real.sqrt 2 : ℝ) : ℂ))⁻¹) *
        star ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹)) = (1 / 2 : ℂ) := by
      simp only [Complex.star_def, Complex.conj_inv, Complex.conj_ofReal]
      rw [← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hc' : (((((Real.sqrt 2 : ℝ) : ℂ))⁻¹) *
        ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹)) = (1 / 2 : ℂ) := by
      simpa only [Complex.star_def, Complex.conj_inv, Complex.conj_ofReal] using hc
    rw [rankOneMatrix_trace]
    simp [dotProduct, hc']

/-- The coherent flag preserves a nonzero cross-outcome density-matrix entry
for the equal superposition. -/
theorem coherentFlag_cross_outcome_ne_zero :
    rankOneMatrix ((coordinatePVM Bool).coherentFlagMatrix.mulVec boolPlus.amp)
      (false, false) (true, true) = (1 / 2 : ℂ) := by
  have hc : (((((Real.sqrt 2 : ℝ) : ℂ))⁻¹) *
      star ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹)) = (1 / 2 : ℂ) := by
    simp only [Complex.star_def, Complex.conj_inv, Complex.conj_ofReal]
    rw [← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [rankOneMatrix_apply]
  have hfalse : (coordinatePVM Bool).coherentFlagMatrix.mulVec boolPlus.amp
      (false, false) = ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹) := by
    simp [ProjectiveMeasurement.coherentFlagMatrix, Matrix.mulVec, dotProduct,
      coordinatePVM, boolPlus, Matrix.diagonal]
  have htrue : (coordinatePVM Bool).coherentFlagMatrix.mulVec boolPlus.amp
      (true, true) = ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹) := by
    simp [ProjectiveMeasurement.coherentFlagMatrix, Matrix.mulVec, dotProduct,
      coordinatePVM, boolPlus, Matrix.diagonal]
  rw [hfalse, htrue]
  exact hc

/-- The destructive outcome-recording channel kills exactly that
cross-outcome entry. -/
theorem flaggedPinching_cross_outcome_eq_zero :
    (coordinatePVM Bool).flaggedPinchingChannel.map boolPlus.state.matrix
      (false, false) (true, true) = 0 := by
  rw [ProjectiveMeasurement.flaggedPinchingChannel_map_apply]
  simp

end SpectralBinning

end

end QIT
