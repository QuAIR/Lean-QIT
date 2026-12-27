/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.FQSW.Core
public import QIT.Protocols.FQSW.OneShot
public import QIT.OneShot.Decoupling.MinEntropy
public import QIT.OneShot.MaxInformation.DataProcessing
public import QIT.OneShot.Smooth
public import QIT.OneShot.SmoothEndpoint.Subnormalized
public import QIT.States.MaximallyMixed
public import QIT.States.PosSqrt
public import QIT.States.Subnormalized
public import QIT.States.TraceNorm.Distance
public import QIT.Channels.Diamond
public import QIT.States.Schatten
public import QIT.Util.Matrix.PosSqrt
public import QIT.States.TraceNorm.Variational
public import QIT.States.Geometry.Fidelity
public import QIT.States.Geometry.PureTargetFidelity
public import QIT.States.Purification.PureGeometry
public import QIT.States.Purification.ReferenceUnitary
public import QIT.States.Purification.Equivalence
public import QIT.States.MaximallyEntangled
public import QIT.States.Purification.Uhlmann
public import QIT.States.Purification.Conditioning
public import QIT.States.Geometry.FuchsVdG
public import QIT.States.Geometry.PurifiedDistance
public import QIT.Information.Entropy.Log2Lemmas

/-!
# One-shot coherent merging

Quantum state merging in the sense of Berta, Christandl and Renner: for a
pure source `ρ_{ABR}`, Alice compresses her register onto the spectral support
of `ρ_A`, applies an isometry that decouples her kept register from the
reference, transmits the remaining register, and Bob applies a second isometry
chosen by Uhlmann's theorem.  The output approximates the source together
with a maximally entangled state shared between Alice's kept register and a
register on Bob's side.  The communication cost and the entanglement gain are
controlled by the Rényi zero entropy and the conditional min-entropy of the
source [BertaChristandlRenner2009Qrst, QRST_v18.tex:265-303].

Alice's register is first restricted to the support of its reduced state, as
in the source proof; consequently her operation is a compression followed by
an isometry rather than an isometry of the original register.  Bob's half of
the maximally entangled state is allowed to be larger than Alice's kept
register, which is what the definition requires (a stated Schmidt rank), and
it is what lets the Uhlmann isometry exist for every source.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder NNReal

namespace QIT

universe u v w x y z

noncomputable section

section KroneckerOne

variable {a : Type u} {d : Type x} {s : Type w}
variable [Fintype a] [DecidableEq a] [Fintype d] [DecidableEq d] [Fintype s] [DecidableEq s]

/-- The square matrix `E ⊗ 1` on `A × S`, written entrywise. -/
def kroneckerOneRight (E : CMatrix a) : CMatrix (Prod a s) :=
  fun x y => E x.1 y.1 * (if x.2 = y.2 then (1 : ℂ) else 0)

/-- The rectangular matrix `E ⊗ 1` from `D × S` to `A × S`, written
entrywise. -/
def kroneckerOneRect (E : Matrix a d ℂ) : Matrix (Prod a s) (Prod d s) ℂ :=
  fun x y => E x.1 y.1 * (if x.2 = y.2 then (1 : ℂ) else 0)

omit [Fintype a] [DecidableEq a] [Fintype d] [Fintype s] in
/-- The entrywise square matrix `E ⊗ 1` is the Kronecker product. -/
theorem kroneckerOneRight_eq (E : CMatrix a) :
    kroneckerOneRight (s := s) E = Matrix.kronecker E (1 : CMatrix s) := by
  ext x y
  simp [kroneckerOneRight, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]

omit [DecidableEq a] [DecidableEq d] [Fintype a] in
/-- A rectangular `E ⊗ 1` times its conjugate transpose is `E` times its
conjugate transpose, tensored with `1`. -/
theorem kroneckerOneRect_mul_conjTranspose (E : Matrix a d ℂ) :
    kroneckerOneRect (s := s) E * Matrix.conjTranspose (kroneckerOneRect (s := s) E) =
      kroneckerOneRight (E * Matrix.conjTranspose E) := by
  ext x y
  show ∑ z : Prod d s, kroneckerOneRect E x z * star (kroneckerOneRect E y z) = _
  rw [kroneckerOneRight, Matrix.mul_apply]
  by_cases h : x.2 = y.2
  · simp only [kroneckerOneRect, h, ite_true, mul_one, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single x.2]
    · simp [h]
    · intro z _ hz
      have hy : y.2 ≠ z := fun hz2 => hz (h.trans hz2).symm
      simp [hy]
    · simp
  · have hz : ∀ z : Prod d s, kroneckerOneRect E x z * star (kroneckerOneRect E y z) = 0 := by
      intro z
      simp only [kroneckerOneRect]
      by_cases h1 : x.2 = z.2
      · have h2 : ¬ y.2 = z.2 := fun h2 => h (h1.trans h2.symm)
        simp only [h1, ite_true, mul_one, h2, ite_false, mul_zero, star_zero]
      · simp only [h1, ite_false, mul_zero, zero_mul]
    simp only [hz, Finset.sum_const_zero, h, ite_false, mul_zero]

omit [DecidableEq a] in
/-- Entry form of multiplying a vector by `E ⊗ 1`. -/
theorem kroneckerOneRight_mulVec (E : CMatrix a) (v : Prod a s → ℂ) (x : Prod a s) :
    (kroneckerOneRight (s := s) E).mulVec v x = ∑ k, E x.1 k * v (k, x.2) := by
  simp only [Matrix.mulVec, dotProduct, kroneckerOneRight, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single x.2]
  · simp only [ite_true]
  · intro z _ hz
    simp only [hz.symm, ite_false]
  · simp

omit [DecidableEq a] [DecidableEq d] [Fintype a] in
/-- Entry form of multiplying a vector by a rectangular `E ⊗ 1`. -/
theorem kroneckerOneRect_mulVec (E : Matrix a d ℂ) (v : Prod d s → ℂ) (x : Prod a s) :
    (kroneckerOneRect (s := s) E).mulVec v x = ∑ k, E x.1 k * v (k, x.2) := by
  simp only [Matrix.mulVec, dotProduct, kroneckerOneRect, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single x.2]
  · simp only [ite_true]
  · intro z _ hz
    simp only [hz.symm, ite_false]
  · simp

omit [DecidableEq a] [DecidableEq d] [Fintype d] in
/-- Entry form of multiplying a vector by the conjugate transpose of a rectangular
`E ⊗ 1`. -/
theorem kroneckerOneRect_conjTranspose_mulVec (E : Matrix a d ℂ) (v : Prod a s → ℂ)
    (x : Prod d s) :
    (Matrix.conjTranspose (kroneckerOneRect (s := s) E)).mulVec v x =
      ∑ k, star (E k x.1) * v (k, x.2) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, kroneckerOneRect,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single x.2]
  · simp only [ite_true, mul_one]
  · intro z _ hz
    simp only [hz, ite_false, mul_zero, star_zero, zero_mul]
  · simp

end KroneckerOne

section PureIndex

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- A pure vector lives on a nonempty register. -/
theorem PureVector.nonempty_index (ψ : PureVector ι) : Nonempty ι :=
  ψ.state.nonempty

end PureIndex

section SourceSupport

variable {c : Type x} {d : Type y} {a' : Type z}
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
variable [Fintype a'] [DecidableEq a']

omit [Fintype a'] [DecidableEq a'] in
/-- Entry form of applying a reference isometry to the left factor of a
matrix. -/
theorem ReferenceIsometry.applyMatrix_apply (V : ReferenceIsometry c d)
    (X : CMatrix (Prod c a')) (x y : Prod d a') :
    V.applyMatrix X x y =
      ∑ j, ∑ i, V.matrix x.1 i * (X (i, x.2) (j, y.2) * Matrix.conjTranspose V.matrix j y.1) := by
  simp [ReferenceIsometry.applyMatrix, ReferenceIsometry.targetBlock, Matrix.mul_apply,
    Finset.sum_mul, mul_assoc]

omit [Fintype a'] [DecidableEq a'] in
/-- Scaling a matrix commutes with applying a reference isometry. -/
theorem ReferenceIsometry.applyMatrix_smul (V : ReferenceIsometry c d) (w : ℝ)
    (X : CMatrix (Prod c a')) (x y : Prod d a') :
    V.applyMatrix (w • X) x y = w • V.applyMatrix X x y := by
  simp only [ReferenceIsometry.applyMatrix_apply, Matrix.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Algebra.smul_def]
  ring

/-- A triple sum does not depend on the order of summation. -/
theorem sum_three_comm {α β γ ζ : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid ζ]
    (f : α → β → γ → ζ) :
    (∑ x : α, ∑ y : β, ∑ z : γ, f x y z) = (∑ y : β, ∑ z : γ, ∑ x : α, f x y z) :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

variable {a : Type u} {b : Type v} {r : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]

/-- The source with Alice's register first: `A × (B × R)`. -/
def coherentMergingAliceInput (ψ : PureVector (Prod (Prod a b) r)) :
    PureVector (Prod a (Prod b r)) :=
  ψ.reindex (fqswSourceToAliceInputEquiv a b r)

/-- Entry form of the source in Alice-input layout. -/
theorem coherentMergingAliceInput_amp (ψ : PureVector (Prod (Prod a b) r)) (k : a) (j : b)
    (s : r) :
    (coherentMergingAliceInput ψ).amp (k, (j, s)) = ψ.amp ((k, j), s) :=
  rfl

/-- The `AR` marginal of the source, in the convention of the fully quantum
Slepian--Wolf modules. -/
@[reducible] def coherentMergingReferenceMarginal (ψ : PureVector (Prod (Prod a b) r)) :
    State (Prod a r) :=
  adhwFQSWARState ψ

/-- Entry form of the `AR` marginal of the source. -/
theorem coherentMergingReferenceMarginal_matrix (ψ : PureVector (Prod (Prod a b) r))
    (x y : Prod a r) :
    (coherentMergingReferenceMarginal ψ).matrix x y =
      ∑ j : b, ψ.amp ((x.1, j), x.2) * star (ψ.amp ((y.1, j), y.2)) := by
  simp [coherentMergingReferenceMarginal, adhwFQSWARState, State.coherentTransferReferenceState]

/-- Alice's compressed register: the positive spectral support of `ρ_A`. -/
@[reducible] def coherentMergingSourceSupport (ψ : PureVector (Prod (Prod a b) r)) : Type u :=
  psdSupportIndex (coherentMergingAliceInput ψ).state.marginalA.matrix
    (coherentMergingAliceInput ψ).state.marginalA.pos

/-- The compressed register is finite. -/
instance (ψ : PureVector (Prod (Prod a b) r)) :
    Fintype (coherentMergingSourceSupport ψ) :=
  psdSupportIndex_fintype _ _

/-- The compressed register has decidable equality. -/
instance (ψ : PureVector (Prod (Prod a b) r)) :
    DecidableEq (coherentMergingSourceSupport ψ) :=
  psdSupportIndex_decidableEq _ _

/-- The canonical support isometry `Â → A`. -/
def coherentMergingSupportIsometry (ψ : PureVector (Prod (Prod a b) r)) :
    ReferenceIsometry (coherentMergingSourceSupport ψ) a :=
  State.psdSupportReferenceIsometry _ _

/-- The range projector of the support isometry, tensored with the identity
on `B × R`. -/
def coherentMergingAliceRangeProjector (ψ : PureVector (Prod (Prod a b) r)) :
    CMatrix (Prod a (Prod b r)) :=
  kroneckerOneRight
    ((coherentMergingSupportIsometry ψ).matrix *
      Matrix.conjTranspose (coherentMergingSupportIsometry ψ).matrix)

/-- The range projector is the spectral support projector of `ρ_A ⊗ 1`. -/
theorem coherentMergingAliceRangeProjector_eq (ψ : PureVector (Prod (Prod a b) r)) :
    coherentMergingAliceRangeProjector ψ =
      (psdInvSqrt
          (Matrix.kronecker (coherentMergingAliceInput ψ).state.marginalA.matrix
            (1 : CMatrix (Prod b r)))
          (((coherentMergingAliceInput ψ).state.marginalA.pos).kronecker
            (Matrix.PosSemidef.one : (1 : CMatrix (Prod b r)).PosSemidef)).isHermitian *
        Matrix.kronecker (coherentMergingAliceInput ψ).state.marginalA.matrix
          (1 : CMatrix (Prod b r)) *
        psdInvSqrt
          (Matrix.kronecker (coherentMergingAliceInput ψ).state.marginalA.matrix
            (1 : CMatrix (Prod b r)))
          (((coherentMergingAliceInput ψ).state.marginalA.pos).kronecker
            (Matrix.PosSemidef.one : (1 : CMatrix (Prod b r)).PosSemidef)).isHermitian) := by
  rw [coherentMergingAliceRangeProjector, kroneckerOneRight_eq]
  refine Eq.trans ?_
    (SubnormalizedState.supportProjector_kronecker (coherentMergingAliceInput ψ).state.marginalA.pos
      (Matrix.PosSemidef.one : (1 : CMatrix (Prod b r)).PosSemidef)).symm
  congr 1
  · exact psdSupportIsometry_mul_conjTranspose_eq_supportProjector _ _
  · simp [psdInvSqrt_one]

/-- The range projector fixes the source matrix from both sides. -/
theorem coherentMergingAliceRangeProjector_fixes (ψ : PureVector (Prod (Prod a b) r)) :
    (coherentMergingAliceRangeProjector ψ * rankOneMatrix (coherentMergingAliceInput ψ).amp =
        rankOneMatrix (coherentMergingAliceInput ψ).amp ∧
      rankOneMatrix (coherentMergingAliceInput ψ).amp * coherentMergingAliceRangeProjector ψ =
        rankOneMatrix (coherentMergingAliceInput ψ).amp) := by
  have hS : Matrix.Supports (coherentMergingAliceInput ψ).state.matrix
      (Matrix.kronecker (coherentMergingAliceInput ψ).state.marginalA.matrix
        (1 : CMatrix (Prod b r))) :=
    SubnormalizedState.supports_marginalA_kronecker_one
      (coherentMergingAliceInput ψ).state.toSubnormalized
  have hfix := supportProjector_fixes_of_supports (coherentMergingAliceInput ψ).state.pos
    ((coherentMergingAliceInput ψ).state.marginalA.pos.kronecker
      (Matrix.PosSemidef.one : (1 : CMatrix (Prod b r)).PosSemidef)) hS
  simp only at hfix
  rw [coherentMergingAliceRangeProjector_eq ψ]
  exact hfix

/-- The range projector fixes the source amplitudes. -/
theorem coherentMergingAliceRangeProjector_apply (ψ : PureVector (Prod (Prod a b) r))
    (k : a) (s : Prod b r) :
    ∑ k', ((coherentMergingSupportIsometry ψ).matrix *
        Matrix.conjTranspose (coherentMergingSupportIsometry ψ).matrix) k k' *
        (coherentMergingAliceInput ψ).amp (k', s) =
      (coherentMergingAliceInput ψ).amp (k, s) := by
  have h1 : ∑ i, star ((coherentMergingAliceInput ψ).amp i) *
      (coherentMergingAliceInput ψ).amp i = 1 := by
    have h := (coherentMergingAliceInput ψ).trace_rankOne_eq_one
    rw [rankOneMatrix_trace] at h
    simp only [dotProduct] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hv : (rankOneMatrix (coherentMergingAliceInput ψ).amp).mulVec
      (coherentMergingAliceInput ψ).amp = (coherentMergingAliceInput ψ).amp := by
    funext x
    simp only [Matrix.mulVec, dotProduct, rankOneMatrix_apply]
    simp only [mul_assoc, ← Finset.mul_sum, h1, mul_one]
  have h2 : (coherentMergingAliceRangeProjector ψ).mulVec
      ((rankOneMatrix (coherentMergingAliceInput ψ).amp).mulVec
        (coherentMergingAliceInput ψ).amp) =
      (rankOneMatrix (coherentMergingAliceInput ψ).amp).mulVec
        (coherentMergingAliceInput ψ).amp := by
    rw [Matrix.mulVec_mulVec, (coherentMergingAliceRangeProjector_fixes ψ).1]
  have h := congrFun h2 (k, s)
  rw [hv] at h
  rw [← h, coherentMergingAliceRangeProjector, kroneckerOneRight_mulVec]

/-- The compressed amplitudes have unit norm. -/
theorem coherentMergingCompressedAliceInput_trace (ψ : PureVector (Prod (Prod a b) r)) :
    (rankOneMatrix (fun x : Prod (coherentMergingSourceSupport ψ) (Prod b r) =>
      ∑ k, star ((coherentMergingSupportIsometry ψ).matrix k x.1) *
        (coherentMergingAliceInput ψ).amp (k, x.2))).trace = 1 := by
  have hA : (fun x : Prod (coherentMergingSourceSupport ψ) (Prod b r) =>
      ∑ k, star ((coherentMergingSupportIsometry ψ).matrix k x.1) *
        (coherentMergingAliceInput ψ).amp (k, x.2)) =
      (Matrix.conjTranspose
        (kroneckerOneRect (coherentMergingSupportIsometry ψ).matrix)).mulVec
        (coherentMergingAliceInput ψ).amp :=
    funext fun x => (kroneckerOneRect_conjTranspose_mulVec _ _ x).symm
  rw [hA, rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_cycle]
  rw [kroneckerOneRect_mul_conjTranspose,
    show kroneckerOneRight
        ((coherentMergingSupportIsometry ψ).matrix *
          Matrix.conjTranspose (coherentMergingSupportIsometry ψ).matrix) =
      coherentMergingAliceRangeProjector ψ from rfl,
    (coherentMergingAliceRangeProjector_fixes ψ).1]
  exact (coherentMergingAliceInput ψ).trace_rankOne_eq_one

/-- The source with Alice's register compressed to its support. -/
def coherentMergingCompressedAliceInput (ψ : PureVector (Prod (Prod a b) r)) :
    PureVector (Prod (coherentMergingSourceSupport ψ) (Prod b r)) where
  amp x :=
    ∑ k, star ((coherentMergingSupportIsometry ψ).matrix k x.1) *
      (coherentMergingAliceInput ψ).amp (k, x.2)
  trace_rankOne_eq_one := coherentMergingCompressedAliceInput_trace ψ

/-- Re-expanding the compressed source by the support isometry returns the
source. -/
theorem coherentMergingSupportIsometry_applyPureVector (ψ : PureVector (Prod (Prod a b) r)) :
    (coherentMergingSupportIsometry ψ).applyPureVector
      (coherentMergingCompressedAliceInput ψ) = coherentMergingAliceInput ψ := by
  apply PureVector.ext_amp
  funext x
  let W : Prod a (Prod b r) → ℂ := fun z' => (coherentMergingAliceInput ψ).amp (z'.1, x.2)
  have h1 : ∀ i : coherentMergingSourceSupport ψ,
      (coherentMergingCompressedAliceInput ψ).amp (i, x.2) =
        (Matrix.conjTranspose (kroneckerOneRect (coherentMergingSupportIsometry ψ).matrix)).mulVec
          W (i, x.2) :=
    fun i => (kroneckerOneRect_conjTranspose_mulVec _ W (i, x.2)).symm
  show (coherentMergingSupportIsometry ψ).matrix.mulVec
      (fun i => (coherentMergingCompressedAliceInput ψ).amp (i, x.2)) x.1 = _
  simp only [Matrix.mulVec, dotProduct]
  simp only [h1]
  have hfold : (kroneckerOneRect (coherentMergingSupportIsometry ψ).matrix).mulVec
      ((Matrix.conjTranspose
        (kroneckerOneRect (coherentMergingSupportIsometry ψ).matrix)).mulVec W) x =
      ∑ i, (coherentMergingSupportIsometry ψ).matrix x.1 i *
        (Matrix.conjTranspose (kroneckerOneRect (coherentMergingSupportIsometry ψ).matrix)).mulVec
          W (i, x.2) :=
    kroneckerOneRect_mulVec _ _ x
  rw [← hfold, Matrix.mulVec_mulVec, kroneckerOneRect_mul_conjTranspose,
    show kroneckerOneRight
        ((coherentMergingSupportIsometry ψ).matrix *
          Matrix.conjTranspose (coherentMergingSupportIsometry ψ).matrix) =
      coherentMergingAliceRangeProjector ψ from rfl,
    coherentMergingAliceRangeProjector, kroneckerOneRight_mulVec]
  exact coherentMergingAliceRangeProjector_apply ψ x.1 x.2

/-- The compressed source in the standard layout `(Â × B) × R`. -/
def coherentMergingCompressedSource (ψ : PureVector (Prod (Prod a b) r)) :
    PureVector (Prod (Prod (coherentMergingSourceSupport ψ) b) r) :=
  (coherentMergingCompressedAliceInput ψ).reindex
    (fqswSourceToAliceInputEquiv (coherentMergingSourceSupport ψ) b r).symm

/-- In Alice-input layout the compressed source is the compressed amplitude vector. -/
theorem coherentMergingAliceInput_compressedSource (ψ : PureVector (Prod (Prod a b) r)) :
    coherentMergingAliceInput (coherentMergingCompressedSource ψ) =
      coherentMergingCompressedAliceInput ψ := by
  apply PureVector.ext_amp
  funext x
  rfl

/-- Re-expanding the compressed source by the support isometry returns the
source, entrywise in the standard layout. -/
theorem coherentMerging_lift_amp (ψ : PureVector (Prod (Prod a b) r)) (k : a) (j : b) (s : r) :
    ψ.amp ((k, j), s) =
      ∑ x, (coherentMergingSupportIsometry ψ).matrix k x *
        (coherentMergingCompressedSource ψ).amp ((x, j), s) := by
  have h := congrArg PureVector.amp (coherentMergingSupportIsometry_applyPureVector ψ)
  have h2 := congrFun h (k, (j, s))
  rw [show ψ.amp ((k, j), s) = (coherentMergingAliceInput ψ).amp (k, (j, s)) from rfl, ← h2]
  have hhat : ∀ x : coherentMergingSourceSupport ψ,
      (coherentMergingCompressedSource ψ).amp ((x, j), s) =
        (coherentMergingCompressedAliceInput ψ).amp (x, (j, s)) := by
    intro x
    rw [show (coherentMergingCompressedSource ψ).amp ((x, j), s) =
      (coherentMergingAliceInput (coherentMergingCompressedSource ψ)).amp (x, (j, s)) from rfl,
      coherentMergingAliceInput_compressedSource ψ]
  simp only [hhat, ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp,
    Matrix.mulVec, dotProduct]

/-- Applying the support isometry to the `AR` marginal of the compressed
source returns the `AR` marginal of the source. -/
theorem coherentMergingCompressedSource_referenceMarginal_sourceIsometryApply
    (ψ : PureVector (Prod (Prod a b) r)) :
    SubnormalizedState.sourceIsometryApply
      ((coherentMergingReferenceMarginal (coherentMergingCompressedSource ψ)).toSubnormalized)
      (coherentMergingSupportIsometry ψ) =
      (coherentMergingReferenceMarginal ψ).toSubnormalized := by
  apply SubnormalizedState.ext
  refine Matrix.ext fun x y => ?_
  simp only [SubnormalizedState.sourceIsometryApply_matrix, State.toSubnormalized_matrix,
    ReferenceIsometry.applyMatrix_apply, coherentMergingReferenceMarginal_matrix]
  have hr (j : b) : star (ψ.amp ((y.1, j), y.2)) =
      ∑ i : coherentMergingSourceSupport ψ,
        star ((coherentMergingCompressedSource ψ).amp ((i, j), y.2)) *
          star ((coherentMergingSupportIsometry ψ).matrix y.1 i) := by
    rw [coherentMerging_lift_amp ψ y.1 j y.2]
    simp only [star_sum, star_mul]
  simp only [hr]
  simp only [coherentMerging_lift_amp ψ, Finset.sum_mul, Finset.mul_sum, mul_assoc,
    Matrix.conjTranspose_apply]
  rw [sum_three_comm (α := coherentMergingSourceSupport ψ) (β := coherentMergingSourceSupport ψ)
    (γ := b) (ζ := ℂ)]
  rw [sum_three_comm (α := coherentMergingSourceSupport ψ) (β := b)
    (γ := coherentMergingSourceSupport ψ) (ζ := ℂ)]

/-- Applying the support isometry to the scaled `AR` marginal of the compressed source
returns the scaled `AR` marginal of the source. -/
theorem coherentMergingCompressedSource_referenceMarginal_sourceIsometryApply_smul
    (ψ : PureVector (Prod (Prod a b) r)) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    SubnormalizedState.sourceIsometryApply
      (SubnormalizedState.ofStateScale
        (coherentMergingReferenceMarginal (coherentMergingCompressedSource ψ)) w hw0 hw1)
      (coherentMergingSupportIsometry ψ) =
      SubnormalizedState.ofStateScale (coherentMergingReferenceMarginal ψ) w hw0 hw1 := by
  have key : (coherentMergingSupportIsometry ψ).applyMatrix
      (coherentMergingReferenceMarginal (coherentMergingCompressedSource ψ)).matrix =
      (coherentMergingReferenceMarginal ψ).matrix := by
    have h := congrArg SubnormalizedState.matrix
      (coherentMergingCompressedSource_referenceMarginal_sourceIsometryApply ψ)
    simpa only [SubnormalizedState.sourceIsometryApply_matrix, State.toSubnormalized_matrix] using h
  apply SubnormalizedState.ext
  rw [SubnormalizedState.sourceIsometryApply_matrix, SubnormalizedState.ofStateScale_matrix,
    SubnormalizedState.ofStateScale_matrix]
  refine Matrix.ext fun x y => ?_
  rw [ReferenceIsometry.applyMatrix_smul _ _ _ x y]
  simp only [Matrix.smul_apply]
  rw [key]

/-- A pure tripartite source cannot live on an empty reference register. -/
theorem coherentMerging_reference_nonempty (ψ : PureVector (Prod (Prod a b) r)) :
    Nonempty r :=
  ψ.nonempty_index.elim fun x => ⟨x.2⟩

/-- The spectral support of Alice's reduced state is nonempty. -/
theorem coherentMergingSourceSupport_nonempty (ψ : PureVector (Prod (Prod a b) r)) :
    Nonempty (coherentMergingSourceSupport ψ) :=
  psdSupportIndex_nonempty_of_ne_zero _ (fun hz => by
    have h := (coherentMergingAliceInput ψ).state.marginalA.trace_eq_one
    rw [hz] at h
    simp at h)

/-- The number of nonzero eigenvalues of Alice's reduced state is at most the
dimension of Alice's register. -/
theorem coherentMergingSourceSupport_card_le (ψ : PureVector (Prod (Prod a b) r)) :
    Fintype.card (coherentMergingSourceSupport ψ) ≤ Fintype.card a :=
  Fintype.card_subtype_le _

/-- The cardinality of the compressed register is the rank of Alice's reduced
state, that is, its number of nonzero eigenvalues. -/
theorem coherentMergingSourceSupport_card_eq_rank
    (ψ : PureVector (Prod (Prod a b) r)) :
    Fintype.card (coherentMergingSourceSupport ψ) =
      (coherentMergingAliceInput ψ).state.marginalA.matrix.rank :=
  (Matrix.rank_eq_card_psdSupportIndex _ _).symm

end SourceSupport

section ScaledFidelity

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The generalized fidelity of two normalized states scaled by the same
weight: the overlap term scales with the weight and the remaining mass
contributes `(1 - w)`. -/
theorem SubnormalizedState.generalizedFidelity_ofStateScale_self
    (ρ σ : State ι) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (SubnormalizedState.ofStateScale ρ w hw0 hw1).generalizedFidelity
        (SubnormalizedState.ofStateScale σ w hw0 hw1) =
      (w * ρ.fidelity σ + (1 - w)) ^ 2 := by
  rw [SubnormalizedState.generalizedFidelity_eq, SubnormalizedState.ofStateScale_matrix,
    SubnormalizedState.ofStateScale_matrix]
  have hρ : ρ.matrix.trace.re = 1 := by
    rw [ρ.trace_eq_one]
    norm_num
  have hσ : σ.matrix.trace.re = 1 := by
    rw [σ.trace_eq_one]
    norm_num
  have hsqrtρ :
      psdSqrt (w • ρ.matrix) = ((Real.sqrt w : ℝ) : ℂ) • ρ.sqrtMatrix := by
    simpa [State.sqrtMatrix] using psdSqrt_real_smul hw0 ρ.pos
  have hsqrtσ :
      psdSqrt (w • σ.matrix) = ((Real.sqrt w : ℝ) : ℂ) • σ.sqrtMatrix := by
    simpa [State.sqrtMatrix] using psdSqrt_real_smul hw0 σ.pos
  have hproduct :
      psdSqrt (w • ρ.matrix) * psdSqrt (w • σ.matrix) =
        (((Real.sqrt w * Real.sqrt w : ℝ) : ℂ) • (ρ.sqrtMatrix * σ.sqrtMatrix)) := by
    rw [hsqrtρ, hsqrtσ]
    ext i j
    simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc, mul_left_comm]
  have htrρ : (Matrix.trace (w • ρ.matrix)).re = w := by
    simp [hρ]
  have htrσ : (Matrix.trace (w • σ.matrix)).re = w := by
    simp [hσ]
  have hnorm : traceNorm (ρ.sqrtMatrix * σ.sqrtMatrix) = ρ.fidelity σ := rfl
  rw [hproduct, traceNorm_real_smul_eq
    (mul_nonneg (Real.sqrt_nonneg w) (Real.sqrt_nonneg w)), htrρ, htrσ, hnorm]
  have hw1' : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  rw [Real.sqrt_mul hw1', Real.mul_self_sqrt hw1', Real.mul_self_sqrt hw0]

/-- The squared fidelity of two pure states is the squared modulus of their
overlap. -/
theorem PureVector.state_squaredFidelity_eq_overlapSq (φ χ : PureVector ι) :
    φ.state.squaredFidelity χ.state = φ.overlapSq χ := by
  rw [State.squaredFidelity_pure_right_eq_trace, PureVector.state_matrix,
    PureVector.state_matrix, PureVector.rankOneMatrix_mul_trace_re_eq_overlapSq]

/-- The purified distance of two pure states is the sine distance
`sqrt (1 - |⟨φ|χ⟩|²)`. -/
theorem PureVector.state_purifiedDistance_eq (φ χ : PureVector ι) :
    φ.state.purifiedDistance χ.state = Real.sqrt (1 - φ.overlapSq χ) := by
  rw [State.purifiedDistance_eq, PureVector.state_squaredFidelity_eq_overlapSq]

end ScaledFidelity

section SharpUhlmann

variable {r₁ : Type u} {r₂ : Type v} {α : Type w}

/-- Sharp form of Uhlmann's theorem for two purifications with different
references.  If the reference of the ideal purification `Θ` can hold both the
purified system and the reference of `Ψ`, some isometry maps `Ψ` to a
purification whose squared overlap with `Θ` is the squared fidelity of the
purified states [Tomamichel2015FiniteResources, metric.tex:314-327]. -/
theorem PureVector.exists_referenceIsometry_applyPureVector_overlapSq_eq_squaredFidelity
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂] [Fintype α] [DecidableEq α]
    {ρ σ : State α}
    {Ψ : PureVector (Prod r₁ α)} {Θ : PureVector (Prod r₂ α)}
    (hΨ : Ψ.Purifies ρ) (hΘ : Θ.Purifies σ)
    (hcardIdeal : Fintype.card α ≤ Fintype.card r₂)
    (hcardRef : Fintype.card r₁ ≤ Fintype.card r₂) :
    ∃ V : ReferenceIsometry r₁ r₂, (V.applyPureVector Ψ).overlapSq Θ = ρ.squaredFidelity σ := by
  obtain ⟨Φ, hΦ, hov⟩ :=
    PureVector.exists_purification_with_overlapSq_eq_squaredFidelity hΘ hcardIdeal
  obtain ⟨V, hV⟩ :=
    PureVector.exists_referenceIsometry_applyPureVector_eq_of_purifies_same_state hΨ hΦ hcardRef
  refine ⟨V, ?_⟩
  rw [hV.symm, PureVector.overlapSq_comm, hov, State.squaredFidelity_comm_of_uhlmann]

end SharpUhlmann

section Decoupling

variable {c : Type u} {b : Type v} {r : Type w} {s : Type x} {e : Type y} {q : Type z}
variable [Fintype c] [DecidableEq c] [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
variable [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e] [Fintype q] [DecidableEq q]

/-- The reference isometry of a unitary on `e × q`. -/
def coherentMergingUnitaryIsometry (U : Matrix.unitaryGroup (Prod e q) ℂ) :
    ReferenceIsometry (Prod e q) (Prod e q) :=
  ReferenceUnitary.toReferenceIsometry ({ matrix := U } : ReferenceUnitary (Prod e q))

/-- Alice's isometry induced by a unitary on `e × q`: the compressed register is
mapped by `E`, identified with `e × q` through `split`, rotated by `U`, and put
in the order `q × e` of the coherent merging protocol. -/
def coherentMergingAliceIsometryOfUnitary (E : ReferenceIsometry c s) (split : s ≃ Prod e q)
    (U : Matrix.unitaryGroup (Prod e q) ℂ) : ReferenceIsometry c (Prod q e) :=
  (ReferenceIsometry.ofEquiv (Equiv.prodComm e q)).comp
    ((coherentMergingUnitaryIsometry U).comp ((ReferenceIsometry.ofEquiv split).comp E))

/-- Entry form of applying an equivalence isometry to the left factor of a
matrix. -/
theorem ReferenceIsometry.ofEquiv_applyMatrix_apply {α : Type u} {β : Type v} {γ : Type w}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (E : α ≃ β) (X : CMatrix (Prod α γ)) (x y : Prod β γ) :
    (ReferenceIsometry.ofEquiv E).applyMatrix X x y = X (E.symm x.1, x.2) (E.symm y.1, y.2) := by
  rw [referenceIsometry_ofEquiv_applyMatrix_eq_submatrix]
  rfl

/-- Complex conjugation commutes with a conditional zero. -/
theorem conj_ite_zero (c : Prop) [Decidable c] (a : ℂ) :
    starRingEnd ℂ (if c then a else 0) = if c then starRingEnd ℂ a else 0 := by
  split <;> simp

/-- Conjugating a raw matrix by `U ⊗ 1` is the reference isometry of `U`. -/
theorem decouplingConjugatedMatrixM_eq_unitaryIsometry_applyMatrix
    (Y : CMatrix (Prod (Prod e q) r)) (U : Matrix.unitaryGroup (Prod e q) ℂ) :
    decouplingConjugatedMatrixM Y U =
      (coherentMergingUnitaryIsometry U).applyMatrix Y := by
  rw [referenceIsometry_applyMatrix_eq_kronecker_one_conj]
  ext x y
  simp [decouplingConjugatedMatrixM,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, coherentMergingUnitaryIsometry,
    ReferenceUnitary.toReferenceIsometry,
    conj_ite_zero, eq_comm]

/-- Entry form of the state on `e × r` after Alice's isometry: tracing out the
transmitted register `q` of the matrix conjugated by `U ⊗ 1`. -/
theorem adhwFQSWSigmaA2RStateOfIsometry_apply_aliceIsometryOfUnitary
    (χ : PureVector (Prod (Prod c b) r)) (E : ReferenceIsometry c s)
    (split : s ≃ Prod e q) (U : Matrix.unitaryGroup (Prod e q) ℂ)
    (i i' : e) (t t' : r) :
    (adhwFQSWSigmaA2RStateOfIsometry χ (coherentMergingAliceIsometryOfUnitary E split U)).matrix
        (i, t) (i', t') =
      ∑ m : q,
        ((coherentMergingUnitaryIsometry U).applyMatrix
          (((ReferenceIsometry.ofEquiv split).comp E).applyMatrix
            (adhwFQSWARState χ).matrix)) ((i, m), t) ((i', m), t') := by
  rw [adhwFQSWSigmaA2RStateOfIsometry_matrix_eq_partialTraceA_applyMatrix_AR]
  have hW : ∀ X : CMatrix (Prod c r),
      (coherentMergingAliceIsometryOfUnitary E split U).applyMatrix X =
        (ReferenceIsometry.ofEquiv (Equiv.prodComm e q)).applyMatrix
          ((coherentMergingUnitaryIsometry U).applyMatrix
            ((ReferenceIsometry.ofEquiv split).applyMatrix (E.applyMatrix X))) := by
    intro X
    show ((ReferenceIsometry.ofEquiv (Equiv.prodComm e q)).comp
      ((coherentMergingUnitaryIsometry U).comp
        ((ReferenceIsometry.ofEquiv split).comp E))).applyMatrix X = _
    rw [referenceIsometry_comp_applyMatrix (ReferenceIsometry.ofEquiv (Equiv.prodComm e q)) _ X,
      referenceIsometry_comp_applyMatrix (coherentMergingUnitaryIsometry U) _ _,
      referenceIsometry_comp_applyMatrix (ReferenceIsometry.ofEquiv split) E _]
  rw [hW]
  have hi : ∀ (m : q) (i : e), (Equiv.prodComm q e) (m, i) = (i, m) :=
    fun m i => rfl
  simp only [partialTraceA, Matrix.submatrix_apply,
    show ⇑(fqswQERToA2REquiv q e r).symm = fun x : Prod q (Prod e r) => ((x.1, x.2.1), x.2.2) from
      rfl,
    ReferenceIsometry.ofEquiv_applyMatrix_apply, Equiv.prodComm_symm, hi,
    referenceIsometry_comp_applyMatrix (ReferenceIsometry.ofEquiv split) E]

/-- Entry form of the product target after a split isometry: the reference
marginal of the source is unchanged by the isometry on Alice's register. -/
theorem decouplingTargetM_apply_of_split (χ : PureVector (Prod (Prod c b) r))
    (G : ReferenceIsometry c s) (split : s ≃ Prod e q) [Nonempty e] (i i' : e) (t t' : r) :
    decouplingTargetM ((ReferenceIsometry.ofEquiv split).applyMatrix
      (G.applyMatrix (adhwFQSWARState χ).matrix)) (i, t) (i', t') =
      ((State.maximallyMixed e).prod (adhwFQSWSigmaRState χ)).matrix (i, t) (i', t') := by
  classical
  have hsum :
      (∑ x : Prod e q,
        (ReferenceIsometry.ofEquiv split).applyMatrix (G.applyMatrix (adhwFQSWARState χ).matrix)
          (x, t) (x, t')) =
      ((adhwFQSWARState χ).marginalB.matrix) t t' := by
    simp only [ReferenceIsometry.ofEquiv_applyMatrix_apply]
    rw [Equiv.sum_comp split.symm
      (fun z : s => G.applyMatrix (adhwFQSWARState χ).matrix (z, t) (z, t'))]
    rw [show (∑ z : s, G.applyMatrix (adhwFQSWARState χ).matrix (z, t) (z, t')) =
      (∑ z : s, ∑ j : c, ∑ k : c,
        G.matrix z k * ((adhwFQSWARState χ).matrix (k, t) (j, t') *
          Matrix.conjTranspose G.matrix j z)) from
      Finset.sum_congr (ι := s) (M := ℂ) rfl fun z _ =>
        ReferenceIsometry.applyMatrix_apply G (adhwFQSWARState χ).matrix (z, t) (z, t')]
    simp only [Matrix.conjTranspose_apply]
    rw [sum_three_comm (α := s) (β := c) (γ := c) (ζ := ℂ)]
    refine Finset.sum_congr (ι := c) (M := ℂ) rfl fun i₂ _ => ?_
    have h1 : ∀ z : c,
        (∑ x : s, G.matrix x z *
          ((adhwFQSWARState χ).matrix (z, t) (i₂, t') * star (G.matrix x i₂))) =
        (∑ x : s, G.matrix x z * star (G.matrix x i₂)) *
          (adhwFQSWARState χ).matrix (z, t) (i₂, t') := by
      intro z
      rw [show (∑ x : s, G.matrix x z * star (G.matrix x i₂)) *
          (adhwFQSWARState χ).matrix (z, t) (i₂, t') =
          (∑ x : s, (G.matrix x z * star (G.matrix x i₂)) *
            (adhwFQSWARState χ).matrix (z, t) (i₂, t')) from
        Finset.sum_mul Finset.univ (fun x : s => G.matrix x z * star (G.matrix x i₂))
          ((adhwFQSWARState χ).matrix (z, t) (i₂, t'))]
      exact Finset.sum_congr (ι := s) (M := ℂ) rfl fun x _ => by ring
    simp only [h1, ReferenceIsometry.sum_mul_star, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  show ((1 / (Fintype.card e : ℝ) : ℝ) : ℂ) *
      (Matrix.kronecker (1 : CMatrix e)
        (decouplingRMarginalM ((ReferenceIsometry.ofEquiv split).applyMatrix
          (G.applyMatrix (adhwFQSWARState χ).matrix)))) (i, t) (i', t') = _
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, decouplingRMarginalM,
    partialTraceA]
  rw [hsum]
  simp only [State.prod, Matrix.kronecker, Matrix.kroneckerMap_apply, State.maximallyMixed_matrix,
    adhwFQSWSigmaRState, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, one_div]
  ring

/-- A reference isometry can only map a nonempty register into a nonempty one. -/
theorem ReferenceIsometry.nonempty_target {r₁ : Type u} {r₂ : Type x} [Fintype r₁] [DecidableEq r₁]
    [Fintype r₂] [DecidableEq r₂] [Nonempty r₁] (V : ReferenceIsometry r₁ r₂) :
    Nonempty r₂ := by
  by_contra h
  have h' : IsEmpty r₂ := ⟨fun x => h ⟨x⟩⟩
  let i : r₁ := Classical.arbitrary r₁
  have hs := V.sum_mul_star i i
  simp at hs

/-- Matrix form of scaling under a reference isometry. -/
theorem ReferenceIsometry.applyMatrix_smul_matrix {α : Type u} {β : Type x} {γ : Type w}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (V : ReferenceIsometry α β) (w : ℝ) (X : CMatrix (Prod α γ)) :
    V.applyMatrix (w • X) = w • V.applyMatrix X := by
  ext x y
  rw [ReferenceIsometry.applyMatrix_smul]
  simp [Matrix.smul_apply]

section Source

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- The subnormalized `AR` marginal of the compressed source, pushed through
the isometry `E` and identified with `e × q` through `split`. -/
def coherentMergingDecouplingInput (ψ : PureVector (Prod (Prod a b) r)) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (E : ReferenceIsometry (coherentMergingSourceSupport ψ) s) (split : s ≃ Prod e q) :
    SubnormalizedState (Prod (Prod e q) r) :=
  SubnormalizedState.sourceIsometryApply
    (SubnormalizedState.sourceIsometryApply
      (SubnormalizedState.ofStateScale
        (coherentMergingReferenceMarginal (coherentMergingCompressedSource ψ)) w hw0 hw1) E)
    (ReferenceIsometry.ofEquiv split)

/-- Matrix form of the decoupling input. -/
theorem coherentMergingDecouplingInput_matrix (ψ : PureVector (Prod (Prod a b) r)) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (E : ReferenceIsometry (coherentMergingSourceSupport ψ) s) (split : s ≃ Prod e q) :
    (coherentMergingDecouplingInput ψ w hw0 hw1 E split).matrix =
      (w : ℂ) • (ReferenceIsometry.ofEquiv split).applyMatrix
        (E.applyMatrix
          (coherentMergingReferenceMarginal (coherentMergingCompressedSource ψ)).matrix) := by
  simp only [coherentMergingDecouplingInput, SubnormalizedState.sourceIsometryApply_matrix,
    SubnormalizedState.ofStateScale_matrix, ReferenceIsometry.applyMatrix_smul_matrix]
  rfl

/-- The decoupling input has trace `w`. -/
theorem coherentMergingDecouplingInput_trace_re (ψ : PureVector (Prod (Prod a b) r)) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (E : ReferenceIsometry (coherentMergingSourceSupport ψ) s) (split : s ≃ Prod e q) :
    (coherentMergingDecouplingInput ψ w hw0 hw1 E split).matrix.trace.re = w := by
  rw [coherentMergingDecouplingInput, SubnormalizedState.sourceIsometryApply_trace_re,
    SubnormalizedState.sourceIsometryApply_trace_re, SubnormalizedState.ofStateScale_trace_re]

/-- The conditional min-entropy of the decoupling input is that of the
subnormalized `AR` marginal of the source. -/
theorem coherentMergingDecouplingInput_conditionalMinEntropy
    (ψ : PureVector (Prod (Prod a b) r)) [Nonempty r] (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (E : ReferenceIsometry (coherentMergingSourceSupport ψ) s) (split : s ≃ Prod e q) :
    (coherentMergingDecouplingInput ψ w hw0.le hw1 E split).conditionalMinEntropyRaw =
      (coherentMergingReferenceMarginal ψ).conditionalMinEntropy - log2 w := by
  have hne : Nonempty (coherentMergingSourceSupport ψ) := coherentMergingSourceSupport_nonempty ψ
  have hs : Nonempty s := ReferenceIsometry.nonempty_target E
  have hp : Nonempty (Prod e q) := ⟨split (Classical.arbitrary s)⟩
  have ha : Nonempty a := ReferenceIsometry.nonempty_target (coherentMergingSupportIsometry ψ)
  have htr : 0 < (Matrix.trace (SubnormalizedState.ofStateScale
      (coherentMergingReferenceMarginal (coherentMergingCompressedSource ψ))
      w hw0.le hw1).matrix).re := by
    rw [SubnormalizedState.ofStateScale_trace_re]
    exact hw0
  have htrE : 0 < (Matrix.trace (SubnormalizedState.sourceIsometryApply
      (SubnormalizedState.ofStateScale
        (coherentMergingReferenceMarginal (coherentMergingCompressedSource ψ))
        w hw0.le hw1) E).matrix).re := by
    rw [SubnormalizedState.sourceIsometryApply_trace_re]
    exact htr
  rw [coherentMergingDecouplingInput,
    SubnormalizedState.conditionalMinEntropy_sourceIsometryApply
      (a := s) (b := r) (aPlus := Prod e q) _ htrE _,
    SubnormalizedState.conditionalMinEntropy_sourceIsometryApply
      (a := coherentMergingSourceSupport ψ) (b := r) (aPlus := s) _ htr _,
    ← SubnormalizedState.conditionalMinEntropy_sourceIsometryApply
      (a := coherentMergingSourceSupport ψ) (b := r) (aPlus := a) _ htr
      (coherentMergingSupportIsometry ψ),
    congrArg SubnormalizedState.conditionalMinEntropyRaw
      (coherentMergingCompressedSource_referenceMarginal_sourceIsometryApply_smul ψ w hw0.le hw1)]
  exact SubnormalizedState.conditionalMinEntropy_ofStateScale _ hw0 hw1

/-- Compressing Alice's register does not change the reference marginal. -/
theorem coherentMergingCompressedSource_sigmaRState (ψ : PureVector (Prod (Prod a b) r)) :
    adhwFQSWSigmaRState (coherentMergingCompressedSource ψ) = adhwFQSWSigmaRState ψ := by
  unfold adhwFQSWSigmaRState
  apply State.ext
  rw [State.marginalB_matrix, State.marginalB_matrix]
  show partialTraceA
    (coherentMergingReferenceMarginal (coherentMergingCompressedSource ψ)).matrix = _
  have key : (coherentMergingSupportIsometry ψ).applyMatrix
      (coherentMergingReferenceMarginal (coherentMergingCompressedSource ψ)).matrix =
      (coherentMergingReferenceMarginal ψ).matrix := by
    have h := congrArg SubnormalizedState.matrix
      (coherentMergingCompressedSource_referenceMarginal_sourceIsometryApply ψ)
    simpa only [SubnormalizedState.sourceIsometryApply_matrix, State.toSubnormalized_matrix] using h
  rw [← key]
  exact ((coherentMergingSupportIsometry ψ).partialTraceA_applyMatrix _).symm

/-- The decoupled state and the decoupling target of the decoupling input are
the post-Alice state and the product target, both weighted by `w`. -/
theorem coherentMerging_decoupling_bridge
    (ψ : PureVector (Prod (Prod a b) r)) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (E : ReferenceIsometry (coherentMergingSourceSupport ψ) s) (split : s ≃ Prod e q)
    [Nonempty e] (U : Matrix.unitaryGroup (Prod e q) ℂ) :
    decouplingSigma (coherentMergingDecouplingInput ψ w hw0 hw1 E split) U =
        (w : ℂ) • (adhwFQSWSigmaA2RStateOfIsometry (coherentMergingCompressedSource ψ)
          (coherentMergingAliceIsometryOfUnitary E split U)).matrix ∧
      decouplingTarget (coherentMergingDecouplingInput ψ w hw0 hw1 E split) =
        (w : ℂ) • ((State.maximallyMixed e).prod (adhwFQSWSigmaRState ψ)).matrix := by
  classical
  refine ⟨?_, ?_⟩
  ·
    have h2 : decouplingSigmaM ((ReferenceIsometry.ofEquiv split).applyMatrix
        (E.applyMatrix
          (coherentMergingReferenceMarginal (coherentMergingCompressedSource ψ)).matrix)) U =
        (adhwFQSWSigmaA2RStateOfIsometry (coherentMergingCompressedSource ψ)
          (coherentMergingAliceIsometryOfUnitary E split U)).matrix := by
      refine Matrix.ext fun x y => ?_
      simp only [decouplingSigmaM_apply,
        decouplingConjugatedMatrixM_eq_unitaryIsometry_applyMatrix,
        ← referenceIsometry_comp_applyMatrix (ReferenceIsometry.ofEquiv split) E]
      exact (adhwFQSWSigmaA2RStateOfIsometry_apply_aliceIsometryOfUnitary
        _ E split U x.1 y.1 x.2 y.2).symm
    have h1 : decouplingSigma (coherentMergingDecouplingInput ψ w hw0 hw1 E split) U =
        decouplingSigmaM ((w : ℂ) • (ReferenceIsometry.ofEquiv split).applyMatrix
          (E.applyMatrix
            (coherentMergingReferenceMarginal (coherentMergingCompressedSource ψ)).matrix)) U :=
      congrArg (fun M => decouplingSigmaM M U)
        (coherentMergingDecouplingInput_matrix ψ w hw0 hw1 E split)
    rw [h1, decouplingSigmaM_smul, h2]
  ·
    have h1 : decouplingTarget (coherentMergingDecouplingInput ψ w hw0 hw1 E split) =
        decouplingTargetM ((w : ℂ) • (ReferenceIsometry.ofEquiv split).applyMatrix
          (E.applyMatrix
            (coherentMergingReferenceMarginal (coherentMergingCompressedSource ψ)).matrix)) :=
      congrArg decouplingTargetM (coherentMergingDecouplingInput_matrix ψ w hw0 hw1 E split)
    rw [h1, decouplingTargetM_smul]
    congr 1
    refine Matrix.ext fun x y => ?_
    rw [← coherentMergingCompressedSource_sigmaRState ψ]
    exact decouplingTargetM_apply_of_split _ E split x.1 y.1 x.2 y.2
/-- When the compressed register is a singleton, the kept register is already
decoupled from the reference. -/
theorem coherentMerging_decoupling_unitary_of_card_one
    (ψ : PureVector (Prod (Prod a b) r)) [Nonempty r]
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (E : ReferenceIsometry (coherentMergingSourceSupport ψ) s) (split : s ≃ Prod e q)
    [Nonempty e] (hcard : Fintype.card s = 1) :
    traceNorm
      ((w : ℂ) • (adhwFQSWSigmaA2RStateOfIsometry (coherentMergingCompressedSource ψ)
        (coherentMergingAliceIsometryOfUnitary E split 1)).matrix -
      (w : ℂ) • ((State.maximallyMixed e).prod (adhwFQSWSigmaRState ψ)).matrix) = 0 := by
  have hne : Nonempty (coherentMergingSourceSupport ψ) := coherentMergingSourceSupport_nonempty ψ
  have hs : Nonempty s := ReferenceIsometry.nonempty_target E
  have hnq : Nonempty q := ⟨(split (Classical.arbitrary s)).2⟩
  have hcard' : Fintype.card (Prod e q) = 1 := by
    rw [← Fintype.card_congr split]; exact hcard
  have h := coherentMerging_decoupling_bridge ψ w hw0 hw1 E split 1
  rw [← h.1, ← h.2, decouplingSigma_eq_target_of_card_prod_eq_one _ hcard' 1, sub_self,
    traceNorm_zero]

/-- Decoupling for one-shot coherent merging.  If `e` is small enough for the
min-entropy of the source, some unitary on `e × q` makes the state of the kept
register and the reference close to the maximally mixed state on `e` tensored
with the reference marginal, by the decoupling theorem for the conditional
min-entropy as realized in `decoupling_exists_unitary_traceNorm_le_minEntropy`.
The decoupling radius is `ε ^ 2`, and both states carry the subnormalized
weight `w`. -/
theorem coherentMerging_exists_decoupling_unitary
    (ψ : PureVector (Prod (Prod a b) r)) [Nonempty r] [Nonempty e]
    {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (E : ReferenceIsometry (coherentMergingSourceSupport ψ) s) (split : s ≃ Prod e q)
    (hmin : log2 (Fintype.card e : ℝ) ≤
      (log2 (Fintype.card s : ℝ) +
        ((coherentMergingReferenceMarginal ψ).conditionalMinEntropy - log2 w)) / 2 -
        2 * log2 (1 / ε)) :
    ∃ U : Matrix.unitaryGroup (Prod e q) ℂ,
      traceNorm
        ((w : ℂ) • (adhwFQSWSigmaA2RStateOfIsometry (coherentMergingCompressedSource ψ)
          (coherentMergingAliceIsometryOfUnitary E split U)).matrix -
        (w : ℂ) • ((State.maximallyMixed e).prod (adhwFQSWSigmaRState ψ)).matrix) ≤ ε ^ 2 := by
  classical
  have hne : Nonempty (coherentMergingSourceSupport ψ) := coherentMergingSourceSupport_nonempty ψ
  have hs : Nonempty s := ReferenceIsometry.nonempty_target E
  have hnq : Nonempty q := ⟨(split (Classical.arbitrary s)).2⟩
  have hbr : ∀ U : Matrix.unitaryGroup (Prod e q) ℂ,
      decouplingSigma (coherentMergingDecouplingInput ψ w hw0.le hw1 E split) U =
        (w : ℂ) • (adhwFQSWSigmaA2RStateOfIsometry (coherentMergingCompressedSource ψ)
          (coherentMergingAliceIsometryOfUnitary E split U)).matrix ∧
      decouplingTarget (coherentMergingDecouplingInput ψ w hw0.le hw1 E split) =
        (w : ℂ) • ((State.maximallyMixed e).prod (adhwFQSWSigmaRState ψ)).matrix :=
    fun U => coherentMerging_decoupling_bridge ψ w hw0.le hw1 E split U
  have hρ : (coherentMergingDecouplingInput ψ w hw0.le hw1 E split).matrix ≠ 0 :=
    SubnormalizedState.matrix_ne_zero_of_trace_re_pos _ (by
      rw [coherentMergingDecouplingInput_trace_re]; exact hw0)
  have hmin' : log2 (Fintype.card e : ℝ) ≤
      (log2 (Fintype.card (Prod e q) : ℝ) +
        (coherentMergingDecouplingInput ψ w hw0.le hw1 E split).conditionalMinEntropyFinite hρ) / 2
        - log2 (1 / ε ^ 2) := by
    rw [show Fintype.card (Prod e q) = Fintype.card s from (Fintype.card_congr split).symm,
      show (coherentMergingDecouplingInput ψ w hw0.le hw1 E split).conditionalMinEntropyFinite hρ =
        (coherentMergingReferenceMarginal ψ).conditionalMinEntropy - log2 w from
        coherentMergingDecouplingInput_conditionalMinEntropy ψ w hw0 hw1 E split,
      ← two_mul_log2_one_div hε]
    exact hmin
  have hdec : ∃ U : Matrix.unitaryGroup (Prod e q) ℂ,
      traceNorm (decouplingSigma (coherentMergingDecouplingInput ψ w hw0.le hw1 E split) U -
        decouplingTarget (coherentMergingDecouplingInput ψ w hw0.le hw1 E split)) ≤ ε ^ 2 := by
    by_cases hcard : Fintype.card s = 1
    · have hcard' : Fintype.card (Prod e q) = 1 := by
        rw [← Fintype.card_congr split]; exact hcard
      refine ⟨1, ?_⟩
      rw [decouplingSigma_eq_target_of_card_prod_eq_one _ hcard' 1, sub_self, traceNorm_zero]
      exact sq_nonneg ε
    · have hpos : 0 < Fintype.card s := Fintype.card_pos_iff.mpr inferInstance
      have hlt : 1 < Fintype.card s := by omega
      have hnt : Nontrivial (Prod e q) :=
        Fintype.one_lt_card_iff_nontrivial.mp (by
          rw [← Fintype.card_congr split]; exact hlt)
      exact decoupling_exists_unitary_traceNorm_le_minEntropy _ (sq_pos_of_pos hε) hρ hmin'
  obtain ⟨U, hU⟩ := hdec
  refine ⟨U, ?_⟩
  rw [(hbr U).1, (hbr U).2] at hU
  exact hU

end Source

end Decoupling

section Protocol

variable {a : Type u} {b : Type v} {r : Type w}
variable {q : Type x} {e : Type y} {et : Type z}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
variable [Fintype q] [DecidableEq q] [Fintype e] [DecidableEq e] [Nonempty e] [Fintype et]
variable [DecidableEq et]

/-- One-shot coherent merging protocol data for the pure source `ψ_{ABR}`.

Alice's register is first compressed to the spectral support of its reduced
state; `aliceIsometry` then maps the compressed register to `q × e`.  The
register `e` stays with Alice and becomes her half of the maximally entangled
state, and the register `q` is sent to Bob.  Bob's half of the maximally
entangled state is the register `et`, which receives `e` through an injective
embedding, and `bobIsometry` acts on the transmitted register together with
Bob's register `B`.  The final states are not fields: they are computed from
the source and these operations.  The communication cost and the entanglement
gain are base-2 logarithms of the register dimensions; for registers of
power-of-two size they are the integer cost and gain of the source. -/
structure CoherentMergingOneShotProtocol (ψ : PureVector (Prod (Prod a b) r))
    (q : Type x) (e : Type y) (et : Type z)
    [Fintype q] [DecidableEq q] [Fintype e] [DecidableEq e] [Nonempty e]
    [Fintype et] [DecidableEq et] where
  aliceIsometry : ReferenceIsometry (coherentMergingSourceSupport ψ) (Prod q e)
  ebitEmbedding : e → et
  ebitEmbedding_injective : Function.Injective ebitEmbedding
  bobIsometry : ReferenceIsometry (Prod q b) (Prod (Prod a b) et)

namespace CoherentMergingOneShotProtocol

variable {ψ : PureVector (Prod (Prod a b) r)}

/-- The post-Alice pure vector, regrouped as a purification of the state on
`e × r` with Bob's input `q × b` as the purifying system. -/
def postAlicePurification (C : CoherentMergingOneShotProtocol ψ q e et) :
    PureVector (Prod (Prod q b) (Prod e r)) :=
  adhwFQSWPostAliceA2RPurificationOfIsometry (coherentMergingCompressedSource ψ)
    C.aliceIsometry

/-- The maximally entangled state between Alice's kept register `e` and Bob's
register `et`, with Bob's half embedded through `ebitEmbedding`.  Its Schmidt
rank is `|e|`. -/
def ebitVector (C : CoherentMergingOneShotProtocol ψ q e et) : PureVector (Prod e et) :=
  PureVector.maximallyEntangledOfEmbedding C.ebitEmbedding C.ebitEmbedding_injective

/-- The target as a pure vector: the source with Alice's register relabeled as
Bob's, together with the maximally entangled state. -/
def targetPureVector (C : CoherentMergingOneShotProtocol ψ q e et) :
    PureVector (Prod (Prod (Prod a b) r) (Prod e et)) :=
  ψ.prod C.ebitVector

/-- The computed pure output: Alice compresses and applies her isometry, the
transmitted register is given to Bob, and Bob applies his isometry. -/
def outputPureVector (C : CoherentMergingOneShotProtocol ψ q e et) :
    PureVector (Prod (Prod (Prod a b) r) (Prod e et)) :=
  let ψU : PureVector (Prod (Prod q e) (Prod b r)) :=
    C.aliceIsometry.applyPureVector (coherentMergingCompressedAliceInput ψ)
  let ψBobIn : PureVector (Prod (Prod q b) (Prod r e)) :=
    ψU.reindex (fqswAliceOutputToBobInputEquiv q e b r)
  let ψV : PureVector (Prod (Prod (Prod a b) et) (Prod r e)) :=
    C.bobIsometry.applyPureVector ψBobIn
  ψV.reindex (fqswBobOutputToFinalEquiv a b et r e)

/-- The computed output state. -/
def outputState (C : CoherentMergingOneShotProtocol ψ q e et) :
    State (Prod (Prod (Prod a b) r) (Prod e et)) :=
  C.outputPureVector.state

/-- The target state: the source with Alice's register relabeled as Bob's,
together with the maximally entangled state. -/
def targetState (C : CoherentMergingOneShotProtocol ψ q e et) :
    State (Prod (Prod (Prod a b) r) (Prod e et)) :=
  C.targetPureVector.state

/-- The target regrouped as a purification of the state `μ_e ⊗ ρ_R`. -/
def idealPurification (C : CoherentMergingOneShotProtocol ψ q e et) :
    PureVector (Prod (Prod (Prod a b) et) (Prod e r)) :=
  C.targetPureVector.reindex (fqswIdealTargetToA2RPurificationEquiv a b r e et)

/-- Purified distance between the output state and the target state. -/
def purifiedError (C : CoherentMergingOneShotProtocol ψ q e et) : ℝ :=
  C.outputState.purifiedDistance C.targetState

/-- Purified distance between the output and the target when the source
carries the subnormalized weight `w`. -/
def subnormalizedPurifiedError (C : CoherentMergingOneShotProtocol ψ q e et)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : ℝ :=
  (SubnormalizedState.ofStateScale C.outputState w hw0 hw1).purifiedDistance
    (SubnormalizedState.ofStateScale C.targetState w hw0 hw1)

/-- Quantum communication cost in qubits: the logarithm of the dimension of
the transmitted register. -/
def communicationCost (_C : CoherentMergingOneShotProtocol ψ q e et) : ℝ :=
  log2 (Fintype.card q : ℝ)

/-- Entanglement gain in ebits: the logarithm of the Schmidt rank of the
maximally entangled state. -/
def entanglementGain (_C : CoherentMergingOneShotProtocol ψ q e et) : ℝ :=
  log2 (Fintype.card e : ℝ)

/-- The ideal target purifies the decoupling target `μ_e ⊗ ρ_R` whenever the
`e` marginal of the second factor is maximally mixed. -/
theorem coherentMerging_idealPurification_purifies_of_marginalA
    (ψ : PureVector (Prod (Prod a b) r)) {Ω : PureVector (Prod e et)}
    (hΩ : Ω.state.marginalA = State.maximallyMixed e) :
    ((ψ.prod Ω).reindex (fqswIdealTargetToA2RPurificationEquiv a b r e et)).Purifies
      ((State.maximallyMixed e).prod (adhwFQSWSigmaRState ψ)) := by
  rw [PureVector.purifies_iff]
  ext x y
  simp only [fqswIdealTargetToA2RPurificationEquiv, PureVector.reindex_state,
    PureVector.prod_state, State.reindex, State.prod, Matrix.kronecker, Matrix.kroneckerMap_apply,
    partialTraceA, adhwFQSWSigmaRState_eq_source_marginalB, State.marginalB,
    Fintype.sum_prod_type]
  have hebit :
      (∑ k : et,
        Ω.amp (x.1, k) * (starRingEnd ℂ) (Ω.amp (y.1, k))) =
        (State.maximallyMixed e).matrix x.1 y.1 := by
    have h := congrArg (fun ρ : State e => ρ.matrix x.1 y.1) hΩ
    simpa [State.marginalA, partialTraceB, PureVector.state, rankOneMatrix_apply] using h
  exact
    (fqsw_sum_sum_sum_mul_right
      (fun i : a => fun j : b =>
        ψ.amp ((i, j), x.2) * (starRingEnd ℂ) (ψ.amp ((i, j), y.2)))
      (fun k : et =>
        Ω.amp (x.1, k) * (starRingEnd ℂ) (Ω.amp (y.1, k)))).trans
      (by rw [hebit]; simp [PureVector.state, rankOneMatrix_apply])

variable (C : CoherentMergingOneShotProtocol ψ q e et)

/-- The ideal target purifies `μ_e ⊗ ρ_R`. -/
theorem idealPurification_purifies (C : CoherentMergingOneShotProtocol ψ q e et) :
    C.idealPurification.Purifies
      ((State.maximallyMixed e).prod (adhwFQSWSigmaRState ψ)) :=
  coherentMerging_idealPurification_purifies_of_marginalA ψ
    (PureVector.maximallyEntangledOfEmbedding_marginalA C.ebitEmbedding
      C.ebitEmbedding_injective)

/-- Regrouping the computed output as a purification of the state on `e × r`
is the same pure vector as applying Bob's isometry to the post-Alice
purification. -/
theorem outputPureVector_reindex (C : CoherentMergingOneShotProtocol ψ q e et) :
    (C.outputPureVector.reindex (fqswIdealTargetToA2RPurificationEquiv a b r e et)) =
      C.bobIsometry.applyPureVector C.postAlicePurification := by
  apply PureVector.ext_amp
  funext x
  simp [outputPureVector, postAlicePurification,
    adhwFQSWPostAliceA2RPurificationOfIsometry,
    fqswSourceToAliceInputEquiv, fqswAliceOutputToBobInputEquiv, fqswAliceOutputToA2REquiv,
    fqswBobOutputToFinalEquiv, fqswIdealTargetToA2RPurificationEquiv,
    ReferenceIsometry.applyPureVector, ReferenceIsometry.applyAmp, Matrix.mulVec]
  rfl

/-- The computed output state in purification order. -/
theorem outputState_reindex (C : CoherentMergingOneShotProtocol ψ q e et) :
    C.outputState.reindex (fqswIdealTargetToA2RPurificationEquiv a b r e et) =
      (C.bobIsometry.applyPureVector C.postAlicePurification).state := by
  change C.outputPureVector.state.reindex
    (fqswIdealTargetToA2RPurificationEquiv a b r e et) = _
  rw [← PureVector.reindex_state, outputPureVector_reindex]

/-- The target state in purification order. -/
theorem targetState_reindex (C : CoherentMergingOneShotProtocol ψ q e et) :
    C.targetState.reindex (fqswIdealTargetToA2RPurificationEquiv a b r e et) =
      C.idealPurification.state := by
  exact PureVector.reindex_state C.targetPureVector _

/-- The protocol error is the sine distance between the pure output and the
pure target. -/
theorem purifiedError_eq (C : CoherentMergingOneShotProtocol ψ q e et) :
    C.purifiedError = Real.sqrt (1 - C.outputPureVector.overlapSq C.targetPureVector) := by
  rw [purifiedError, show C.outputState = C.outputPureVector.state from rfl,
    show C.targetState = C.targetPureVector.state from rfl, PureVector.state_purifiedDistance_eq]

/-- The error of the subnormalized protocol in terms of the fidelity between
the normalized output and target. -/
theorem subnormalizedPurifiedError_eq (C : CoherentMergingOneShotProtocol ψ q e et)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    C.subnormalizedPurifiedError w hw0 hw1 =
      Real.sqrt (1 - (w * Real.sqrt (C.outputState.squaredFidelity C.targetState)
        + (1 - w)) ^ 2) := by
  rw [subnormalizedPurifiedError, SubnormalizedState.purifiedDistance_eq,
    SubnormalizedState.generalizedFidelity_ofStateScale_self _ _ hw0 hw1,
    State.squaredFidelity_eq_fidelity_sq, Real.sqrt_sq (State.fidelity_nonneg _ _)]

/-- Weight one recovers the error of the normalized protocol. -/
theorem subnormalizedPurifiedError_one (C : CoherentMergingOneShotProtocol ψ q e et) :
    C.subnormalizedPurifiedError 1 (by norm_num) (le_refl 1) = C.purifiedError := by
  have h1 : C.outputState.squaredFidelity C.targetState =
      C.outputPureVector.overlapSq C.targetPureVector :=
    PureVector.state_squaredFidelity_eq_overlapSq _ _
  have h3 : (1 * Real.sqrt (C.outputPureVector.overlapSq C.targetPureVector) + (1 - 1)) ^ 2 =
      C.outputPureVector.overlapSq C.targetPureVector := by
    rw [sub_self, add_zero, one_mul]
    exact Real.sq_sqrt (PureVector.overlapSq_nonneg _ _)
  rw [subnormalizedPurifiedError_eq, h1, h3, purifiedError_eq]

end CoherentMergingOneShotProtocol

open CoherentMergingOneShotProtocol in
/-- Uhlmann assembly for one-shot coherent merging.  If, after Alice's
isometry `W`, the state `σ_{er}` of the kept and reference registers is within
trace norm `ε ^ 2` of the decoupling target `μ_e ⊗ ρ_R`, both weighted by `w`,
then Bob has an isometry for which the protocol error of the subnormalized
source is at most `ε` [Tomamichel2015FiniteResources, metric.tex:314-327].
Bob's isometry maps `q × b` into the ideal target's register `(a × b) × et`, so
that register only has to be large enough to hold the state `e × r` and Bob's
input `q × b`. -/
theorem exists_coherentMergingOneShotProtocol_of_decoupling
    (ψ : PureVector (Prod (Prod a b) r))
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (W : ReferenceIsometry (coherentMergingSourceSupport ψ) (Prod q e))
    (f : e → et) (hf : Function.Injective f)
    (hcardSys : Fintype.card (Prod e r) ≤ Fintype.card (Prod (Prod a b) et))
    (hcardRef : Fintype.card (Prod q b) ≤ Fintype.card (Prod (Prod a b) et))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdec : traceNorm
        ((w : ℂ) • (adhwFQSWSigmaA2RStateOfIsometry (coherentMergingCompressedSource ψ) W).matrix -
          (w : ℂ) • ((State.maximallyMixed e).prod (adhwFQSWSigmaRState ψ)).matrix) ≤ ε ^ 2) :
    ∃ C : CoherentMergingOneShotProtocol ψ q e et,
      C.aliceIsometry = W ∧ C.ebitEmbedding = f ∧
      C.subnormalizedPurifiedError w hw0 hw1 ≤ ε := by
  classical
  have hΩ : (PureVector.maximallyEntangledOfEmbedding f hf).state.marginalA =
      State.maximallyMixed e :=
    PureVector.maximallyEntangledOfEmbedding_marginalA f hf
  have hpost :
      (adhwFQSWPostAliceA2RPurificationOfIsometry (coherentMergingCompressedSource ψ) W).Purifies
        (adhwFQSWSigmaA2RStateOfIsometry (coherentMergingCompressedSource ψ) W) :=
    adhwFQSWPostAliceA2RPurificationOfIsometry_purifies _ W
  have hideal :
      ((ψ.prod (PureVector.maximallyEntangledOfEmbedding f hf)).reindex
        (fqswIdealTargetToA2RPurificationEquiv a b r e et)).Purifies
        ((State.maximallyMixed e).prod (adhwFQSWSigmaRState ψ)) :=
    coherentMerging_idealPurification_purifies_of_marginalA ψ hΩ
  obtain ⟨V, hV⟩ :=
    PureVector.exists_referenceIsometry_applyPureVector_overlapSq_eq_squaredFidelity hpost hideal
      hcardSys hcardRef
  set σ : State (Prod e r) :=
    adhwFQSWSigmaA2RStateOfIsometry (coherentMergingCompressedSource ψ) W with hσdef
  set τ : State (Prod e r) := (State.maximallyMixed e).prod (adhwFQSWSigmaRState ψ) with hτdef
  let C : CoherentMergingOneShotProtocol ψ q e et :=
    { aliceIsometry := W, ebitEmbedding := f, ebitEmbedding_injective := hf, bobIsometry := V }
  have hCout :
      C.outputPureVector.reindex (fqswIdealTargetToA2RPurificationEquiv a b r e et) =
        V.applyPureVector
          (adhwFQSWPostAliceA2RPurificationOfIsometry (coherentMergingCompressedSource ψ) W) :=
    outputPureVector_reindex C
  have hCtgt :
      C.targetPureVector.reindex (fqswIdealTargetToA2RPurificationEquiv a b r e et) =
        (ψ.prod (PureVector.maximallyEntangledOfEmbedding f hf)).reindex
          (fqswIdealTargetToA2RPurificationEquiv a b r e et) := rfl
  have hF : C.outputState.squaredFidelity C.targetState = σ.squaredFidelity τ := by
    have h1 : C.outputState.squaredFidelity C.targetState =
        C.outputPureVector.overlapSq C.targetPureVector :=
      PureVector.state_squaredFidelity_eq_overlapSq _ _
    rw [h1, ← PureVector.overlapSq_reindex C.outputPureVector C.targetPureVector
      (fqswIdealTargetToA2RPurificationEquiv a b r e et), hCout, hCtgt, hV]
  refine ⟨C, rfl, rfl, ?_⟩
  rw [subnormalizedPurifiedError_eq C w hw0 hw1, hF, State.squaredFidelity_eq_fidelity_sq,
    Real.sqrt_sq (State.fidelity_nonneg σ τ), Real.sqrt_le_iff]
  refine ⟨hε, ?_⟩
  have hfid1 : σ.fidelity τ ≤ 1 := State.fidelity_le_one σ τ
  have hnneg : 0 ≤ w * (1 - σ.fidelity τ) := mul_nonneg hw0 (sub_nonneg.mpr hfid1)
  calc 1 - (w * σ.fidelity τ + (1 - w)) ^ 2
      = w * (1 - σ.fidelity τ) * (2 - w * (1 - σ.fidelity τ)) := by ring
    _ ≤ w * (1 - σ.fidelity τ) * 2 := mul_le_mul_of_nonneg_left (by linarith) hnneg
    _ = w * (2 * (1 - σ.fidelity τ)) := by ring
    _ ≤ w * (2 * σ.normalizedTraceDistance τ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (State.fuchs_van_de_graaf_lower σ τ) (by norm_num)) hw0
    _ = traceNorm ((w : ℂ) • (σ.matrix - τ.matrix)) := by
      rw [State.normalizedTraceDistance_eq_matrix, normalizedTraceDistance_eq,
        traceNormDistance_eq_traceNorm_sub, traceNorm_real_smul_eq hw0]
      ring
    _ ≤ ε ^ 2 := by rw [smul_sub]; exact hdec

end Protocol

section Achievability

open CoherentMergingOneShotProtocol

variable {a : Type u} {b : Type v} {r : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
variable {ψ : PureVector (Prod (Prod a b) r)}
variable {q : Type x} {e : Type y} {et : Type z}
variable [Fintype q] [DecidableEq q] [Fintype e] [DecidableEq e] [Nonempty e] [Fintype et]
variable [DecidableEq et]

/-- The protocol error is nonnegative. -/
theorem CoherentMergingOneShotProtocol.purifiedError_nonneg
    (C : CoherentMergingOneShotProtocol ψ q e et) : 0 ≤ C.purifiedError := by
  unfold CoherentMergingOneShotProtocol.purifiedError State.purifiedDistance
  exact Real.sqrt_nonneg _

/-- The error of the subnormalized protocol is nonnegative. -/
theorem CoherentMergingOneShotProtocol.subnormalizedPurifiedError_nonneg
    (C : CoherentMergingOneShotProtocol ψ q e et) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ C.subnormalizedPurifiedError w hw0 hw1 := by
  unfold CoherentMergingOneShotProtocol.subnormalizedPurifiedError
  unfold SubnormalizedState.purifiedDistance
  exact Real.sqrt_nonneg _

omit [DecidableEq q] [DecidableEq e] [Nonempty e] [DecidableEq et] in
/-- Cardinality conditions under which Uhlmann's isometry exists for Bob:
Bob's half `et` of the maximally entangled state holds the state on `e × r`,
and the transmitted register is no larger than the product of Alice's register
and `et`. -/
theorem coherentMerging_uhlmann_cards
    (ψ : PureVector (Prod (Prod a b) r))
    (hqr : Fintype.card (Prod e r) ≤ Fintype.card et)
    (hq : Fintype.card q ≤ Fintype.card a * Fintype.card et) :
    Fintype.card (Prod e r) ≤ Fintype.card (Prod (Prod a b) et) ∧
      Fintype.card (Prod q b) ≤ Fintype.card (Prod (Prod a b) et) := by
  refine ⟨?_, ?_⟩
  · calc Fintype.card (Prod e r) ≤ Fintype.card et := hqr
    _ = 1 * Fintype.card et := by ring
    _ ≤ Fintype.card (Prod a b) * (1 * Fintype.card et) :=
      Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.mpr (ψ.nonempty_index.elim fun x => ⟨x.1⟩))
    _ = Fintype.card (Prod (Prod a b) et) := by simp only [Fintype.card_prod]; ring
  · calc Fintype.card (Prod q b) = Fintype.card q * Fintype.card b := by rw [Fintype.card_prod]
    _ ≤ (Fintype.card a * Fintype.card et) * Fintype.card b := Nat.mul_le_mul_right _ hq
    _ = Fintype.card (Prod (Prod a b) et) := by simp only [Fintype.card_prod]; ring

/-- One-shot quantum state merging.  For the subnormalized source of weight
`weight`, any registers `e` and `q` whose dimensions multiply to the number of
nonzero eigenvalues of Alice's reduced state: a merging protocol exists whenever
`log₂ |e|` does not exceed half the sum of `log₂ |e × q|` and the conditional
min-entropy lower bound `h`, minus twice `log₂ (1/ε)`.  Alice keeps `e`, sends
`q`, and the protocol error is at most `ε`.  The quantum communication cost is
`log₂ |q|` and the entanglement gain is `log₂ |e|`. -/
theorem PureVector.exists_coherentMergingOneShotProtocol_of_log2_card_le
    (ψ : PureVector (Prod (Prod a b) r))
    {weight : ℝ} (hw0 : 0 < weight) (hw1 : weight ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (h : ℝ)
    (hh : h ≤ (coherentMergingReferenceMarginal ψ).conditionalMinEntropy - log2 weight)
    (hdk : Fintype.card e * Fintype.card q =
      Fintype.card (coherentMergingSourceSupport ψ))
    (hd : log2 (Fintype.card e : ℝ) ≤
      (log2 (Fintype.card (coherentMergingSourceSupport ψ) : ℝ) + h) / 2 - 2 * log2 (1 / ε)) :
    ∃ C : CoherentMergingOneShotProtocol ψ q e (Prod e r),
      C.subnormalizedPurifiedError weight hw0.le hw1 ≤ ε ∧
      C.communicationCost = log2 (Fintype.card q : ℝ) ∧
      C.entanglementGain = log2 (Fintype.card e : ℝ) := by
  classical
  have hr : Nonempty r := coherentMerging_reference_nonempty ψ
  have split : coherentMergingSourceSupport ψ ≃ Prod e q :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod]; exact hdk.symm)
  obtain ⟨U, hU⟩ :=
    coherentMerging_exists_decoupling_unitary ψ hw0 hw1 hε
      (ReferenceIsometry.ofEquiv (Equiv.refl (coherentMergingSourceSupport ψ))) split
      (by linarith)
  have hke : 1 ≤ Fintype.card e := Fintype.card_pos_iff.mpr inferInstance
  have hqa : Fintype.card q ≤ Fintype.card a := by
    calc Fintype.card q = 1 * Fintype.card q := by ring
      _ ≤ Fintype.card e * Fintype.card q := Nat.mul_le_mul_right _ hke
      _ = Fintype.card (coherentMergingSourceSupport ψ) := hdk
      _ ≤ Fintype.card a := coherentMergingSourceSupport_card_le ψ
  have hq : Fintype.card q ≤ Fintype.card a * Fintype.card (Prod e r) := by
    calc Fintype.card q ≤ Fintype.card a * 1 := by simp [hqa]
      _ ≤ Fintype.card a * Fintype.card (Prod e r) :=
        Nat.mul_le_mul_left _ (Fintype.card_pos_iff.mpr inferInstance)
  have hcards := coherentMerging_uhlmann_cards ψ (le_refl _) hq
  obtain ⟨C, -, -, hC⟩ :=
    exists_coherentMergingOneShotProtocol_of_decoupling ψ hw0.le hw1
      (coherentMergingAliceIsometryOfUnitary
        (ReferenceIsometry.ofEquiv (Equiv.refl (coherentMergingSourceSupport ψ))) split U)
      (fun i => (i, Classical.arbitrary r)) (fun _ _ hij => congrArg Prod.fst hij)
      hcards.1 hcards.2 hε.le hU
  exact ⟨C, hC, rfl, rfl⟩

/-- Normalized special case of one-shot quantum state merging: the purified
distance between the output and the target is at most `ε`. -/
theorem PureVector.exists_coherentMergingOneShotProtocol_of_log2_card_le_normalized
    (ψ : PureVector (Prod (Prod a b) r))
    {ε : ℝ} (hε : 0 < ε) (h : ℝ)
    (hh : h ≤ (coherentMergingReferenceMarginal ψ).conditionalMinEntropy)
    (hdk : Fintype.card e * Fintype.card q =
      Fintype.card (coherentMergingSourceSupport ψ))
    (hd : log2 (Fintype.card e : ℝ) ≤
      (log2 (Fintype.card (coherentMergingSourceSupport ψ) : ℝ) + h) / 2 - 2 * log2 (1 / ε)) :
    ∃ C : CoherentMergingOneShotProtocol ψ q e (Prod e r),
      C.purifiedError ≤ ε ∧
      C.communicationCost = log2 (Fintype.card q : ℝ) ∧
      C.entanglementGain = log2 (Fintype.card e : ℝ) := by
  obtain ⟨C, hC, hq, he⟩ :=
    PureVector.exists_coherentMergingOneShotProtocol_of_log2_card_le ψ one_pos le_rfl hε h
      (by rw [log2_one, sub_zero]; exact hh) hdk hd
  refine ⟨C, ?_, hq, he⟩
  rw [← subnormalizedPurifiedError_one C]
  exact hC

/-- A source whose Alice register has rank one merges perfectly, without
communication and without entanglement gain. -/
theorem PureVector.exists_coherentMergingOneShotProtocol_of_card_one
    (ψ : PureVector (Prod (Prod a b) r))
    {weight : ℝ} (hw0 : 0 < weight) (hw1 : weight ≤ 1)
    (hcard : Fintype.card (coherentMergingSourceSupport ψ) = 1) :
    ∃ C : CoherentMergingOneShotProtocol ψ (Fin 1) (Fin 1) (Prod (Fin 1) r),
      C.subnormalizedPurifiedError weight hw0.le hw1 = 0 := by
  classical
  have hr : Nonempty r := coherentMerging_reference_nonempty ψ
  have split : coherentMergingSourceSupport ψ ≃ Prod (Fin 1) (Fin 1) :=
    Fintype.equivOfCardEq (by simp [hcard])
  have hzero :=
    coherentMerging_decoupling_unitary_of_card_one ψ weight hw0.le hw1
      (ReferenceIsometry.ofEquiv (Equiv.refl (coherentMergingSourceSupport ψ))) split hcard
  have hca : 0 < Fintype.card a := Fintype.card_pos_iff.mpr (ψ.nonempty_index.elim fun x => ⟨x.1.1⟩)
  have hcr : 0 < Fintype.card r := Fintype.card_pos_iff.mpr hr
  have hq : Fintype.card (Fin 1) ≤ Fintype.card a * Fintype.card (Prod (Fin 1) r) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hca (Nat.mul_pos (by norm_num) hcr)
  have hcards := coherentMerging_uhlmann_cards ψ (le_refl _) hq
  obtain ⟨C, -, -, hC⟩ :=
    exists_coherentMergingOneShotProtocol_of_decoupling ψ hw0.le hw1
      (coherentMergingAliceIsometryOfUnitary
        (ReferenceIsometry.ofEquiv (Equiv.refl (coherentMergingSourceSupport ψ))) split 1)
      (fun i => (i, Classical.arbitrary r)) (fun _ _ hij => congrArg Prod.fst hij)
      hcards.1 hcards.2 (le_refl 0) (by rw [hzero]; simp)
  exact ⟨C, le_antisymm hC (subnormalizedPurifiedError_nonneg C weight hw0.le hw1)⟩

/-- The cost that complements a floored gain: if the real gain `x` and the real
cost `y` add up to `m`, then `m - ⌊x⌋ = ⌈y⌉`. -/
theorem coherentMerging_ceil_cost_of_floor_gain (m : ℕ) {x y : ℝ} (hx0 : 0 ≤ x)
    (hxm : x ≤ (m : ℝ)) (hxy : x + y = (m : ℝ)) : m - Nat.floor x = Nat.ceil y := by
  have hy : y = (m : ℝ) - x := by
    linarith
  have hmy : 0 ≤ (m : ℝ) - x := sub_nonneg.mpr hxm
  have hf : Nat.floor x ≤ m := (Nat.floor_le_floor hxm).trans (Nat.floor_natCast m).le
  apply Int.natCast_inj.mp
  rw [hy, Int.natCast_ceil_eq_ceil hmy, Nat.cast_sub hf, Int.natCast_floor_eq_floor hx0]
  have hneg : ((m : ℝ) - x) = -(x - ((m : ℤ) : ℝ)) := by
    rw [Int.cast_natCast]
    ring
  rw [hneg, Int.ceil_neg, Int.floor_sub_intCast]
  ring

/-- After padding the exponent to `m = ⌈K⌉`, the cost that complements the
floored gain exceeds the complement `⌈y⌉` of the gain by at most one. -/
theorem coherentMerging_ceil_cost_le_of_floor_gain (m : ℕ) {K x y : ℝ} (hx0 : 0 ≤ x)
    (hxy : x + y = K) (hKm : K ≤ (m : ℝ)) (hmK : (m : ℝ) < K + 1) :
    m - Nat.floor x ≤ Nat.ceil y + 1 := by
  have key : x ≤ (m : ℝ) → m - Nat.floor x ≤ Nat.ceil y + 1 := by
    intro hxm
    have h1 := coherentMerging_ceil_cost_of_floor_gain m hx0 hxm
      (show x + ((m : ℝ) - x) = (m : ℝ) by ring)
    have hsplit : (m : ℝ) - x = ((m : ℝ) - K) + y := by
      linarith
    have hle : ((m : ℝ) - K) + y ≤ ((Nat.ceil y + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil y]
    rw [h1, hsplit]
    exact Nat.ceil_le.mpr hle
  rcases le_or_gt x K with hxK | hxK
  · exact key (hxK.trans hKm)
  · rcases le_or_gt x (m : ℝ) with hxm | hxm
    · exact key hxm
    · have hf : Nat.floor (m : ℝ) ≤ Nat.floor x := Nat.floor_le_floor hxm.le
      rw [Nat.floor_natCast m] at hf
      omega

/-- Products of complementary powers of two. -/
theorem coherentMerging_pow_two_mul_pow_two {m g : ℕ} (hg : g ≤ m) :
    2 ^ g * 2 ^ (m - g) = 2 ^ m := by
  rw [← Nat.pow_add]
  congr 1
  omega

/-- The binary logarithm of a positive natural number is nonnegative. -/
theorem coherentMerging_log2_nat_nonneg {k : ℕ} (hk : 0 < k) : 0 ≤ log2 (k : ℝ) := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hk
  have h2 : log2 1 ≤ log2 (k : ℝ) := log2_mono_of_pos (by norm_num) hk'
  rw [log2_one] at h2
  exact h2

section SourceFormulas

/-- The entanglement gain of the source formula for a register of Rényi zero
entropy `K`: `⌊(K + h) / 2 - 2 log₂ (1 / ε)⌋`. -/
def coherentMergingSourceGain (K h ε : ℝ) : ℕ :=
  Nat.floor ((K + h) / 2 - 2 * log2 (1 / ε))

/-- The quantum communication cost of the source formula for a register of
Rényi zero entropy `K`: `⌈(K - h) / 2 + 2 log₂ (1 / ε)⌉`. -/
def coherentMergingSourceCost (K h ε : ℝ) : ℕ :=
  Nat.ceil ((K - h) / 2 + 2 * log2 (1 / ε))

/-- In the feasible range, the cost of the source formula is the complement of
its gain when the Rényi zero entropy is an integer. -/
theorem coherentMergingSourceCost_eq_sub_of_feasible {m : ℕ} {h ε : ℝ}
    (hx0 : 0 ≤ ((m : ℝ) + h) / 2 - 2 * log2 (1 / ε))
    (hxm : ((m : ℝ) + h) / 2 - 2 * log2 (1 / ε) ≤ (m : ℝ)) :
    coherentMergingSourceCost ((m : ℝ)) h ε = m - coherentMergingSourceGain ((m : ℝ)) h ε := by
  unfold coherentMergingSourceCost coherentMergingSourceGain
  exact (coherentMerging_ceil_cost_of_floor_gain m hx0 hxm (by ring)).symm

/-- After padding the exponent to the ceiling of the Rényi zero entropy, the
cost exceeds the complement of the gain by at most one. -/
theorem coherentMergingSourceCost_ge_sub_of_pad {m : ℕ} {K h ε : ℝ}
    (hx0 : 0 ≤ (K + h) / 2 - 2 * log2 (1 / ε)) (hKm : K ≤ (m : ℝ)) (hmK : (m : ℝ) < K + 1) :
    m - coherentMergingSourceGain K h ε ≤ coherentMergingSourceCost K h ε + 1 := by
  unfold coherentMergingSourceCost coherentMergingSourceGain
  exact coherentMerging_ceil_cost_le_of_floor_gain m hx0 (by ring) hKm hmK

/-- One-shot quantum state merging when the number `2 ^ m` of nonzero
eigenvalues of Alice's reduced state is a power of two.  The entanglement gain
and the communication cost are the formulas of the source: the gain is
`coherentMergingSourceGain`, that is `⌊(m + h) / 2 - 2 log₂ (1 / ε)⌋` ebits, and
the cost is the least integer that is at least `(m - h) / 2 + 2 log₂ (1 / ε)`
qubits. -/
theorem PureVector.exists_coherentMergingOneShotProtocol_of_pow_card
    (ψ : PureVector (Prod (Prod a b) r))
    {weight : ℝ} (hw0 : 0 < weight) (hw1 : weight ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (h : ℝ)
    (hh : h ≤ (coherentMergingReferenceMarginal ψ).conditionalMinEntropy - log2 weight)
    {m : ℕ} (hm : Fintype.card (coherentMergingSourceSupport ψ) = 2 ^ m)
    (hhm : h ≤ (m : ℝ))
    (hfeas : 2 * log2 (1 / ε) ≤ ((m : ℝ) + h) / 2)
    (g : ℕ) (hg : g = coherentMergingSourceGain ((m : ℝ)) h ε) :
    ∃ C : CoherentMergingOneShotProtocol ψ (Fin (2 ^ (m - g))) (Fin (2 ^ g)) (Prod (Fin (2 ^ g)) r),
      C.subnormalizedPurifiedError weight hw0.le hw1 ≤ ε ∧
      C.entanglementGain = (g : ℝ) ∧
      C.communicationCost = ((m - g : ℕ) : ℝ) ∧
      coherentMergingSourceCost ((m : ℝ)) h ε = m - g := by
  classical
  have hc0 := two_mul_log2_one_div_nonneg hε0 hε1
  have hx0 : 0 ≤ ((m : ℝ) + h) / 2 - 2 * log2 (1 / ε) := by
    linarith
  have hxm : ((m : ℝ) + h) / 2 - 2 * log2 (1 / ε) ≤ (m : ℝ) := by
    linarith
  have hgm : g ≤ m := by
    have hle : ((g : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [hg]
      exact le_trans (Nat.floor_le hx0) hxm
    exact_mod_cast hle
  have hk : log2 (Fintype.card (coherentMergingSourceSupport ψ) : ℝ) = (m : ℝ) := by
    rw [hm]
    exact log2_two_pow_nat m
  have hdk : Fintype.card (Fin (2 ^ g)) * Fintype.card (Fin (2 ^ (m - g))) =
      Fintype.card (coherentMergingSourceSupport ψ) := by
    rw [Fintype.card_fin, Fintype.card_fin, coherentMerging_pow_two_mul_pow_two hgm]
    exact hm.symm
  have hd : log2 (Fintype.card (Fin (2 ^ g)) : ℝ) ≤
      (log2 (Fintype.card (coherentMergingSourceSupport ψ) : ℝ) + h) / 2 - 2 * log2 (1 / ε) := by
    rw [Fintype.card_fin, log2_two_pow_nat, hk, hg]
    exact Nat.floor_le hx0
  obtain ⟨C, hC, -, -⟩ :=
    PureVector.exists_coherentMergingOneShotProtocol_of_log2_card_le ψ hw0 hw1 hε0 h hh
      (e := Fin (2 ^ g)) (q := Fin (2 ^ (m - g))) hdk hd
  refine ⟨C, hC, ?_, ?_, (coherentMergingSourceCost_eq_sub_of_feasible hx0 hxm).trans (by rw [hg])⟩
  · rw [CoherentMergingOneShotProtocol.entanglementGain, Fintype.card_fin,
      log2_two_pow_nat]
  · rw [CoherentMergingOneShotProtocol.communicationCost, Fintype.card_fin,
      log2_two_pow_nat]

/-- One-shot quantum state merging for a general number `k` of nonzero
eigenvalues of Alice's reduced state.  The source's rounding formulas need the
compressed register to split into a power-of-two number of cells, so the
register is padded to `2 ^ m` with `m = ⌈log₂ k⌉`.  The entanglement gain is
the source's value `coherentMergingSourceGain (log₂ k) h ε`, and the
communication cost exceeds the source's value
`coherentMergingSourceCost (log₂ k) h ε` by at most one qubit.  Bob's half of
the maximally entangled state is then `e × q × r`. -/
theorem PureVector.exists_coherentMergingOneShotProtocol_general
    (ψ : PureVector (Prod (Prod a b) r))
    {weight : ℝ} (hw0 : 0 < weight) (hw1 : weight ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (h : ℝ)
    (hh : h ≤ (coherentMergingReferenceMarginal ψ).conditionalMinEntropy - log2 weight)
    {m : ℕ}
    (hm : (m : ℝ) = (Nat.ceil (log2 (Fintype.card (coherentMergingSourceSupport ψ) : ℝ)) : ℝ))
    (hhm : h ≤ (m : ℝ))
    (hfeas : 2 * log2 (1 / ε) ≤
      (log2 (Fintype.card (coherentMergingSourceSupport ψ) : ℝ) + h) / 2)
    (g : ℕ)
    (hg : g = coherentMergingSourceGain
      (log2 (Fintype.card (coherentMergingSourceSupport ψ) : ℝ)) h ε) :
    ∃ C : CoherentMergingOneShotProtocol ψ (Fin (2 ^ (m - g))) (Fin (2 ^ g))
        ((Fin (2 ^ g) × Fin (2 ^ (m - g))) × r),
      C.subnormalizedPurifiedError weight hw0.le hw1 ≤ ε ∧
      C.entanglementGain = (g : ℝ) ∧
      C.communicationCost = ((m - g : ℕ) : ℝ) ∧
      m - g ≤ coherentMergingSourceCost
        (log2 (Fintype.card (coherentMergingSourceSupport ψ) : ℝ)) h ε + 1 := by
  classical
  have hr : Nonempty r := coherentMerging_reference_nonempty ψ
  have hk : 0 < Fintype.card (coherentMergingSourceSupport ψ) :=
    Fintype.card_pos_iff.mpr (coherentMergingSourceSupport_nonempty ψ)
  have hKm : log2 (Fintype.card (coherentMergingSourceSupport ψ) : ℝ) ≤ (m : ℝ) := by
    rw [hm]
    exact Nat.le_ceil _
  have hmK : (m : ℝ) < log2 (Fintype.card (coherentMergingSourceSupport ψ) : ℝ) + 1 := by
    rw [hm]
    exact Nat.ceil_lt_add_one (coherentMerging_log2_nat_nonneg hk)
  have hkle : Fintype.card (coherentMergingSourceSupport ψ) ≤ 2 ^ m := by
    have h2 := le_two_pow_ceil_log2 _ hk
    rw [Nat.cast_inj.mp hm]
    exact h2
  have hc0 := two_mul_log2_one_div_nonneg hε0 hε1
  have hx0 : 0 ≤ (log2 (Fintype.card (coherentMergingSourceSupport ψ) : ℝ) + h) / 2 -
      2 * log2 (1 / ε) := by
    linarith
  have hxm : (log2 (Fintype.card (coherentMergingSourceSupport ψ) : ℝ) + h) / 2 -
      2 * log2 (1 / ε) ≤ (m : ℝ) := by
    linarith
  have hfloor : ((Nat.floor ((log2 (Fintype.card (coherentMergingSourceSupport ψ) : ℝ) + h) / 2 -
      2 * log2 (1 / ε)) : ℕ) : ℝ) ≤ (m : ℝ) :=
    le_trans (Nat.floor_le hx0) hxm
  have hgm : g ≤ m := by
    have hle : ((g : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [hg]
      exact hfloor
    exact_mod_cast hle
  have hpad : Function.Injective
      (fun (x : coherentMergingSourceSupport ψ) =>
        Fin.castLE hkle (Fintype.equivFin (coherentMergingSourceSupport ψ) x)) := by
    intro x y hxy
    apply (Fintype.equivFin (coherentMergingSourceSupport ψ)).injective
    apply Fin.ext
    exact congrArg (fun z : Fin (2 ^ m) => (z : ℕ)) hxy
  have hpow : 2 ^ g * 2 ^ (m - g) = 2 ^ m := coherentMerging_pow_two_mul_pow_two hgm
  have split : Fin (2 ^ m) ≃ Prod (Fin (2 ^ g)) (Fin (2 ^ (m - g))) :=
    (finCongr hpow).symm.trans finProdFinEquiv.symm
  have hmin : log2 (Fintype.card (Fin (2 ^ g)) : ℝ) ≤
      (log2 (Fintype.card (Fin (2 ^ m)) : ℝ) +
        ((coherentMergingReferenceMarginal ψ).conditionalMinEntropy - log2 weight)) / 2 -
        2 * log2 (1 / ε) := by
    rw [Fintype.card_fin, Fintype.card_fin, log2_two_pow_nat,
      log2_two_pow_nat, hg]
    have hxle : (log2 (Fintype.card (coherentMergingSourceSupport ψ) : ℝ) + h) / 2 -
        2 * log2 (1 / ε) ≤
        ((m : ℝ) +
          ((coherentMergingReferenceMarginal ψ).conditionalMinEntropy - log2 weight)) / 2 -
        2 * log2 (1 / ε) := by
      linarith
    calc ((Nat.floor ((log2 (Fintype.card (coherentMergingSourceSupport ψ) : ℝ) + h) / 2 -
          2 * log2 (1 / ε)) : ℕ) : ℝ) ≤
        (log2 (Fintype.card (coherentMergingSourceSupport ψ) : ℝ) + h) / 2 - 2 * log2 (1 / ε) :=
        Nat.floor_le hx0
      _ ≤ _ := hxle
  obtain ⟨U, hU⟩ :=
    coherentMerging_exists_decoupling_unitary ψ hw0 hw1 hε0
      (ReferenceIsometry.ofInjective
        (fun x : coherentMergingSourceSupport ψ =>
          Fin.castLE hkle (Fintype.equivFin (coherentMergingSourceSupport ψ) x)) hpad) split hmin
  have hca : 0 < Fintype.card a := Fintype.card_pos_iff.mpr (ψ.nonempty_index.elim fun x => ⟨x.1.1⟩)
  have hcr : 0 < Fintype.card r := Fintype.card_pos_iff.mpr hr
  have hqr : Fintype.card (Prod (Fin (2 ^ g)) r) ≤
      Fintype.card ((Fin (2 ^ g) × Fin (2 ^ (m - g))) × r) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have hq : Fintype.card (Fin (2 ^ (m - g))) ≤
      Fintype.card a * Fintype.card ((Fin (2 ^ g) × Fin (2 ^ (m - g))) × r) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc 2 ^ (m - g) ≤ 2 ^ g * 2 ^ (m - g) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos g)
      _ ≤ (2 ^ g * 2 ^ (m - g)) * Fintype.card r := Nat.le_mul_of_pos_right _ hcr
      _ ≤ Fintype.card a * ((2 ^ g * 2 ^ (m - g)) * Fintype.card r) :=
        Nat.le_mul_of_pos_left _ hca
  have hcards := coherentMerging_uhlmann_cards ψ hqr hq
  obtain ⟨C, -, -, hC⟩ :=
    exists_coherentMergingOneShotProtocol_of_decoupling ψ hw0.le hw1
      (coherentMergingAliceIsometryOfUnitary
        (ReferenceIsometry.ofInjective
          (fun x : coherentMergingSourceSupport ψ =>
            Fin.castLE hkle (Fintype.equivFin (coherentMergingSourceSupport ψ) x)) hpad) split U)
      (fun i => ((i, 0), Classical.arbitrary r))
      (fun _ _ hij => congrArg Prod.fst (congrArg Prod.fst hij))
      hcards.1 hcards.2 hε0.le hU
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · rw [CoherentMergingOneShotProtocol.entanglementGain, Fintype.card_fin,
      log2_two_pow_nat]
  · rw [CoherentMergingOneShotProtocol.communicationCost, Fintype.card_fin,
      log2_two_pow_nat]
  · rw [hg]
    exact coherentMergingSourceCost_ge_sub_of_pad hx0 hKm hmK

end SourceFormulas

end Achievability

end

end QIT
