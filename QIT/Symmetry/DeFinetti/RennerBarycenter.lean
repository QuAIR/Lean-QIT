/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Symmetry.DeFinetti.RennerProjectors
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

@[expose] public section

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal
open MeasureTheory
open Convexity

namespace QIT

universe u v

noncomputable section

/-- In a finite-dimensional real normed space, the convex hull of a compact
set is compact. Caratheodory bounds the number of points needed in every
convex combination; the resulting finite simplex/tuple space is compact. -/
theorem isCompact_convexHull_of_finiteDimensional
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E}
    (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let Φ : (Σ m : Fin (Module.finrank ℝ E + 2),
      StdSimplex ℝ (Fin m) × (Fin m → s)) → E :=
    fun q => ∑ i : Fin q.1, q.2.1.weights i • (q.2.2 i : E)
  have hΦ : Continuous Φ := by
    apply continuous_sigma
    intro m
    dsimp [Φ]
    apply continuous_finsetSum (Finset.univ : Finset (Fin m))
    intro i _
    exact ((StdSimplex.continuous_weights_apply (R := ℝ) i).comp continuous_fst).smul
      (continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd))
  have hcompact : IsCompact (Set.range Φ) := isCompact_range hΦ
  have heq : Set.range Φ = convexHull ℝ s := by
    apply Set.Subset.antisymm
    · rintro x ⟨⟨m, w, z⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem
        (fun i _ => w.weights_nonneg i)
        (by simp)
        (fun i _ => subset_convexHull ℝ s (z i).property)
    · intro x hx
      obtain ⟨ι, hι, z, w, hz, hai, hw, hsum, hrepr⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      let _ := hι
      have hcard : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
        hai.card_le_finrank_succ.trans
          (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
      let w' : StdSimplex ℝ (Fin (Fintype.card ι)) :=
        { weights := Finsupp.equivFunOnFinite.symm (fun j => w (e.symm j))
          nonneg := fun j => by simpa using (hw (e.symm j)).le
          total := by
            simpa [Finsupp.sum_fintype] using
              (e.symm.sum_comp w).trans hsum }
      let z' : Fin (Fintype.card ι) → s := fun j =>
        ⟨z (e.symm j), hz (Set.mem_range_self _)⟩
      let m : Fin (Module.finrank ℝ E + 2) :=
        ⟨Fintype.card ι, by omega⟩
      refine ⟨⟨m, w', z'⟩, ?_⟩
      simpa [Φ, w', z', m] using
        (e.symm.sum_comp (fun i => w i • z i)).trans hrepr
  exact heq ▸ hcompact

/-- A probability integral lies in the convex hull of the range of its
continuous integrand on a compact domain. -/
theorem integral_mem_convexHull_range
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    [CompactSpace α] (f : α → E) (hf : Continuous f) (hfi : Integrable f μ) :
    (∫ x, f x ∂μ) ∈ convexHull ℝ (Set.range f) := by
  have hcompact : IsCompact (Set.range f) := isCompact_range hf
  have hclosed : IsClosed (convexHull ℝ (Set.range f)) :=
    (isCompact_convexHull_of_finiteDimensional hcompact).isClosed
  refine Convex.integral_mem (s := convexHull ℝ (Set.range f)) (f := f) (μ := μ)
    (convex_convexHull ℝ _) hclosed ?_ hfi
  exact Filter.Eventually.of_forall fun x =>
    subset_convexHull ℝ (Set.range f) (Set.mem_range_self x)

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [Fintype a] [DecidableEq a]

/-- Exact zero-trace route for a PSD matrix. -/
private theorem psd_eq_zero_of_trace_re_eq_zero {α : Type*} [Fintype α]
    {A : CMatrix α} (hA : A.PosSemidef) (htrace : A.trace.re = 0) : A = 0 := by
  apply (Matrix.PosSemidef.trace_eq_zero_iff hA).mp
  apply Complex.ext
  · simpa using htrace
  · simpa using (Matrix.PosSemidef.trace_nonneg hA).2.symm

/-- Real scaling preserves a projector-sandwich fixed-point equation. -/
private theorem sandwich_real_smul {α : Type*} [Fintype α]
    (P A : CMatrix α) (t : ℝ) (hfixed : P * A * P = A) :
    P * (t • A) * P = t • A := by
  rw [Matrix.mul_smul, Matrix.smul_mul, hfixed]

/-- A common projector fixes a finite sum when it fixes every summand. -/
private theorem sandwich_sum
    {κ : Type*} {α : Type*} [Fintype κ] [Fintype α]
    (P : CMatrix α) (A : κ → CMatrix α)
    (hfixed : ∀ i, P * A i * P = A i) :
    P * (∑ i, A i) * P = ∑ i, A i := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, hfixed]

/-- Real scaling cannot increase matrix rank, including the zero-scalar case. -/
private theorem rank_real_smul_le {α : Type*} [Fintype α]
    (A : CMatrix α) (t : ℝ) : (t • A).rank ≤ A.rank := by
  by_cases ht : t = 0
  · simp [ht]
  · have htC : (t : ℂ) ∈ nonZeroDivisors ℂ :=
      mem_nonZeroDivisors_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht)
    change (((t : ℂ) • A).rank ≤ A.rank)
    exact (Matrix.rank_smul_of_mem_nonZeroDivisors A htC).le

/-- The zero subnormalized state used by the normalize-or-zero split. -/
private def zeroSubnormalized (α : Type*) [Fintype α] [DecidableEq α] :
    SubnormalizedState α where
  matrix := 0
  pos := Matrix.PosSemidef.zero
  trace_le_one := by simp

/-- Normalize a nonzero-trace PSD matrix, and use zero otherwise. -/
private def normalizeOrZero {α : Type*} [Fintype α] [DecidableEq α]
    (A : CMatrix α) (hA : A.PosSemidef) : SubnormalizedState α :=
  if htr : A.trace.re = 0 then
    zeroSubnormalized α
  else
    (State.normalizePSD A hA htr).toSubnormalized

/-- The mass to use as the weight in the normalize-or-zero split. -/
private def traceMass {α : Type*} [Fintype α]
    (A : CMatrix α) (hA : A.PosSemidef) : ℝ≥0 :=
  ⟨A.trace.re, (Matrix.PosSemidef.trace_nonneg hA).1⟩

private theorem normalizeOrZero_normalized_or_zero {α : Type*} [Fintype α] [DecidableEq α]
    (A : CMatrix α) (hA : A.PosSemidef) :
    (normalizeOrZero A hA).matrix.trace = 1 ∨
      (normalizeOrZero A hA).matrix = 0 := by
  unfold normalizeOrZero
  split_ifs with htr
  · exact Or.inr rfl
  · exact Or.inl (State.normalizePSD A hA htr).trace_eq_one

/-- Normalization preserves projector-sandwich support. -/
private theorem normalizeOrZero_sandwich {α : Type*} [Fintype α] [DecidableEq α]
    (P A : CMatrix α) (hA : A.PosSemidef) (hfixed : P * A * P = A) :
    P * (normalizeOrZero A hA).matrix * P =
      (normalizeOrZero A hA).matrix := by
  unfold normalizeOrZero
  split_ifs with htr
  · simp [zeroSubnormalized]
  · change P * ((A.trace.re)⁻¹ • A) * P = (A.trace.re)⁻¹ • A
    exact sandwich_real_smul P A (A.trace.re)⁻¹ hfixed

/-- Normalization preserves a rank-at-most-one bound. -/
private theorem normalizeOrZero_rank_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (A : CMatrix α) (hA : A.PosSemidef) (hrank : A.rank ≤ 1) :
    (normalizeOrZero A hA).matrix.rank ≤ 1 := by
  unfold normalizeOrZero
  split_ifs with htr
  · simp [zeroSubnormalized]
  · change (((A.trace.re)⁻¹ • A).rank ≤ 1)
    exact (rank_real_smul_le A (A.trace.re)⁻¹).trans hrank

/-- The trace mass times the normalized-or-zero component reconstructs the input. -/
private theorem traceMass_smul_normalizeOrZero {α : Type*} [Fintype α] [DecidableEq α]
    (A : CMatrix α) (hA : A.PosSemidef) :
    (traceMass A hA : ℝ) • (normalizeOrZero A hA).matrix = A := by
  unfold traceMass normalizeOrZero
  split_ifs with htr
  · have hzero : A = 0 := psd_eq_zero_of_trace_re_eq_zero hA htr
    simp [zeroSubnormalized, hzero]
  · change A.trace.re • ((A.trace.re)⁻¹ • A) = A
    rw [smul_smul, mul_inv_cancel₀ htr, one_smul]

/--
Finite supported subnormalized Renner barycenter.

`bases` is indexed so that every existing `FiniteRennerMIIDMixture` converts
without assuming that its bases coincide. The Haar construction instantiates
`bases := fun _ => ν` for its fixed source base `ν` and varies `rotations`.
-/
structure FiniteRennerMIIDSupportedSubnormalizedMixture
    (ι : Type u) (a : Type v) [Fintype ι] [Fintype a] [DecidableEq a]
    (m r : ℕ) where
  probs : ι → ℝ≥0
  weights_sum_le : (∑ i, probs i) ≤ 1
  bases : ι → PureVector a
  rotations : ι → Matrix.unitaryGroup a ℂ
  components : ι → SubnormalizedState (TensorPower a (m + r))
  components_normalized_or_zero : ∀ i,
    (components i).matrix.trace = 1 ∨ (components i).matrix = 0
  supported : ∀ i,
    rennerMIIDProjector (a := a) m r (bases i) (rotations i) *
        (components i).matrix *
      rennerMIIDProjector (a := a) m r (bases i) (rotations i) =
        (components i).matrix

namespace FiniteRennerMIIDSupportedSubnormalizedMixture

variable {m r : ℕ}
variable (M : FiniteRennerMIIDSupportedSubnormalizedMixture ι a m r)

/-- The finite barycenter matrix. Real scalars make the trace bound direct. -/
def matrix : CMatrix (TensorPower a (m + r)) :=
  ∑ i, (M.probs i : ℝ) • (M.components i).matrix

/-- The finite barycenter as a subnormalized state. -/
def state : SubnormalizedState (TensorPower a (m + r)) where
  matrix := M.matrix
  pos := by
    exact Matrix.posSemidef_sum Finset.univ fun i _ =>
      (M.components i).pos.smul (NNReal.coe_nonneg (M.probs i))
  trace_le_one := by
    have htrace : M.matrix.trace.re =
        ∑ i, (M.probs i : ℝ) * (M.components i).matrix.trace.re := by
      simp [matrix, Matrix.trace_sum, Matrix.trace_smul, Complex.real_smul]
    rw [htrace]
    calc
      (∑ i, (M.probs i : ℝ) * (M.components i).matrix.trace.re) ≤
          ∑ i, (M.probs i : ℝ) * 1 := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (M.components i).trace_le_one
          (NNReal.coe_nonneg (M.probs i))
      _ = ∑ i, (M.probs i : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast M.weights_sum_le

@[simp]
theorem state_matrix : M.state.matrix = M.matrix := rfl

@[simp]
theorem matrix_eq :
    M.matrix = ∑ i, (M.probs i : ℝ) • (M.components i).matrix := rfl

theorem state_pos : M.matrix.PosSemidef := M.state.pos

theorem state_trace_le_one : M.matrix.trace.re ≤ 1 := M.state.trace_le_one

/-- If one projector fixes every component, it fixes the finite barycenter.
Different components need not have such a common projector. -/
theorem commonProjector_sandwich (P : CMatrix (TensorPower a (m + r)))
    (hP : ∀ i, P * (M.components i).matrix * P = (M.components i).matrix) :
    P * M.matrix * P = M.matrix := by
  unfold matrix
  apply sandwich_sum
  intro i
  rw [Matrix.mul_smul, Matrix.smul_mul, hP i]

end FiniteRennerMIIDSupportedSubnormalizedMixture

namespace FiniteRennerMIIDMixture

variable {m r : ℕ} (M : FiniteRennerMIIDMixture ι a m r)

/-- Unconditional one-way conversion from the normalized pure-component mixture. -/
def toSupportedSubnormalizedMixture :
    FiniteRennerMIIDSupportedSubnormalizedMixture ι a m r where
  probs := M.probs
  weights_sum_le := M.weights_sum.le
  bases := M.bases
  rotations := fun _ => 1
  components := fun i => (M.vectors i).state.toSubnormalized
  components_normalized_or_zero := by
    intro i
    exact Or.inl (M.vectors i).state.trace_eq_one
  supported := by
    intro i
    have hP : rennerMIIDProjector (a := a) m r (M.bases i) 1 =
        rennerMIIDProjectorFor (a := a) m r (M.bases i) := by
      simp [rennerMIIDProjector, rennerMIIDProjectorId]
    change rennerMIIDProjector (a := a) m r (M.bases i) 1 *
        (M.vectors i).state.matrix *
      rennerMIIDProjector (a := a) m r (M.bases i) 1 =
        (M.vectors i).state.matrix
    rw [hP]
    exact State.rennerMIIDProjector_sandwich_eq_of_supported
      (State.supportedOnRennerMIIDSubspace_of_rankOne (M.renner_miid i))

@[simp]
theorem toSupportedSubnormalizedMixture_matrix :
    M.toSupportedSubnormalizedMixture.matrix = M.state.matrix := by
  simp [FiniteRennerMIIDSupportedSubnormalizedMixture.matrix,
    toSupportedSubnormalizedMixture, NNReal.smul_def]

@[simp]
theorem toSupportedSubnormalizedMixture_state :
    M.toSupportedSubnormalizedMixture.state = M.state.toSubnormalized := by
  apply SubnormalizedState.ext
  exact M.toSupportedSubnormalizedMixture_matrix

end FiniteRennerMIIDMixture

/-- Rank-one companion: only the components, not their sum, have rank at most one. -/
structure FiniteRennerMIIDSupportedRankOneSubnormalizedMixture
    (ι : Type u) (a : Type v) [Fintype ι] [Fintype a] [DecidableEq a]
    (m r : ℕ) extends
      FiniteRennerMIIDSupportedSubnormalizedMixture ι a m r where
  components_rank_le_one : ∀ i, (components i).matrix.rank ≤ 1

namespace FiniteRennerMIIDSupportedRankOneSubnormalizedMixture

variable {m r : ℕ}
variable (M : FiniteRennerMIIDSupportedRankOneSubnormalizedMixture ι a m r)

/-- The rank-one companion has the same finite barycenter matrix. -/
abbrev matrix : CMatrix (TensorPower a (m + r)) :=
  M.toFiniteRennerMIIDSupportedSubnormalizedMixture.matrix

/-- The rank-one companion has the same subnormalized barycenter state. -/
abbrev state : SubnormalizedState (TensorPower a (m + r)) :=
  M.toFiniteRennerMIIDSupportedSubnormalizedMixture.state

end FiniteRennerMIIDSupportedRankOneSubnormalizedMixture

namespace FiniteRennerMIIDMixture

variable {m r : ℕ} (M : FiniteRennerMIIDMixture ι a m r)

/-- The legacy normalized pure mixture also satisfies the rank-one companion. -/
def toSupportedRankOneSubnormalizedMixture :
    FiniteRennerMIIDSupportedRankOneSubnormalizedMixture ι a m r where
  toFiniteRennerMIIDSupportedSubnormalizedMixture :=
    M.toSupportedSubnormalizedMixture
  components_rank_le_one := by
    intro i
    exact (M.vectors i).state_matrix_rank_le_one

end FiniteRennerMIIDMixture

namespace State

variable [Nonempty a] {m k r : ℕ}

/-- Internal form of the finite extraction that also records the Haar point
used for each normalized-or-zero component. -/
private theorem rennerProjectedFamily_exists_supportedSubnormalizedMixture_aux
    (ρ : State (TensorPower a ((m + r) + k))) (ν : PureVector a)
    (hρ : ρ.SupportedOnSymmetricSubspace (a := a)) :
    ∃ (ι : Type v) (_ : Fintype ι)
      (M : FiniteRennerMIIDSupportedSubnormalizedMixture ι a m r),
      M.matrix = ρ.rennerProjectedRhoUAverageMatrix
        (a := a) (m := m) (k := k) (r := r) ν ∧
      (∀ i, M.components i = normalizeOrZero
        (ρ.rennerProjectedRhoUMatrix
          (a := a) (m := m) (k := k) (r := r) ν (M.rotations i))
        (rennerProjectedRhoUMatrix_posSemidef ρ ν (M.rotations i))) ∧
      ∀ i, symmetricProjectionMatrix (a := a) (m + r) *
          (M.components i).matrix *
        symmetricProjectionMatrix (a := a) (m + r) =
          (M.components i).matrix := by
  classical
  let f : Matrix.unitaryGroup a ℂ → CMatrix (TensorPower a (m + r)) :=
    fun U => ρ.rennerProjectedRhoUMatrix (a := a) (m := m) (k := k) (r := r) ν U
  have hfcont : Continuous f := by
    simpa [f] using rennerProjectedRhoUMatrix_continuous (a := a) ρ ν
  have hfi : Integrable f (unitaryHaarMeasure (a := a)) := by
    simpa [f] using rennerProjectedRhoUMatrix_integrable (a := a) ρ ν
  have hmem : (∫ U, f U ∂unitaryHaarMeasure (a := a)) ∈
      convexHull ℝ (Set.range f) :=
    integral_mem_convexHull_range f hfcont hfi
  obtain ⟨ι, hι, z, w, hz, hai, hw, hsum, hrepr⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem
  let _ := hι
  let _ := hai
  let _ := hsum
  choose U hU using fun i => hz (Set.mem_range_self i)
  let X : ι → CMatrix (TensorPower a (m + r)) := fun i => f (U i)
  have hXpos (i : ι) : (X i).PosSemidef := by
    simpa [X, f] using rennerProjectedRhoUMatrix_posSemidef ρ ν (U i)
  have hdecomp : (∑ i, w i • X i) =
      ρ.rennerProjectedRhoUAverageMatrix (a := a) (m := m) (k := k) (r := r) ν := by
    calc
      (∑ i, w i • X i) = ∑ i, w i • z i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show X i = z i from hU i]
      _ = ∫ U, f U ∂unitaryHaarMeasure (a := a) := hrepr
      _ = ρ.rennerProjectedRhoUAverageMatrix
          (a := a) (m := m) (k := k) (r := r) ν := rfl
  let p : ι → ℝ≥0 := fun i =>
    ⟨w i * (traceMass (X i) (hXpos i) : ℝ),
      mul_nonneg (hw i).le (traceMass (X i) (hXpos i)).val_nonneg⟩
  have hpsum : (∑ i, (p i : ℝ)) =
      (ρ.rennerProjectedRhoUAverageMatrix
        (a := a) (m := m) (k := k) (r := r) ν).trace.re := by
    calc
      (∑ i, (p i : ℝ)) = ∑ i, w i * (X i).trace.re := by rfl
      _ = (∑ i, w i • X i).trace.re := by
        simp [Matrix.trace_sum, Matrix.trace_smul, Complex.real_smul]
      _ = (ρ.rennerProjectedRhoUAverageMatrix
          (a := a) (m := m) (k := k) (r := r) ν).trace.re := by rw [hdecomp]
  have hp_le : (∑ i, p i) ≤ 1 := by
    have hreal : (∑ i, (p i : ℝ)) ≤ 1 := by
      rw [hpsum]
      exact rennerProjectedRhoUAverageMatrix_trace_re_le_one ρ ν hρ
    exact_mod_cast hreal
  let σ : ι → SubnormalizedState (TensorPower a (m + r)) :=
    fun i => normalizeOrZero (X i) (hXpos i)
  let M : FiniteRennerMIIDSupportedSubnormalizedMixture ι a m r := {
    probs := p
    weights_sum_le := hp_le
    bases := fun _ => ν
    rotations := U
    components := σ
    components_normalized_or_zero := by
      intro i
      exact normalizeOrZero_normalized_or_zero (X i) (hXpos i)
    supported := by
      intro i
      exact normalizeOrZero_sandwich _ _ _
        (by
          simpa [X, f] using
            rennerProjectedRhoUMatrix_projector_sandwich ρ ν (U i)) }
  have hMmatrix : M.matrix = ρ.rennerProjectedRhoUAverageMatrix
      (a := a) (m := m) (k := k) (r := r) ν := by
    calc
      M.matrix = ∑ i, (p i : ℝ) • (σ i).matrix := rfl
      _ = ∑ i, w i • X i := by
        apply Finset.sum_congr rfl
        intro i _
        change (w i * (traceMass (X i) (hXpos i) : ℝ)) •
          (normalizeOrZero (X i) (hXpos i)).matrix = w i • X i
        rw [← smul_smul, traceMass_smul_normalizeOrZero]
      _ = ρ.rennerProjectedRhoUAverageMatrix
          (a := a) (m := m) (k := k) (r := r) ν := hdecomp
  refine ⟨ι, hι, M, hMmatrix, fun i => rfl, ?_⟩
  intro i
  change symmetricProjectionMatrix (a := a) (m + r) *
      (normalizeOrZero (X i) (hXpos i)).matrix *
    symmetricProjectionMatrix (a := a) (m + r) =
      (normalizeOrZero (X i) (hXpos i)).matrix
  exact normalizeOrZero_sandwich _ _ _
    (by
      simpa [X, f] using
        State.rennerProjectedRhoUMatrix_symmetricProjectionMatrix_sandwich_of_supported
          ρ ν hρ (U i))

/-- The Haar-averaged projected family has an exact finite supported
subnormalized barycenter. The weights are subprobabilistic because projection
can discard trace mass; no component is assumed nonzero. -/
theorem rennerProjectedFamily_exists_supportedSubnormalizedMixture
    (ρ : State (TensorPower a ((m + r) + k))) (ν : PureVector a)
    (hρ : ρ.SupportedOnSymmetricSubspace (a := a)) :
    ∃ (ι : Type v) (_ : Fintype ι)
      (M : FiniteRennerMIIDSupportedSubnormalizedMixture ι a m r),
      M.matrix = ρ.rennerProjectedRhoUAverageMatrix
        (a := a) (m := m) (k := k) (r := r) ν := by
  obtain ⟨ι, hι, M, hM, _, _⟩ :=
    rennerProjectedFamily_exists_supportedSubnormalizedMixture_aux ρ ν hρ
  exact ⟨ι, hι, M, hM⟩

/-- Haar-generated finite supported-subnormalized replacement with the
additional componentwise symmetric-subspace support required by Renner's final
representation theorem. The older gentle-bound API below remains available as
the same result with this extra proof datum omitted. -/
theorem rennerProjectedFamily_exists_supportedSymmetricSubnormalizedMixture_gentle_bound
    (ρ : State (TensorPower a ((m + r) + k))) (ν : PureVector a)
    (hρ : ρ.SupportedOnSymmetricSubspace (a := a)) :
    ∃ (ι : Type v) (_ : Fintype ι)
      (M : FiniteRennerMIIDSupportedSubnormalizedMixture ι a m r),
      M.matrix = ρ.rennerProjectedRhoUAverageMatrix
        (a := a) (m := m) (k := k) (r := r) ν ∧
      (∀ i, symmetricProjectionMatrix (a := a) (m + r) *
          (M.components i).matrix *
        symmetricProjectionMatrix (a := a) (m + r) =
          (M.components i).matrix) ∧
      traceNorm
          ((ρ.traceOutLastK (a := a) (n := m + r) (k := k)).matrix - M.matrix) ≤
        3 * traceNorm
          (∫ U : Matrix.unitaryGroup a ℂ,
            ((1 : CMatrix (TensorPower a (m + r))) -
              rennerMIIDProjector (a := a) m r ν U) *
              ρ.rennerRhoUMatrix (a := a) (n := m + r) (k := k) ν U
            ∂unitaryHaarMeasure (a := a)) := by
  obtain ⟨ι, hι, M, hM, _, hsym⟩ :=
    rennerProjectedFamily_exists_supportedSubnormalizedMixture_aux ρ ν hρ
  refine ⟨ι, hι, M, hM, hsym, ?_⟩
  rw [hM]
  exact rennerProjectedFamily_gentle_traceNorm_bound_of_supported ρ ν hρ

/-- Finite supported subnormalized replacement for the projected Haar family,
combined with Renner's gentle-measurement bound. This realizes the finite
barycenter route in Renner `sub.tex:833-908`; it does not assert the later
exponential estimate. -/
theorem rennerProjectedFamily_exists_supportedSubnormalizedMixture_gentle_bound
    (ρ : State (TensorPower a ((m + r) + k))) (ν : PureVector a)
    (hρ : ρ.SupportedOnSymmetricSubspace (a := a)) :
    ∃ (ι : Type v) (_ : Fintype ι)
      (M : FiniteRennerMIIDSupportedSubnormalizedMixture ι a m r),
      M.matrix = ρ.rennerProjectedRhoUAverageMatrix
        (a := a) (m := m) (k := k) (r := r) ν ∧
      traceNorm
          ((ρ.traceOutLastK (a := a) (n := m + r) (k := k)).matrix - M.matrix) ≤
        3 * traceNorm
          (∫ U : Matrix.unitaryGroup a ℂ,
            ((1 : CMatrix (TensorPower a (m + r))) -
              rennerMIIDProjector (a := a) m r ν U) *
              ρ.rennerRhoUMatrix (a := a) (n := m + r) (k := k) ν U
            ∂unitaryHaarMeasure (a := a)) := by
  obtain ⟨ι, hι, M, hM, _, hbound⟩ :=
    rennerProjectedFamily_exists_supportedSymmetricSubnormalizedMixture_gentle_bound ρ ν hρ
  exact ⟨ι, hι, M, hM, hbound⟩

/-- Pure-input finite extraction with both rank-at-most-one components and
componentwise symmetric-subspace support. Zero components remain allowed. -/
theorem rennerProjectedFamily_exists_supportedSymmetricRankOneSubnormalizedMixture_gentle_bound
    (ψ : PureVector (TensorPower a ((m + r) + k))) (ν : PureVector a)
    (hψ : ψ.state.SupportedOnSymmetricSubspace (a := a)) :
    ∃ (ι : Type v) (_ : Fintype ι)
      (M : FiniteRennerMIIDSupportedRankOneSubnormalizedMixture ι a m r),
      M.matrix = ψ.state.rennerProjectedRhoUAverageMatrix
        (a := a) (m := m) (k := k) (r := r) ν ∧
      (∀ i, symmetricProjectionMatrix (a := a) (m + r) *
          (M.components i).matrix *
        symmetricProjectionMatrix (a := a) (m + r) =
          (M.components i).matrix) ∧
      traceNorm
          ((ψ.state.traceOutLastK (a := a) (n := m + r) (k := k)).matrix - M.matrix) ≤
        3 * traceNorm
          (∫ U : Matrix.unitaryGroup a ℂ,
            ((1 : CMatrix (TensorPower a (m + r))) -
              rennerMIIDProjector (a := a) m r ν U) *
              ψ.state.rennerRhoUMatrix (a := a) (n := m + r) (k := k) ν U
            ∂unitaryHaarMeasure (a := a)) := by
  obtain ⟨ι, hι, M, hM, hcomponents, hsym⟩ :=
    rennerProjectedFamily_exists_supportedSubnormalizedMixture_aux ψ.state ν hψ
  let MR : FiniteRennerMIIDSupportedRankOneSubnormalizedMixture ι a m r := {
    toFiniteRennerMIIDSupportedSubnormalizedMixture := M
    components_rank_le_one := by
      intro i
      rw [hcomponents i]
      exact normalizeOrZero_rank_le_one _ _
        (rennerProjectedRhoUMatrix_rank_le_one_of_pure ψ ν (M.rotations i)) }
  refine ⟨ι, hι, MR, hM, hsym, ?_⟩
  change traceNorm
      ((ψ.state.traceOutLastK (a := a) (n := m + r) (k := k)).matrix - M.matrix) ≤ _
  rw [hM]
  exact rennerProjectedFamily_gentle_traceNorm_bound ψ ν hψ

/-- Pure-input companion of the finite supported barycenter extraction. Every
component has matrix rank at most one; zero components are allowed. -/
theorem rennerProjectedFamily_exists_supportedRankOneSubnormalizedMixture_gentle_bound
    (ψ : PureVector (TensorPower a ((m + r) + k))) (ν : PureVector a)
    (hψ : ψ.state.SupportedOnSymmetricSubspace (a := a)) :
    ∃ (ι : Type v) (_ : Fintype ι)
      (M : FiniteRennerMIIDSupportedRankOneSubnormalizedMixture ι a m r),
      M.matrix = ψ.state.rennerProjectedRhoUAverageMatrix
        (a := a) (m := m) (k := k) (r := r) ν ∧
      traceNorm
          ((ψ.state.traceOutLastK (a := a) (n := m + r) (k := k)).matrix - M.matrix) ≤
        3 * traceNorm
          (∫ U : Matrix.unitaryGroup a ℂ,
            ((1 : CMatrix (TensorPower a (m + r))) -
              rennerMIIDProjector (a := a) m r ν U) *
              ψ.state.rennerRhoUMatrix (a := a) (n := m + r) (k := k) ν U
            ∂unitaryHaarMeasure (a := a)) := by
  obtain ⟨ι, hι, MR, hM, _, hbound⟩ :=
    rennerProjectedFamily_exists_supportedSymmetricRankOneSubnormalizedMixture_gentle_bound
      ψ ν hψ
  exact ⟨ι, hι, MR, hM, hbound⟩

end State

end

end QIT
