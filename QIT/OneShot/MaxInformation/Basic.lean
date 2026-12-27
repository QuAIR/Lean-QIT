/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.OneShot.Smooth
public import QIT.States.Purification.Conditioning
public import QIT.States.MaximallyEntangled
public import QIT.Information.Entropy.Log2Lemmas
public import QIT.Util.Matrix.MarginalOrder

/-!
# Max-relative entropy and smooth max-information

The max-relative entropy of a subnormalized state with respect to a positive
semidefinite reference, the resulting asymmetric max-information as an infimum
over normalized side states, and the purified-distance smoothing of the
max-information.  Support failures are recorded honestly in the extended-real
value sets, and the product and maximally entangled reference values are
computed explicitly
[BertaChristandlRenner2009Qrst, QRST_v18.tex:184-234].
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section

namespace SubnormalizedState

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable (ρ : SubnormalizedState a)

/-- Order feasibility for the max-relative entropy: `ρ ≤ 2^λ • σ` in the
positive semidefinite order. -/
def maxRelativeEntropyFeasible (σ : CMatrix a) (lam : ℝ) : Prop :=
  ρ.matrix ≤ (Real.rpow 2 lam : ℂ) • σ

open scoped _root_.Classical in
/-- Extended-real value set of the max-relative entropy order constraint;
infeasible scales contribute the top element, so singular references are
recorded honestly. -/
def maxRelativeEntropyValueSet (σ : CMatrix a) : Set EReal :=
  Set.range fun lam : ℝ =>
    if ρ.maxRelativeEntropyFeasible σ lam then (lam : EReal) else ⊤

/-- The max-relative entropy: the infimum of feasible order scales. -/
def maxRelativeEntropyE (σ : CMatrix a) : EReal :=
  sInf (ρ.maxRelativeEntropyValueSet σ)

theorem maxRelativeEntropyE_eq_sInf (σ : CMatrix a) :
    ρ.maxRelativeEntropyE σ = sInf (ρ.maxRelativeEntropyValueSet σ) :=
  rfl

theorem maxRelativeEntropyE_le_candidate (σ : CMatrix a)
    (lam : ℝ) (h : ρ.maxRelativeEntropyFeasible σ lam) :
    ρ.maxRelativeEntropyE σ ≤ (lam : EReal) :=
  sInf_le (Set.mem_range.mpr ⟨lam, dite_eq_left h⟩)

/-- The zero state makes every scale feasible, so its max-relative entropy
bottoms out. -/
theorem maxRelativeEntropyE_eq_bot_of_matrix_eq_zero (σ : CMatrix a)
    (hσ : σ.PosSemidef) (hρ : ρ.matrix = 0) :
    ρ.maxRelativeEntropyE σ = ⊥ := by
  refine (EReal.eq_bot_iff_forall_lt _).2 fun r : ℝ => ?_
  have hfeas : ρ.maxRelativeEntropyFeasible σ (r - 1) := by
    show _ ≤ _
    rw [hρ]
    exact Matrix.nonneg_iff_posSemidef.mpr
      (Matrix.PosSemidef.smul hσ (a := Real.rpow 2 (r - 1))
        (le_of_lt (Real.rpow_pos_of_pos (x := 2) (by norm_num) (r - 1))))
  exact lt_of_le_of_lt
    (sInf_le (Set.mem_range.mpr ⟨r - 1, dite_eq_left hfeas⟩))
    (EReal.coe_lt_coe_iff.mpr (sub_lt_self r one_pos))

/-- Tracing out the second system in an order constraint between product
references with a common normalized first factor forces the scale above
one. -/
theorem prod_scale_ge_one_of_feasible (ρA : State a) (σB τB : State b)
    {lam : ℝ}
    (h : (ρA.prod τB |>.toSubnormalized).maxRelativeEntropyFeasible
        ((ρA.prod σB).matrix) lam) :
    1 ≤ (Real.rpow 2 lam : ℝ) := by
  have hord : (ρA.prod τB).toSubnormalized.matrix ≤
      (Real.rpow 2 lam : ℂ) • (ρA.prod σB).matrix := h
  have htrace := partialTraceB_mono (a := a) (b := b) hord
  rw [partialTraceB_smul] at htrace
  have hlhs : partialTraceB (a := a) (b := b)
      (ρA.prod τB).toSubnormalized.matrix = ρA.matrix :=
    ρA.partialTraceB_prod τB
  have hrhs : partialTraceB (a := a) (b := b) (ρA.prod σB).matrix = ρA.matrix :=
    ρA.partialTraceB_prod σB
  rw [hlhs, hrhs] at htrace
  have hsub : (((Real.rpow 2 lam : ℝ) : ℂ) • ρA.matrix - ρA.matrix : CMatrix a).PosSemidef :=
    Matrix.le_iff.mp htrace
  have htr := Matrix.PosSemidef.trace_nonneg hsub
  have hre : ((((Real.rpow 2 lam : ℝ) : ℂ) • ρA.matrix - ρA.matrix : CMatrix a)).trace.re
      = (Real.rpow 2 lam : ℝ) - 1 := by
    rw [Matrix.trace_sub]
    have h1 : Matrix.trace (((Real.rpow 2 lam : ℝ) : ℂ) • ρA.matrix)
        = ((Real.rpow 2 lam : ℝ) : ℂ) * ρA.matrix.trace := by
      rw [Matrix.trace_smul, smul_eq_mul]
    rw [h1, ρA.trace_eq_one, mul_one]
    simp [Complex.sub_re, Complex.ofReal_re]
  have htrre : 0 ≤ ((((Real.rpow 2 lam : ℝ) : ℂ) • ρA.matrix - ρA.matrix :
      CMatrix a)).trace.re := (Complex.nonneg_iff.mp htr).1
  rw [hre] at htrre
  linarith

/-- Candidate asymmetric max-information for a fixed normalized side state:
`D_max(ρ_AB ‖ ρ_A ⊗ σ_B)` with the marginal of the candidate state itself. -/
def maxInformationCandidateE (ρ : SubnormalizedState (Prod a b)) (σ : State b) :
    EReal :=
  ρ.maxRelativeEntropyE ((ρ.marginalA).prod σ.toSubnormalized).matrix

/-- Value set of the asymmetric max-information over normalized side
states, before the infimum. -/
def maxInformationValueSet (ρ : SubnormalizedState (Prod a b)) : Set EReal :=
  Set.range fun σ : State b => ρ.maxInformationCandidateE σ

/-- The asymmetric max-information `I_max(A:B)_ρ`, the infimum over
normalized side states. -/
def maxInformationE (ρ : SubnormalizedState (Prod a b)) : EReal :=
  sInf ρ.maxInformationValueSet

theorem maxInformationE_eq_sInf (ρ : SubnormalizedState (Prod a b)) :
    ρ.maxInformationE = sInf ρ.maxInformationValueSet :=
  rfl

theorem maxInformationE_le_candidate (ρ : SubnormalizedState (Prod a b))
    (σ : State b) :
    ρ.maxInformationE ≤ ρ.maxInformationCandidateE σ :=
  sInf_le ⟨σ, rfl⟩

/-- The max-information value set is inhabited whenever the side system is
inhabited. -/
theorem maxInformationValueSet_nonempty [Nonempty b]
    (ρ : SubnormalizedState (Prod a b)) :
    ρ.maxInformationValueSet.Nonempty :=
  ⟨ρ.maxInformationCandidateE (State.maximallyMixed b), Set.mem_range_self _⟩

/-- The zero state has bottom max-information. -/
theorem maxInformationE_eq_bot_of_matrix_eq_zero [Nonempty b]
    (ρ : SubnormalizedState (Prod a b)) (hρ : ρ.matrix = 0) :
    ρ.maxInformationE = ⊥ := by
  have hmarg : ∀ σ : State b, ρ.maxInformationCandidateE σ = ⊥ := fun σ =>
    ρ.maxRelativeEntropyE_eq_bot_of_matrix_eq_zero
      ((ρ.marginalA.prod σ.toSubnormalized).matrix)
      ((ρ.marginalA.prod σ.toSubnormalized).pos) hρ
  have hmem : ⊥ ∈ ρ.maxInformationValueSet := by
    obtain ⟨σ⟩ : Nonempty (State b) := ⟨State.maximallyMixed b⟩
    exact Set.mem_range.mpr ⟨σ, hmarg σ⟩
  exact le_antisymm (sInf_le hmem) bot_le

/-- The smooth max-information: the infimum of the max-information over the
purified-distance ball of subnormalized states. -/
def smoothMaxInformationE (ρ : SubnormalizedState (Prod a b)) (ε : ℝ)
    (_hε0 : 0 ≤ ε) : EReal :=
  sInf {v | ∃ ρ', ρ.purifiedBall ε ρ' ∧ v = ρ'.maxInformationE}

/-- Smoothing never increases the max-information, since the ball contains
its center. -/
theorem smoothMaxInformationE_le_maxInformationE
    (ρ : SubnormalizedState (Prod a b)) {ε : ℝ} (hε0 : 0 ≤ ε) :
    ρ.smoothMaxInformationE ε hε0 ≤ ρ.maxInformationE := by
  refine sInf_le ?_
  exact ⟨ρ, ρ.purifiedBall_self_of_nonneg hε0, rfl⟩

/-- At radius zero the purified ball is a singleton, so smoothing leaves
max-information unchanged. -/
theorem smoothMaxInformationE_zero (ρ : SubnormalizedState (Prod a b))
    (hε0 : 0 ≤ (0 : ℝ)) :
    ρ.smoothMaxInformationE 0 hε0 = ρ.maxInformationE := by
  unfold smoothMaxInformationE
  have hset : {v | ∃ ρ', ρ.purifiedBall 0 ρ' ∧ v = ρ'.maxInformationE} =
      {ρ.maxInformationE} := by
    ext v
    constructor
    · rintro ⟨ρ', hball, rfl⟩
      rw [Set.mem_singleton_iff]
      have hρ : ρ = ρ' := (ρ.purifiedBall_zero_iff_eq ρ').mp hball
      subst ρ'
      rfl
    · intro hv
      rw [Set.mem_singleton_iff] at hv
      exact ⟨ρ, ρ.purifiedBall_self_of_nonneg hε0, hv⟩
  rw [hset]
  exact csInf_singleton _

/-- The zero subnormalized state. -/
def zero (a : Type u) [Fintype a] [DecidableEq a] : SubnormalizedState a where
  matrix := 0
  pos := Matrix.PosSemidef.zero
  trace_le_one := by simp

@[simp]
theorem zero_matrix (a : Type u) [Fintype a] [DecidableEq a] :
    (zero a).matrix = 0 := rfl

/-- The generalized fidelity between a normalized state and the zero state
vanishes. -/
theorem toSubnormalized_generalizedFidelity_zero (ρ : State a) :
    ρ.toSubnormalized.generalizedFidelity (zero a) = 0 := by
  simp [SubnormalizedState.generalizedFidelity_eq, zero, ρ.trace_re_eq_one]

/-- A normalized state has purified distance exactly one from the zero
state. -/
theorem toSubnormalized_purifiedDistance_zero (ρ : State a) :
    ρ.toSubnormalized.purifiedDistance (zero a) = 1 := by
  rw [SubnormalizedState.purifiedDistance_eq,
    toSubnormalized_generalizedFidelity_zero]
  norm_num

/-- The zero state belongs to every radius-at-least-one purified ball around
a normalized state. -/
theorem toSubnormalized_purifiedBall_zero (ρ : State a) {ε : ℝ}
    (hε : 1 ≤ ε) : ρ.toSubnormalized.purifiedBall ε (zero a) := by
  rw [SubnormalizedState.purifiedBall_eq, toSubnormalized_purifiedDistance_zero]
  exact hε

/-- At smoothing radius at least one, the zero state lies in the ball and
makes the smooth max-information bottom. -/
theorem smoothMaxInformationE_eq_bot_of_one_le
    (ρ : State (Prod a b)) [Nonempty b] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : 1 ≤ ε) :
    ρ.toSubnormalized.smoothMaxInformationE ε hε0 = ⊥ := by
  have hmax : (zero (Prod a b)).maxInformationE = ⊥ :=
    (zero (Prod a b)).maxInformationE_eq_bot_of_matrix_eq_zero rfl
  apply le_antisymm
  · exact sInf_le ⟨zero (Prod a b), toSubnormalized_purifiedBall_zero ρ hε,
      hmax.symm⟩
  · exact bot_le

end SubnormalizedState

end

end QIT

namespace QIT

universe u v

noncomputable section

open _root_.Matrix
open scoped ComplexOrder MatrixOrder

/-! ### Complex Cauchy-Schwarz and rank-one order facts -/

/-- The self inner product of a finite amplitude is the cast of the sum of
squared moduli. -/
private theorem star_dotProduct_self_eq {a : Type u} [Fintype a] (x : a → ℂ) :
    star x ⬝ᵥ x = ((∑ i, Complex.abs (x i) ^ 2 : ℝ) : ℂ) := by
  have hterm : ∀ i, star x i * x i = ((Complex.abs (x i) ^ 2 : ℝ) : ℂ) := by
    intro i
    have hcomm : star x i * x i = x i * star x i := mul_comm _ _
    rw [hcomm]
    show x i * starRingEnd ℂ (x i) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [dotProduct, hterm]
  simp

/-- A nonnegative real is nonnegative as a complex number. -/
private theorem ofReal_nonneg' {r : ℝ} (hr : 0 ≤ r) : (0:ℂ) ≤ (r:ℂ) :=
  Complex.nonneg_iff.mpr ⟨by simpa using hr, by simp⟩

/-- Cauchy-Schwarz for finite complex dot products, in squared form. -/
private theorem abs_sq_star_dotProduct_le {a : Type u} [Fintype a]
    (x y : a → ℂ) :
    Complex.abs (star x ⬝ᵥ y) ^ 2 ≤ ((star x ⬝ᵥ x) * (star y ⬝ᵥ y)).re := by
  have habs : Complex.abs (star x ⬝ᵥ y) ≤ ∑ i, Complex.abs (x i) * Complex.abs (y i) := by
    calc Complex.abs (star x ⬝ᵥ y) ≤ ∑ i, ‖star x i * y i‖ :=
          norm_sum_le Finset.univ (fun i => star x i * y i)
      _ = ∑ i, Complex.abs (x i) * Complex.abs (y i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (s := (Finset.univ : Finset a))
    (f := fun i => Complex.abs (x i)) (g := fun i => Complex.abs (y i))
  have hnn : 0 ≤ Complex.abs (star x ⬝ᵥ y) := norm_nonneg _
  have hsq : Complex.abs (star x ⬝ᵥ y) ^ 2
      ≤ (∑ i, Complex.abs (x i) * Complex.abs (y i)) ^ 2 :=
    pow_le_pow_left₀ hnn habs 2
  rw [star_dotProduct_self_eq x, star_dotProduct_self_eq y,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  calc Complex.abs (star x ⬝ᵥ y) ^ 2
      ≤ (∑ i, Complex.abs (x i) * Complex.abs (y i)) ^ 2 := hsq
    _ ≤ (∑ i, Complex.abs (x i) ^ 2) * ∑ i, Complex.abs (y i) ^ 2 := hcs


/-- Complex conjugation exchanges the two sides of a star dot product. -/
private theorem star_dotProduct_conj_comm {a : Type u} [Fintype a] (ψ x : a → ℂ) :
    (star x ⬝ᵥ ψ) = star (star ψ ⬝ᵥ x) := by
  simp only [dotProduct, star_sum, star_mul]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Pi.star_apply, star_star]

/-- The contraction of a rank-one kernel against its own amplitude factors as
a product of the two star dot products. -/
private theorem star_dotProduct_rankOneMatrix_mulVec_self {a : Type u} [Fintype a]
    (ψ x : a → ℂ) :
    star x ⬝ᵥ ((rankOneMatrix ψ) *ᵥ x) = (star x ⬝ᵥ ψ) * (star ψ ⬝ᵥ x) := by
  have hmulVec : (rankOneMatrix ψ) *ᵥ x = fun i => ψ i * (star ψ ⬝ᵥ x) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, rankOneMatrix_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply]
    ring
  rw [hmulVec]
  show (∑ i, star x i * (ψ i * (star ψ ⬝ᵥ x))) =
    (∑ i, star x i * ψ i) * (∑ j, star ψ j * x j)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  show star x i * (ψ i * (star ψ ⬝ᵥ x)) = (star x i * ψ i) * (star ψ ⬝ᵥ x)
  ring

/-- The converted product of the two star dot products is the real cast of the
squared modulus. -/
private theorem star_dotProduct_mul_conj {a : Type u} [Fintype a] (ψ x : a → ℂ) :
    (star x ⬝ᵥ ψ) * (star ψ ⬝ᵥ x) = ((Complex.abs (star ψ ⬝ᵥ x) ^ 2 : ℝ) : ℂ) := by
  rw [show (star x ⬝ᵥ ψ) = star (star ψ ⬝ᵥ x) from star_dotProduct_conj_comm ψ x,
    mul_comm]
  show (star ψ ⬝ᵥ x) * starRingEnd ℂ (star ψ ⬝ᵥ x) = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The squared-norm dot product of an amplitude equals the trace of its
rank-one kernel. -/
private theorem star_dotProduct_eq_trace_rankOne {a : Type u} [Fintype a]
    {ψ : a → ℂ} :
    star ψ ⬝ᵥ ψ = (rankOneMatrix ψ).trace := by
  rw [rankOneMatrix_trace]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A rank-one matrix of a normalized amplitude is bounded by the identity
in the positive semidefinite order. -/
private theorem rankOneMatrix_le_one {a : Type u} [Fintype a] [DecidableEq a]
    {ψ : a → ℂ}
    (hnorm : star ψ ⬝ᵥ ψ = 1) :
    rankOneMatrix ψ ≤ (1 : CMatrix a) := by
  classical
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact Matrix.isHermitian_one.sub (rankOneMatrix_isHermitian ψ)
  · intro x
    have hcs := abs_sq_star_dotProduct_le ψ x
    rw [hnorm, star_dotProduct_self_eq x, one_mul, Complex.ofReal_re] at hcs
    have hq : star x ⬝ᵥ (((1 : CMatrix a) - rankOneMatrix ψ) *ᵥ x)
        = ((∑ i, Complex.abs (x i) ^ 2 - Complex.abs (star ψ ⬝ᵥ x) ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
        star_dotProduct_rankOneMatrix_mulVec_self, star_dotProduct_mul_conj,
        star_dotProduct_self_eq, ← Complex.ofReal_sub]
    rw [hq]
    refine ofReal_nonneg' ?_
    linarith

/-! ### Maximally entangled overlap -/

/-- Pull a scalar off the left tensor factor. -/
private theorem kron_smul_one_left {a : Type u} {b : Type v} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] (c : ℂ) (M : CMatrix b) :
    Matrix.kronecker (c • (1 : CMatrix a)) M = c • Matrix.kronecker (1 : CMatrix a) M := by
  ext i j
  obtain ⟨i1, i2⟩ := i
  obtain ⟨j1, j2⟩ := j
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases h1 : i1 = j1 <;> simp [h1]

/-- Scalar multiples of the identity tensor as a single scalar multiple. -/
private theorem kron_smul_one_smul_one {a : Type u} {b : Type v} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] (c c' : ℂ) :
    Matrix.kronecker (c • (1 : CMatrix a)) (c' • (1 : CMatrix b))
      = (c * c') • (1 : CMatrix (Prod a b)) := by
  ext i j
  obtain ⟨i1, i2⟩ := i
  obtain ⟨j1, j2⟩ := j
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> simp [h1, h2]

/-- The overlap of the maximally entangled amplitude with a tensor product of
the identity and a side-system matrix is the normalized trace of that
matrix. -/
private theorem meOverlap {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Nonempty a] (e : a ≃ b) (M : CMatrix b) :
    star (PureVector.maximallyEntangled e).amp ⬝ᵥ
        ((Matrix.kronecker (1 : CMatrix a) M) *ᵥ (PureVector.maximallyEntangled e).amp)
      = M.trace / ((Fintype.card a : ℝ) : ℂ) := by
  classical
  have hcardpos : 0 < (Fintype.card a : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr inferInstance)
  set c : ℂ := ((Real.sqrt (Fintype.card a : ℝ) : ℂ)⁻¹) with hcdef
  have hsq : c * c = (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [hcdef, ← mul_inv]
    rw [show ((Real.sqrt (Fintype.card a : ℝ) : ℂ) * (Real.sqrt (Fintype.card a : ℝ) : ℂ))
        = ((Fintype.card a : ℝ) : ℂ) from by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hcardpos.le]]
    simp
  have hconjc : star c = c := by
    rw [hcdef, ← Complex.ofReal_inv]
    exact Complex.conj_ofReal _
  -- reduction of the matrix-vector product entries
  have hmulVec : ∀ (i : a) (j : b),
      ((Matrix.kronecker (1 : CMatrix a) M) *ᵥ (PureVector.maximallyEntangled e).amp)
          (i, j) = M j (e i) * c := by
    intro i j
    simp only [Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, PureVector.maximallyEntangled_amp]
    simp [hcdef]
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [hmulVec]
  -- each term: star (amp (i,j)) * (M j (e i) * c)
  have hinner : ∀ i : a, (∑ j : b,
      star ((PureVector.maximallyEntangled e).amp (i, j)) * (M j (e i) * c))
        = c * (M (e i) (e i) * c) := by
    intro i
    rw [Finset.sum_eq_single (e i)]
    · rw [PureVector.maximallyEntangled_amp, ite_eq_left rfl, hconjc]
    · intro j _ hj
      rw [PureVector.maximallyEntangled_amp, ite_eq_right]
      · simp
      · intro hcontra
        exact hj hcontra.symm
    · intro hi
      exact absurd (Finset.mem_univ _) hi
  simp only [Pi.star_apply, hinner]
  have htr : (∑ i : a, M (e i) (e i)) = M.trace := by
    rw [Matrix.trace]
    exact Fintype.sum_equiv e (fun i => M (e i) (e i)) (fun j => M j j)
      (fun i => rfl)
  rw [show (∑ i : a, c * (M (e i) (e i) * c)) = c * (∑ i : a, M (e i) (e i)) * c from by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring]
  rw [htr]
  rw [show c * M.trace * c = M.trace * (c * c) from by ring]
  rw [hsq, div_eq_mul_inv, Complex.ofReal_inv]

/-! ### Explicit max-information values -/

/-- The asymmetric max-information of a product state vanishes: the product
reference itself is a feasible candidate at scale zero, and every feasible
scale is nonnegative. -/
theorem State.maxInformationE_prod_eq_zero {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρA : State a) (ρB : State b) :
    (ρA.prod ρB).toSubnormalized.maxInformationE = 0 := by
  have hmarg : (ρA.prod ρB).toSubnormalized.marginalA = ρA.toSubnormalized := by
    apply SubnormalizedState.ext
    show partialTraceB (a := a) (b := b) (ρA.prod ρB).matrix = ρA.matrix
    exact ρA.partialTraceB_prod ρB
  apply le_antisymm
  · refine (SubnormalizedState.maxInformationE_le_candidate _ ρB).trans ?_
    refine SubnormalizedState.maxRelativeEntropyE_le_candidate
      (ρ := (ρA.prod ρB).toSubnormalized) _ 0 ?_
    show (ρA.prod ρB).toSubnormalized.matrix ≤ _
    rw [hmarg, show Real.rpow 2 (0 : ℝ) = 1 from Real.rpow_zero 2]
    refine le_of_eq ?_
    rw [show ((1:ℝ) : ℂ) = (1:ℂ) from by norm_num, one_smul]
    rfl
  · refine le_sInf ?_
    rintro _ ⟨σ, rfl⟩
    unfold SubnormalizedState.maxInformationCandidateE SubnormalizedState.maxRelativeEntropyE
    refine le_sInf ?_
    rintro v ⟨lam, rfl⟩
    simp only []
    split_ifs with hfeas
    · refine EReal.coe_le_coe_iff.mpr ?_
      have hfeas' : (ρA.prod ρB).toSubnormalized.maxRelativeEntropyFeasible
          ((ρA.prod σ).matrix) lam := by
        have h := hfeas
        rw [SubnormalizedState.maxRelativeEntropyFeasible] at h ⊢
        rw [hmarg] at h
        simpa [SubnormalizedState.prod, State.prod, State.toSubnormalized_matrix,
          Matrix.kronecker] using h
      have hge := SubnormalizedState.prod_scale_ge_one_of_feasible ρA σ ρB hfeas'
      have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2 : Real.log (1 : ℝ) ≤ Real.log (Real.rpow 2 lam) :=
        Real.log_le_log (by norm_num) hge
      rw [Real.log_one,
        show Real.log (Real.rpow 2 lam) = lam * Real.log 2 from
          Real.log_rpow (by norm_num) lam] at h2
      nlinarith
    · exact le_top

/-- The asymmetric max-information of the canonical maximally entangled state
is twice the logarithm of the system dimension. -/
theorem State.maxInformationE_maximallyEntangled_eq {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (e : a ≃ b) :
    (PureVector.maximallyEntangled e).state.toSubnormalized.maxInformationE =
      2 * QIT.log2 (Fintype.card a : ℝ) := by
  classical
  have : Nonempty b := ⟨e (Classical.choice ‹Nonempty a›)⟩
  set d : ℝ := (Fintype.card a : ℝ) with hddef
  have hdpos : 0 < d := by
    rw [hddef]
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr inferInstance)
  have hcard : (Fintype.card b : ℝ) = d := by
    rw [hddef]
    exact_mod_cast (Fintype.card_congr e).symm
  have hmarg : (PureVector.maximallyEntangled e).state.marginalA =
      State.maximallyMixed a :=
    PureVector.maximallyEntangled_marginalA e
  have hnorm : star (PureVector.maximallyEntangled e).amp ⬝ᵥ
      (PureVector.maximallyEntangled e).amp = 1 := by
    rw [star_dotProduct_eq_trace_rankOne]
    exact (PureVector.maximallyEntangled e).trace_rankOne_eq_one
  have hstate : (PureVector.maximallyEntangled e).state.matrix =
      rankOneMatrix (PureVector.maximallyEntangled e).amp :=
    PureVector.state_matrix _
  have hle_one : (PureVector.maximallyEntangled e).state.matrix ≤
      (1 : CMatrix (Prod a b)) := by
    rw [hstate]
    exact rankOneMatrix_le_one hnorm
  -- the reference matrix of the maximally mixed candidate
  have hcarda : (Fintype.card a : ℝ) = d := by
    rw [hddef]
  have href : ((State.maximallyMixed a).toSubnormalized.prod
        (State.maximallyMixed b).toSubnormalized).matrix
      = ((d⁻¹ * d⁻¹ : ℝ) : ℂ) • (1 : CMatrix (Prod a b)) := by
    simp only [SubnormalizedState.prod, State.toSubnormalized_matrix,
      State.maximallyMixed_matrix]
    rw [hcarda, hcard]
    rw [kron_smul_one_smul_one]
    congr 1
    push_cast
    ring
  have hscale : ((Real.rpow 2 (2 * QIT.log2 d) : ℝ)) * (d⁻¹ * d⁻¹) = 1 := by
    have hd2 : Real.rpow 2 (2 * QIT.log2 d) = d ^ 2 := by
      have hpos2 : 0 < d ^ 2 := by positivity
      rw [show 2 * QIT.log2 d = QIT.log2 (d ^ 2) from by
        rw [QIT.log2, QIT.log2, Real.log_pow]
        push_cast
        ring]
      exact QIT.rpow_two_log2_pos hpos2
    rw [hd2]
    field_simp
  apply le_antisymm
  · -- upper bound: the maximally mixed side state is a feasible candidate
    refine (SubnormalizedState.maxInformationE_le_candidate _ (State.maximallyMixed b)).trans ?_
    refine SubnormalizedState.maxRelativeEntropyE_le_candidate
      (ρ := (PureVector.maximallyEntangled e).state.toSubnormalized)
      _ (2 * QIT.log2 d) ?_
    have hmarg' : (PureVector.maximallyEntangled e).state.toSubnormalized.marginalA =
        (State.maximallyMixed a).toSubnormalized :=
      congrArg State.toSubnormalized hmarg
    rw [SubnormalizedState.maxRelativeEntropyFeasible, hmarg', href]
    have hcast : (Real.rpow 2 (2 * QIT.log2 d) : ℂ) * ((d⁻¹ * d⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hscale, Complex.ofReal_one]
    have hrhs1 : (Real.rpow 2 (2 * QIT.log2 d) : ℂ) •
        (((d⁻¹ * d⁻¹ : ℝ) : ℂ) • (1 : CMatrix (Prod a b))) = 1 := by
      rw [smul_smul, hcast, one_smul]
    rw [hrhs1]
    exact hle_one
  · -- lower bound: every candidate forces the scale above `d ^ 2`
    refine le_sInf ?_
    rintro _ ⟨σ, rfl⟩
    unfold SubnormalizedState.maxInformationCandidateE
    refine le_sInf ?_
    rintro v ⟨lam, rfl⟩
    simp only []
    split_ifs with hfeas
    · refine EReal.coe_le_coe_iff.mpr ?_
      -- evaluate the order constraint on the maximally entangled amplitude
      have hmarg' : (PureVector.maximallyEntangled e).state.toSubnormalized.marginalA =
          (State.maximallyMixed a).toSubnormalized :=
        congrArg State.toSubnormalized hmarg
      unfold SubnormalizedState.maxRelativeEntropyFeasible at hfeas
      rw [hmarg'] at hfeas
      -- pointwise evaluation at the maximally entangled amplitude
      have hnn := Matrix.PosSemidef.dotProduct_mulVec_nonneg (Matrix.le_iff.mp hfeas)
        (PureVector.maximallyEntangled e).amp
      rw [Matrix.sub_mulVec, dotProduct_sub] at hnn
      have hleft : star (PureVector.maximallyEntangled e).amp ⬝ᵥ
          ((PureVector.maximallyEntangled e).state.toSubnormalized.matrix *ᵥ
            (PureVector.maximallyEntangled e).amp) = 1 := by
        rw [State.toSubnormalized_matrix, hstate,
          star_dotProduct_rankOneMatrix_mulVec_self,
          star_dotProduct_mul_conj, hnorm]
        norm_num
      have hrefσ : ((State.maximallyMixed a).toSubnormalized.prod
            σ.toSubnormalized).matrix
          = ((d⁻¹ : ℝ) : ℂ) • (Matrix.kronecker (1 : CMatrix a) σ.matrix) := by
        simp only [SubnormalizedState.prod, State.toSubnormalized_matrix,
          State.maximallyMixed_matrix]
        rw [kron_smul_one_left]
      have hright : star (PureVector.maximallyEntangled e).amp ⬝ᵥ
          (((Real.rpow 2 lam : ℂ) •
            ((State.maximallyMixed a).toSubnormalized.prod σ.toSubnormalized).matrix) *ᵥ
            (PureVector.maximallyEntangled e).amp)
          = ((Real.rpow 2 lam : ℝ) * (d⁻¹ * d⁻¹) : ℝ) := by
        rw [hrefσ, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul,
          dotProduct_smul, meOverlap, σ.trace_eq_one, div_eq_mul_inv,
          show (((Fintype.card a : ℝ) : ℂ)) = (d : ℂ) from by exact_mod_cast hcarda,
          ← Complex.ofReal_inv]
        push_cast
        ring
      rw [hleft, hright] at hnn
      have hreal : (1:ℝ) ≤ Real.rpow 2 lam * (d⁻¹ * d⁻¹) := by
        have hre := (Complex.nonneg_iff.mp hnn).1
        have hcast : ((((Real.rpow 2 lam : ℝ) * (d⁻¹ * d⁻¹) : ℝ) : ℂ) - 1).re
            = Real.rpow 2 lam * (d⁻¹ * d⁻¹) - 1 := by
          simp
        rw [hcast] at hre
        linarith
      have hd2 : d * d ≤ Real.rpow 2 lam := by
        have hpos : (0:ℝ) < d * d := by positivity
        have hmul := mul_le_mul_of_nonneg_right hreal hpos.le
        rw [one_mul, show Real.rpow 2 lam * (d⁻¹ * d⁻¹) * (d * d) = Real.rpow 2 lam from by
          field_simp] at hmul
        exact hmul
      have hlogd : QIT.log2 (d * d) = 2 * QIT.log2 d := by
        rw [QIT.log2, QIT.log2, Real.log_mul (ne_of_gt hdpos) (ne_of_gt hdpos)]
        ring
      have hmain : QIT.log2 (d * d) ≤ lam := by
        have hmono := QIT.log2_mono_of_pos (by positivity : (0:ℝ) < d * d) hd2
        rwa [QIT.log2_rpow_two] at hmono
      rw [hlogd] at hmain
      exact hmain
    · exact le_top

end

end QIT
