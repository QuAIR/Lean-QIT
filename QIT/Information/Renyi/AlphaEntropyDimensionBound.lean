/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Information.Renyi.AlphaEntropyContinuity
public import QIT.Information.Renyi.ConditionalPetzRenyiDuality
public import QIT.Information.Renyi.SandwichedRenyiOptimizedUSC
public import QIT.States.Purification.Canonical
public import QIT.States.TraceNorm.Spectral

/-!
# Dimension-uniform bounds for the finite-AEP eta constant

The finite-AEP error term of Tomamichel--Colbeck--Renner is controlled by the
trace-eta constant `finiteAEPEtaTrace = t_{3/2} + t_{1/2} + 1`, where
`t_α = Re Tr[ρ^α (I ⊗ ρ_B)^(1-α)]`.  This module proves that both trace terms
are bounded by the square root of the left local dimension: the `t_{1/2}` bound
is Hilbert--Schmidt Cauchy--Schwarz, and the `t_{3/2}` bound transports the same
estimate through the pure-state Petz duality
`t_{3/2}(A|B) = t_{1/2}(A|C)` along a purification.  For pure bipartite states
both terms reduce to power traces of the side marginal, giving the sharper
bound used on the max-entropy side of the finite AEP.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

namespace QIT

universe u v

noncomputable section

noncomputable local instance cMatrixCStarAlgebraForAlphaEntropyDimensionBound
    (n : Type*) [Fintype n] [DecidableEq n] : CStarAlgebra (CMatrix n) := {}

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

namespace State

/-! ### CFC power bridges

The scoped real-power notation of the continuous functional calculus is kept
out of this file; these three defeq bridges restate the standard power
identities (`M^(1:ℝ) = M`, `1^s = 1`, and `sqrt M = M^(1/2)`) in the explicit
`CFC.rpow` spelling used throughout the library.  The identity-power bridge
needs the local dimension typeclasses; the two defeq re-spellings are
computationally heavier and get a raised heartbeat budget. -/

/-- The first power of a positive semidefinite matrix is itself. -/
private theorem cMatrix_rpow_one_eq_self {n : Type u} [Fintype n] [DecidableEq n]
    {M : CMatrix n} (hM : M.PosSemidef) : CFC.rpow M 1 = M :=
  CFC.rpow_one M (ha := Matrix.nonneg_iff_posSemidef.mpr hM)

set_option maxHeartbeats 800000 in
private theorem cMatrix_rpow_one_matrix {n : Type u} [Fintype n] [DecidableEq n]
    {s : ℝ} : CFC.rpow (1 : CMatrix n) s = 1 :=
  CFC.one_rpow

set_option maxHeartbeats 800000 in
private theorem cMatrix_sqrt_eq_rpow_half {n : Type u} [Fintype n] [DecidableEq n]
    {M : CMatrix n} : CFC.sqrt M = CFC.rpow M (1 / 2) :=
  CFC.sqrt_eq_rpow

/-! ### Hilbert--Schmidt Cauchy--Schwarz -/

/-- The Hilbert--Schmidt square of a finite complex matrix is the sum of
squared entry moduli, indexed by the transposed position. -/
private theorem hilbertSchmidtSq_eq_sum {n : Type u} [Fintype n] [DecidableEq n]
    (X : CMatrix n) :
    hilbertSchmidtSq X = ∑ p : Prod n n, Complex.abs (X p.2 p.1) ^ 2 := by
  have htrace : (star X * X).trace = ∑ i, ∑ j, star X i j * X j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  have hentry : ∀ i : n, Complex.re (∑ j : n, star X i j * X j i) =
      ∑ j : n, Complex.abs (X j i) ^ 2 := by
    intro i
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hstar : star X i j = star (X j i) := by
      simp
    have hval : star (X j i) * X j i = X j i * star (X j i) := mul_comm _ _
    rw [hstar, hval]
    show Complex.re (X j i * starRingEnd ℂ (X j i)) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  unfold hilbertSchmidtSq
  rw [htrace, Complex.re_sum]
  simp only [hentry, Fintype.sum_prod_type]

/-- The real part of a product trace obeys Hilbert--Schmidt Cauchy--Schwarz. -/
private theorem re_trace_mul_le {n : Type u} [Fintype n] [DecidableEq n]
    (X Y : CMatrix n) :
    Complex.re (X * Y).trace ≤
      Real.sqrt (hilbertSchmidtSq X) * Real.sqrt (hilbertSchmidtSq Y) := by
  classical
  have htri : (X * Y).trace = ∑ p : Prod n n, X p.1 p.2 * Y p.2 p.1 := by
    simp only [Matrix.trace, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => rfl
  have habs : Complex.abs (X * Y).trace ≤
      ∑ i, ∑ j, Complex.abs (X i j) * Complex.abs (Y j i) := by
    calc Complex.abs (X * Y).trace
        ≤ ∑ p : Prod n n, ‖X p.1 p.2 * Y p.2 p.1‖ := by
          rw [htri]
          exact norm_sum_le Finset.univ (fun p : Prod n n => X p.1 p.2 * Y p.2 p.1)
      _ = ∑ i, ∑ j, Complex.abs (X i j) * Complex.abs (Y j i) := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ)
    (s := (Finset.univ : Finset (Prod n n)))
    (f := fun p : Prod n n => Complex.abs (X p.1 p.2))
    (g := fun p : Prod n n => Complex.abs (Y p.2 p.1))
  have hswap : ∑ p : Prod n n, Complex.abs (X p.2 p.1) ^ 2 =
      ∑ p : Prod n n, Complex.abs (X p.1 p.2) ^ 2 :=
    (Equiv.prodComm n n).sum_comp
      (fun p : Prod n n => Complex.abs (X p.1 p.2) ^ 2)
  have hnn : 0 ≤ Complex.abs (X * Y).trace := norm_nonneg _
  have hsq : Complex.abs (X * Y).trace ^ 2 ≤
      hilbertSchmidtSq X * hilbertSchmidtSq Y := by
    calc Complex.abs (X * Y).trace ^ 2
        ≤ (∑ i, ∑ j, Complex.abs (X i j) * Complex.abs (Y j i)) ^ 2 :=
          pow_le_pow_left₀ (a := Complex.abs (X * Y).trace) hnn habs 2
      _ = (∑ p : Prod n n, Complex.abs (X p.1 p.2) * Complex.abs (Y p.2 p.1)) ^ 2 := by
          rw [Fintype.sum_prod_type]
      _ ≤ (∑ p : Prod n n, Complex.abs (X p.1 p.2) ^ 2) *
            ∑ p : Prod n n, Complex.abs (Y p.2 p.1) ^ 2 := hcs
      _ = hilbertSchmidtSq X * hilbertSchmidtSq Y := by
          rw [hilbertSchmidtSq_eq_sum X, hilbertSchmidtSq_eq_sum Y, hswap]
  calc Complex.re (X * Y).trace ≤ Complex.abs (X * Y).trace :=
        Complex.re_le_norm (X * Y).trace
    _ = Real.sqrt (Complex.abs (X * Y).trace ^ 2) :=
        (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (hilbertSchmidtSq X * hilbertSchmidtSq Y) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (hilbertSchmidtSq X) * Real.sqrt (hilbertSchmidtSq Y) :=
        Real.sqrt_mul (hilbertSchmidtSq_nonneg X) (hilbertSchmidtSq Y)

/-- The Hilbert--Schmidt square of the half power of a positive semidefinite
matrix is the real part of its trace. -/
private theorem hilbertSchmidtSq_rpow_half {n : Type u} [Fintype n] [DecidableEq n]
    {M : CMatrix n} (hM : M.PosSemidef) :
    hilbertSchmidtSq (CFC.rpow M (1 / 2)) = Complex.re M.trace := by
  have hS : (CFC.rpow M (1 / 2)).PosSemidef :=
    cMatrix_rpow_posSemidef (A := M) (s := 1 / 2) hM
  have hstar : star (CFC.rpow M (1 / 2)) = CFC.rpow M (1 / 2) := by
    rw [Matrix.star_eq_conjTranspose]
    exact hS.isHermitian
  have hmul : CFC.rpow M (1 / 2) * CFC.rpow M (1 / 2) = CFC.rpow M 1 := by
    rw [cMatrix_rpow_add_psd_forPetz hM (p := 1 / 2) (q := 1 / 2) (by norm_num)]
    norm_num
  have hrpowOne : CFC.rpow M 1 = M := cMatrix_rpow_one_eq_self hM
  unfold hilbertSchmidtSq
  rw [hstar, hmul, hrpowOne]

/-- The real part of the trace of `I ⊗ M` is the left dimension times the real
part of the trace of `M`. -/
private theorem trace_kronecker_one_re {n : Type u} [Fintype n] [DecidableEq n]
    {m : Type v} [Fintype m] [DecidableEq m] (M : CMatrix m) :
    Complex.re (Matrix.kronecker (1 : CMatrix n) M).trace =
      (Fintype.card n : ℝ) * Complex.re M.trace := by
  change Complex.re ((1 : CMatrix n).kroneckerMap (fun x y => x * y) M).trace = _
  rw [Matrix.trace_kronecker, Matrix.trace_one, Complex.mul_re]
  simp

/-- The Hilbert--Schmidt square of an identity matrix is the dimension. -/
private theorem hilbertSchmidtSq_one {n : Type u} [Fintype n] [DecidableEq n] :
    hilbertSchmidtSq (1 : CMatrix n) = (Fintype.card n : ℝ) := by
  have h : hilbertSchmidtSq (CFC.rpow (1 : CMatrix n) (1 / 2)) = (Fintype.card n : ℝ) := by
    rw [hilbertSchmidtSq_rpow_half Matrix.PosSemidef.one, Matrix.trace_one]
    simp
  rw [show hilbertSchmidtSq (1 : CMatrix n) =
      hilbertSchmidtSq (CFC.rpow (1 : CMatrix n) (1 / 2)) from by
    rw [cMatrix_rpow_one_matrix]]
  exact h

/-! ### The half trace term and its square-root dimension bound -/

/-- The fixed-reference Petz trace term at `α = 1/2` is bounded by the square
root of the left local dimension.

The estimate is Hilbert--Schmidt Cauchy--Schwarz: the half power of the state
has Hilbert--Schmidt square `Tr ρ = 1`, and the half power of `I ⊗ ρ_B` has
Hilbert--Schmidt square `Tr (I ⊗ ρ_B) = card A`. -/
private theorem conditionalPetzRenyiTraceTerm_half_le_sqrt_card
    (σ : State (Prod a b)) :
    σ.conditionalPetzRenyiTraceTerm σ.marginalB (1 / 2) ≤
      Real.sqrt (Fintype.card a : ℝ) := by
  have hB : (identityTensorStateMatrix (a := a) σ.marginalB).PosSemidef :=
    identityTensorStateMatrix_posSemidef σ.marginalB
  have hHSX : hilbertSchmidtSq (CFC.rpow σ.matrix (1 / 2)) = 1 := by
    rw [hilbertSchmidtSq_rpow_half σ.pos, σ.trace_eq_one]
    simp
  have hHSY : hilbertSchmidtSq
      (CFC.rpow (identityTensorStateMatrix (a := a) σ.marginalB) (1 / 2)) =
      (Fintype.card a : ℝ) := by
    rw [hilbertSchmidtSq_rpow_half hB]
    show Complex.re (Matrix.kronecker (1 : CMatrix a) σ.marginalB.matrix).trace = _
    rw [trace_kronecker_one_re, σ.marginalB.trace_eq_one]
    simp
  rw [conditionalPetzRenyiTraceTerm]
  norm_num
  have hcs := re_trace_mul_le (CFC.rpow σ.matrix (1 / 2))
    (CFC.rpow (identityTensorStateMatrix (a := a) σ.marginalB) (1 / 2))
  rw [hHSX, hHSY] at hcs
  refine le_trans hcs ?_
  rw [Real.sqrt_one, one_mul]

/-! ### The three-halves trace term via Petz duality -/

/-- The flipped canonical purification has the state as its `AB` marginal. -/
private theorem canonicalPurification_prodComm_marginalAB (ρ : State (Prod a b)) :
    (ρ.canonicalPurification.reindex
        (Equiv.prodComm (Prod a b) (Prod a b))).state.marginalAB = ρ := by
  apply State.ext
  have hswap : ∀ X : CMatrix (Prod (Prod a b) (Prod a b)),
      partialTraceB (X.submatrix Prod.swap Prod.swap) = partialTraceA X := by
    intro X
    ext ab ab'
    simp [partialTraceA, partialTraceB, Matrix.submatrix_apply, Prod.swap_prod_mk]
  rw [show (ρ.canonicalPurification.reindex
        (Equiv.prodComm (Prod a b) (Prod a b))).state.marginalAB.matrix =
      partialTraceB ((rankOneMatrix ρ.canonicalPurification.amp).submatrix
        Prod.swap Prod.swap) from by
    simp [State.marginalAB_eq_marginalA, PureVector.reindex_state, State.reindex,
      State.marginalA, PureVector.state_matrix]]
  rw [hswap]
  exact ρ.canonicalPurification_purifies

/-- The fixed-reference Petz trace term at `α = 3/2` is bounded by the square
root of the left local dimension.

The pure-state Petz duality `t_{3/2}(A|B) = t_{1/2}(A|C)` along a purification
of `ρ_AB` transports the `α = 1/2` Hilbert--Schmidt estimate from the
complementary `AC` marginal back to `ρ_AB`; the transported left system is
still `A`, so the dimension constant is unchanged. -/
private theorem conditionalPetzRenyiTraceTerm_three_halves_le_sqrt_card
    (ρ : State (Prod a b)) :
    ρ.conditionalPetzRenyiTraceTerm ρ.marginalB (3 / 2) ≤
      Real.sqrt (Fintype.card a : ℝ) := by
  have hAB := canonicalPurification_prodComm_marginalAB ρ
  have hdual :=
    PureVector.conditionalPetzRenyiTraceTerm_marginalAB_eq_marginalAC_dualParam
      (a := a) (b := b) (c := Prod a b)
      (ρ.canonicalPurification.reindex (Equiv.prodComm (Prod a b) (Prod a b)))
      (alpha := 3 / 2) (beta := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hkey : ρ.conditionalPetzRenyiTraceTerm ρ.marginalB (3 / 2) =
      ((ρ.canonicalPurification.reindex
          (Equiv.prodComm (Prod a b) (Prod a b))).state.marginalAC).conditionalPetzRenyiTraceTerm
      (((ρ.canonicalPurification.reindex
          (Equiv.prodComm (Prod a b) (Prod a b))).state).marginalAC).marginalB
      (1 / 2) := by
    rw [← hdual, State.marginalBOfABC_eq, hAB]
  rw [hkey]
  exact conditionalPetzRenyiTraceTerm_half_le_sqrt_card
    ((ρ.canonicalPurification.reindex
      (Equiv.prodComm (Prod a b) (Prod a b))).state.marginalAC)

/-- **Dimension-uniform eta bound.**

The trace-eta constant of the finite conditional AEP is bounded in terms of
the left local dimension only: `t_{3/2} ≤ √ card A` by Petz duality and
`t_{1/2} ≤ √ card A` by Hilbert--Schmidt Cauchy--Schwarz. -/
theorem finiteAEPEtaTrace_le_two_sqrt_card_add_one (ρ : State (Prod a b)) :
    ρ.finiteAEPEtaTrace ≤ 2 * Real.sqrt (Fintype.card a : ℝ) + 1 := by
  have h32 := conditionalPetzRenyiTraceTerm_three_halves_le_sqrt_card ρ
  have h12 := conditionalPetzRenyiTraceTerm_half_le_sqrt_card ρ
  unfold State.finiteAEPEtaTrace conditionalAlphaConvergenceParameterTrace
  linarith

/-! ### Pure-state trace terms and power-trace bounds -/

/-- A normalized rank-one kernel is idempotent. -/
private theorem rankOneMatrix_mul_self {n : Type u} [Fintype n] [DecidableEq n]
    (ψ : PureVector n) :
    rankOneMatrix ψ.amp * rankOneMatrix ψ.amp = rankOneMatrix ψ.amp := by
  have hnorm : ∑ k, ψ.amp k * star (ψ.amp k) = 1 := by
    have h1 := ψ.trace_rankOne_eq_one
    rwa [rankOneMatrix_trace, dotProduct] at h1
  ext i j
  simp only [Matrix.mul_apply, rankOneMatrix_apply]
  calc ∑ k, (ψ.amp i * star (ψ.amp k)) * (ψ.amp k * star (ψ.amp j))
      = ψ.amp i * star (ψ.amp j) * (∑ k, ψ.amp k * star (ψ.amp k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = ψ.amp i * star (ψ.amp j) * 1 := by rw [hnorm]
    _ = ψ.amp i * star (ψ.amp j) := mul_one _

/-- Every positive power of a pure state matrix is the matrix itself: the half
power case, via uniqueness of the positive square root of an idempotent. -/
private theorem pure_rpow_half (ψ : PureVector (Prod a b)) :
    CFC.rpow ψ.state.matrix (1 / 2) = ψ.state.matrix := by
  have hpsd : ψ.state.matrix.PosSemidef := ψ.state.pos
  have hnn : 0 ≤ ψ.state.matrix := Matrix.nonneg_iff_posSemidef.mpr hpsd
  have hidem : ψ.state.matrix * ψ.state.matrix = ψ.state.matrix := by
    rw [PureVector.state_matrix]
    exact rankOneMatrix_mul_self ψ
  rw [← cMatrix_sqrt_eq_rpow_half]
  exact CFC.sqrt_unique hidem hnn

/-- Every positive power of a pure state matrix is the matrix itself: the
three-halves power case. -/
private theorem pure_rpow_three_halves (ψ : PureVector (Prod a b)) :
    CFC.rpow ψ.state.matrix (3 / 2) = ψ.state.matrix := by
  have hpsd : ψ.state.matrix.PosSemidef := ψ.state.pos
  have hidem : ψ.state.matrix * ψ.state.matrix = ψ.state.matrix := by
    rw [PureVector.state_matrix]
    exact rankOneMatrix_mul_self ψ
  have hsplit : CFC.rpow ψ.state.matrix (3 / 2) =
      CFC.rpow ψ.state.matrix (1 / 2 + 1) := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num]
  rw [hsplit,
    ← cMatrix_rpow_add_psd_forPetz hpsd (p := 1 / 2) (q := 1)
      (by norm_num : (1 / 2 : ℝ) + 1 ≠ 0), pure_rpow_half,
    cMatrix_rpow_one_eq_self hpsd, hidem]

/-- Contracting a pure-state kernel against `I ⊗ M` gives the marginal-side
product trace `Tr (ρ_B M)`. -/
private theorem pure_rankOne_mul_kronecker_one_trace (ψ : PureVector (Prod a b))
    (M : CMatrix b) :
    (rankOneMatrix ψ.amp * Matrix.kronecker (1 : CMatrix a) M).trace =
      (ψ.state.marginalB.matrix * M).trace := by
  rw [← partialTraceA_trace (a := a) (b := b)
      (rankOneMatrix ψ.amp * Matrix.kronecker (1 : CMatrix a) M),
    partialTraceA_mul_rightKroneckerOne]
  simp [State.marginalB]

/-- For a pure bipartite state, the `α = 1/2` trace term against the side
marginal reference is the `3/2` power trace of the marginal. -/
private theorem pure_conditionalPetzRenyiTraceTerm_half
    (ψ : PureVector (Prod a b)) :
    ψ.state.conditionalPetzRenyiTraceTerm ψ.state.marginalB (1 / 2) =
      psdTracePower ψ.state.marginalB.matrix ψ.state.marginalB.pos (3 / 2) := by
  have hB : ψ.state.marginalB.matrix.PosSemidef := ψ.state.marginalB.pos
  have hkron : CFC.rpow
      (identityTensorStateMatrix (a := a) ψ.state.marginalB) (1 / 2) =
      Matrix.kronecker (1 : CMatrix a)
        (CFC.rpow ψ.state.marginalB.matrix (1 / 2)) := by
    show CFC.rpow (Matrix.kronecker (1 : CMatrix a) ψ.state.marginalB.matrix)
        (1 / 2) = _
    rw [cMatrix_rpow_kronecker_psd Matrix.PosSemidef.one hB (1 / 2),
      cMatrix_rpow_one_matrix]
  have hexp : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hsum : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  rw [conditionalPetzRenyiTraceTerm, hexp, pure_rpow_half, hkron,
    PureVector.state_matrix, pure_rankOne_mul_kronecker_one_trace]
  conv_lhs => rw [show ψ.state.marginalB.matrix * CFC.rpow ψ.state.marginalB.matrix (1 / 2)
      = CFC.rpow ψ.state.marginalB.matrix 1 * CFC.rpow ψ.state.marginalB.matrix (1 / 2) from by
      rw [cMatrix_rpow_one_eq_self hB]]
  rw [cMatrix_rpow_add_psd_forPetz hB (p := 1) (q := 1 / 2)
      (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0), hsum]
  rfl

/-- For a pure bipartite state, the `α = 3/2` trace term against the side
marginal reference is the `1/2` power trace of the marginal. -/
private theorem pure_conditionalPetzRenyiTraceTerm_three_halves
    (ψ : PureVector (Prod a b)) :
    ψ.state.conditionalPetzRenyiTraceTerm ψ.state.marginalB (3 / 2) =
      psdTracePower ψ.state.marginalB.matrix ψ.state.marginalB.pos (1 / 2) := by
  have hB : ψ.state.marginalB.matrix.PosSemidef := ψ.state.marginalB.pos
  have hkron : CFC.rpow
      (identityTensorStateMatrix (a := a) ψ.state.marginalB) (-(1 / 2)) =
      Matrix.kronecker (1 : CMatrix a)
        (CFC.rpow ψ.state.marginalB.matrix (-(1 / 2))) := by
    show CFC.rpow (Matrix.kronecker (1 : CMatrix a) ψ.state.marginalB.matrix)
        (-(1 / 2)) = _
    rw [cMatrix_rpow_kronecker_psd Matrix.PosSemidef.one hB (-(1 / 2)),
      cMatrix_rpow_one_matrix]
  have hexp : (1 : ℝ) - 3 / 2 = -(1 / 2) := by norm_num
  have hsum : (1 : ℝ) + -(1 / 2) = 1 / 2 := by norm_num
  rw [conditionalPetzRenyiTraceTerm, hexp, pure_rpow_three_halves, hkron,
    PureVector.state_matrix, pure_rankOne_mul_kronecker_one_trace]
  conv_lhs => rw [show ψ.state.marginalB.matrix * CFC.rpow ψ.state.marginalB.matrix (-(1 / 2))
      = CFC.rpow ψ.state.marginalB.matrix 1 * CFC.rpow ψ.state.marginalB.matrix (-(1 / 2)) from by
      rw [cMatrix_rpow_one_eq_self hB]]
  rw [cMatrix_rpow_add_psd_forPetz hB (p := 1) (q := -(1 / 2))
      (by norm_num : (1 : ℝ) + -(1 / 2) ≠ 0), hsum]
  rfl

/-- The `1/2` power trace of a finite state is bounded by the square root of
the local dimension, by Hilbert--Schmidt Cauchy--Schwarz against the
identity. -/
private theorem psdTracePower_half_le_sqrt_card (σ : State b) :
    psdTracePower σ.matrix σ.pos (1 / 2) ≤ Real.sqrt (Fintype.card b : ℝ) := by
  have hHSX : hilbertSchmidtSq (CFC.rpow σ.matrix (1 / 2)) = 1 := by
    rw [hilbertSchmidtSq_rpow_half σ.pos, σ.trace_eq_one]
    simp
  have hcs := re_trace_mul_le (CFC.rpow σ.matrix (1 / 2)) (1 : CMatrix b)
  rw [mul_one, hHSX, hilbertSchmidtSq_one] at hcs
  calc psdTracePower σ.matrix σ.pos (1 / 2)
      = Complex.re (CFC.rpow σ.matrix (1 / 2)).trace :=
        psdTracePower_eq σ.matrix σ.pos (1 / 2)
    _ ≤ Real.sqrt 1 * Real.sqrt (Fintype.card b : ℝ) := hcs
    _ = Real.sqrt (Fintype.card b : ℝ) := by
        rw [Real.sqrt_one, one_mul]

/-- The `3/2` power trace of a finite state is at most one: on the eigenvalue
level `λ^(3/2) ≤ λ` for `λ ∈ [0, 1]`, and the eigenvalues of a state are
nonnegative with total mass one. -/
private theorem psdTracePower_three_halves_le_one (σ : State b) :
    psdTracePower σ.matrix σ.pos (3 / 2) ≤ 1 := by
  have hherm := σ.pos.isHermitian
  have hnnonneg (i : b) : 0 ≤ hherm.eigenvalues i := σ.pos.eigenvalues_nonneg i
  have hsum : ∑ i, hherm.eigenvalues i = 1 := by
    have h : σ.matrix.trace = ∑ i, (hherm.eigenvalues i : ℂ) :=
      Matrix.IsHermitian.trace_eq_sum_eigenvalues hherm
    have h0 : ∑ i, (hherm.eigenvalues i : ℂ) = 1 := by
      rw [← h]
      exact σ.trace_eq_one
    exact_mod_cast h0
  have hle : ∀ i : b,
      hherm.eigenvalues i ^ (3 / 2 : ℝ) ≤ hherm.eigenvalues i := by
    intro i
    have heig0 : 0 ≤ hherm.eigenvalues i := hnnonneg i
    have heig1 : hherm.eigenvalues i ≤ 1 := by
      have hsingle : hherm.eigenvalues i ≤ ∑ j, hherm.eigenvalues j :=
        Finset.single_le_sum (fun j _ => hnnonneg j) (Finset.mem_univ i)
      rw [hsum] at hsingle
      exact hsingle
    by_cases hzero : hherm.eigenvalues i = 0
    · rw [hzero, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    · have heigpos : 0 < hherm.eigenvalues i :=
        lt_of_le_of_ne heig0 (fun h => hzero h.symm)
      have hhalf : hherm.eigenvalues i ^ (1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one heig0 heig1 (by norm_num)
      have hsplit : hherm.eigenvalues i ^ (3 / 2 : ℝ) =
          hherm.eigenvalues i ^ (1 / 2 : ℝ) * hherm.eigenvalues i := by
        rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add heigpos,
          Real.rpow_one]
      rw [hsplit]
      exact (mul_le_mul_of_nonneg_right hhalf heig0).trans_eq (one_mul _)
  calc psdTracePower σ.matrix σ.pos (3 / 2)
      = ∑ i, hherm.eigenvalues i ^ (3 / 2 : ℝ) :=
        psdTracePower_eq_sum_eigenvalues_rpow σ.matrix σ.pos (3 / 2)
    _ ≤ ∑ i, hherm.eigenvalues i := Finset.sum_le_sum (fun i _ => hle i)
    _ = 1 := hsum

/-- **Dimension-uniform eta bound for pure states.**

For a pure bipartite state, the trace-eta constant is bounded by the square
root of the side local dimension plus two: `t_{3/2} = Tr ρ_B^{1/2} ≤ √ card B`
and `t_{1/2} = Tr ρ_B^{3/2} ≤ 1`. -/
theorem finiteAEPEtaTrace_le_sqrt_card_add_two_of_pure
    (ψ : PureVector (Prod a b)) :
    ψ.state.finiteAEPEtaTrace ≤ Real.sqrt (Fintype.card b : ℝ) + 2 := by
  have h32 := psdTracePower_half_le_sqrt_card ψ.state.marginalB
  have h12 := psdTracePower_three_halves_le_one ψ.state.marginalB
  unfold State.finiteAEPEtaTrace conditionalAlphaConvergenceParameterTrace
  rw [pure_conditionalPetzRenyiTraceTerm_three_halves,
    pure_conditionalPetzRenyiTraceTerm_half]
  linarith

end State

end

end QIT
