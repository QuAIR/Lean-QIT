/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Util.Matrix

/-!
# Spectral projectors selected by an eigenvalue predicate

For a Hermitian matrix and a decidable predicate on its eigenbasis index, the
spectral projector onto the selected eigenspaces is the unitary diagonalization
conjugated with the indicator diagonal.  This module records the projector
calculus (positivity, idempotence, the effect bound, trace formulas and the
eigenvalue compression bounds).  It is matrix-level and free of state
assumptions, so it is consumed by the `Util` layer and above.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- Spectral projector obtained by selecting a decidable predicate on the
eigenbasis of a Hermitian matrix. -/
def spectralPredicateProjector
    (H : CMatrix a) (hH : H.IsHermitian) (p : a → Prop) [DecidablePred p] :
    CMatrix a :=
  (hH.eigenvectorUnitary : CMatrix a) *
    Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0) *
      star (hH.eigenvectorUnitary : CMatrix a)

/-- A spectral predicate projector is positive semidefinite. -/
theorem spectralPredicateProjector_posSemidef
    (H : CMatrix a) (hH : H.IsHermitian) (p : a → Prop) [DecidablePred p] :
    (spectralPredicateProjector H hH p).PosSemidef := by
  classical
  unfold spectralPredicateProjector
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe :
    IsUnit (hH.eigenvectorUnitary : CMatrix a))]
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  by_cases hi : p i
  · simp [hi]
  · simp [hi]

/-- A spectral predicate projector is Hermitian. -/
theorem spectralPredicateProjector_isHermitian
    (H : CMatrix a) (hH : H.IsHermitian) (p : a → Prop) [DecidablePred p] :
    (spectralPredicateProjector H hH p).IsHermitian :=
  (spectralPredicateProjector_posSemidef H hH p).1

/-- A spectral predicate projector is idempotent. -/
theorem spectralPredicateProjector_idempotent
    (H : CMatrix a) (hH : H.IsHermitian) (p : a → Prop) [DecidablePred p] :
    spectralPredicateProjector H hH p * spectralPredicateProjector H hH p =
      spectralPredicateProjector H hH p := by
  classical
  unfold spectralPredicateProjector
  let U : CMatrix a := hH.eigenvectorUnitary
  let D : CMatrix a := Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0)
  have hU : star U * U = 1 := by
    simp [U, Unitary.coe_star_mul_self hH.eigenvectorUnitary]
  have hD : D * D = D := by
    change
      Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0) *
          Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0) =
        Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0)
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : p i <;> simp [hi]
    · simp [Matrix.diagonal, hij]
  calc
    (U * D * star U) * (U * D * star U) =
        U * D * (star U * U) * D * star U := by
          noncomm_ring
    _ = U * D * 1 * D * star U := by rw [hU]
    _ = U * (D * D) * star U := by noncomm_ring
    _ = U * D * star U := by rw [hD]

/-- A spectral predicate projector is bounded above by the identity effect. -/
theorem spectralPredicateProjector_le_one
    (H : CMatrix a) (hH : H.IsHermitian) (p : a → Prop) [DecidablePred p] :
    spectralPredicateProjector H hH p ≤ 1 := by
  classical
  rw [Matrix.le_iff]
  unfold spectralPredicateProjector
  have hOne :
      (1 : CMatrix a) =
        (hH.eigenvectorUnitary : CMatrix a) *
          (1 : CMatrix a) *
            star (hH.eigenvectorUnitary : CMatrix a) := by
    simp
  rw [hOne]
  have hsub :
      (hH.eigenvectorUnitary : CMatrix a) * 1 * star (hH.eigenvectorUnitary : CMatrix a) -
        (hH.eigenvectorUnitary : CMatrix a) *
          Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0) *
            star (hH.eigenvectorUnitary : CMatrix a) =
        (hH.eigenvectorUnitary : CMatrix a) *
          (1 - Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0)) *
            star (hH.eigenvectorUnitary : CMatrix a) := by
    noncomm_ring
  rw [hsub]
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe :
    IsUnit (hH.eigenvectorUnitary : CMatrix a))]
  have hdiag :
      (1 - Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0) : CMatrix a) =
        Matrix.diagonal (fun i => 1 - if p i then (1 : ℂ) else 0) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [Matrix.diagonal, hij]
  rw [hdiag]
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  by_cases hi : p i
  · simp [hi]
  · simp [hi]

/-- The trace of a spectral predicate projector is the number of selected
eigenbasis directions. -/
theorem spectralPredicateProjector_trace_re
    (H : CMatrix a) (hH : H.IsHermitian) (p : a → Prop) [DecidablePred p] :
    (spectralPredicateProjector H hH p).trace.re =
      ∑ i, if p i then (1 : ℝ) else (0 : ℝ) := by
  classical
  unfold spectralPredicateProjector
  let U : CMatrix a := hH.eigenvectorUnitary
  let D : CMatrix a := Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0)
  change ((U * D * star U).trace).re = ∑ i, if p i then (1 : ℝ) else 0
  calc
    ((U * D * star U).trace).re = D.trace.re := by
      rw [Matrix.trace_mul_cycle]
      simp [U]
    _ = ∑ i, if p i then (1 : ℝ) else (0 : ℝ) := by
      simp [D, Matrix.trace_diagonal]

/-- The probability weight of a spectral predicate projector against its
underlying Hermitian matrix is the selected eigenvalue sum. -/
theorem spectralPredicateProjector_trace_mul_re
    (H : CMatrix a) (hH : H.IsHermitian) (p : a → Prop) [DecidablePred p] :
    ((H * spectralPredicateProjector H hH p).trace).re =
      ∑ i, if p i then hH.eigenvalues i else (0 : ℝ) := by
  classical
  let U : CMatrix a := hH.eigenvectorUnitary
  let Λ : CMatrix a := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
  let P : CMatrix a := Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0)
  have hspec : H = U * Λ * star U := by
    simpa [U, Λ, Function.comp_def, Unitary.conjStarAlgAut_apply]
      using hH.spectral_theorem
  unfold spectralPredicateProjector
  change ((H * (U * P * star U)).trace).re =
    ∑ i, if p i then hH.eigenvalues i else (0 : ℝ)
  conv_lhs => rw [hspec]
  have hU : star U * U = 1 := by
    simp [U, Unitary.coe_star_mul_self hH.eigenvectorUnitary]
  have hmul :
      (U * Λ * star U) * (U * P * star U) = U * (Λ * P) * star U := by
    calc
      (U * Λ * star U) * (U * P * star U) =
          U * Λ * (star U * U) * P * star U := by
            noncomm_ring
      _ = U * Λ * 1 * P * star U := by rw [hU]
      _ = U * (Λ * P) * star U := by noncomm_ring
  rw [hmul]
  calc
    ((U * (Λ * P) * star U).trace).re = (Λ * P).trace.re := by
      rw [Matrix.trace_mul_cycle]
      simp [U]
    _ = ∑ i, if p i then hH.eigenvalues i else (0 : ℝ) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : p i <;> simp [hi]

/-- Compressing a Hermitian matrix to a spectral predicate projector is bounded
above by any scalar upper bound on the selected eigenvalues. -/
theorem spectralPredicateProjector_compress_le
    (H : CMatrix a) (hH : H.IsHermitian) (p : a → Prop) [DecidablePred p]
    {c : ℝ} (hp : ∀ i, p i → hH.eigenvalues i ≤ c) :
    spectralPredicateProjector H hH p * H * spectralPredicateProjector H hH p ≤
      (↑c : ℂ) • spectralPredicateProjector H hH p := by
  classical
  let U : CMatrix a := hH.eigenvectorUnitary
  let Λ : CMatrix a := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
  let D : CMatrix a := Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0)
  have hspec : H = U * Λ * star U := by
    simpa [U, Λ, Function.comp_def, Unitary.conjStarAlgAut_apply]
      using hH.spectral_theorem
  have hU : star U * U = 1 := by
    simp [U, Unitary.coe_star_mul_self hH.eigenvectorUnitary]
  set P : CMatrix a := spectralPredicateProjector H hH p with hP_def
  have hP : P = U * D * star U := by
    rw [hP_def]
    rfl
  have hPHP : P * H * P = U * (D * Λ * D) * star U := by
    conv_lhs => rw [hP, hspec]
    conv_lhs =>
      rw [show (U * D * star U) * (U * Λ * star U) =
            U * D * (star U * U) * Λ * star U by noncomm_ring]
      rw [show U * D * (star U * U) * Λ * star U * (U * D * star U) =
            U * D * (star U * U) * Λ * (star U * U) * D * star U by
          noncomm_ring]
      simp only [hU, one_mul, mul_one]
    noncomm_ring
  have hcP : (↑c : ℂ) • P = U * ((↑c : ℂ) • D) * star U := by
    rw [hP]
    calc
      (↑c : ℂ) • (U * D * star U) =
          ((↑c : ℂ) • (U * D)) * star U := by rw [← Matrix.smul_mul]
      _ = (U * ((↑c : ℂ) • D)) * star U := by rw [← Matrix.mul_smul]
      _ = U * ((↑c : ℂ) • D) * star U := rfl
  rw [Matrix.le_iff]
  rw [show (↑c : ℂ) • P - P * H * P =
        U * ((↑c : ℂ) • D - D * Λ * D) * star U by
      rw [hcP, hPHP]
      noncomm_ring]
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe :
    IsUnit (hH.eigenvectorUnitary : CMatrix a))]
  have hdiag_inner :
      ((↑c : ℂ) • D - D * Λ * D : CMatrix a) =
        Matrix.diagonal (fun i =>
          if p i then (↑c : ℂ) - hH.eigenvalues i else 0) := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : p i
      all_goals simp [hi, D, Λ, Matrix.diagonal_apply_eq, Matrix.diagonal_mul_diagonal]
    · have hne : ∀ (f : a → ℂ), Matrix.diagonal f i j = 0 :=
        fun f => Matrix.diagonal_apply_ne f hij
      simp only [D, Λ, ← Matrix.diagonal_smul, Matrix.diagonal_mul_diagonal]
      conv_lhs => rw [show ∀ (A B : CMatrix a), (A - B) i j = A i j - B i j
        from fun _ _ => rfl]
      simp only [hne, sub_zero]
  rw [hdiag_inner]
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  by_cases hi : p i
  · simp only [hi, ite_true]
    exact_mod_cast sub_nonneg.mpr (hp i hi)
  · simp only [hi, ite_false]
    exact le_refl _

/-- The complementary spectral projector is the spectral projector of the
negated predicate. -/
theorem spectralPredicateProjector_compl
    (H : CMatrix a) (hH : H.IsHermitian) (p : a → Prop) [DecidablePred p] :
    (1 : CMatrix a) - spectralPredicateProjector H hH p =
      spectralPredicateProjector H hH (fun i => ¬ p i) := by
  unfold spectralPredicateProjector
  let U : CMatrix a := hH.eigenvectorUnitary
  let D : CMatrix a := Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0)
  have hOne : U * (1 : CMatrix a) * star U = 1 := by
    simp [U]
  have hdiag :
      (1 : CMatrix a) - D =
        Matrix.diagonal (fun i => if ¬ p i then (1 : ℂ) else 0) := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : p i <;> simp [D, hi]
    · simp [D, hij]
  calc
    (1 : CMatrix a) - U * D * star U =
        U * (1 : CMatrix a) * star U - U * D * star U := by rw [hOne]
    _ = U * ((1 : CMatrix a) - D) * star U := by noncomm_ring
    _ = U * Matrix.diagonal (fun i => if ¬ p i then (1 : ℂ) else 0) * star U := by
        rw [hdiag]

/-- A spectral projector of a Hermitian matrix absorbs that matrix from the
left. -/
theorem spectralPredicateProjector_mul_eq_sandwich
    (H : CMatrix a) (hH : H.IsHermitian) (p : a → Prop) [DecidablePred p] :
    spectralPredicateProjector H hH p * H =
      spectralPredicateProjector H hH p * H * spectralPredicateProjector H hH p := by
  classical
  let U : CMatrix a := hH.eigenvectorUnitary
  let Λ : CMatrix a := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
  let D : CMatrix a := Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0)
  have hspec : H = U * Λ * star U := by
    simpa [U, Λ, Function.comp_def, Unitary.conjStarAlgAut_apply]
      using hH.spectral_theorem
  have hU : star U * U = 1 := by
    simp [U, Unitary.coe_star_mul_self hH.eigenvectorUnitary]
  have hDL : D * Λ = D * Λ * D := by
    change
      Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0) *
          Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) =
        Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0) *
          Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
          Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0)
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : p i <;> simp [hi]
    · simp [Matrix.diagonal, hij]
  set P : CMatrix a := spectralPredicateProjector H hH p with hPdef
  have hP : P = U * D * star U := by
    rw [hPdef]
    rfl
  have hPH : P * H = U * (D * Λ) * star U := by
    calc
      P * H = (U * D * star U) * (U * Λ * star U) := by
        conv_lhs => rw [hP, hspec]
      _ = U * D * (star U * U) * Λ * star U := by noncomm_ring
      _ = U * D * 1 * Λ * star U := by rw [hU]
      _ = U * (D * Λ) * star U := by noncomm_ring
  have hPHP : P * H * P = U * (D * Λ * D) * star U := by
    calc
      P * H * P = (U * (D * Λ) * star U) * (U * D * star U) := by
        conv_lhs => rw [hPH, hP]
      _ = U * (D * Λ) * (star U * U) * D * star U := by noncomm_ring
      _ = U * (D * Λ) * 1 * D * star U := by rw [hU]
      _ = U * (D * Λ * D) * star U := by noncomm_ring
  rw [hPHP, hPH, ← hDL]

/-- A spectral projector of a Hermitian matrix commutes with it. -/
theorem spectralPredicateProjector_comm
    (H : CMatrix a) (hH : H.IsHermitian) (p : a → Prop) [DecidablePred p] :
    spectralPredicateProjector H hH p * H =
      H * spectralPredicateProjector H hH p := by
  have hleft := spectralPredicateProjector_mul_eq_sandwich H hH p
  have hconj := congrArg Matrix.conjTranspose hleft
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (spectralPredicateProjector_isHermitian H hH p).eq, hH.eq, ← Matrix.mul_assoc] at hconj
  exact hleft.trans hconj.symm

/-- Compressing a positive semidefinite matrix to a spectral projector never
increases it in the Loewner order. -/
theorem spectralPredicateProjector_sandwich_le_self
    (H : CMatrix a) (hH : H.PosSemidef) (p : a → Prop) [DecidablePred p] :
    spectralPredicateProjector H hH.isHermitian p * H *
      spectralPredicateProjector H hH.isHermitian p ≤ H := by
  set P : CMatrix a := spectralPredicateProjector H hH.isHermitian p
  have hPherm : P.IsHermitian :=
    spectralPredicateProjector_isHermitian H hH.isHermitian p
  have habsL : P * H = P * H * P :=
    spectralPredicateProjector_mul_eq_sandwich H hH.isHermitian p
  have habsR : H * P = P * H * P :=
    (spectralPredicateProjector_comm H hH.isHermitian p).symm.trans habsL
  rw [Matrix.le_iff]
  have hXstar : Matrix.conjTranspose (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPherm.eq]
  have hrewrite : Matrix.conjTranspose (1 - P) * H * (1 - P) = H - P * H * P := by
    rw [hXstar]
    calc
      (1 - P) * H * (1 - P) = H - P * H - H * P + P * H * P := by noncomm_ring
      _ = H - P * H - H * P + P * H := by rw [← habsL]
      _ = H - H * P := by abel
      _ = H - P * H * P := by rw [habsR]
  rw [← hrewrite]
  exact hH.conjTranspose_mul_mul_same (1 - P)

/-- Compressing a Hermitian matrix to a spectral predicate projector is bounded
below by any scalar lower bound on the selected eigenvalues. -/
theorem spectralPredicateProjector_compress_ge
    (H : CMatrix a) (hH : H.IsHermitian) (p : a → Prop) [DecidablePred p]
    {c : ℝ} (hp : ∀ i, p i → c ≤ hH.eigenvalues i) :
    (c : ℂ) • spectralPredicateProjector H hH p ≤
      spectralPredicateProjector H hH p * H * spectralPredicateProjector H hH p := by
  classical
  let U : CMatrix a := hH.eigenvectorUnitary
  let Λ : CMatrix a := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
  let D : CMatrix a := Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0)
  have hspec : H = U * Λ * star U := by
    simpa [U, Λ, Function.comp_def, Unitary.conjStarAlgAut_apply]
      using hH.spectral_theorem
  have hU : star U * U = 1 := by
    simp [U, Unitary.coe_star_mul_self hH.eigenvectorUnitary]
  set P : CMatrix a := spectralPredicateProjector H hH p with hP_def
  have hP : P = U * D * star U := by
    rw [hP_def]
    rfl
  have hPHP : P * H * P = U * (D * Λ * D) * star U := by
    conv_lhs => rw [hP, hspec]
    conv_lhs =>
      rw [show (U * D * star U) * (U * Λ * star U) =
            U * D * (star U * U) * Λ * star U by noncomm_ring]
      rw [show U * D * (star U * U) * Λ * star U * (U * D * star U) =
            U * D * (star U * U) * Λ * (star U * U) * D * star U by
          noncomm_ring]
      simp only [hU, one_mul, mul_one]
    noncomm_ring
  have hcP : (c : ℂ) • P = U * ((c : ℂ) • D) * star U := by
    rw [hP]
    calc
      (c : ℂ) • (U * D * star U) =
          ((c : ℂ) • (U * D)) * star U := by rw [← Matrix.smul_mul]
      _ = (U * ((c : ℂ) • D)) * star U := by rw [← Matrix.mul_smul]
      _ = U * ((c : ℂ) • D) * star U := rfl
  rw [Matrix.le_iff]
  rw [show P * H * P - (c : ℂ) • P =
        U * (D * Λ * D - (c : ℂ) • D) * star U by
      rw [hPHP, hcP]
      noncomm_ring]
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe :
    IsUnit (hH.eigenvectorUnitary : CMatrix a))]
  have hdiag_inner :
      (D * Λ * D - (c : ℂ) • D : CMatrix a) =
        Matrix.diagonal (fun i =>
          if p i then (hH.eigenvalues i : ℂ) - (c : ℂ) else 0) := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : p i
      all_goals simp [hi, D, Λ, Matrix.diagonal_apply_eq, Matrix.diagonal_mul_diagonal]
    · have hne : ∀ (f : a → ℂ), Matrix.diagonal f i j = 0 :=
        fun f => Matrix.diagonal_apply_ne f hij
      simp only [D, Λ, ← Matrix.diagonal_smul, Matrix.diagonal_mul_diagonal]
      conv_lhs => rw [show ∀ (A B : CMatrix a), (A - B) i j = A i j - B i j
        from fun _ _ => rfl]
      simp only [hne, sub_zero]
  rw [hdiag_inner]
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  by_cases hi : p i
  · simp only [hi, ite_true]
    exact_mod_cast sub_nonneg.mpr (hp i hi)
  · simp only [hi, ite_false]
    exact le_refl _

/-- Compressing a positive semidefinite matrix to a spectral projector is bounded
above by a scalar multiple of the identity whenever the selected eigenvalues are
bounded by that scalar. -/
theorem spectralPredicateProjector_sandwich_le_smul_one
    (H : CMatrix a) (hH : H.PosSemidef) (p : a → Prop) [DecidablePred p]
    {c : ℝ} (hc : 0 ≤ c) (hp : ∀ i, p i → hH.isHermitian.eigenvalues i ≤ c) :
    spectralPredicateProjector H hH.isHermitian p * H *
      spectralPredicateProjector H hH.isHermitian p ≤ (c : ℂ) • (1 : CMatrix a) :=
  (spectralPredicateProjector_compress_le H hH.isHermitian p hp).trans
    (cMatrix_ofReal_smul_le_smul hc
      (spectralPredicateProjector_le_one H hH.isHermitian p))

end

end QIT
