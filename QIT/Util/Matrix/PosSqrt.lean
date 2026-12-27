/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Util.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Positive semidefinite square roots

This module provides the matrix-level QIT wrapper around mathlib's continuous
functional calculus square root and the inverse square root on the support.
It is quantum-state independent and may be consumed by other `QIT.Util`
developments without importing the state layer.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- The positive semidefinite square root of a finite complex matrix. -/
def psdSqrt (M : CMatrix a) : CMatrix a :=
  CFC.sqrt M

/-- The square root returned by `psdSqrt` is positive semidefinite. -/
theorem psdSqrt_pos (M : CMatrix a) :
    (psdSqrt M).PosSemidef := by
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)

/-- The square root returned by `psdSqrt` is Hermitian. -/
theorem psdSqrt_isHermitian (M : CMatrix a) :
    (psdSqrt M).IsHermitian :=
  (psdSqrt_pos M).isHermitian

/-- `psdSqrt M` squares back to a positive semidefinite matrix `M`. -/
theorem psdSqrt_mul_self_of_posSemidef {M : CMatrix a} (hM : M.PosSemidef) :
    psdSqrt M * psdSqrt M = M := by
  simpa [psdSqrt, sq] using (CFC.sq_sqrt M hM.nonneg)

/-! These scalar identities belong to the matrix square-root layer; they are
used by normalized state constructors and lower-level matrix developments. -/

theorem psdSqrt_real_smul_one {a : Type u} [Fintype a] [DecidableEq a]
    {r : ℝ} (hr : 0 ≤ r) :
    psdSqrt (((r : ℂ) • (1 : CMatrix a))) =
      ((Real.sqrt r : ℝ) : ℂ) • (1 : CMatrix a) := by
  apply CFC.sqrt_unique
  · simp only [Matrix.mul_smul, smul_smul, Matrix.mul_one,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  · apply Matrix.PosSemidef.nonneg
    apply Matrix.PosSemidef.smul Matrix.PosSemidef.one
    exact_mod_cast Real.sqrt_nonneg r

theorem psdSqrt_real_smul {a : Type u} [Fintype a] [DecidableEq a]
    {r : ℝ} (hr : 0 ≤ r) {M : CMatrix a} (hM : M.PosSemidef) :
    psdSqrt (((r : ℂ) • M)) =
      ((Real.sqrt r : ℝ) : ℂ) • psdSqrt M := by
  let S : CMatrix a := ((Real.sqrt r : ℝ) : ℂ) • psdSqrt M
  have hSsq : S * S = ((r : ℂ) • M) := by
    dsimp [S]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hr,
      psdSqrt_mul_self_of_posSemidef hM]
  have hSpos : S.PosSemidef := by
    have hscalar : (0 : ℂ) ≤ ((Real.sqrt r : ℝ) : ℂ) := by
      exact_mod_cast Real.sqrt_nonneg r
    exact Matrix.PosSemidef.smul (psdSqrt_pos M) hscalar
  change psdSqrt (((r : ℂ) • M)) = S
  simpa [psdSqrt, S] using
    (CFC.sqrt_unique (a := ((r : ℂ) • M)) (b := S) hSsq hSpos.nonneg)

/-! ### Inverse square root on the support -/

/-- The inverse square root of a Hermitian matrix on its support, extended by
zero on the kernel. For a positive-definite matrix this is the ordinary
`(·)^{-1/2}`; for a singular positive semidefinite matrix it acts as the
inverse square root on the range and annihilates the kernel.
[Wilde2011Qst, qit-notes.tex:29363-29415] -/
def psdInvSqrt {a : Type u} [Fintype a] [DecidableEq a]
    (M : CMatrix a) (hM : M.IsHermitian) : CMatrix a :=
  (hM.eigenvectorUnitary : CMatrix a) *
    Matrix.diagonal (fun i : a =>
      if 0 < hM.eigenvalues i
      then (↑(Real.rpow (hM.eigenvalues i) (-(1:ℝ)/2)) : ℂ)
      else (0 : ℂ)) *
      star (hM.eigenvectorUnitary : CMatrix a)

/-- `psdInvSqrt` is positive semidefinite: each eigenvalue-side entry is
`λ^{-1/2} ≥ 0` on the support and `0` on the kernel. -/
theorem psdInvSqrt_posSemidef {a : Type u} [Fintype a] [DecidableEq a]
    (M : CMatrix a) (hM : M.IsHermitian) : (psdInvSqrt M hM).PosSemidef := by
  classical
  unfold psdInvSqrt
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe :
    IsUnit (hM.eigenvectorUnitary : CMatrix a))]
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  by_cases hi : 0 < hM.eigenvalues i
  · simp only [hi, ↓reduceIte]
    exact_mod_cast le_of_lt (Real.rpow_pos_of_pos hi _)
  · simp only [hi, ↓reduceIte]
    exact le_refl (0 : ℂ)

/-- `psdInvSqrt` is Hermitian. -/
theorem psdInvSqrt_isHermitian {a : Type u} [Fintype a] [DecidableEq a]
    (M : CMatrix a) (hM : M.IsHermitian) : (psdInvSqrt M hM).IsHermitian :=
  (psdInvSqrt_posSemidef M hM).isHermitian

/-- Internal: the sandwich `psdInvSqrt M * M * psdInvSqrt M`, for a positive
semidefinite `M`, equals `U * P * star U` where `P` is the diagonal mask that
is `1` on positive eigenvalues and `0` elsewhere — the spectral support
projector of `M`.
[Wilde2011Qst, qit-notes.tex:29363-29415] -/
theorem psdInvSqrt_support_eq
    {a : Type u} [Fintype a] [DecidableEq a]
    {M : CMatrix a} (hM : M.PosSemidef) :
    psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian =
      (hM.isHermitian.eigenvectorUnitary : CMatrix a) *
        Matrix.diagonal (fun i : a =>
          if 0 < hM.isHermitian.eigenvalues i then (1 : ℂ) else 0) *
          star (hM.isHermitian.eigenvectorUnitary : CMatrix a) := by
  classical
  let U : CMatrix a := hM.isHermitian.eigenvectorUnitary
  let Λ : CMatrix a := Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ))
  let R : CMatrix a := Matrix.diagonal (fun i : a =>
    if 0 < hM.isHermitian.eigenvalues i
    then (↑(Real.rpow (hM.isHermitian.eigenvalues i) (-(1:ℝ)/2)) : ℂ)
    else (0 : ℂ))
  let P : CMatrix a := Matrix.diagonal (fun i =>
    if 0 < hM.isHermitian.eigenvalues i then (1 : ℂ) else 0)
  have hspec : M = U * Λ * star U := by
    simpa [U, Λ, Function.comp_def, Unitary.conjStarAlgAut_apply]
      using hM.isHermitian.spectral_theorem
  have hU : star U * U = 1 := by
    simp [U, Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary]
  have hRLR : R * Λ * R = P := by
    show Matrix.diagonal (fun i => if 0 < hM.isHermitian.eigenvalues i
          then ↑(Real.rpow (hM.isHermitian.eigenvalues i) (-(1:ℝ)/2)) else (0:ℂ)) *
        Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) *
        Matrix.diagonal (fun i => if 0 < hM.isHermitian.eigenvalues i
          then ↑(Real.rpow (hM.isHermitian.eigenvalues i) (-(1:ℝ)/2)) else (0:ℂ)) =
      Matrix.diagonal (fun i => if 0 < hM.isHermitian.eigenvalues i then (1:ℂ) else 0)
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply]
      by_cases hi : 0 < hM.isHermitian.eigenvalues i
      · -- positive eigenvalue: λ^{-1/2} · λ · λ^{-1/2} = 1.
        simp only [hi, ↓reduceIte]
        have hprod : (↑((hM.isHermitian.eigenvalues i) ^ (-(1:ℝ)/2)) : ℂ) *
            ↑(hM.isHermitian.eigenvalues i) *
            ↑((hM.isHermitian.eigenvalues i) ^ (-(1:ℝ)/2)) = 1 := by
          have hreal : (hM.isHermitian.eigenvalues i) ^ (-(1:ℝ)/2) *
              (hM.isHermitian.eigenvalues i) *
              (hM.isHermitian.eigenvalues i) ^ (-(1:ℝ)/2) = 1 := by
            have hsum : (-(1:ℝ)/2) + -(1:ℝ)/2 = -1 := by ring
            rw [mul_right_comm, ← Real.rpow_add hi, hsum,
              Real.rpow_neg (le_of_lt hi), Real.rpow_one, inv_mul_cancel₀ (ne_of_gt hi)]
          exact_mod_cast hreal
        exact hprod
      · -- non-positive eigenvalue (hence zero by PSD): product is 0.
        have heig_nn : 0 ≤ hM.isHermitian.eigenvalues i := hM.eigenvalues_nonneg i
        have heig_zero : hM.isHermitian.eigenvalues i = 0 := by linarith
        rw [heig_zero]
        simp
    · -- off-diagonal: a product of diagonal matrices is diagonal.
      simp only [Matrix.diagonal_apply, hij, ↓reduceIte]
  -- `psdInvSqrt M hM.isHermitian` unfolds to `U * R * star U`.
  have hInvSqrt : psdInvSqrt M hM.isHermitian = U * R * star U := by
    simp only [psdInvSqrt, U, R]
  -- The sandwich, written with the unfolded pieces, collapses via the unitary
  -- identity `star U * U = 1` to `U * (R * Λ * R) * star U = U * P * star U`.
  have h1 : (U * R * star U) * (U * Λ * star U) = U * (R * Λ) * star U := by
    calc (U * R * star U) * (U * Λ * star U)
        = U * R * (star U * U) * Λ * star U := by noncomm_ring
      _ = U * R * 1 * Λ * star U := by rw [hU]
      _ = U * (R * Λ) * star U := by noncomm_ring
  have h2 : (U * (R * Λ) * star U) * (U * R * star U) = U * (R * Λ * R) * star U := by
    calc (U * (R * Λ) * star U) * (U * R * star U)
        = U * (R * Λ) * (star U * U) * R * star U := by noncomm_ring
      _ = U * (R * Λ) * 1 * R * star U := by rw [hU]
      _ = U * (R * Λ * R) * star U := by noncomm_ring
  -- Substitute the middle `M` via `hspec`, and the two `psdInvSqrt` flanks
  -- via `hInvSqrt`. The dependent motive (the `M` appears in `hM`'s type)
  -- defeats plain `rw`, so finish by `simp only` with the rewriting lemmas
  -- alone (no `let` expansion, which would loop), then close by `rfl`.
  have key : psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian
      = U * P * star U := by
    simp only [hInvSqrt, hspec, h1, h2, hRLR]
  exact key

/-- The sandwich `psdInvSqrt M * M * psdInvSqrt M` is positive semidefinite:
it is the spectral projector onto the support of `M`.
[Wilde2011Qst, qit-notes.tex:29363-29415] -/
theorem psdInvSqrt_support_posSemidef
    {a : Type u} [Fintype a] [DecidableEq a]
    {M : CMatrix a} (hM : M.PosSemidef) :
    (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian).PosSemidef := by
  rw [psdInvSqrt_support_eq hM]
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe :
    IsUnit (hM.isHermitian.eigenvectorUnitary : CMatrix a))]
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  by_cases hi : 0 < hM.isHermitian.eigenvalues i <;> simp [hi]

/-- The sandwich `psdInvSqrt M * M * psdInvSqrt M` is Hermitian. -/
theorem psdInvSqrt_support_isHermitian
    {a : Type u} [Fintype a] [DecidableEq a]
    {M : CMatrix a} (hM : M.PosSemidef) :
    (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian).IsHermitian :=
  (psdInvSqrt_support_posSemidef hM).isHermitian

/-- The sandwich `psdInvSqrt M * M * psdInvSqrt M` is idempotent: it is the
spectral projector onto the support of `M`, so it squares to itself.
[Wilde2011Qst, qit-notes.tex:29363-29415] -/
theorem psdInvSqrt_support_idempotent
    {a : Type u} [Fintype a] [DecidableEq a]
    {M : CMatrix a} (hM : M.PosSemidef) :
    (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian) *
      (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian) =
    psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian := by
  rw [psdInvSqrt_support_eq hM]
  let U : CMatrix a := hM.isHermitian.eigenvectorUnitary
  let P : CMatrix a := Matrix.diagonal (fun i =>
    if 0 < hM.isHermitian.eigenvalues i then (1 : ℂ) else 0)
  have hU : star U * U = 1 := by
    simp [U, Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary]
  have hPP : P * P = P := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : 0 < hM.isHermitian.eigenvalues i <;> simp [P, hi]
    · simp [P, hij]
  calc (U * P * star U) * (U * P * star U)
      = U * P * (star U * U) * P * star U := by noncomm_ring
    _ = U * P * 1 * P * star U := by rw [hU]
    _ = U * (P * P) * star U := by noncomm_ring
    _ = U * P * star U := by rw [hPP]

/-- The inverse square root on the support is absorbed by the support projector. -/
theorem psdInvSqrt_mul_support {M : CMatrix a} (hM : M.PosSemidef) :
    psdInvSqrt M hM.isHermitian *
      (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian) =
        psdInvSqrt M hM.isHermitian := by
  let U : CMatrix a := hM.isHermitian.eigenvectorUnitary
  let R : CMatrix a := Matrix.diagonal (fun i : a =>
    if 0 < hM.isHermitian.eigenvalues i
    then (↑(Real.rpow (hM.isHermitian.eigenvalues i) (-(1 : ℝ) / 2)) : ℂ)
    else (0 : ℂ))
  let P : CMatrix a := Matrix.diagonal (fun i : a =>
    if 0 < hM.isHermitian.eigenvalues i then (1 : ℂ) else 0)
  have hK : psdInvSqrt M hM.isHermitian = U * R * star U := by
    rfl
  have hP : psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian =
      U * P * star U := by
    simpa [U, P] using psdInvSqrt_support_eq hM
  have hU : star U * U = 1 := by
    simp [U, Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary]
  have hRP : R * P = R := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : 0 < hM.isHermitian.eigenvalues i <;> simp [R, P, hi]
    · simp [R, P, hij]
  calc
    psdInvSqrt M hM.isHermitian *
        (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian) =
        (U * R * star U) * (U * P * star U) := by rw [hP, hK]
    _ = U * R * (star U * U) * P * star U := by noncomm_ring
    _ = U * (R * P) * star U := by rw [hU]; noncomm_ring
    _ = U * R * star U := by rw [hRP]
    _ = psdInvSqrt M hM.isHermitian := hK.symm

/-- The support projector absorbs the inverse square root on the left. -/
theorem support_mul_psdInvSqrt {M : CMatrix a} (hM : M.PosSemidef) :
    (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian) *
      psdInvSqrt M hM.isHermitian = psdInvSqrt M hM.isHermitian := by
  let K : CMatrix a := psdInvSqrt M hM.isHermitian
  let P : CMatrix a := K * M * K
  have hK : K.IsHermitian := psdInvSqrt_isHermitian M hM.isHermitian
  have hP : P.IsHermitian := psdInvSqrt_support_isHermitian hM
  have h := congrArg Matrix.conjTranspose (show K * P = K from psdInvSqrt_mul_support hM)
  simpa only [Matrix.conjTranspose_mul, hK.eq, hP.eq] using h

/-- The sandwich `psdInvSqrt M * M * psdInvSqrt M` is bounded above by the
identity: it is an effect (the support projector of `M`).
[Wilde2011Qst, qit-notes.tex:29363-29415] -/
theorem psdInvSqrt_support_le_one
    {a : Type u} [Fintype a] [DecidableEq a]
    {M : CMatrix a} (hM : M.PosSemidef) :
    psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian ≤ 1 := by
  classical
  rw [psdInvSqrt_support_eq hM]
  rw [Matrix.le_iff]
  have hOne : (1 : CMatrix a) =
      (hM.isHermitian.eigenvectorUnitary : CMatrix a) * 1 *
        star (hM.isHermitian.eigenvectorUnitary : CMatrix a) := by
    let U : CMatrix a := hM.isHermitian.eigenvectorUnitary
    simp
  rw [hOne]
  have hsub :
      (hM.isHermitian.eigenvectorUnitary : CMatrix a) * 1 *
          star (hM.isHermitian.eigenvectorUnitary : CMatrix a) -
        (hM.isHermitian.eigenvectorUnitary : CMatrix a) *
          Matrix.diagonal (fun i => if 0 < hM.isHermitian.eigenvalues i
            then (1 : ℂ) else 0) *
          star (hM.isHermitian.eigenvectorUnitary : CMatrix a) =
        (hM.isHermitian.eigenvectorUnitary : CMatrix a) *
          (1 - Matrix.diagonal (fun i => if 0 < hM.isHermitian.eigenvalues i
            then (1 : ℂ) else 0)) *
          star (hM.isHermitian.eigenvectorUnitary : CMatrix a) := by
    noncomm_ring
  rw [hsub]
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe :
    IsUnit (hM.isHermitian.eigenvectorUnitary : CMatrix a))]
  have hdiag :
      (1 - Matrix.diagonal (fun i => if 0 < hM.isHermitian.eigenvalues i
          then (1 : ℂ) else 0) : CMatrix a) =
        Matrix.diagonal (fun i =>
          (1 : ℂ) - if 0 < hM.isHermitian.eigenvalues i then (1 : ℂ) else 0) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  rw [hdiag]
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  by_cases hi : 0 < hM.isHermitian.eigenvalues i <;> simp [hi]

/-- The inverse square root on the support is the continuous-functional-calculus
power `M ↦ M^{-1/2}` for a positive semidefinite matrix. -/
theorem psdInvSqrt_eq_cfc_rpow {M : CMatrix a} (hM : M.PosSemidef) :
    psdInvSqrt M hM.isHermitian = CFC.rpow M (-(1 : ℝ) / 2) := by
  have hcfc : CFC.rpow M (-(1 : ℝ) / 2) =
      cfc (fun x : ℝ => x ^ (-(1 : ℝ) / 2)) M := by
    simpa using CFC.rpow_eq_cfc_real (a := M) (y := -(1 : ℝ) / 2)
      (Matrix.nonneg_iff_posSemidef.mpr hM)
  rw [hcfc, Matrix.IsHermitian.cfc_eq hM.isHermitian, Matrix.IsHermitian.cfc]
  simp only [Unitary.conjStarAlgAut_apply, Function.comp_def, psdInvSqrt]
  have hdiag : (fun i : a => if 0 < hM.isHermitian.eigenvalues i
        then ((Real.rpow (hM.isHermitian.eigenvalues i) (-(1 : ℝ) / 2) : ℝ) : ℂ)
        else (0 : ℂ)) =
      (fun i : a => RCLike.ofReal (hM.isHermitian.eigenvalues i ^ (-(1 : ℝ) / 2))) := by
    funext i
    by_cases hi : 0 < hM.isHermitian.eigenvalues i
    · simp [hi]
    · have hzero : hM.isHermitian.eigenvalues i = 0 := by
        have := hM.eigenvalues_nonneg i
        linarith
      rw [hzero]
      simp [Real.zero_rpow (by norm_num : (-(1 : ℝ) / 2) ≠ 0)]
  rw [hdiag]

/-- The inverse square root of the identity is the identity. -/
theorem psdInvSqrt_one (h : (1 : CMatrix a).IsHermitian) :
    psdInvSqrt (1 : CMatrix a) h = 1 := by
  rw [psdInvSqrt_eq_cfc_rpow (M := (1 : CMatrix a)) Matrix.PosSemidef.one]
  exact CFC.one_rpow (A := CMatrix a) (x := -(1 : ℝ) / 2)

/-- Auxiliary: the inverse square root on the support and the square root of a
positive semidefinite matrix commute, since both are realized in the same
eigenbasis (continuous-functional-calculus images of the same Hermitian).
[Wilde2011Qst, qit-notes.tex:29363-29415] -/
theorem psdInvSqrt_mul_psdSqrt {M : CMatrix a} (hM : M.PosSemidef) :
    psdInvSqrt M hM.isHermitian * psdSqrt M =
      psdSqrt M * psdInvSqrt M hM.isHermitian := by
  let U : CMatrix a := hM.isHermitian.eigenvectorUnitary
  have hU : star U * U = (1 : CMatrix a) :=
    by simp [U, Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary]
  have hdiag_comm (D₁ D₂ : CMatrix a) :
      U * D₁ * star U * (U * D₂ * star U) = U * (D₁ * D₂) * star U := by
    calc (U * D₁ * star U) * (U * D₂ * star U)
        = U * D₁ * (star U * U) * D₂ * star U := by noncomm_ring
      _ = U * D₁ * 1 * D₂ * star U := by rw [hU]
      _ = U * (D₁ * D₂) * star U := by noncomm_ring
  have hRspec : psdSqrt M =
      U * Matrix.diagonal (fun i =>
        (↑((hM.isHermitian.eigenvalues i) ^ ((1:ℝ)/2) : ℝ) : ℂ)) * star U := by
    show CFC.sqrt M = _
    rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real (a := M) (y := (1:ℝ)/2)
        (Matrix.nonneg_iff_posSemidef.mpr hM),
      Matrix.IsHermitian.cfc_eq hM.isHermitian, Matrix.IsHermitian.cfc]
    simp only [Unitary.conjStarAlgAut_apply, Function.comp_def]
    rfl
  have hBspec : psdInvSqrt M hM.isHermitian =
      U * Matrix.diagonal (fun i : a =>
        if 0 < hM.isHermitian.eigenvalues i
        then (↑(Real.rpow (hM.isHermitian.eigenvalues i) (-(1:ℝ)/2)) : ℂ) else (0 : ℂ)) * star U := by
    rfl
  simp only [hRspec, hBspec]
  set Dinv : CMatrix a := Matrix.diagonal (fun i : a =>
    if 0 < hM.isHermitian.eigenvalues i
    then (↑(Real.rpow (hM.isHermitian.eigenvalues i) (-(1:ℝ)/2)) : ℂ) else (0 : ℂ)) with _
  set Dsqrt : CMatrix a := Matrix.diagonal (fun i =>
    (↑((hM.isHermitian.eigenvalues i) ^ ((1:ℝ)/2) : ℝ) : ℂ)) with _
  have hdiag_comm' : (U * Dinv * star U) * (U * Dsqrt * star U) = U * (Dinv * Dsqrt) * star U :=
    hdiag_comm Dinv Dsqrt
  have hdiag_comm'' : (U * Dsqrt * star U) * (U * Dinv * star U) = U * (Dsqrt * Dinv) * star U :=
    hdiag_comm Dsqrt Dinv
  have hDD : Dinv * Dsqrt = Dsqrt * Dinv := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Dinv, Dsqrt, reduceIte]
      exact mul_comm _ _
    · simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Dinv, Dsqrt, hij, ite_false]
  rw [hdiag_comm', hdiag_comm'', hDD]

/-- For positive semidefinite `M` with square root `R = psdSqrt M` and
inverse-square-root-on-support `B = psdInvSqrt M`, the product `B * R` equals
the spectral support projector of `M` (it is `λ^{-1/2}·λ^{1/2} = 1` on the
support and `0` on the kernel). This is the same diagonal mask appearing in
`psdInvSqrt_support_eq`, since `B = U·diag(λ^{-1/2})·U†` and
`R = U·diag(λ^{1/2})·U†` share the eigenvector basis `U`.
[Wilde2011Qst, qit-notes.tex:29363-29415] -/
theorem psdInvSqrt_mul_psdSqrt_eq_support {M : CMatrix a} (hM : M.PosSemidef) :
    psdInvSqrt M hM.isHermitian * psdSqrt M =
      (hM.isHermitian.eigenvectorUnitary : CMatrix a) *
        Matrix.diagonal (fun i : a =>
          if 0 < hM.isHermitian.eigenvalues i then (1 : ℂ) else 0) *
        star (hM.isHermitian.eigenvectorUnitary : CMatrix a) := by
  let U : CMatrix a := hM.isHermitian.eigenvectorUnitary
  let Dinv : CMatrix a := Matrix.diagonal (fun i : a =>
    if 0 < hM.isHermitian.eigenvalues i
    then (↑(Real.rpow (hM.isHermitian.eigenvalues i) (-(1:ℝ)/2)) : ℂ) else (0 : ℂ))
  let Dsqrt : CMatrix a := Matrix.diagonal (fun i =>
    (↑((hM.isHermitian.eigenvalues i) ^ ((1:ℝ)/2) : ℝ) : ℂ))
  have hU : star U * U = 1 := by
    simp [U, Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary]
  have hBspec : psdInvSqrt M hM.isHermitian = U * Dinv * star U := by rfl
  have hRspec : psdSqrt M = U * Dsqrt * star U := by
    show CFC.sqrt M = _
    rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real (a := M) (y := (1:ℝ)/2)
        (Matrix.nonneg_iff_posSemidef.mpr hM),
      Matrix.IsHermitian.cfc_eq hM.isHermitian, Matrix.IsHermitian.cfc]
    simp only [Unitary.conjStarAlgAut_apply, Function.comp_def]
    rfl
  have hDD : Dinv * Dsqrt =
      Matrix.diagonal (fun i : a =>
        if 0 < hM.isHermitian.eigenvalues i then (1 : ℂ) else 0) := by
    show (Matrix.diagonal _ * Matrix.diagonal _) =
      Matrix.diagonal (fun i : a =>
        if 0 < hM.isHermitian.eigenvalues i then (1 : ℂ) else 0)
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hi : 0 < hM.isHermitian.eigenvalues i
      · simp only [hi, ↓reduceIte]
        have hreal : (hM.isHermitian.eigenvalues i) ^ (-(1:ℝ)/2) *
            (hM.isHermitian.eigenvalues i) ^ ((1:ℝ)/2) = 1 := by
          have hsum : (-(1:ℝ)/2) + (1:ℝ)/2 = 0 := by ring
          rw [← Real.rpow_add hi, hsum, Real.rpow_zero]
        exact_mod_cast hreal
      · have heig_nn : 0 ≤ hM.isHermitian.eigenvalues i := hM.eigenvalues_nonneg i
        have heig_zero : hM.isHermitian.eigenvalues i = 0 := by linarith
        simp only [heig_zero, reduceIte]
        have hn : ¬ (0 : ℝ) < 0 := lt_irrefl _
        simp only [hn, ↓reduceIte]
        exact zero_mul _
    · simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, hij, ↓reduceIte]
  rw [hBspec, hRspec]
  calc (U * Dinv * star U) * (U * Dsqrt * star U)
      = U * Dinv * (star U * U) * Dsqrt * star U := by noncomm_ring
    _ = U * Dinv * 1 * Dsqrt * star U := by rw [hU]
    _ = U * (Dinv * Dsqrt) * star U := by noncomm_ring
    _ = U * Matrix.diagonal (fun i : a =>
          if 0 < hM.isHermitian.eigenvalues i then (1 : ℂ) else 0) * star U := by rw [hDD]

end

end QIT
