/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.OneShot.MaxInformation.Basic
public import QIT.OneShot.SmoothEndpoint.Subnormalized
public import QIT.OneShot.SmoothSupportRestriction
public import QIT.States.Schatten
public import QIT.States.Geometry.PurifiedDistance
public import QIT.Util.Matrix.PosSqrt
public import QIT.Util.Matrix.KroneckerNorm
public import QIT.Information.Renyi.SandwichedRenyiOptimizedUSC

/-!
# Max-information order form and local-channel calculus

The max-relative-entropy data-processing inequality, its asymmetric
max-information consequence under product-local channels, the
support-filtered `H_0 − H_min` form of the max-information, and the derived
smoothing and isometry corollaries.
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1055-1086]
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder
open scoped Matrix.Norms.L2Operator

namespace QIT

universe u v w x

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w} {d : Type x}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

namespace MatrixMap

/-- A completely positive map preserves the Loewner order. -/
theorem IsCompletelyPositive.mapsOrder {Φ : MatrixMap a b}
    (hΦ : Φ.IsCompletelyPositive) {X Y : CMatrix a} (h : X ≤ Y) :
    Φ X ≤ Φ Y := by
  rw [Matrix.le_iff] at h ⊢
  have hsub : Φ (Y - X) = Φ Y - Φ X := map_sub Φ Y X
  rw [← hsub]
  exact isCompletelyPositive_mapsPositive Φ hΦ (Y - X) h

end MatrixMap

/-- Dropping a support projector on the left factor inside a Loewner bound. -/
theorem order_support_reduction {A : CMatrix (Prod a b)} {P : CMatrix a}
    {Q : CMatrix b} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hPle : P ≤ 1) (hPid : P * P = P)
    (hfix : Matrix.kronecker P (1 : CMatrix b) * A *
      Matrix.kronecker P (1 : CMatrix b) = A)
    (c : ℝ) (hc : 0 ≤ c) :
    A ≤ c • (Matrix.kronecker P Q) ↔
      A ≤ c • (Matrix.kronecker (1 : CMatrix a) Q) := by
  constructor
  · intro h
    refine h.trans ?_
    have hone : ((1 : CMatrix a) - P).PosSemidef := by
      simpa [Matrix.le_iff] using hPle
    have hkron : Matrix.kronecker ((1 : CMatrix a) - P) Q =
        Matrix.kronecker (1 : CMatrix a) Q - Matrix.kronecker P Q := by
      ext ⟨i, j⟩ ⟨i', j'⟩
      simp [Matrix.kronecker, Matrix.sub_apply, sub_mul]
    have hPQ : Matrix.kronecker P Q ≤ Matrix.kronecker (1 : CMatrix a) Q := by
      rw [Matrix.le_iff, ← hkron]
      exact hone.kronecker hQ
    exact cMatrix_real_smul_le_smul hc hPQ
  · intro h
    have hsub : (c • (Matrix.kronecker (1 : CMatrix a) Q) - A).PosSemidef :=
      Matrix.le_iff.mp h
    have hKpos : (Matrix.kronecker P (1 : CMatrix b)).PosSemidef :=
      hP.kronecker Matrix.PosSemidef.one
    have hK : (Matrix.kronecker P (1 : CMatrix b)).IsHermitian := hKpos.isHermitian
    have hpsd : (Matrix.kronecker P (1 : CMatrix b) *
        (c • (Matrix.kronecker (1 : CMatrix a) Q) - A) *
        Matrix.kronecker P (1 : CMatrix b)).PosSemidef := by
      simpa only [hK.eq, Matrix.mul_assoc] using
        hsub.conjTranspose_mul_mul_same (Matrix.kronecker P (1 : CMatrix b))
    rw [Matrix.le_iff]
    have h1 : Matrix.kronecker P (1 : CMatrix b) *
        Matrix.kronecker (1 : CMatrix a) Q *
        Matrix.kronecker P (1 : CMatrix b) =
        Matrix.kronecker P Q := by
      simp only [Matrix.kronecker]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp [hPid]
    have hEq : c • (Matrix.kronecker P Q) - A =
        Matrix.kronecker P (1 : CMatrix b) *
          (c • (Matrix.kronecker (1 : CMatrix a) Q) - A) *
          Matrix.kronecker P (1 : CMatrix b) := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul, h1, hfix]
    rw [hEq]
    exact hpsd


/-- A support-projector bound is equivalent to the corresponding identity
bound for a matrix fixed by that projector. -/
theorem order_supportProjector_iff {X P : CMatrix a}
    (hP : P.PosSemidef) (hPle : P ≤ 1) (hPid : P * P = P)
    (hfix : P * X * P = X) (t : ℝ) (ht : 0 ≤ t) :
    X ≤ (t : ℂ) • P ↔ X ≤ (t : ℂ) • (1 : CMatrix a) := by
  constructor
  · intro h
    exact h.trans (cMatrix_ofReal_smul_le_smul ht hPle)
  · intro h
    have hsub : ((t : ℂ) • (1 : CMatrix a) - X).PosSemidef := Matrix.le_iff.mp h
    have hpsd : (P * ((t : ℂ) • (1 : CMatrix a) - X) * P).PosSemidef := by
      simpa only [hP.isHermitian.eq, Matrix.mul_assoc] using
        hsub.conjTranspose_mul_mul_same P
    rw [Matrix.le_iff]
    have hPone : P * (1 : CMatrix a) * P = P := by
      rw [Matrix.mul_one, hPid]
    have hEq : (t : ℂ) • P - X = P * ((t : ℂ) • (1 : CMatrix a) - X) * P := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        hPone, hfix]
    rw [hEq]
    exact hpsd


namespace SubnormalizedState

/-- The inverse square root on the support factors across a Kronecker product
of two positive semidefinite matrices. -/
theorem psdInvSqrt_kronecker {M : CMatrix a} {N : CMatrix b}
    (hM : M.PosSemidef) (hN : N.PosSemidef) :
    psdInvSqrt (Matrix.kronecker M N) (hM.kronecker hN).isHermitian =
      Matrix.kronecker (psdInvSqrt M hM.isHermitian) (psdInvSqrt N hN.isHermitian) := by
  have hKpos : (Matrix.kronecker M N).PosSemidef := hM.kronecker hN
  have h1 : psdInvSqrt (Matrix.kronecker M N) hKpos.isHermitian =
      CFC.rpow (Matrix.kronecker M N) (-(1 : ℝ) / 2) := psdInvSqrt_eq_cfc_rpow hKpos
  have h2 : psdInvSqrt M hM.isHermitian = CFC.rpow M (-(1 : ℝ) / 2) :=
    psdInvSqrt_eq_cfc_rpow hM
  have h3 : psdInvSqrt N hN.isHermitian = CFC.rpow N (-(1 : ℝ) / 2) :=
    psdInvSqrt_eq_cfc_rpow hN
  have h4 : CFC.rpow (Matrix.kronecker M N) (-(1 : ℝ) / 2) =
      Matrix.kronecker (CFC.rpow M (-(1 : ℝ) / 2)) (CFC.rpow N (-(1 : ℝ) / 2)) :=
    cMatrix_rpow_kronecker_psd hM hN (-(1 : ℝ) / 2)
  calc psdInvSqrt (Matrix.kronecker M N) hKpos.isHermitian
      = CFC.rpow (Matrix.kronecker M N) (-(1 : ℝ) / 2) := h1
    _ = Matrix.kronecker (CFC.rpow M (-(1 : ℝ) / 2)) (CFC.rpow N (-(1 : ℝ) / 2)) := h4
    _ = Matrix.kronecker (psdInvSqrt M hM.isHermitian) (psdInvSqrt N hN.isHermitian) := by
        rw [← h2, ← h3]

/-- The inverse square root on the support factors across a Kronecker product
with the identity. -/
theorem psdInvSqrt_kronecker_one {M : CMatrix a} (hM : M.PosSemidef) :
    psdInvSqrt (Matrix.kronecker M (1 : CMatrix b))
        (hM.kronecker Matrix.PosSemidef.one).isHermitian =
      Matrix.kronecker (psdInvSqrt M hM.isHermitian) (1 : CMatrix b) := by
  rw [psdInvSqrt_kronecker hM Matrix.PosSemidef.one, psdInvSqrt_one]

/-- The Rényi-0 entropy `H_0(A)_ρ = log₂ rank(ρ_A)`, with the honest `⊥`
value on the zero state. -/
def H0 (ρ : SubnormalizedState a) : EReal :=
  if ρ.matrix = 0 then ⊥ else (QIT.log2 (ρ.matrix.rank : ℝ) : EReal)

/-- On a nonzero state, `H_0` is the base-two logarithm of the rank. -/
theorem H0_eq_log2_rank_of_ne_zero {ρ : SubnormalizedState a}
    (hρ : ρ.matrix ≠ 0) :
    ρ.H0 = (QIT.log2 (ρ.matrix.rank : ℝ) : EReal) := by
  simp [H0, hρ]

/-- The spectral support projector factors across a Kronecker product. -/
theorem supportProjector_kronecker {M : CMatrix a} {N : CMatrix b}
    (hM : M.PosSemidef) (hN : N.PosSemidef) :
    psdInvSqrt (Matrix.kronecker M N) (hM.kronecker hN).isHermitian *
        Matrix.kronecker M N *
      psdInvSqrt (Matrix.kronecker M N) (hM.kronecker hN).isHermitian =
      Matrix.kronecker
        (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian)
        (psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian) := by
  rw [psdInvSqrt_kronecker hM hN]
  simp only [Matrix.kronecker]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- Conjugation by the inverse square root of the left factor preserves the
Loewner order for a state supported by that left factor. -/
theorem leftSupportConj_order_iff {R : CMatrix (Prod a b)}
    {A : CMatrix a} {N : CMatrix b} (hR : R.PosSemidef) (hA : A.PosSemidef)
    (hLeft : Matrix.Supports R (Matrix.kronecker A (1 : CMatrix b))) (t : ℝ) :
    R ≤ (t : ℂ) • Matrix.kronecker A N ↔
      Matrix.kronecker (psdInvSqrt A hA.isHermitian) (1 : CMatrix b) * R *
        Matrix.kronecker (psdInvSqrt A hA.isHermitian) (1 : CMatrix b) ≤
      (t : ℂ) • Matrix.kronecker
        (psdInvSqrt A hA.isHermitian * A * psdInvSqrt A hA.isHermitian) N := by
  let K : CMatrix a := psdInvSqrt A hA.isHermitian
  let S : CMatrix a := psdSqrt A
  let P : CMatrix a := K * A * K
  let F : CMatrix (Prod a b) := Matrix.kronecker K (1 : CMatrix b)
  let L : CMatrix (Prod a b) := Matrix.kronecker S (1 : CMatrix b)
  let X : CMatrix (Prod a b) := F * R * F
  have hKS : K * S = P := by
    rw [show P = (hA.isHermitian.eigenvectorUnitary : CMatrix a) *
      Matrix.diagonal (fun i : a =>
        if 0 < hA.isHermitian.eigenvalues i then (1 : ℂ) else 0) *
      star (hA.isHermitian.eigenvectorUnitary : CMatrix a) from psdInvSqrt_support_eq hA]
    exact psdInvSqrt_mul_psdSqrt_eq_support hA
  have hSK : S * K = P := by
    rw [← psdInvSqrt_mul_psdSqrt hA]
    exact hKS
  have hprojLeft : psdInvSqrt (Matrix.kronecker A (1 : CMatrix b))
      (hA.kronecker Matrix.PosSemidef.one).isHermitian *
      Matrix.kronecker A (1 : CMatrix b) *
      psdInvSqrt (Matrix.kronecker A (1 : CMatrix b))
        (hA.kronecker Matrix.PosSemidef.one).isHermitian =
        Matrix.kronecker P (1 : CMatrix b) := by
    rw [supportProjector_kronecker hA Matrix.PosSemidef.one]
    simp [P, K, psdInvSqrt_one]
  simp only [Matrix.kronecker] at hprojLeft
  have hLeftFix : Matrix.kronecker P (1 : CMatrix b) * R *
      Matrix.kronecker P (1 : CMatrix b) = R := by
    have h := (supports_iff_supportProjector_sandwich hR
      (hA.kronecker Matrix.PosSemidef.one)).mp hLeft
    rwa [hprojLeft] at h
  have hPAP : P * A * P = A := by
    have hfix := supportProjector_fixes_of_supports hA hA (Matrix.Supports.refl A)
    calc P * A * P = (P * A) * P := by rw [Matrix.mul_assoc]
      _ = A * P := by rw [hfix.1]
      _ = A := hfix.2
  have hSPS : S * P * S = A := by
    calc S * P * S = (S * K) * A * (K * S) := by simp only [P]; noncomm_ring
      _ = P * A * P := by rw [hSK, hKS]
      _ = A := hPAP
  have hLF : L * F = Matrix.kronecker P (1 : CMatrix b) := by
    simp only [L, F, Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul]
    simp [hSK]
  have hFL : F * L = Matrix.kronecker P (1 : CMatrix b) := by
    simp only [F, L, Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul]
    simp [hKS]
  have hLXL : L * X * L = R := by
    calc L * X * L = (L * F) * R * (F * L) := by simp only [X]; noncomm_ring
      _ = Matrix.kronecker P (1 : CMatrix b) * R *
          Matrix.kronecker P (1 : CMatrix b) := by rw [hLF, hFL]
      _ = R := hLeftFix
  have hFRefF : F * Matrix.kronecker A N * F = Matrix.kronecker P N := by
    simp only [F, P, Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  have hLRefL : L * Matrix.kronecker P N * L = Matrix.kronecker A N := by
    simp only [L, Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rw [hSPS]
    simp
  have hFpos : F.PosSemidef :=
    (psdInvSqrt_posSemidef A hA.isHermitian).kronecker Matrix.PosSemidef.one
  have hLpos : L.PosSemidef := (psdSqrt_pos A).kronecker Matrix.PosSemidef.one
  constructor
  · intro h
    have hle : ((t : ℂ) • Matrix.kronecker A N - R).PosSemidef := Matrix.le_iff.mp h
    have hpsd : (F * ((t : ℂ) • Matrix.kronecker A N - R) * F).PosSemidef := by
      simpa only [hFpos.isHermitian.eq, Matrix.mul_assoc] using
        hle.conjTranspose_mul_mul_same F
    rw [Matrix.le_iff]
    have hEq : (t : ℂ) • Matrix.kronecker P N - X =
        F * ((t : ℂ) • Matrix.kronecker A N - R) * F := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hFRefF]
    rw [hEq]
    exact hpsd
  · intro h
    have hle : ((t : ℂ) • Matrix.kronecker P N - X).PosSemidef := Matrix.le_iff.mp h
    have hpsd : (L * ((t : ℂ) • Matrix.kronecker P N - X) * L).PosSemidef := by
      simpa only [hLpos.isHermitian.eq, Matrix.mul_assoc] using
        hle.conjTranspose_mul_mul_same L
    rw [Matrix.le_iff]
    have hEq : (t : ℂ) • Matrix.kronecker A N - R =
        L * ((t : ℂ) • Matrix.kronecker P N - X) * L := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        hLRefL, hLXL]
    rw [hEq]
    exact hpsd

/-- Multiplication by a positive real converts between the two normalized
forms of a Loewner bound. -/
theorem smul_order_iff_of_pos {X Y : CMatrix a} {r u : ℝ} (hr : 0 < r) :
    X ≤ ((r * u : ℝ) : ℂ) • Y ↔
      (((r⁻¹ : ℝ) : ℂ) • X) ≤ (u : ℂ) • Y := by
  constructor
  · intro h
    have h' := cMatrix_ofReal_smul_le_smul (le_of_lt (inv_pos.mpr hr)) h
    have hscalar : r⁻¹ * (r * u) = u := by field_simp
    simpa only [smul_smul, ← Complex.ofReal_mul, hscalar] using h'
  · intro h
    have h' := cMatrix_ofReal_smul_le_smul (le_of_lt hr) h
    simpa only [smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (ne_of_gt hr), Complex.ofReal_one, one_smul] using h'

/-- Support domination is preserved by filtering the left marginal and
rescaling by a nonzero scalar. -/
theorem supportFiltered_supports_iff {R : CMatrix (Prod a b)}
    {A : CMatrix a} {N : CMatrix b} (hR : R.PosSemidef)
    (hA : A.PosSemidef) (hN : N.PosSemidef)
    (hLeft : Matrix.Supports R (Matrix.kronecker A (1 : CMatrix b)))
    (z : ℂ) (hz : z ≠ 0) :
    Matrix.Supports R (Matrix.kronecker A N) ↔
      Matrix.Supports
        (z • (Matrix.kronecker (psdInvSqrt A hA.isHermitian) (1 : CMatrix b) * R *
          Matrix.kronecker (psdInvSqrt A hA.isHermitian) (1 : CMatrix b)))
        (Matrix.kronecker (1 : CMatrix a) N) := by
  let K : CMatrix a := psdInvSqrt A hA.isHermitian
  let S : CMatrix a := psdSqrt A
  let P : CMatrix a := K * A * K
  let Q : CMatrix b := psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian
  let F : CMatrix (Prod a b) := Matrix.kronecker K (1 : CMatrix b)
  let L : CMatrix (Prod a b) := Matrix.kronecker S (1 : CMatrix b)
  let G : CMatrix (Prod a b) := Matrix.kronecker P Q
  let T : CMatrix (Prod a b) := Matrix.kronecker (1 : CMatrix a) Q
  let X : CMatrix (Prod a b) := F * R * F
  have hKS : K * S = P := by
    rw [show P = (hA.isHermitian.eigenvectorUnitary : CMatrix a) *
      Matrix.diagonal (fun i : a =>
        if 0 < hA.isHermitian.eigenvalues i then (1 : ℂ) else 0) *
      star (hA.isHermitian.eigenvectorUnitary : CMatrix a) from psdInvSqrt_support_eq hA]
    exact psdInvSqrt_mul_psdSqrt_eq_support hA
  have hSK : S * K = P := by
    rw [← psdInvSqrt_mul_psdSqrt hA]
    exact hKS
  have hKP : K * P = K := psdInvSqrt_mul_support hA
  have hPK : P * K = K := support_mul_psdInvSqrt hA
  have hproj : psdInvSqrt (Matrix.kronecker A N) (hA.kronecker hN).isHermitian *
      Matrix.kronecker A N *
      psdInvSqrt (Matrix.kronecker A N) (hA.kronecker hN).isHermitian =
        Matrix.kronecker P Q := by
    simpa [P, Q] using supportProjector_kronecker hA hN
  have hprojLeft : psdInvSqrt (Matrix.kronecker A (1 : CMatrix b))
      (hA.kronecker Matrix.PosSemidef.one).isHermitian *
      Matrix.kronecker A (1 : CMatrix b) *
      psdInvSqrt (Matrix.kronecker A (1 : CMatrix b))
        (hA.kronecker Matrix.PosSemidef.one).isHermitian =
        Matrix.kronecker P (1 : CMatrix b) := by
    rw [supportProjector_kronecker hA Matrix.PosSemidef.one]
    simp [P, K, psdInvSqrt_one]
  have hprojRight : psdInvSqrt (Matrix.kronecker (1 : CMatrix a) N)
      (Matrix.PosSemidef.one.kronecker hN).isHermitian *
      Matrix.kronecker (1 : CMatrix a) N *
      psdInvSqrt (Matrix.kronecker (1 : CMatrix a) N)
        (Matrix.PosSemidef.one.kronecker hN).isHermitian =
        Matrix.kronecker (1 : CMatrix a) Q := by
    rw [supportProjector_kronecker Matrix.PosSemidef.one hN]
    simp [Q, psdInvSqrt_one]
  simp only [Matrix.kronecker] at hproj hprojLeft hprojRight
  have hLeftFix : Matrix.kronecker P (1 : CMatrix b) * R *
      Matrix.kronecker P (1 : CMatrix b) = R := by
    have h := (supports_iff_supportProjector_sandwich hR
      (hA.kronecker Matrix.PosSemidef.one)).mp hLeft
    rwa [hprojLeft] at h
  have hFpos : F.PosSemidef :=
    (psdInvSqrt_posSemidef A hA.isHermitian).kronecker Matrix.PosSemidef.one
  have hXpos : X.PosSemidef := by
    simpa only [X, hFpos.isHermitian.eq, Matrix.mul_assoc] using
      hR.conjTranspose_mul_mul_same F
  have hscalar : Matrix.Supports (z • X) (Matrix.kronecker (1 : CMatrix a) N) ↔
      Matrix.Supports X (Matrix.kronecker (1 : CMatrix a) N) := by
    constructor
    · intro h v hv
      have hzero := h v hv
      rw [Matrix.smul_mulVec] at hzero
      exact (smul_eq_zero.mp hzero).resolve_left hz
    · intro h
      exact Matrix.Supports.smul_left z h
  have hTF : T * F = F * G := by
    simp only [T, F, G, Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp [hKP]
  have hFT : F * T = G * F := by
    simp only [T, F, G, Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp [hPK]
  have hLTF : L * T * F = G := by
    simp only [L, T, F, G, Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp [hSK]
  have hFTL : F * T * L = G := by
    simp only [F, T, L, G, Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp [hKS]
  have hLF : L * F = Matrix.kronecker P (1 : CMatrix b) := by
    simp only [L, F, Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul]
    simp [hSK]
  have hFL : F * L = Matrix.kronecker P (1 : CMatrix b) := by
    simp only [F, L, Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul]
    simp [hKS]
  constructor
  · intro hSupp
    have hRfix : G * R * G = R := by
      have h := (supports_iff_supportProjector_sandwich hR (hA.kronecker hN)).mp hSupp
      rwa [hproj] at h
    rw [hscalar]
    apply (supports_iff_supportProjector_sandwich hXpos
      (Matrix.PosSemidef.one.kronecker hN)).mpr
    rw [hprojRight]
    calc T * X * T = (T * F) * R * (F * T) := by simp only [X, Matrix.mul_assoc]
      _ = (F * G) * R * (G * F) := by rw [hTF, hFT]
      _ = F * (G * R * G) * F := by noncomm_ring
      _ = F * R * F := by rw [hRfix]
      _ = X := rfl
  · intro hSupp
    have hXfix : T * X * T = X := by
      have h := (supports_iff_supportProjector_sandwich hXpos
        (Matrix.PosSemidef.one.kronecker hN)).mp (hscalar.mp hSupp)
      rwa [hprojRight] at h
    apply (supports_iff_supportProjector_sandwich hR (hA.kronecker hN)).mpr
    rw [hproj]
    calc G * R * G = (L * T * F) * R * (F * T * L) := by rw [hLTF, hFTL]
      _ = L * (T * X * T) * L := by simp only [X]; noncomm_ring
      _ = L * X * L := by rw [hXfix]
      _ = (L * F) * R * (F * L) := by simp only [X]; noncomm_ring
      _ = Matrix.kronecker P (1 : CMatrix b) * R *
          Matrix.kronecker P (1 : CMatrix b) := by rw [hLF, hFL]
      _ = R := hLeftFix

/-- The support-filtered normalized conditional state `ρ_{B|A}` used in the
`H_0 − H_min` form of the max-information. -/
def supportFilteredConditionalState (ρ : SubnormalizedState (Prod a b))
    (hρA : ρ.marginalA.matrix ≠ 0) : State (Prod a b) where
  matrix := ((ρ.marginalA.matrix.rank : ℝ)⁻¹ : ℂ) •
    (Matrix.kronecker (psdInvSqrt ρ.marginalA.matrix ρ.marginalA.pos.isHermitian)
        (1 : CMatrix b) * ρ.matrix *
      Matrix.kronecker (psdInvSqrt ρ.marginalA.matrix ρ.marginalA.pos.isHermitian)
        (1 : CMatrix b))
  pos := by
    have hKpos :
        (Matrix.kronecker (psdInvSqrt ρ.marginalA.matrix ρ.marginalA.pos.isHermitian)
          (1 : CMatrix b)).PosSemidef :=
      (psdInvSqrt_posSemidef ρ.marginalA.matrix ρ.marginalA.pos.isHermitian).kronecker
        Matrix.PosSemidef.one
    have hpsd :
        (Matrix.kronecker (psdInvSqrt ρ.marginalA.matrix ρ.marginalA.pos.isHermitian)
            (1 : CMatrix b) * ρ.matrix *
          Matrix.kronecker (psdInvSqrt ρ.marginalA.matrix ρ.marginalA.pos.isHermitian)
            (1 : CMatrix b)).PosSemidef := by
      simpa only [hKpos.isHermitian.eq, Matrix.mul_assoc] using
        ρ.pos.conjTranspose_mul_mul_same (Matrix.kronecker
          (psdInvSqrt ρ.marginalA.matrix ρ.marginalA.pos.isHermitian) (1 : CMatrix b))
    exact hpsd.smul (by positivity)
  trace_eq_one := by
    have hpt : partialTraceB (a := a) (b := b)
        (Matrix.kronecker (psdInvSqrt ρ.marginalA.matrix ρ.marginalA.pos.isHermitian)
            (1 : CMatrix b) * ρ.matrix *
          Matrix.kronecker (psdInvSqrt ρ.marginalA.matrix ρ.marginalA.pos.isHermitian)
            (1 : CMatrix b)) =
        psdInvSqrt ρ.marginalA.matrix ρ.marginalA.pos.isHermitian *
          ρ.marginalA.matrix *
          psdInvSqrt ρ.marginalA.matrix ρ.marginalA.pos.isHermitian := by
      rw [Matrix.mul_assoc, partialTraceB_leftKroneckerOne_mul,
        partialTraceB_mul_leftKroneckerOne, ← Matrix.mul_assoc]
      rfl
    have htrK :
        (Matrix.kronecker (psdInvSqrt ρ.marginalA.matrix ρ.marginalA.pos.isHermitian)
            (1 : CMatrix b) * ρ.matrix *
          Matrix.kronecker (psdInvSqrt ρ.marginalA.matrix ρ.marginalA.pos.isHermitian)
            (1 : CMatrix b)).trace = ((ρ.marginalA.matrix.rank : ℝ) : ℂ) := by
      have h := congrArg Matrix.trace hpt
      rw [partialTraceB_trace] at h
      rw [h]
      have hre := psdInvSqrt_support_trace_re_eq_rank ρ.marginalA.matrix ρ.marginalA.pos
      rw [← Matrix.rank_eq_card_psdSupportIndex ρ.marginalA.matrix ρ.marginalA.pos] at hre
      have him := (Matrix.PosSemidef.trace_nonneg
        (psdInvSqrt_support_posSemidef ρ.marginalA.pos)).2.symm
      apply Complex.ext
      · simpa using hre
      · simpa using him
    rw [Matrix.trace_smul, htrK, smul_eq_mul]
    have hcard : 0 < Fintype.card (psdSupportIndex ρ.marginalA.matrix ρ.marginalA.pos) :=
      Fintype.card_pos_iff.mpr
        (psdSupportIndex_nonempty_of_ne_zero ρ.marginalA.pos hρA)
    have hrankne : ρ.marginalA.matrix.rank ≠ 0 := by
      rw [Matrix.rank_eq_card_psdSupportIndex ρ.marginalA.matrix ρ.marginalA.pos]
      exact Nat.ne_of_gt hcard
    have hrankC : ((ρ.marginalA.matrix.rank : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.cast_ne_zero.mpr hrankne :
        ((ρ.marginalA.matrix.rank : ℝ)) ≠ 0)
    field_simp

/-- Every bipartite subnormalized state is supported by its left marginal
tensor the identity. -/
theorem supports_marginalA_kronecker_one (ρ : SubnormalizedState (Prod a b)) :
    Matrix.Supports ρ.matrix
      (Matrix.kronecker ρ.marginalA.matrix (1 : CMatrix b)) := by
  have hprod : Matrix.Supports (ρ.marginalA.prod ρ.marginalB).matrix
      (Matrix.kronecker ρ.marginalA.matrix (1 : CMatrix b)) := by
    intro v hv
    have hfactor : (ρ.marginalA.prod ρ.marginalB).matrix =
        Matrix.kronecker (1 : CMatrix a) ρ.marginalB.matrix *
          Matrix.kronecker ρ.marginalA.matrix (1 : CMatrix b) := by
      change Matrix.kronecker ρ.marginalA.matrix ρ.marginalB.matrix = _
      simp only [Matrix.kronecker]
      rw [← Matrix.mul_kronecker_mul]
      simp
    calc
      Matrix.mulVec (ρ.marginalA.prod ρ.marginalB).matrix v =
          Matrix.mulVec (Matrix.kronecker (1 : CMatrix a) ρ.marginalB.matrix *
            Matrix.kronecker ρ.marginalA.matrix (1 : CMatrix b)) v := by rw [hfactor]
      _ = Matrix.mulVec (Matrix.kronecker (1 : CMatrix a) ρ.marginalB.matrix)
          (Matrix.mulVec (Matrix.kronecker ρ.marginalA.matrix (1 : CMatrix b)) v) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by
        rw [hv]
        simp
  exact (bipartiteSupport_center_support ρ).trans hprod

/-- The original and support-filtered states have corresponding support
conditions for the same local reference operator. -/
theorem supports_marginalA_prod_iff_supportFilteredConditionalState
    (ρ : SubnormalizedState (Prod a b)) (σ : State b)
    (hρA : ρ.marginalA.matrix ≠ 0) :
    Matrix.Supports ρ.matrix (ρ.marginalA.prod σ.toSubnormalized).matrix ↔
      Matrix.Supports (ρ.supportFilteredConditionalState hρA).matrix
        (Matrix.kronecker (1 : CMatrix a) σ.matrix) := by
  have hcard : 0 < Fintype.card (psdSupportIndex ρ.marginalA.matrix ρ.marginalA.pos) :=
    Fintype.card_pos_iff.mpr
      (psdSupportIndex_nonempty_of_ne_zero ρ.marginalA.pos hρA)
  have hrankNat : 0 < ρ.marginalA.matrix.rank := by
    rw [Matrix.rank_eq_card_psdSupportIndex ρ.marginalA.matrix ρ.marginalA.pos]
    exact hcard
  have hrank : 0 < (ρ.marginalA.matrix.rank : ℝ) := by
    exact_mod_cast hrankNat
  have hz : (((ρ.marginalA.matrix.rank : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (ne_of_gt hrank)
  have hLeft : Matrix.Supports ρ.matrix
      (Matrix.kronecker ρ.marginalA.matrix (1 : CMatrix b)) :=
    supports_marginalA_kronecker_one ρ
  simpa [supportFilteredConditionalState, SubnormalizedState.prod, State.prod] using
    (supportFiltered_supports_iff ρ.pos ρ.marginalA.pos σ.pos hLeft
      (((ρ.marginalA.matrix.rank : ℝ)⁻¹ : ℝ) : ℂ) hz)

/-- The conditional-min and max-relative order constraints have exactly
translated feasible exponents for the support-filtered state. -/
theorem conditionalMinEntropyFeasible_iff_maxRelativeEntropyFeasible
    (ρ : SubnormalizedState (Prod a b)) (σ : State b)
    (hρA : ρ.marginalA.matrix ≠ 0) (mu : ℝ) :
    State.ConditionalMinEntropyFeasible (a := a)
      (ρ.supportFilteredConditionalState hρA) σ mu ↔
    ρ.maxRelativeEntropyFeasible (ρ.marginalA.prod σ.toSubnormalized).matrix
      (QIT.log2 (ρ.marginalA.matrix.rank : ℝ) - mu) := by
  let K : CMatrix a := psdInvSqrt ρ.marginalA.matrix ρ.marginalA.pos.isHermitian
  let P : CMatrix a := K * ρ.marginalA.matrix * K
  let F : CMatrix (Prod a b) := Matrix.kronecker K (1 : CMatrix b)
  let X : CMatrix (Prod a b) := F * ρ.matrix * F
  let Y : CMatrix (Prod a b) := Matrix.kronecker (1 : CMatrix a) σ.matrix
  let r : ℝ := (ρ.marginalA.matrix.rank : ℝ)
  have hcard : 0 < Fintype.card (psdSupportIndex ρ.marginalA.matrix ρ.marginalA.pos) :=
    Fintype.card_pos_iff.mpr
      (psdSupportIndex_nonempty_of_ne_zero ρ.marginalA.pos hρA)
  have hrankNat : 0 < ρ.marginalA.matrix.rank := by
    rw [Matrix.rank_eq_card_psdSupportIndex ρ.marginalA.matrix ρ.marginalA.pos]
    exact hcard
  have hr : 0 < r := by
    dsimp [r]
    exact_mod_cast hrankNat
  have hrpow : Real.rpow 2 (QIT.log2 r - mu) = r * Real.rpow 2 (-mu) := by
    rw [sub_eq_add_neg]
    change (2 : ℝ) ^ (QIT.log2 r + -mu) = r * (2 : ℝ) ^ (-mu)
    have hlog : (2 : ℝ) ^ QIT.log2 r = r := QIT.rpow_two_log2_pos hr
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), hlog]
  by_cases hSupp : Matrix.Supports ρ.matrix (ρ.marginalA.prod σ.toSubnormalized).matrix
  · have hconj := leftSupportConj_order_iff (N := σ.matrix) ρ.pos ρ.marginalA.pos
      (supports_marginalA_kronecker_one ρ)
      (Real.rpow 2 (QIT.log2 r - mu))
    have hKP : K * P = K := psdInvSqrt_mul_support ρ.marginalA.pos
    have hPK : P * K = K := support_mul_psdInvSqrt ρ.marginalA.pos
    have hPF : Matrix.kronecker P (1 : CMatrix b) * F = F := by
      simp only [F, Matrix.kronecker]
      rw [← Matrix.mul_kronecker_mul]
      simp [hPK]
    have hFP : F * Matrix.kronecker P (1 : CMatrix b) = F := by
      simp only [F, Matrix.kronecker]
      rw [← Matrix.mul_kronecker_mul]
      simp [hKP]
    have hfix : Matrix.kronecker P (1 : CMatrix b) * X *
        Matrix.kronecker P (1 : CMatrix b) = X := by
      calc Matrix.kronecker P (1 : CMatrix b) * X *
          Matrix.kronecker P (1 : CMatrix b) =
          (Matrix.kronecker P (1 : CMatrix b) * F) * ρ.matrix *
            (F * Matrix.kronecker P (1 : CMatrix b)) := by
              simp only [X]; noncomm_ring
        _ = F * ρ.matrix * F := by rw [hPF, hFP]
        _ = X := rfl
    have hred := order_support_reduction (A := X)
      (psdInvSqrt_support_posSemidef ρ.marginalA.pos) σ.pos
      (psdInvSqrt_support_le_one ρ.marginalA.pos)
      (psdInvSqrt_support_idempotent ρ.marginalA.pos) hfix
      (Real.rpow 2 (QIT.log2 r - mu))
      (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
    have hred' : X ≤ (Real.rpow 2 (QIT.log2 r - mu) : ℂ) • Matrix.kronecker P σ.matrix ↔
        X ≤ (Real.rpow 2 (QIT.log2 r - mu) : ℂ) • Y := by
      rw [show (Real.rpow 2 (QIT.log2 r - mu) : ℂ) • Matrix.kronecker P σ.matrix =
          Real.rpow 2 (QIT.log2 r - mu) • Matrix.kronecker P σ.matrix from
        (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm,
        show (Real.rpow 2 (QIT.log2 r - mu) : ℂ) • Y =
          Real.rpow 2 (QIT.log2 r - mu) • Y from
        (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm]
      exact hred
    have hscale := smul_order_iff_of_pos (X := X) (Y := Y)
      (r := r) (u := Real.rpow 2 (-mu)) hr
    rw [hrpow] at hconj hred'
    simp only [State.ConditionalMinEntropyFeasible, State.identityTensorStateMatrix,
      SubnormalizedState.maxRelativeEntropyFeasible,
      SubnormalizedState.supportFilteredConditionalState,
      SubnormalizedState.prod, ← Complex.ofReal_inv]
    change (((r⁻¹ : ℝ) : ℂ) • X) ≤ (Real.rpow 2 (-mu) : ℂ) • Y ↔
      ρ.matrix ≤ (Real.rpow 2 (QIT.log2 r - mu) : ℂ) •
        Matrix.kronecker ρ.marginalA.matrix σ.matrix
    rw [hrpow]
    exact hscale.symm.trans (hred'.symm.trans hconj.symm)
  · have hmax : ¬ ρ.maxRelativeEntropyFeasible
        (ρ.marginalA.prod σ.toSubnormalized).matrix (QIT.log2 r - mu) := by
      intro hf
      exact hSupp (Matrix.Supports.of_le_smul ρ.pos
        (ρ.marginalA.prod σ.toSubnormalized).pos
        (Real.rpow_pos_of_pos (by norm_num) _) hf)
    have hcond : ¬ State.ConditionalMinEntropyFeasible (a := a)
        (ρ.supportFilteredConditionalState hρA) σ mu := by
      intro hf
      have hBAref : Matrix.Supports (ρ.supportFilteredConditionalState hρA).matrix
          (Matrix.kronecker (1 : CMatrix a) σ.matrix) :=
        Matrix.Supports.of_le_smul (ρ.supportFilteredConditionalState hρA).pos
          (Matrix.PosSemidef.one.kronecker σ.pos)
          (Real.rpow_pos_of_pos (by norm_num) _) hf
      exact hSupp ((ρ.supports_marginalA_prod_iff_supportFilteredConditionalState
        σ hρA).mpr hBAref)
    exact iff_of_false hcond hmax

/-- Conjugating a Loewner order by the inverse square root on the support is
an equivalence, for a supported left-hand side. -/
theorem maxRelativeEntropyFeasible_iff_conj {M N : CMatrix a}
    (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hSupp : Matrix.Supports M N) (lam : ℝ) :
    M ≤ (Real.rpow 2 lam : ℂ) • N ↔
      psdInvSqrt N hN.isHermitian * M * psdInvSqrt N hN.isHermitian ≤
        (Real.rpow 2 lam : ℂ) •
          (psdInvSqrt N hN.isHermitian * N * psdInvSqrt N hN.isHermitian) := by
  let K : CMatrix a := psdInvSqrt N hN.isHermitian
  let S : CMatrix a := psdSqrt N
  let P : CMatrix a := K * N * K
  have hKherm : K.IsHermitian := psdInvSqrt_isHermitian N hN.isHermitian
  have hSherm : S.IsHermitian := psdSqrt_isHermitian N
  have hP : P = (hN.isHermitian.eigenvectorUnitary : CMatrix a) *
      Matrix.diagonal (fun i : a =>
        if 0 < hN.isHermitian.eigenvalues i then (1 : ℂ) else 0) *
      star (hN.isHermitian.eigenvectorUnitary : CMatrix a) :=
    psdInvSqrt_support_eq hN
  have hKS : K * S = P := by
    rw [hP]
    exact psdInvSqrt_mul_psdSqrt_eq_support hN
  have hSK : S * K = P := by
    rw [← psdInvSqrt_mul_psdSqrt hN]
    exact hKS
  have hfix := supportProjector_fixes_of_supports hM hN hSupp
  have hPM : P * M = M := hfix.1
  have hMP : M * P = M := hfix.2
  have hPNP : P * N * P = N := by
    have h1 := (supportProjector_fixes_of_supports hN hN (Matrix.Supports.refl N)).1
    have h2 := (supportProjector_fixes_of_supports hN hN (Matrix.Supports.refl N)).2
    calc P * N * P = (P * N) * P := by rw [Matrix.mul_assoc]
      _ = N * P := by rw [h1]
      _ = N := h2
  have hS1 : S * (K * M * K) * S = M := by
    calc S * (K * M * K) * S = (S * K) * M * (K * S) := by noncomm_ring
      _ = P * M * P := by rw [hSK, hKS]
      _ = (P * M) * P := by rw [Matrix.mul_assoc]
      _ = M * P := by rw [hPM]
      _ = M := hMP
  have hS2 : S * (K * N * K) * S = N := by
    calc S * (K * N * K) * S = (S * K) * N * (K * S) := by noncomm_ring
      _ = P * N * P := by rw [hSK, hKS]
      _ = N := hPNP
  constructor
  · intro h
    have hle : ((Real.rpow 2 lam : ℂ) • N - M).PosSemidef := Matrix.le_iff.mp h
    have hpsd : (K * ((Real.rpow 2 lam : ℂ) • N - M) * K).PosSemidef := by
      simpa only [hKherm.eq, Matrix.mul_assoc] using hle.conjTranspose_mul_mul_same K
    rw [Matrix.le_iff]
    have hEq : (Real.rpow 2 lam : ℂ) • (K * N * K) - K * M * K =
        K * ((Real.rpow 2 lam : ℂ) • N - M) * K := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hEq]
    exact hpsd
  · intro h
    have hle : ((Real.rpow 2 lam : ℂ) • (K * N * K) - K * M * K).PosSemidef :=
      Matrix.le_iff.mp h
    have hpsd : (S * ((Real.rpow 2 lam : ℂ) • (K * N * K) - K * M * K) * S).PosSemidef := by
      simpa only [hSherm.eq, Matrix.mul_assoc] using hle.conjTranspose_mul_mul_same S
    rw [Matrix.le_iff]
    have hEq : (Real.rpow 2 lam : ℂ) • N - M =
        S * ((Real.rpow 2 lam : ℂ) • (K * N * K) - K * M * K) * S := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        hS1, hS2]
    rw [hEq]
    exact hpsd

/-- Infimum characterization of the max-relative entropy. -/
theorem le_maxRelativeEntropyE (ρ : SubnormalizedState a) (σ : CMatrix a)
    (v : EReal)
    (h : ∀ lam : ℝ, ρ.maxRelativeEntropyFeasible σ lam → v ≤ (lam : EReal)) :
    v ≤ ρ.maxRelativeEntropyE σ := by
  rw [maxRelativeEntropyE_eq_sInf]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨lam, rfl⟩
  by_cases hf : ρ.maxRelativeEntropyFeasible σ lam
  · simpa [hf] using h lam hf
  · simp [hf]

/-- Feasibility of the max-relative order constraint is a spectral-norm bound
after generalized-inverse conjugation. -/
theorem maxRelativeEntropyFeasible_iff_norm (ρ : SubnormalizedState a)
    {σ : CMatrix a} (hσ : σ.PosSemidef) (hSupp : Matrix.Supports ρ.matrix σ)
    (lam : ℝ) :
    ρ.maxRelativeEntropyFeasible σ lam ↔
      ‖psdInvSqrt σ hσ.isHermitian * ρ.matrix * psdInvSqrt σ hσ.isHermitian‖ ≤
        Real.rpow 2 lam := by
  let K : CMatrix a := psdInvSqrt σ hσ.isHermitian
  let P : CMatrix a := K * σ * K
  let X : CMatrix a := K * ρ.matrix * K
  have hKP : K * P = K := psdInvSqrt_mul_support hσ
  have hPK : P * K = K := support_mul_psdInvSqrt hσ
  have hfix : P * X * P = X := by
    calc P * X * P = (P * K) * ρ.matrix * (K * P) := by simp only [X]; noncomm_ring
      _ = K * ρ.matrix * K := by rw [hPK, hKP]
      _ = X := rfl
  have hKpos : K.PosSemidef := psdInvSqrt_posSemidef σ hσ.isHermitian
  have hXpos : X.PosSemidef := by
    simpa only [X, hKpos.isHermitian.eq, Matrix.mul_assoc] using
      ρ.pos.conjTranspose_mul_mul_same K
  have ht : 0 ≤ Real.rpow 2 lam := le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  have hred : X ≤ (Real.rpow 2 lam : ℂ) • P ↔
      X ≤ (Real.rpow 2 lam : ℂ) • (1 : CMatrix a) :=
    order_supportProjector_iff (psdInvSqrt_support_posSemidef hσ)
      (psdInvSqrt_support_le_one hσ) (psdInvSqrt_support_idempotent hσ) hfix _ ht
  have hnorm : ‖X‖ ≤ Real.rpow 2 lam ↔ X ≤ (Real.rpow 2 lam : ℂ) • (1 : CMatrix a) := by
    have hnorm0 := CStarAlgebra.norm_le_iff_le_algebraMap X ht hXpos.nonneg
    rw [Algebra.algebraMap_eq_smul_one] at hnorm0
    have hscalar := RCLike.real_smul_eq_coe_smul (K := ℂ)
      (Real.rpow 2 lam) (1 : CMatrix a)
    rw [hscalar] at hnorm0
    exact hnorm0
  change ρ.matrix ≤ (Real.rpow 2 lam : ℂ) • σ ↔ _
  rw [maxRelativeEntropyFeasible_iff_conj ρ.pos hσ hSupp]
  exact hred.trans hnorm.symm

/-- Generalized-inverse spectral-norm form of the max-relative entropy on the
support of the reference. -/
theorem maxRelativeEntropyE_eq_log2_opNorm (ρ : SubnormalizedState a)
    {σ : CMatrix a} (hσ : σ.PosSemidef) (hSupp : Matrix.Supports ρ.matrix σ)
    (hρ : ρ.matrix ≠ 0) :
    ρ.maxRelativeEntropyE σ =
      (QIT.log2 ‖psdInvSqrt σ hσ.isHermitian * ρ.matrix *
        psdInvSqrt σ hσ.isHermitian‖ : EReal) := by
  let K : CMatrix a := psdInvSqrt σ hσ.isHermitian
  let S : CMatrix a := psdSqrt σ
  let P : CMatrix a := K * σ * K
  let X : CMatrix a := K * ρ.matrix * K
  have hKS : K * S = P := by
    rw [show P = (hσ.isHermitian.eigenvectorUnitary : CMatrix a) *
      Matrix.diagonal (fun i : a =>
        if 0 < hσ.isHermitian.eigenvalues i then (1 : ℂ) else 0) *
      star (hσ.isHermitian.eigenvectorUnitary : CMatrix a) from psdInvSqrt_support_eq hσ]
    exact psdInvSqrt_mul_psdSqrt_eq_support hσ
  have hSK : S * K = P := by
    rw [← psdInvSqrt_mul_psdSqrt hσ]
    exact hKS
  have hrec : S * X * S = ρ.matrix := by
    have hfix := supportProjector_fixes_of_supports ρ.pos hσ hSupp
    calc S * X * S = (S * K) * ρ.matrix * (K * S) := by simp only [X]; noncomm_ring
      _ = P * ρ.matrix * P := by rw [hSK, hKS]
      _ = (P * ρ.matrix) * P := by rw [Matrix.mul_assoc]
      _ = ρ.matrix * P := by rw [hfix.1]
      _ = ρ.matrix := hfix.2
  have hXne : X ≠ 0 := by
    intro hzero
    apply hρ
    rw [← hrec, hzero]
    simp
  have hnormpos : 0 < ‖X‖ := norm_pos_iff.mpr hXne
  have hlog : (2 : ℝ) ^ QIT.log2 ‖X‖ = ‖X‖ := QIT.rpow_two_log2_pos hnormpos
  change ρ.maxRelativeEntropyE σ = (QIT.log2 ‖X‖ : EReal)
  apply le_antisymm
  · apply maxRelativeEntropyE_le_candidate ρ σ (QIT.log2 ‖X‖)
    apply (maxRelativeEntropyFeasible_iff_norm ρ hσ hSupp _).mpr
    exact le_of_eq hlog.symm
  · refine le_maxRelativeEntropyE ρ σ _ ?_
    intro lam hlam
    have hnormle := (maxRelativeEntropyFeasible_iff_norm ρ hσ hSupp lam).mp hlam
    have hrpow : (2 : ℝ) ^ QIT.log2 ‖X‖ ≤ (2 : ℝ) ^ lam := by
      rw [hlog]
      exact hnormle
    exact EReal.coe_le_coe_iff.mpr ((Real.rpow_le_rpow_left_iff one_lt_two).mp hrpow)

/-- An unsupported reference has top max-relative entropy. -/
theorem maxRelativeEntropyE_eq_top_of_not_supports
    (ρ : SubnormalizedState a) (σ : CMatrix a) (hσ : σ.PosSemidef)
    (h : ¬ Matrix.Supports ρ.matrix σ) :
    ρ.maxRelativeEntropyE σ = ⊤ := by
  refine le_antisymm le_top ?_
  rw [maxRelativeEntropyE_eq_sInf]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨lam, rfl⟩
  by_cases hf : ρ.maxRelativeEntropyFeasible σ lam
  · exact absurd (Matrix.Supports.of_le_smul ρ.pos hσ
      (Real.rpow_pos_of_pos (by norm_num) lam) hf) h
  · simp [hf]

/-- The max-relative entropy does not increase under trace-nonincreasing CP
maps.  The proof pushes each feasible order scale forward and takes the
infimum; no optimizer is assumed to exist. -/
theorem maxRelativeEntropyE_applyTraceNonincreasingCP_le
    (ρ : SubnormalizedState a) (Φ : MatrixMap a b)
    (hΦ : MatrixMap.TraceNonincreasingCP Φ) (σ : CMatrix a) (_hσ : σ.PosSemidef) :
    (ρ.applyTraceNonincreasingCP Φ hΦ).maxRelativeEntropyE (Φ σ) ≤
      ρ.maxRelativeEntropyE σ := by
  refine le_maxRelativeEntropyE ρ σ _ ?_
  intro lam hlam
  have hle : Φ ρ.matrix ≤ (Real.rpow 2 lam : ℂ) • Φ σ := by
    have h := hΦ.completelyPositive.mapsOrder (X := ρ.matrix)
      (Y := (Real.rpow 2 lam : ℂ) • σ) hlam
    simpa [map_smul] using h
  exact maxRelativeEntropyE_le_candidate (ρ.applyTraceNonincreasingCP Φ hΦ) (Φ σ) lam hle

/-- Apply a CPTP channel to a subnormalized state. -/
def applyChannel (ρ : SubnormalizedState a) (Φ : Channel a b) : SubnormalizedState b :=
  ρ.applyTraceNonincreasingCP Φ.map Φ.traceNonincreasingCP_map

@[simp]
theorem applyChannel_matrix (ρ : SubnormalizedState a) (Φ : Channel a b) :
    (ρ.applyChannel Φ).matrix = Φ.map ρ.matrix := rfl

/-- A channel on the right subsystem preserves the left marginal. -/
theorem marginalA_applyChannel_id_prod
    (ρ : SubnormalizedState (Prod a b)) (D : Channel b c) :
    (ρ.applyChannel ((Channel.idChannel a).prod D)).marginalA = ρ.marginalA := by
  apply SubnormalizedState.ext
  change partialTraceB (a := a) (b := c)
      (MatrixMap.kron (Channel.idChannel a).map D.map ρ.matrix) =
    partialTraceB (a := a) (b := b) ρ.matrix
  ext i i'
  simp only [partialTraceB]
  let S : CMatrix b := fun j j' => ρ.matrix (i, j) (i', j')
  have htrace : (D.map S).trace = S.trace := D.tracePreserving S
  calc
    ∑ j : c, MatrixMap.kron (Channel.idChannel a).map D.map ρ.matrix (i, j) (i', j) =
        ∑ j : c, D.map S j j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simpa [S] using
            (MatrixMap.kron_idChannel_left_apply_slice (a := a)
              (Φ := D.map) (X := ρ.matrix) (ad := (i, j)) (ad' := (i', j)))
    _ = S.trace := htrace
    _ = ∑ j : b, ρ.matrix (i, j) (i', j) := rfl

/-- Infimum characterization of the max-information. -/
theorem le_maxInformationE (ρ : SubnormalizedState (Prod a b)) [Nonempty b]
    (v : EReal)
    (h : ∀ σ : State b, v ≤ ρ.maxInformationCandidateE σ) :
    v ≤ ρ.maxInformationE := by
  rw [maxInformationE_eq_sInf]
  refine le_csInf (maxInformationValueSet_nonempty ρ) ?_
  rintro _ ⟨σ, rfl⟩
  exact h σ

/-- A channel on the second subsystem does not increase the
max-information. -/
theorem maxInformationE_applyChannel_id_prod_le
    (ρ : SubnormalizedState (Prod a b)) (D : Channel b c) [Nonempty b] :
    (ρ.applyChannel ((Channel.idChannel a).prod D)).maxInformationE ≤
      ρ.maxInformationE := by
  let Φ : MatrixMap (Prod a b) (Prod a c) :=
    MatrixMap.kron (Channel.idChannel a).map D.map
  have hΦ : MatrixMap.TraceNonincreasingCP Φ :=
    MatrixMap.traceNonincreasingCP_id_kron (a := a) (Φ := D.map)
      D.traceNonincreasingCP_map
  refine le_maxInformationE ρ _ ?_
  intro σ
  have hmarg := marginalA_applyChannel_id_prod ρ D
  have hid : (Channel.idChannel a).map ρ.marginalA.matrix = ρ.marginalA.matrix := by
    simp [Channel.idChannel, MatrixMap.ofKraus]
  have href : Φ ((ρ.marginalA.prod σ.toSubnormalized).matrix) =
      ((ρ.applyChannel ((Channel.idChannel a).prod D)).marginalA.prod
        (D.applyState σ).toSubnormalized).matrix := by
    simp only [Φ, SubnormalizedState.prod]
    rw [hmarg]
    rw [MatrixMap.kron_apply_kronecker, hid]
    rfl
  have hdpi := ρ.maxRelativeEntropyE_applyTraceNonincreasingCP_le Φ hΦ
    ((ρ.marginalA.prod σ.toSubnormalized).matrix)
    (ρ.marginalA.prod σ.toSubnormalized).pos
  rw [href] at hdpi
  have hcand :
      (ρ.applyChannel ((Channel.idChannel a).prod D)).maxInformationCandidateE
          (D.applyState σ) ≤ ρ.maxInformationCandidateE σ := by
    simpa [SubnormalizedState.maxInformationCandidateE, applyChannel, Φ, Channel.prod]
      using hdpi
  exact (maxInformationE_le_candidate _ (D.applyState σ)).trans hcand

/-- A channel on the left subsystem sends the left marginal to the channel
applied to the left marginal. -/
theorem marginalA_applyChannel_prod_id
    (ρ : SubnormalizedState (Prod a b)) (D : Channel a c) :
    (ρ.applyChannel (D.prod (Channel.idChannel b))).marginalA.matrix =
      D.map ρ.marginalA.matrix := by
  change partialTraceB (a := c) (b := b)
      (MatrixMap.kron D.map (Channel.idChannel b).map ρ.matrix) =
    D.map (partialTraceB (a := a) (b := b) ρ.matrix)
  ext i i'
  simp only [partialTraceB]
  let S : b → CMatrix a := fun j => fun x x' => ρ.matrix (x, j) (x', j)
  have hsum :
      (fun x x' => ∑ j : b, ρ.matrix (x, j) (x', j)) =
        ∑ j : b, S j := by
    ext x x'
    simp only [Matrix.sum_apply]
    rfl
  change (∑ j : b,
      MatrixMap.kron D.map (Channel.idChannel b).map ρ.matrix (i, j) (i', j)) =
    D.map (fun x x' => ∑ j : b, ρ.matrix (x, j) (x', j)) i i'
  rw [hsum, map_sum]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [S] using
    (MatrixMap.kron_idChannel_apply_slice (a := a) (b := c) (r := b)
      (Φ := D.map) (X := ρ.matrix) (br := (i, j)) (br' := (i', j)))

/-- Applying a composed channel is applying the two channels in sequence. -/
theorem applyChannel_comp (ρ : SubnormalizedState a) (Ψ : Channel b c) (Φ : Channel a b) :
    ρ.applyChannel (Ψ.comp Φ) = (ρ.applyChannel Φ).applyChannel Ψ := by
  apply SubnormalizedState.ext
  rfl

/-- A product of channels on the two subsystems does not increase the
max-information. -/
theorem maxInformationE_applyChannel_prod_le
    (ρ : SubnormalizedState (Prod a b)) (DA : Channel a c) (DB : Channel b d)
    [Nonempty b] :
    (ρ.applyChannel (DA.prod DB)).maxInformationE ≤ ρ.maxInformationE := by
  let Φ : MatrixMap (Prod a b) (Prod c d) :=
    MatrixMap.kron DA.map DB.map
  have hΦ : MatrixMap.TraceNonincreasingCP Φ :=
    MatrixMap.traceNonincreasingCP_of_tracePreserving
      (MatrixMap.isCompletelyPositive_kron DA.map DB.map
        DA.completelyPositive DB.completelyPositive)
      (MatrixMap.isTracePreserving_kron DA.map DB.map
        DA.tracePreserving DB.tracePreserving)
  refine le_maxInformationE ρ _ ?_
  intro σ
  let ρB : SubnormalizedState (Prod a d) :=
    ρ.applyChannel ((Channel.idChannel a).prod DB)
  have hB : ρB.marginalA = ρ.marginalA :=
    marginalA_applyChannel_id_prod ρ DB
  have hidmap : (Channel.idChannel a).map = (1 : MatrixMap a a) := by
    ext X
    simp [Channel.idChannel, MatrixMap.ofKraus]
  have hidmapd : (Channel.idChannel d).map = (1 : MatrixMap d d) := by
    ext X
    simp [Channel.idChannel, MatrixMap.ofKraus]
  have hA : (ρ.applyChannel (DA.prod DB)).marginalA.matrix =
      DA.map ρ.marginalA.matrix := by
    change partialTraceB (a := c) (b := d)
        (MatrixMap.kron DA.map DB.map ρ.matrix) = DA.map ρ.marginalA.matrix
    have hstep : MatrixMap.kron DA.map DB.map ρ.matrix =
        MatrixMap.kron DA.map (Channel.idChannel d).map
          (MatrixMap.kron (Channel.idChannel a).map DB.map ρ.matrix) := by
      have hk := MatrixMap.kron_comp_apply_general
        (Φ₁ := DA.map) (Ψ₁ := (Channel.idChannel d).map)
        (Φ₂ := (Channel.idChannel a).map) (Ψ₂ := DB.map) (X := ρ.matrix)
      have hmap : MatrixMap.kron (DA.map.comp (1 : MatrixMap a a))
          ((1 : MatrixMap d d).comp DB.map) = MatrixMap.kron DA.map DB.map := by
        congr 1
      rw [← hmap]
      rw [hidmap, hidmapd] at hk ⊢
      exact hk.symm
    rw [hstep]
    have hleft := marginalA_applyChannel_prod_id
      (ρ.applyChannel ((Channel.idChannel a).prod DB)) DA
    have hB : (ρ.applyChannel ((Channel.idChannel a).prod DB)).marginalA.matrix =
        ρ.marginalA.matrix := by
      rw [marginalA_applyChannel_id_prod ρ DB]
    have hident : partialTraceB (a := c) (b := d)
        (MatrixMap.kron DA.map (Channel.idChannel d).map
          (MatrixMap.kron (Channel.idChannel a).map DB.map ρ.matrix)) =
        ((ρ.applyChannel ((Channel.idChannel a).prod DB)).applyChannel
          (DA.prod (Channel.idChannel d))).marginalA.matrix := rfl
    rw [hident, hleft, hB]
  have href : Φ ((ρ.marginalA.prod σ.toSubnormalized).matrix) =
      ((ρ.applyChannel (DA.prod DB)).marginalA.prod
        (DB.applyState σ).toSubnormalized).matrix := by
    simp only [Φ, SubnormalizedState.prod]
    rw [MatrixMap.kron_apply_kronecker, hA]
    rfl
  have hdpi := ρ.maxRelativeEntropyE_applyTraceNonincreasingCP_le Φ hΦ
    ((ρ.marginalA.prod σ.toSubnormalized).matrix)
    (ρ.marginalA.prod σ.toSubnormalized).pos
  rw [href] at hdpi
  have hcand :
      (ρ.applyChannel (DA.prod DB)).maxInformationCandidateE
          (DB.applyState σ) ≤ ρ.maxInformationCandidateE σ := by
    simpa [SubnormalizedState.maxInformationCandidateE, applyChannel, Φ, Channel.prod]
      using hdpi
  exact (maxInformationE_le_candidate _ (DB.applyState σ)).trans hcand

/-- A channel on the left subsystem alone does not increase max-information. -/
theorem maxInformationE_applyChannel_prod_id_le
    (ρ : SubnormalizedState (Prod a b)) (D : Channel a c) [Nonempty b] :
    (ρ.applyChannel (D.prod (Channel.idChannel b))).maxInformationE ≤ ρ.maxInformationE :=
  maxInformationE_applyChannel_prod_le ρ D (Channel.idChannel b)

/-- The left marginal of source-isometry compression is compression of the
left marginal. -/
theorem marginalA_sourceIsometryCompressed_matrix
    {aPlus : Type*} [Fintype aPlus] [DecidableEq aPlus]
    (ρPlus : SubnormalizedState (Prod aPlus b)) (V : ReferenceIsometry a aPlus) :
    (ρPlus.sourceIsometryCompressed V).marginalA.matrix =
      Matrix.conjTranspose V.matrix * ρPlus.marginalA.matrix * V.matrix := by
  let Γ : MatrixMap aPlus a :=
    MatrixMap.ofKraus (fun _ : Unit => Matrix.conjTranspose V.matrix)
  let S : b → CMatrix aPlus := fun j => fun x x' => ρPlus.matrix (x, j) (x', j)
  have hsum : ρPlus.marginalA.matrix = ∑ j : b, S j := by
    ext x x'
    rw [Matrix.sum_apply]
    rfl
  change partialTraceB (a := a) (b := b)
      (MatrixMap.kron Γ (Channel.idChannel b).map ρPlus.matrix) = _
  calc
    partialTraceB (a := a) (b := b)
        (MatrixMap.kron Γ (Channel.idChannel b).map ρPlus.matrix) =
        ∑ j : b, Γ (S j) := by
      ext i i'
      simp only [partialTraceB, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simpa [S] using
        (MatrixMap.kron_idChannel_apply_slice (a := aPlus) (b := a) (r := b)
          (Φ := Γ) (X := ρPlus.matrix) (br := (i, j)) (br' := (i', j)))
    _ = Γ (∑ j : b, S j) := by rw [map_sum]
    _ = Γ ρPlus.marginalA.matrix := by rw [← hsum]
    _ = Matrix.conjTranspose V.matrix * ρPlus.marginalA.matrix * V.matrix := by
      simp [Γ, MatrixMap.ofKraus]

/-- Source-isometry compression does not increase max-information. -/
theorem maxInformationE_sourceIsometryCompressed_le
    {aPlus : Type*} [Fintype aPlus] [DecidableEq aPlus]
    (ρPlus : SubnormalizedState (Prod aPlus b)) (V : ReferenceIsometry a aPlus)
    [Nonempty b] :
    (ρPlus.sourceIsometryCompressed V).maxInformationE ≤ ρPlus.maxInformationE := by
  let Γ : MatrixMap aPlus a :=
    MatrixMap.ofKraus (fun _ : Unit => Matrix.conjTranspose V.matrix)
  let Φ : MatrixMap (Prod aPlus b) (Prod a b) :=
    MatrixMap.kron Γ (Channel.idChannel b).map
  have hΓ : MatrixMap.TraceNonincreasingCP Γ :=
    referenceIsometry_conjTranspose_traceNonincreasingCP V
  have hΦ : MatrixMap.TraceNonincreasingCP Φ :=
    MatrixMap.traceNonincreasingCP_kron_id (a := b) (hΦ := hΓ)
  refine le_maxInformationE ρPlus _ ?_
  intro σ
  have hid : (Channel.idChannel b).map σ.toSubnormalized.matrix = σ.toSubnormalized.matrix := by
    change (Channel.idChannel b).map σ.matrix = σ.matrix
    simp [Channel.idChannel, MatrixMap.ofKraus]
  have href : Φ ((ρPlus.marginalA.prod σ.toSubnormalized).matrix) =
      ((ρPlus.sourceIsometryCompressed V).marginalA.prod σ.toSubnormalized).matrix := by
    simp only [Φ, SubnormalizedState.prod]
    rw [MatrixMap.kron_apply_kronecker,
      marginalA_sourceIsometryCompressed_matrix ρPlus V, hid]
    simp [Γ, MatrixMap.ofKraus]
  have hdpi := ρPlus.maxRelativeEntropyE_applyTraceNonincreasingCP_le Φ hΦ
    ((ρPlus.marginalA.prod σ.toSubnormalized).matrix)
    (ρPlus.marginalA.prod σ.toSubnormalized).pos
  change (ρPlus.sourceIsometryCompressed V).maxRelativeEntropyE
    (Φ ((ρPlus.marginalA.prod σ.toSubnormalized).matrix)) ≤
      ρPlus.maxRelativeEntropyE ((ρPlus.marginalA.prod σ.toSubnormalized).matrix) at hdpi
  rw [href] at hdpi
  exact (maxInformationE_le_candidate _ σ).trans hdpi

/-- Applying a source isometry does not increase max-information. -/
theorem maxInformationE_sourceIsometryApply_le
    {aPlus : Type*} [Fintype aPlus] [DecidableEq aPlus]
    (ρ : SubnormalizedState (Prod a b)) (V : ReferenceIsometry a aPlus)
    [Nonempty b] :
    (ρ.sourceIsometryApply V).maxInformationE ≤ ρ.maxInformationE := by
  simpa [sourceIsometryApply, applyChannel, Channel.prod, Channel.ofReferenceIsometry] using
    (maxInformationE_applyChannel_prod_le ρ
      (Channel.ofReferenceIsometry V) (Channel.idChannel b))

/-- Source-isometry application preserves max-information. -/
theorem maxInformationE_sourceIsometryApply_eq
    {aPlus : Type*} [Fintype aPlus] [DecidableEq aPlus]
    (ρ : SubnormalizedState (Prod a b)) (V : ReferenceIsometry a aPlus)
    [Nonempty b] :
    (ρ.sourceIsometryApply V).maxInformationE = ρ.maxInformationE := by
  apply le_antisymm (maxInformationE_sourceIsometryApply_le ρ V)
  have h := maxInformationE_sourceIsometryCompressed_le (ρ.sourceIsometryApply V) V
  rwa [sourceIsometryCompressed_sourceIsometryApply] at h

/-- Product-local channels do not increase smooth max-information. -/
theorem smoothMaxInformationE_applyChannel_prod_le
    (ρ : SubnormalizedState (Prod a b)) (DA : Channel a c) (DB : Channel b d)
    [Nonempty b] {ε : ℝ} (hε0 : 0 ≤ ε) :
    (ρ.applyChannel (DA.prod DB)).smoothMaxInformationE ε hε0 ≤
      ρ.smoothMaxInformationE ε hε0 := by
  unfold smoothMaxInformationE
  refine le_csInf ⟨ρ.maxInformationE, ρ, ρ.purifiedBall_self_of_nonneg hε0, rfl⟩ ?_
  rintro _ ⟨τ, hτball, rfl⟩
  have hball : (ρ.applyChannel (DA.prod DB)).purifiedBall ε
      (τ.applyChannel (DA.prod DB)) := by
    simpa [applyChannel] using
      (SubnormalizedState.purifiedBall_of_traceNonincreasingCP
        (DA.prod DB).map (DA.prod DB).traceNonincreasingCP_map hτball)
  exact (sInf_le (show (τ.applyChannel (DA.prod DB)).maxInformationE ∈
    {v | ∃ ρ', (ρ.applyChannel (DA.prod DB)).purifiedBall ε ρ' ∧ v = ρ'.maxInformationE} from
      ⟨τ.applyChannel (DA.prod DB), hball, rfl⟩)).trans
    (maxInformationE_applyChannel_prod_le τ DA DB)

/-- Source isometries preserve smooth max-information. -/
theorem smoothMaxInformationE_sourceIsometryApply_eq
    {aPlus : Type*} [Fintype aPlus] [DecidableEq aPlus]
    (ρ : SubnormalizedState (Prod a b)) (V : ReferenceIsometry a aPlus)
    [Nonempty b] {ε : ℝ} (hε0 : 0 ≤ ε) :
    (ρ.sourceIsometryApply V).smoothMaxInformationE ε hε0 =
      ρ.smoothMaxInformationE ε hε0 := by
  apply le_antisymm
  · unfold smoothMaxInformationE
    refine le_csInf ⟨ρ.maxInformationE, ρ, ρ.purifiedBall_self_of_nonneg hε0, rfl⟩ ?_
    rintro _ ⟨τ, hτball, rfl⟩
    exact (sInf_le (show (τ.sourceIsometryApply V).maxInformationE ∈
      {v | ∃ ρ', (ρ.sourceIsometryApply V).purifiedBall ε ρ' ∧ v = ρ'.maxInformationE} from
        ⟨τ.sourceIsometryApply V,
          purifiedBall_sourceIsometryApply V hτball, rfl⟩)).trans
      (maxInformationE_sourceIsometryApply_le τ V)
  · unfold smoothMaxInformationE
    refine le_csInf ⟨(ρ.sourceIsometryApply V).maxInformationE,
      ρ.sourceIsometryApply V,
      (ρ.sourceIsometryApply V).purifiedBall_self_of_nonneg hε0, rfl⟩ ?_
    rintro _ ⟨τPlus, hτPlusball, rfl⟩
    exact (sInf_le (show (τPlus.sourceIsometryCompressed V).maxInformationE ∈
      {v | ∃ ρ', ρ.purifiedBall ε ρ' ∧ v = ρ'.maxInformationE} from
        ⟨τPlus.sourceIsometryCompressed V,
          purifiedBall_sourceIsometryCompressed_of_sourceIsometryApply V hτPlusball, rfl⟩)).trans
      (maxInformationE_sourceIsometryCompressed_le τPlus V)

/-- The support-filtered `H_0 − H_min` form of the max-information. -/
theorem maxInformationE_eq_H0_sub_conditionalMinEntropy
    (ρ : SubnormalizedState (Prod a b)) (hρA : ρ.marginalA.matrix ≠ 0) :
    ρ.maxInformationE = ρ.marginalA.H0 -
      ((ρ.supportFilteredConditionalState hρA).conditionalMinEntropy : EReal) := by
  let ρc : State (Prod a b) := ρ.supportFilteredConditionalState hρA
  let h : ℝ := QIT.log2 (ρ.marginalA.matrix.rank : ℝ)
  let S : Set ℝ := ρc.conditionalMinEntropyFeasibleExponentValueSet (a := a)
  let : Nonempty b := ⟨(Classical.choice ρc.nonempty).2⟩
  have hS_bdd : BddAbove S := by
    exact ρc.conditionalMinEntropyFeasibleExponentValueSet_bddAbove (a := a)
  have hS_ne : S.Nonempty := by
    exact ρc.conditionalMinEntropyFeasibleExponentValueSet_nonempty (a := a)
  change ρ.maxInformationE = ρ.marginalA.H0 - (ρc.conditionalMinEntropy : EReal)
  rw [H0_eq_log2_rank_of_ne_zero hρA]
  change ρ.maxInformationE = (h : EReal) - (ρc.conditionalMinEntropy : EReal)
  rw [← EReal.coe_sub]
  change ρ.maxInformationE = ((h - sSup S : ℝ) : EReal)
  apply le_antisymm
  · refine EReal.le_of_forall_lt_iff_le.mp ?_
    intro z hz
    have hz' : h - sSup S < z := EReal.coe_lt_coe_iff.mp hz
    have hlt : h - z < sSup S := by linarith
    obtain ⟨mu, ⟨σ, hmuFeas⟩, hmu⟩ := exists_lt_of_lt_csSup hS_ne hlt
    have hmax : ρ.maxRelativeEntropyFeasible
        (ρ.marginalA.prod σ.toSubnormalized).matrix (h - mu) :=
      (conditionalMinEntropyFeasible_iff_maxRelativeEntropyFeasible ρ σ hρA mu).mp hmuFeas
    calc
      ρ.maxInformationE ≤ ρ.maxInformationCandidateE σ := maxInformationE_le_candidate ρ σ
      _ ≤ ((h - mu : ℝ) : EReal) := maxRelativeEntropyE_le_candidate ρ _ _ hmax
      _ ≤ (z : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
  · refine le_maxInformationE ρ _ ?_
    intro σ
    refine le_maxRelativeEntropyE ρ _ _ ?_
    intro lam hlam
    have hmax : ρ.maxRelativeEntropyFeasible
        (ρ.marginalA.prod σ.toSubnormalized).matrix (h - (h - lam)) := by
      simpa only [sub_sub_cancel] using hlam
    have hcond : State.ConditionalMinEntropyFeasible (a := a) ρc σ (h - lam) :=
      (conditionalMinEntropyFeasible_iff_maxRelativeEntropyFeasible ρ σ hρA
        (h - lam)).mpr hmax
    have hmem : h - lam ∈ S := ⟨σ, hcond⟩
    have hle : h - lam ≤ sSup S := le_csSup hS_bdd hmem
    exact EReal.coe_le_coe_iff.mpr (by linarith)

end SubnormalizedState

end

end QIT
