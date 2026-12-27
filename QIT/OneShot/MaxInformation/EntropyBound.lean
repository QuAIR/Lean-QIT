/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.OneShot.MaxInformation.Basic
public import QIT.OneShot.MaxInformation.DataProcessing
public import QIT.OneShot.Smooth
public import QIT.OneShot.SmoothAttainment
public import QIT.OneShot.SmoothEndpoint.Subnormalized
public import QIT.OneShot.SmoothSupportRestriction
public import QIT.States.Schatten
public import QIT.States.TraceNorm.PositivePart
public import QIT.States.TraceNorm.Variational
public import QIT.States.Geometry.FuchsVdG
public import QIT.Information.Entropy.Log2Lemmas
public import QIT.Util.Matrix.PosSqrt
public import QIT.Util.Matrix.MarginalOrder
public import QIT.Util.Matrix.SpectralProjector
public import QIT.Util.SDP.HermitianPSDTraceDuality
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# Entropy upper bounds for the max-information

The unconditional max-entropy and the smooth max-entropy of a subnormalized
state, the auxiliary entropy recording the smallest nonzero eigenvalue, and
the entropy upper bound for the smooth max-information together with the
spectral truncation lemma it rests on
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1019-1050].  The projector
distance bound and the filtered-state comparison of conditional min-entropies
used along the way are
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1247-1286].
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QIT

universe u v

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-! ## Pinching a state by a positive semidefinite contraction -/

/-- For a positive semidefinite effect `P ≤ 1`, the defect `P - P * P` is
positive semidefinite: with `S` the positive square root of `P` (Hermitian, so
`S† = S`), one has `P - P * P = S * (1 - P) * S`, a conjugate of the positive
semidefinite matrix `1 - P`. -/
theorem posSemidef_sub_sq_of_le_one {P : CMatrix a} (hP : P.PosSemidef) (hPle : P ≤ 1) :
    (P - P * P).PosSemidef := by
  have hS : (psdSqrt P).IsHermitian := psdSqrt_isHermitian P
  have hSS : psdSqrt P * psdSqrt P = P := psdSqrt_mul_self_of_posSemidef hP
  have h1 : (1 - P).PosSemidef := Matrix.le_iff.mp hPle
  have key : P - P * P = Matrix.conjTranspose (psdSqrt P) * (1 - P) * psdSqrt P := by
    rw [hS.eq]
    calc P - P * P
        = psdSqrt P * psdSqrt P - (psdSqrt P * psdSqrt P) * (psdSqrt P * psdSqrt P) := by
          rw [hSS]
      _ = psdSqrt P * (1 - psdSqrt P * psdSqrt P) * psdSqrt P := by
          noncomm_ring
      _ = psdSqrt P * (1 - P) * psdSqrt P := by
          rw [hSS]
  rw [key]
  exact h1.conjTranspose_mul_mul_same (psdSqrt P)

/-- A positive semidefinite matrix bounded above by the identity is dominated
by itself under squaring: `P * P ≤ P` whenever `0 ≤ P ≤ 1`. -/
theorem sq_le_self_of_posSemidef_le_one {P : CMatrix a} (hP : P.PosSemidef) (hPle : P ≤ 1) :
    P * P ≤ P := by
  have hnorm : ‖P‖ ≤ 1 :=
    (cMatrix_norm_le_iff_le_smul_one P hP 1 zero_le_one).mpr (by simpa using hPle)
  exact CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hP.nonneg hnorm

omit [DecidableEq a] [DecidableEq b] in
/-- Tensoring a Loewner inequality `X ≤ Y` on the left by a positive
semidefinite matrix `Z` preserves the inequality. -/
theorem kronecker_mono_left {X Y : CMatrix a} {Z : CMatrix b} (hXY : X ≤ Y)
    (hZ : Z.PosSemidef) : Matrix.kronecker X Z ≤ Matrix.kronecker Y Z := by
  rw [Matrix.le_iff] at hXY ⊢
  have hkron : Matrix.kronecker Y Z - Matrix.kronecker X Z = Matrix.kronecker (Y - X) Z := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp [Matrix.kronecker, Matrix.sub_apply, sub_mul]
  rw [hkron]
  exact hXY.kronecker hZ

omit [DecidableEq a] in
/-- A matrix supported by an idempotent matrix is fixed by it on the right:
for an idempotent reference this is the converse of
`Matrix.Supports.of_mul_right_eq_self`. -/
theorem supports_mul_eq_self_of_idempotent {M P : CMatrix a} (hPid : P * P = P)
    (h : Matrix.Supports M P) : M * P = M := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  have hzero : P.mulVec (v - P.mulVec v) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPid]
    simp
  have hz := h (v - P.mulVec v) hzero
  have hz' : M.mulVec v - M.mulVec (P.mulVec v) = 0 := by
    simpa [Matrix.mulVec_sub, Matrix.mulVec_mulVec] using hz
  calc
    (M * P).mulVec v = M.mulVec (P.mulVec v) := by rw [Matrix.mulVec_mulVec]
    _ = M.mulVec v := (sub_eq_zero.mp hz').symm

/-- An effect fixed by an orthogonal projector on both sides is bounded above
by that projector. -/
theorem le_projector_of_fixed_by_projector {P S : CMatrix a} (hP : P.PosSemidef)
    (hPid : P * P = P) (hS : S ≤ 1) (hPS : P * S = S) (hSP : S * P = S) : S ≤ P := by
  rw [Matrix.le_iff]
  have hdiff : P - S = P * (1 - S) * P := by
    calc
      P - S = P - S * P := by rw [hSP]
      _ = P - P * S * P := by rw [hPS]
      _ = P * P - P * S * P := by rw [hPid]
      _ = P * (1 - S) * P := by noncomm_ring
  rw [hdiff]
  simpa only [hP.isHermitian.eq, Matrix.mul_assoc] using
    (Matrix.le_iff.mp hS).conjTranspose_mul_mul_same P

/-- The support projector of a sandwich `P * M * P` by an orthogonal projector
`P` is bounded above by `P`. -/
theorem supportProjector_le_projector_of_sandwich {M P : CMatrix a} (hM : M.PosSemidef)
    (hP : P.PosSemidef) (hPid : P * P = P) :
    SubnormalizedState.supportProjector (P * M * P)
      (by simpa [hP.isHermitian.eq, Matrix.mul_assoc] using hM.conjTranspose_mul_mul_same P) ≤ P := by
  have hX : (P * M * P).PosSemidef := by
    simpa [hP.isHermitian.eq, Matrix.mul_assoc] using hM.conjTranspose_mul_mul_same P
  have hSpos : (SubnormalizedState.supportProjector (P * M * P) hX).PosSemidef :=
    psdInvSqrt_support_posSemidef hX
  have hXP : P * M * P * P = P * M * P := by
    calc
      P * M * P * P = P * M * (P * P) := by noncomm_ring
      _ = P * M * P := by rw [hPid]
  have hSP : Matrix.Supports (SubnormalizedState.supportProjector (P * M * P) hX) P :=
    (supportProjector_supports (P * M * P) hX).trans
      (Matrix.Supports.of_mul_right_eq_self hXP)
  have hSPeq : SubnormalizedState.supportProjector (P * M * P) hX * P =
      SubnormalizedState.supportProjector (P * M * P) hX :=
    supports_mul_eq_self_of_idempotent hPid hSP
  have hPSeq : P * SubnormalizedState.supportProjector (P * M * P) hX =
      SubnormalizedState.supportProjector (P * M * P) hX := by
    have h := congrArg Matrix.conjTranspose hSPeq
    simpa only [Matrix.conjTranspose_mul, hP.isHermitian.eq, hSpos.isHermitian.eq] using h
  exact le_projector_of_fixed_by_projector hP hPid (psdInvSqrt_support_le_one hX) hPSeq hSPeq

/-- For a positive semidefinite contraction `P`, the matrix `1 - P * P` is
positive semidefinite: writing `S` for the positive square root of `P`,
`1 - P * P = (1 - P) + S * (1 - P) * S` is a sum of two positive semidefinite
matrices. -/
private theorem pinch_one_sub_sq_posSemidef {P : CMatrix a} (hP : P.PosSemidef)
    (hPle : P ≤ 1) : (1 - P * P).PosSemidef := by
  have h1 : (1 - P).PosSemidef := Matrix.le_iff.mp hPle
  have hSsq : psdSqrt P * psdSqrt P = P := psdSqrt_mul_self_of_posSemidef hP
  have hScomm : psdSqrt P * P = P * psdSqrt P := by
    calc
      psdSqrt P * P = psdSqrt P * (psdSqrt P * psdSqrt P) := by rw [hSsq]
      _ = psdSqrt P * psdSqrt P * psdSqrt P := (Matrix.mul_assoc _ _ _).symm
      _ = P * psdSqrt P := by rw [hSsq]
  have h2 : (psdSqrt P * (1 - P) * psdSqrt P).PosSemidef := by
    have h := h1.mul_mul_conjTranspose_same (psdSqrt P)
    rw [psdSqrt_isHermitian P] at h
    exact h
  have hsq : psdSqrt P * (1 - P) * psdSqrt P = P - P * P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hScomm, Matrix.mul_assoc, hSsq]
  have hdecomp : (1 : CMatrix a) - P * P = (1 - P) + psdSqrt P * (1 - P) * psdSqrt P := by
    rw [hsq]
    abel
  rw [hdecomp]
  exact h1.add h2

/-- The one-Kraus map `X ↦ P * X * P` with a positive semidefinite contraction
`P` is trace nonincreasing on positive semidefinite inputs. -/
theorem pinchMap_traceNonincreasing {P : CMatrix a} (hP : P.PosSemidef) (hPle : P ≤ 1) :
    MatrixMap.IsTraceNonincreasing (MatrixMap.ofKraus (fun _ : Unit => P)) := by
  intro X hX
  have hherm : P.IsHermitian := hP.isHermitian
  have h1 : (1 - P * P).PosSemidef := pinch_one_sub_sq_posSemidef hP hPle
  have hnonneg : 0 ≤ ((X * ((1 : CMatrix a) - P * P)).trace).re :=
    cMatrix_trace_mul_posSemidef_re_nonneg hX h1
  have htrace :
      ((X * ((1 : CMatrix a) - P * P)).trace).re =
        X.trace.re - ((X * (P * P)).trace).re := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_one]
  have hsum : MatrixMap.ofKraus (fun _ : Unit => P) X = P * X * P.conjTranspose := by
    simp [MatrixMap.ofKraus]
  have hout : (MatrixMap.ofKraus (fun _ : Unit => P) X).trace = (X * (P * P)).trace := by
    rw [hsum, hherm.eq]
    calc
      (P * X * P).trace = (P * P * X).trace := Matrix.trace_mul_cycle P X P
      _ = (X * (P * P)).trace := Matrix.trace_mul_comm _ _
  rw [hout]
  linarith

namespace SubnormalizedState

/-- Pinching a subnormalized state by a positive semidefinite contraction `P`
(not necessarily idempotent): the one-Kraus map `X ↦ P * X * P`. -/
def pinch (ρ : SubnormalizedState a) (P : CMatrix a) (hP : P.PosSemidef) (hPle : P ≤ 1) :
    SubnormalizedState a :=
  ρ.applyTraceNonincreasingCP (MatrixMap.ofKraus (fun _ : Unit => P))
    (⟨MatrixMap.ofKraus_isCompletelyPositive _, pinchMap_traceNonincreasing hP hPle⟩)

/-- The matrix of the pinched state is the two-sided compression `P ρ P`. -/
@[simp]
theorem pinch_matrix (ρ : SubnormalizedState a) (P : CMatrix a) (hP : P.PosSemidef)
    (hPle : P ≤ 1) : (ρ.pinch P hP hPle).matrix = P * ρ.matrix * P := by
  rw [pinch, SubnormalizedState.applyTraceNonincreasingCP_matrix]
  simp [MatrixMap.ofKraus, hP.isHermitian.eq]

/-- The real part of the trace of the pinched state is the trace of `P * P * ρ`:
`Tr[P ρ P] = Tr[P P ρ]` by cyclicity of the trace. -/
theorem pinch_trace_re (ρ : SubnormalizedState a) (P : CMatrix a) (hP : P.PosSemidef)
    (hPle : P ≤ 1) :
    (ρ.pinch P hP hPle).matrix.trace.re = ((P * P) * ρ.matrix).trace.re := by
  have h : (ρ.pinch P hP hPle).matrix.trace = ((P * P) * ρ.matrix).trace := by
    rw [SubnormalizedState.pinch_matrix ρ P hP hPle]
    exact Matrix.trace_mul_cycle P ρ.matrix P
  exact congrArg Complex.re h

end SubnormalizedState

/-- Kronecker product with the identity is bounded by the identity. -/
theorem kronecker_one_le_one_of_le_one {A : CMatrix a} (hA : A ≤ 1) :
    Matrix.kronecker A (1 : CMatrix b) ≤ 1 :=
  calc Matrix.kronecker A (1 : CMatrix b)
      ≤ Matrix.kronecker (1 : CMatrix a) (1 : CMatrix b) :=
        kronecker_mono_left hA Matrix.PosSemidef.one
    _ = 1 := Matrix.one_kronecker_one

omit [DecidableEq a] in
/-- Partial trace over the second system of a sandwich by a Kronecker product `U ⊗ 1`
is the sandwich of the partial trace by `U`. -/
theorem partialTraceB_leftKroneckerOne_sandwich (X : CMatrix (Prod a b)) (U : CMatrix a) :
    partialTraceB (Matrix.kronecker U (1 : CMatrix b) * X * Matrix.kronecker U (1 : CMatrix b)) =
      U * partialTraceB X * U := by
  calc partialTraceB (Matrix.kronecker U (1 : CMatrix b) * X * Matrix.kronecker U (1 : CMatrix b))
      = partialTraceB (Matrix.kronecker U (1 : CMatrix b) * X) * U := by
        rw [partialTraceB_mul_leftKroneckerOne]
    _ = (U * partialTraceB X) * U := by rw [partialTraceB_leftKroneckerOne_mul]
    _ = U * partialTraceB X * U := by rw [Matrix.mul_assoc]

/-- Pinching by a Kronecker product `PA ⊗ 1` commutes with taking the marginal on the
first system: the marginal of the pinched state is the pinch of the marginal. -/
theorem marginalA_pinch_kronecker_one (ρ : SubnormalizedState (Prod a b)) (PA : CMatrix a)
    (hPA : PA.PosSemidef) (hPAle : PA ≤ 1)
    (hQ : (Matrix.kronecker PA (1 : CMatrix b)).PosSemidef)
    (hQle : Matrix.kronecker PA (1 : CMatrix b) ≤ 1) :
    (ρ.pinch (Matrix.kronecker PA (1 : CMatrix b)) hQ hQle).marginalA
      = ρ.marginalA.pinch PA hPA hPAle := by
  refine SubnormalizedState.ext ?_
  rw [SubnormalizedState.marginalA_matrix, SubnormalizedState.pinch_matrix,
    SubnormalizedState.pinch_matrix]
  exact partialTraceB_leftKroneckerOne_sandwich ρ.matrix PA

/-- Convenience form of `marginalA_pinch_kronecker_one` with the positive semidefiniteness
and contraction bound of `PA ⊗ 1` derived from those of `PA`. -/
theorem marginalA_pinch_kronecker_one_of_le_one (ρ : SubnormalizedState (Prod a b))
    (PA : CMatrix a) (hPA : PA.PosSemidef) (hPAle : PA ≤ 1) :
    (ρ.pinch (Matrix.kronecker PA (1 : CMatrix b)) (hPA.kronecker Matrix.PosSemidef.one)
      (kronecker_one_le_one_of_le_one hPAle)).marginalA
      = ρ.marginalA.pinch PA hPA hPAle :=
  marginalA_pinch_kronecker_one ρ PA hPA hPAle _ _

/-! ## The auxiliary smallest-eigenvalue entropy and the max-entropy -/

namespace SubnormalizedState

/-- Order feasibility underlying the auxiliary entropy `H_R`: the support
projector of `ρ` (the `ρ⁰` of the source) is dominated by `2^lam • ρ` in the
Loewner order, i.e. `ρ ≥ 2^(-lam) • ρ⁰`; equivalently, every nonzero eigenvalue
of `ρ` is at least `2^(-lam)`.  The scale `lam` is the negative of the exponent
`λ` in the source constraint `ρ_A ≥ 2^λ • ρ_A⁰`
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1019-1050], so that the auxiliary
entropy is an infimum rather than minus a supremum of the feasible scales. -/
def hRFeasible (ρ : SubnormalizedState a) (lam : ℝ) : Prop :=
  SubnormalizedState.supportProjector ρ.matrix ρ.pos ≤ (Real.rpow 2 lam : ℂ) • ρ.matrix

open scoped _root_.Classical in
/-- Extended-real value set of the `hRFeasible` order constraint underlying
the auxiliary entropy `H_R`; infeasible scales contribute the top element, so
they never lower the infimum, and a state without a feasible scale is recorded
honestly as `⊤`. -/
def hRValueSet (ρ : SubnormalizedState a) : Set EReal :=
  Set.range fun lam : ℝ =>
    if hRFeasible ρ lam then (lam : EReal) else ⊤

/-- The auxiliary entropy `H_R` of a subnormalized state: the infimum over the
feasible `hRFeasible` order scales. -/
def HR (ρ : SubnormalizedState a) : EReal :=
  sInf (hRValueSet ρ)

/-- Every feasible order scale is an upper bound for the entropy `H_R`. -/
theorem HR_le_of_feasible (ρ : SubnormalizedState a) {lam : ℝ} (h : ρ.hRFeasible lam) :
    ρ.HR ≤ (lam : EReal) :=
  sInf_le (Set.mem_range.mpr ⟨lam, dite_eq_left h⟩)

/-- The zero state makes every scale feasible, so its auxiliary entropy
`H_R` bottoms out. -/
theorem HR_eq_bot_of_matrix_eq_zero {ρ : SubnormalizedState a} (hρ : ρ.matrix = 0) : ρ.HR = ⊥ := by
  refine (EReal.eq_bot_iff_forall_lt _).2 fun r : ℝ => ?_
  have hP : supportProjector ρ.matrix ρ.pos = 0 := by
    rw [supportProjector_apply]
    calc psdInvSqrt ρ.matrix ρ.pos.isHermitian * ρ.matrix * psdInvSqrt ρ.matrix ρ.pos.isHermitian
        = psdInvSqrt ρ.matrix ρ.pos.isHermitian * 0 * psdInvSqrt ρ.matrix ρ.pos.isHermitian :=
          congrArg (fun X : CMatrix a =>
            psdInvSqrt ρ.matrix ρ.pos.isHermitian * X * psdInvSqrt ρ.matrix ρ.pos.isHermitian) hρ
      _ = 0 := by simp
  have hfeas : ρ.hRFeasible (r - 1) := by
    show _ ≤ _
    rw [hP, hρ]
    simp
  exact lt_of_le_of_lt
    (sInf_le (Set.mem_range.mpr ⟨r - 1, dite_eq_left hfeas⟩))
    (EReal.coe_lt_coe_iff.mpr (sub_lt_self r one_pos))

/-- Order feasibility of the support projector against a positive semidefinite
matrix, conjugated by the inverse square root on the support, is a spectral-norm
bound. -/
private theorem HR_support_le_iff_opNorm_le {M : CMatrix a} (hM : M.PosSemidef) (lam : ℝ) :
    (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian) ≤
        (Real.rpow 2 lam : ℂ) • M ↔
      ‖psdInvSqrt M hM.isHermitian *
        (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian) *
        psdInvSqrt M hM.isHermitian‖ ≤ Real.rpow 2 lam := by
  obtain ⟨K, hK⟩ : ∃ K : CMatrix a, K = psdInvSqrt M hM.isHermitian :=
    ⟨psdInvSqrt M hM.isHermitian, rfl⟩
  rw [← hK]
  obtain ⟨P, hP⟩ : ∃ P : CMatrix a, P = K * M * K := ⟨K * M * K, rfl⟩
  rw [← hP]
  obtain ⟨X, hX⟩ : ∃ X : CMatrix a, X = K * P * K := ⟨K * P * K, rfl⟩
  rw [← hX]
  obtain ⟨S, hS⟩ : ∃ S : CMatrix a, S = psdSqrt M := ⟨psdSqrt M, rfl⟩
  have hKherm : K.IsHermitian := by rw [hK]; exact psdInvSqrt_isHermitian M hM.isHermitian
  have hPpos : P.PosSemidef := by rw [hP, hK]; exact psdInvSqrt_support_posSemidef hM
  have hKS : K * S = P := by
    rw [hK, hS, hP, hK, psdInvSqrt_support_eq hM]
    exact psdInvSqrt_mul_psdSqrt_eq_support hM
  have hSK : S * K = P := by
    rw [hK, hS, ← psdInvSqrt_mul_psdSqrt hM, ← hS, ← hK]
    exact hKS
  have hKP : K * P = K := by rw [hP, hK]; exact psdInvSqrt_mul_support hM
  have hPK : P * K = K := by rw [hP, hK]; exact support_mul_psdInvSqrt hM
  have hPX : P * X = X := by
    rw [hX]
    calc P * (K * P * K) = (P * K) * P * K := by noncomm_ring
      _ = K * P * K := by rw [hPK]
  have hfix : P * X * P = X := by
    calc P * X * P = X * P := by rw [hPX]
      _ = K * P * K * P := by rw [hX]
      _ = K * P * (K * P) := by noncomm_ring
      _ = K * P * K := by rw [hKP]
      _ = X := hX.symm
  have hXpos : X.PosSemidef := by
    have h := hPpos.conjTranspose_mul_mul_same K
    rw [hKherm.eq] at h
    rw [hX]
    exact h
  have ht : 0 ≤ Real.rpow 2 lam := le_of_lt (Real.rpow_pos_of_pos (by norm_num) lam)
  have hSupp : Matrix.Supports P M := by rw [hP, hK]; exact supportProjector_supports M hM
  have h1 := maxRelativeEntropyFeasible_iff_conj hPpos hM hSupp lam
  rw [← hK, ← hP, ← hX] at h1
  have hfix' : (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian) *
      (psdInvSqrt M hM.isHermitian *
        (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian) *
        psdInvSqrt M hM.isHermitian) *
      (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian) =
      psdInvSqrt M hM.isHermitian *
        (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian) *
        psdInvSqrt M hM.isHermitian := by
    rw [← hK, ← hP, ← hX]
    exact hfix
  have hred := order_supportProjector_iff (psdInvSqrt_support_posSemidef hM)
    (psdInvSqrt_support_le_one hM) (psdInvSqrt_support_idempotent hM) hfix' (Real.rpow 2 lam) ht
  rw [← hK, ← hP, ← hX] at hred
  have hnorm := cMatrix_norm_le_iff_le_smul_one X hXpos (Real.rpow 2 lam) ht
  constructor
  · intro h
    exact hnorm.mpr (hred.mp (h1.mp h))
  · intro h
    exact h1.mpr (hred.mpr (hnorm.mp h))

/-- The generalized inverse `M^{-1/2} supp(M) M^{-1/2}` of a nonzero positive
semidefinite matrix is nonzero. -/
private theorem HR_psdInvSqrt_support_sandwich_ne_zero {M : CMatrix a} (hM : M.PosSemidef)
    (hMne : M ≠ 0) :
    psdInvSqrt M hM.isHermitian *
      (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian) *
      psdInvSqrt M hM.isHermitian ≠ 0 := by
  obtain ⟨K, hK⟩ : ∃ K : CMatrix a, K = psdInvSqrt M hM.isHermitian :=
    ⟨psdInvSqrt M hM.isHermitian, rfl⟩
  rw [← hK]
  obtain ⟨P, hP⟩ : ∃ P : CMatrix a, P = K * M * K := ⟨K * M * K, rfl⟩
  rw [← hP]
  obtain ⟨X, hX⟩ : ∃ X : CMatrix a, X = K * P * K := ⟨K * P * K, rfl⟩
  rw [← hX]
  obtain ⟨S, hS⟩ : ∃ S : CMatrix a, S = psdSqrt M := ⟨psdSqrt M, rfl⟩
  have hKS : K * S = P := by
    rw [hK, hS, hP, hK, psdInvSqrt_support_eq hM]
    exact psdInvSqrt_mul_psdSqrt_eq_support hM
  have hSK : S * K = P := by
    rw [hK, hS, ← psdInvSqrt_mul_psdSqrt hM, ← hS, ← hK]
    exact hKS
  have hPid : P * P = P := by rw [hP, hK]; exact psdInvSqrt_support_idempotent hM
  have hrecP : S * X * S = P := by
    calc S * X * S = (S * K) * P * (K * S) := by rw [hX]; noncomm_ring
      _ = P * P * P := by rw [hSK, hKS]
      _ = P := by simp only [hPid]
  have hrecM : S * P * S = M := by
    have hfixM := supportProjector_fixes_of_supports hM hM (Matrix.Supports.refl M)
    have hPM : P * M = M := by rw [hP, hK]; exact hfixM.1
    have hMP : M * P = M := by rw [hP, hK]; exact hfixM.2
    calc S * P * S = (S * K) * M * (K * S) := by rw [hP]; noncomm_ring
      _ = P * M * P := by rw [hSK, hKS]
      _ = M * P := by rw [hPM]
      _ = M := hMP
  intro hzero
  apply hMne
  have hP0 : P = 0 := by
    rw [← hrecP, hzero]
    simp
  rw [← hrecM, hP0]
  simp

/-- Spectral-norm form of `H_R` on a nonzero state: `H_R(ρ)` is the base-two
logarithm of the operator norm of `ρ^{-1/2} supp(ρ) ρ^{-1/2}`, i.e. minus the
base-two logarithm of the smallest nonzero eigenvalue of `ρ`. -/
theorem HR_eq_log2_opNorm {ρ : SubnormalizedState a} (hρ : ρ.matrix ≠ 0) :
    ρ.HR = (QIT.log2 ‖psdInvSqrt ρ.matrix ρ.pos.isHermitian *
      SubnormalizedState.supportProjector ρ.matrix ρ.pos *
      psdInvSqrt ρ.matrix ρ.pos.isHermitian‖ : EReal) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : CMatrix a,
      X = psdInvSqrt ρ.matrix ρ.pos.isHermitian *
        (psdInvSqrt ρ.matrix ρ.pos.isHermitian * ρ.matrix *
          psdInvSqrt ρ.matrix ρ.pos.isHermitian) *
        psdInvSqrt ρ.matrix ρ.pos.isHermitian := ⟨_, rfl⟩
  rw [SubnormalizedState.supportProjector_apply, ← hX]
  have hiff : ∀ lam : ℝ, ρ.hRFeasible lam ↔ ‖X‖ ≤ Real.rpow 2 lam := by
    intro lam
    rw [hX]
    exact HR_support_le_iff_opNorm_le ρ.pos lam
  have hXne : X ≠ 0 := by
    rw [hX]
    exact HR_psdInvSqrt_support_sandwich_ne_zero ρ.pos hρ
  have hnormpos : 0 < ‖X‖ := norm_pos_iff.mpr hXne
  have hlog : (2 : ℝ) ^ QIT.log2 ‖X‖ = ‖X‖ := QIT.rpow_two_log2_pos hnormpos
  apply le_antisymm
  · have hfeas : ρ.hRFeasible (QIT.log2 ‖X‖) := (hiff _).mpr (le_of_eq hlog.symm)
    exact sInf_le (Set.mem_range.mpr ⟨QIT.log2 ‖X‖, dite_eq_left hfeas⟩)
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨lam, rfl⟩
    by_cases hf : ρ.hRFeasible lam
    · have hnormle := (hiff lam).mp hf
      have hrpow : (2 : ℝ) ^ QIT.log2 ‖X‖ ≤ (2 : ℝ) ^ lam := by
        rw [hlog]
        exact hnormle
      show ↑(QIT.log2 ‖X‖) ≤ (if ρ.hRFeasible lam then (lam : EReal) else ⊤)
      rw [ite_eq_left hf]
      exact EReal.coe_le_coe_iff.mpr ((Real.rpow_le_rpow_left_iff one_lt_two).mp hrpow)
    · simp [hf]

/-- Feasibility of the auxiliary entropy order constraint is a spectral-norm bound
after conjugation by the inverse square root on the support. -/
private theorem hRFeasible_iff_norm (ρ : SubnormalizedState a) (lam : ℝ) :
    ρ.hRFeasible lam ↔
      ‖psdInvSqrt ρ.matrix ρ.pos.isHermitian * supportProjector ρ.matrix ρ.pos *
        psdInvSqrt ρ.matrix ρ.pos.isHermitian‖ ≤ Real.rpow 2 lam := by
  have hKP : psdInvSqrt ρ.matrix ρ.pos.isHermitian * supportProjector ρ.matrix ρ.pos =
      psdInvSqrt ρ.matrix ρ.pos.isHermitian := psdInvSqrt_mul_support ρ.pos
  have hPK : supportProjector ρ.matrix ρ.pos * psdInvSqrt ρ.matrix ρ.pos.isHermitian =
      psdInvSqrt ρ.matrix ρ.pos.isHermitian := support_mul_psdInvSqrt ρ.pos
  have hfix : supportProjector ρ.matrix ρ.pos *
      (psdInvSqrt ρ.matrix ρ.pos.isHermitian * supportProjector ρ.matrix ρ.pos *
        psdInvSqrt ρ.matrix ρ.pos.isHermitian) *
      supportProjector ρ.matrix ρ.pos =
      psdInvSqrt ρ.matrix ρ.pos.isHermitian * supportProjector ρ.matrix ρ.pos *
        psdInvSqrt ρ.matrix ρ.pos.isHermitian := by
    calc supportProjector ρ.matrix ρ.pos *
        (psdInvSqrt ρ.matrix ρ.pos.isHermitian * supportProjector ρ.matrix ρ.pos *
          psdInvSqrt ρ.matrix ρ.pos.isHermitian) * supportProjector ρ.matrix ρ.pos
        = (supportProjector ρ.matrix ρ.pos * psdInvSqrt ρ.matrix ρ.pos.isHermitian) *
          supportProjector ρ.matrix ρ.pos *
          (psdInvSqrt ρ.matrix ρ.pos.isHermitian * supportProjector ρ.matrix ρ.pos) := by
            noncomm_ring
      _ = psdInvSqrt ρ.matrix ρ.pos.isHermitian * supportProjector ρ.matrix ρ.pos *
          psdInvSqrt ρ.matrix ρ.pos.isHermitian := by
            simp only [hKP, hPK]
  have hXpos : (psdInvSqrt ρ.matrix ρ.pos.isHermitian * supportProjector ρ.matrix ρ.pos *
      psdInvSqrt ρ.matrix ρ.pos.isHermitian).PosSemidef := by
    have h := (psdInvSqrt_support_posSemidef ρ.pos).conjTranspose_mul_mul_same
      (psdInvSqrt ρ.matrix ρ.pos.isHermitian)
    rw [(psdInvSqrt_isHermitian ρ.matrix ρ.pos.isHermitian).eq] at h
    exact h
  have ht : 0 ≤ Real.rpow 2 lam := le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  have hred : psdInvSqrt ρ.matrix ρ.pos.isHermitian * supportProjector ρ.matrix ρ.pos *
        psdInvSqrt ρ.matrix ρ.pos.isHermitian ≤ (Real.rpow 2 lam : ℂ) •
          supportProjector ρ.matrix ρ.pos ↔
      psdInvSqrt ρ.matrix ρ.pos.isHermitian * supportProjector ρ.matrix ρ.pos *
        psdInvSqrt ρ.matrix ρ.pos.isHermitian ≤ (Real.rpow 2 lam : ℂ) • (1 : CMatrix a) :=
    order_supportProjector_iff (psdInvSqrt_support_posSemidef ρ.pos)
      (psdInvSqrt_support_le_one ρ.pos) (psdInvSqrt_support_idempotent ρ.pos) hfix _ ht
  change supportProjector ρ.matrix ρ.pos ≤ (Real.rpow 2 lam : ℂ) • ρ.matrix ↔ _
  have hiff : supportProjector ρ.matrix ρ.pos ≤ (Real.rpow 2 lam : ℂ) • ρ.matrix ↔ _ :=
    maxRelativeEntropyFeasible_iff_conj (psdInvSqrt_support_posSemidef ρ.pos) ρ.pos
      (supportProjector_supports ρ.matrix ρ.pos) lam
  rw [hiff]
  exact hred.trans (cMatrix_norm_le_iff_le_smul_one _ hXpos _ ht).symm

/-- The support projector conjugated by the inverse square root on the support has
positive operator norm for a nonzero state. -/
private theorem supportProjector_conj_norm_pos {ρ : SubnormalizedState a}
    (hρ : ρ.matrix ≠ 0) :
    0 < ‖psdInvSqrt ρ.matrix ρ.pos.isHermitian * supportProjector ρ.matrix ρ.pos *
      psdInvSqrt ρ.matrix ρ.pos.isHermitian‖ := by
  have hfix := supportProjector_fixes_of_supports ρ.pos ρ.pos (Matrix.Supports.refl ρ.matrix)
  have hKS : psdInvSqrt ρ.matrix ρ.pos.isHermitian * psdSqrt ρ.matrix =
      supportProjector ρ.matrix ρ.pos := by
    rw [supportProjector_apply, psdInvSqrt_support_eq ρ.pos]
    exact psdInvSqrt_mul_psdSqrt_eq_support ρ.pos
  have hSK : psdSqrt ρ.matrix * psdInvSqrt ρ.matrix ρ.pos.isHermitian =
      supportProjector ρ.matrix ρ.pos := by
    rw [← psdInvSqrt_mul_psdSqrt ρ.pos]
    exact hKS
  have hPid : supportProjector ρ.matrix ρ.pos * supportProjector ρ.matrix ρ.pos =
      supportProjector ρ.matrix ρ.pos := psdInvSqrt_support_idempotent ρ.pos
  have hPrec : psdSqrt ρ.matrix *
      (psdInvSqrt ρ.matrix ρ.pos.isHermitian * supportProjector ρ.matrix ρ.pos *
        psdInvSqrt ρ.matrix ρ.pos.isHermitian) * psdSqrt ρ.matrix =
      supportProjector ρ.matrix ρ.pos := by
    calc psdSqrt ρ.matrix *
        (psdInvSqrt ρ.matrix ρ.pos.isHermitian * supportProjector ρ.matrix ρ.pos *
          psdInvSqrt ρ.matrix ρ.pos.isHermitian) * psdSqrt ρ.matrix
        = (psdSqrt ρ.matrix * psdInvSqrt ρ.matrix ρ.pos.isHermitian) *
          supportProjector ρ.matrix ρ.pos *
          (psdInvSqrt ρ.matrix ρ.pos.isHermitian * psdSqrt ρ.matrix) := by
            noncomm_ring
      _ = supportProjector ρ.matrix ρ.pos * supportProjector ρ.matrix ρ.pos *
          supportProjector ρ.matrix ρ.pos := by rw [hSK, hKS]
      _ = supportProjector ρ.matrix ρ.pos := by simp only [hPid]
  apply norm_pos_iff.mpr
  intro hzero
  apply hρ
  have hP0 : supportProjector ρ.matrix ρ.pos = 0 := by
    calc supportProjector ρ.matrix ρ.pos
        = psdSqrt ρ.matrix *
          (psdInvSqrt ρ.matrix ρ.pos.isHermitian * supportProjector ρ.matrix ρ.pos *
            psdInvSqrt ρ.matrix ρ.pos.isHermitian) * psdSqrt ρ.matrix := hPrec.symm
      _ = 0 := by rw [hzero]; simp
  calc ρ.matrix = supportProjector ρ.matrix ρ.pos * ρ.matrix := hfix.1.symm
    _ = 0 := by rw [hP0]; simp

/-- Spectral-norm form of the auxiliary entropy on a nonzero state. -/
private theorem HR_eq_log2_opNorm_aux {ρ : SubnormalizedState a} (hρ : ρ.matrix ≠ 0) :
    ρ.HR = (QIT.log2 ‖psdInvSqrt ρ.matrix ρ.pos.isHermitian *
      supportProjector ρ.matrix ρ.pos *
      psdInvSqrt ρ.matrix ρ.pos.isHermitian‖ : EReal) := by
  set X := psdInvSqrt ρ.matrix ρ.pos.isHermitian * supportProjector ρ.matrix ρ.pos *
    psdInvSqrt ρ.matrix ρ.pos.isHermitian
  have hnormpos : 0 < ‖X‖ := supportProjector_conj_norm_pos hρ
  have hlog : (2 : ℝ) ^ QIT.log2 ‖X‖ = ‖X‖ := QIT.rpow_two_log2_pos hnormpos
  have hfeas : ρ.hRFeasible (QIT.log2 ‖X‖) :=
    (hRFeasible_iff_norm ρ _).mpr (le_of_eq hlog.symm)
  change sInf ρ.hRValueSet = (QIT.log2 ‖X‖ : EReal)
  apply le_antisymm
  · exact sInf_le (Set.mem_range.mpr ⟨_, dite_eq_left hfeas⟩)
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨lam, rfl⟩
    by_cases hf : ρ.hRFeasible lam
    · have hnormle := (hRFeasible_iff_norm ρ lam).mp hf
      have hrpow : (2 : ℝ) ^ QIT.log2 ‖X‖ ≤ (2 : ℝ) ^ lam := by
        rw [hlog]
        exact hnormle
      simpa [hf] using
        EReal.coe_le_coe_iff.mpr ((Real.rpow_le_rpow_left_iff one_lt_two).mp hrpow)
    · simp [hf]

/-- On a nonzero state, the real value of the auxiliary entropy `H_R` is itself a
feasible order scale: the support projector of `ρ` is bounded by `2^{H_R} • ρ`. -/
theorem hRFeasible_HR_toReal {ρ : SubnormalizedState a} (hρ : ρ.matrix ≠ 0) :
    ρ.hRFeasible ρ.HR.toReal := by
  have hnormpos := supportProjector_conj_norm_pos hρ
  rw [HR_eq_log2_opNorm_aux hρ, EReal.toReal_coe]
  exact (hRFeasible_iff_norm ρ _).mpr (le_of_eq (QIT.rpow_two_log2_pos hnormpos).symm)

/-- Internal real-valued branch of the max-entropy of a subnormalized state,
`H_max(A)_ρ = 2 log₂ Tr[ρ^{1/2}]`
[Tomamichel2015FiniteResources, calculus.tex:187-201], also
BertaChristandlRenner2009Qrst, QRST_v18.tex:779.

The `1/2`-power trace is taken through `psdTracePower`, so the zero state has
raw value `0`, which is not the canonical value; source-facing code must use
`SubnormalizedState.maxEntropy`, or `maxEntropyFinite` after supplying a
nonzero-state proof. -/
def maxEntropyRaw (ρ : SubnormalizedState a) : ℝ :=
  2 * QIT.log2 (psdTracePower ρ.matrix ρ.pos (1 / 2 : ℝ))

/-- Finite real branch of the max-entropy of a subnormalized state.

The nonzero proof prevents callers from silently projecting the canonical
extended-real zero-state value `⊥` to an arbitrary real number. -/
def maxEntropyFinite (ρ : SubnormalizedState a) (_hρ : ρ.matrix ≠ 0) : ℝ :=
  ρ.maxEntropyRaw

/-- Canonical max-entropy of a subnormalized state.  The zero state has value
`⊥`; every nonzero state uses the finite real branch. -/
def maxEntropy (ρ : SubnormalizedState a) : EReal :=
  if hρ : ρ.matrix = 0 then ⊥ else (ρ.maxEntropyFinite hρ : EReal)

@[simp]
theorem maxEntropy_eq_bot_of_matrix_eq_zero
    {ρ : SubnormalizedState a} (hρ : ρ.matrix = 0) : ρ.maxEntropy = ⊥ := by
  simp [SubnormalizedState.maxEntropy, hρ]

@[simp]
theorem maxEntropy_eq_coe_finite_of_matrix_ne_zero
    {ρ : SubnormalizedState a} (hρ : ρ.matrix ≠ 0) :
    ρ.maxEntropy = (ρ.maxEntropyFinite hρ : EReal) := by
  simp [SubnormalizedState.maxEntropy, hρ]

/-- Unrestricted real-valued infimum helper for subnormalized smooth
max-entropy.

This totalized `sInf` surface is internal. Source-facing uses must call
`smoothMaxEntropy` with the finite-domain hypotheses from
[Tomamichel2015FiniteResources, calculus.tex:386-396] and
[Tomamichel2015FiniteResources, calculus.tex:418-442]. -/
def smoothMaxEntropyRaw (ρ : SubnormalizedState a) (ε : ℝ) : ℝ :=
  sInf {h : ℝ | ∃ ρ' : SubnormalizedState a, ρ.purifiedBall ε ρ' ∧ h = ρ'.maxEntropyRaw}

/-- Canonical finite-domain subnormalized smooth max-entropy.

The explicit radius hypotheses are the source convention from
[Tomamichel2015FiniteResources, calculus.tex:386-396], while the entropy
optimization is [Tomamichel2015FiniteResources, calculus.tex:418-442]. -/
def smoothMaxEntropy (ρ : SubnormalizedState a) (ε : ℝ)
    (_hε_nonneg : 0 ≤ ε)
    (_hε_lt : ε < Real.sqrt ρ.matrix.trace.re) : ℝ :=
  ρ.smoothMaxEntropyRaw ε

@[simp]
theorem smoothMaxEntropy_eq_raw (ρ : SubnormalizedState a) (ε : ℝ)
    (hε_nonneg : 0 ≤ ε) (hε_lt : ε < Real.sqrt ρ.matrix.trace.re) :
    ρ.smoothMaxEntropy ε hε_nonneg hε_lt = ρ.smoothMaxEntropyRaw ε :=
  rfl

@[simp]
theorem smoothMaxEntropyRaw_eq (ρ : SubnormalizedState a) (ε : ℝ) :
    ρ.smoothMaxEntropyRaw ε =
      sInf {h : ℝ | ∃ ρ' : SubnormalizedState a, ρ.purifiedBall ε ρ' ∧ h = ρ'.maxEntropyRaw} :=
  rfl

@[simp]
theorem smoothMaxEntropy_eq (ρ : SubnormalizedState a) (ε : ℝ)
    (hε_nonneg : 0 ≤ ε) (hε_lt : ε < Real.sqrt ρ.matrix.trace.re) :
    ρ.smoothMaxEntropy ε hε_nonneg hε_lt =
      sInf {h : ℝ | ∃ ρ' : SubnormalizedState a, ρ.purifiedBall ε ρ' ∧ h = ρ'.maxEntropyRaw} :=
  rfl

end SubnormalizedState

/-- The one-half power trace of a positive semidefinite matrix dominates the
square root of its trace: `√(Tr A) ≤ Tr[A^{1/2}]`, i.e. the square root is
superadditive on the (nonnegative) eigenvalues. -/
theorem sqrt_trace_re_le_psdTracePower_half {A : CMatrix a} (hA : A.PosSemidef) :
    Real.sqrt A.trace.re ≤ psdTracePower A hA (1 / 2 : ℝ) := by
  have hμ : ∀ i, 0 ≤ hA.isHermitian.eigenvalues i := fun i => hA.eigenvalues_nonneg i
  have htr : A.trace.re = ∑ i, hA.isHermitian.eigenvalues i := by
    have h := congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
    norm_num at h
    exact h
  rw [psdTracePower_eq_sum_eigenvalues_rpow, Real.sqrt_le_left
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hμ i) _), htr]
  have hsingle : ∀ i, hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ)
      ≤ ∑ j, hA.isHermitian.eigenvalues j ^ (1 / 2 : ℝ) :=
    fun i => Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hμ j) _) (Finset.mem_univ i)
  have hstep : ∀ i, hA.isHermitian.eigenvalues i ≤
      hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ) *
        ∑ j, hA.isHermitian.eigenvalues j ^ (1 / 2 : ℝ) := by
    intro i
    have h1 : hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ) *
        hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ) = hA.isHermitian.eigenvalues i := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (hμ i)]
    calc hA.isHermitian.eigenvalues i
        = hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ) *
            hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ) := h1.symm
      _ ≤ hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ) *
            ∑ j, hA.isHermitian.eigenvalues j ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (hsingle i) (Real.rpow_nonneg (hμ i) _)
  have hsum : ∑ i, hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ) *
        ∑ j, hA.isHermitian.eigenvalues j ^ (1 / 2 : ℝ)
      = (∑ i, hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [sq, Finset.sum_mul]
  calc ∑ i, hA.isHermitian.eigenvalues i
      ≤ ∑ i, hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ) *
          ∑ j, hA.isHermitian.eigenvalues j ^ (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ => hstep i
    _ = (∑ i, hA.isHermitian.eigenvalues i ^ (1 / 2 : ℝ)) ^ 2 := hsum

namespace SubnormalizedState

/-- The candidate values of the smooth max-entropy are bounded below: every
state `ρ'` in the purified-distance ball of radius `ε < √(Tr ρ)` has trace at
least `(√(Tr ρ) − ε)²`, hence `Tr[ρ'^{1/2}] ≥ √(Tr ρ) − ε > 0` and so
`H_max(ρ') ≥ 2 log₂ (√(Tr ρ) − ε)`. -/
theorem smoothMaxEntropyCandidate_bddBelow (ρ : SubnormalizedState a) {ε : ℝ}
    (hε_lt : ε < Real.sqrt ρ.matrix.trace.re) :
    BddBelow {h : ℝ | ∃ ρ' : SubnormalizedState a, ρ.purifiedBall ε ρ' ∧ h = ρ'.maxEntropyRaw} := by
  refine ⟨2 * QIT.log2 (Real.sqrt ρ.matrix.trace.re - ε), ?_⟩
  rintro h ⟨ρ', hball, hEq⟩
  rw [hEq]
  have htr := ρ.purifiedBall_trace_lower_bound ρ' hε_lt hball
  have hpos : 0 < Real.sqrt ρ.matrix.trace.re - ε := by linarith
  have hsqrt : Real.sqrt ρ.matrix.trace.re - ε ≤ Real.sqrt ρ'.matrix.trace.re := by
    rw [Real.le_sqrt' hpos]
    exact htr
  have hpower := sqrt_trace_re_le_psdTracePower_half ρ'.pos
  have hlog := log2_mono_of_pos hpos (hsqrt.trans hpower)
  exact mul_le_mul_of_nonneg_left hlog (by norm_num)

end SubnormalizedState

/-- The half-power trace of a subnormalized state dominates its trace:
`Tr[σ] ≤ Tr[σ^{1/2}]`, since every eigenvalue lies in `[0, 1]`. -/
private theorem trace_re_le_psdTracePower_half (σ : SubnormalizedState a) :
    σ.matrix.trace.re ≤ psdTracePower σ.matrix σ.pos (1 / 2 : ℝ) := by
  have hH : σ.matrix.IsHermitian := σ.pos.isHermitian
  have hsum : σ.matrix.trace.re = ∑ i, hH.eigenvalues i := by
    rw [hH.trace_eq_sum_eigenvalues]
    simp
  have hle : ∀ i, hH.eigenvalues i ≤ hH.eigenvalues i ^ (1 / 2 : ℝ) := by
    intro i
    have hnonneg : 0 ≤ hH.eigenvalues i := σ.pos.eigenvalues_nonneg i
    have hle1 : hH.eigenvalues i ≤ 1 := by
      calc
        hH.eigenvalues i ≤ ∑ j, hH.eigenvalues j :=
          Finset.single_le_sum (fun j _ => σ.pos.eigenvalues_nonneg j) (Finset.mem_univ i)
        _ = σ.matrix.trace.re := hsum.symm
        _ ≤ 1 := σ.trace_le_one
    exact Real.self_le_rpow_of_le_one hnonneg hle1 (by norm_num)
  calc
    σ.matrix.trace.re = ∑ i, hH.eigenvalues i := hsum
    _ ≤ ∑ i, hH.eigenvalues i ^ (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => hle i
    _ = psdTracePower σ.matrix σ.pos (1 / 2 : ℝ) :=
      (psdTracePower_eq_sum_eigenvalues_rpow σ.matrix σ.pos (1 / 2 : ℝ)).symm

/-- The candidate set of the smooth max-entropy of `ω` at radius `ε` is bounded
below: every `ω'` in the ball has trace at least `(√Tr ω − ε)² > 0`, hence
`H_max(ω') = 2 log₂ Tr[ω'^{1/2}] ≥ 2 log₂ Tr[ω'] ≥ 2 log₂ ((√Tr ω − ε)²)`. -/
private theorem smoothMaxEntropyCandidate_bddBelow_aux (ω : SubnormalizedState a) {ε : ℝ}
    (hεlt : ε < Real.sqrt ω.matrix.trace.re) :
    BddBelow {h : ℝ | ∃ ω' : SubnormalizedState a, ω.purifiedBall ε ω' ∧
      h = ω'.maxEntropyRaw} := by
  have hpos : 0 < Real.sqrt ω.matrix.trace.re - ε := sub_pos.mpr hεlt
  refine ⟨2 * log2 ((Real.sqrt ω.matrix.trace.re - ε) ^ 2), fun h hh => ?_⟩
  obtain ⟨ω', hball, rfl⟩ := hh
  have htr : (Real.sqrt ω.matrix.trace.re - ε) ^ 2 ≤ ω'.matrix.trace.re :=
    SubnormalizedState.purifiedBall_trace_lower_bound ω ω' hεlt hball
  have htrpos : 0 < ω'.matrix.trace.re :=
    SubnormalizedState.purifiedBall_trace_pos_of_lt_sqrt_trace ω ω' hεlt hball
  have hhalf : ω'.matrix.trace.re ≤ psdTracePower ω'.matrix ω'.pos (1 / 2 : ℝ) :=
    trace_re_le_psdTracePower_half ω'
  have hlog1 : log2 ((Real.sqrt ω.matrix.trace.re - ε) ^ 2) ≤ log2 ω'.matrix.trace.re :=
    log2_mono_of_pos (sq_pos_of_pos hpos) htr
  have hlog2 : log2 ω'.matrix.trace.re ≤ log2 (psdTracePower ω'.matrix ω'.pos (1 / 2 : ℝ)) :=
    log2_mono_of_pos htrpos hhalf
  show 2 * log2 ((Real.sqrt ω.matrix.trace.re - ε) ^ 2) ≤
    2 * log2 (psdTracePower ω'.matrix ω'.pos (1 / 2 : ℝ))
  exact mul_le_mul_of_nonneg_left (hlog1.trans hlog2) (by norm_num)

/-- Enlarging the center of a purified ball enlarges the smooth max-entropy:
if `ρ` is within purified distance `δ` of `ω`, then the `r`-ball around `ρ`
is contained in the `(r + δ)`-ball around `ω`, so for `r + δ ≤ ε₂` the
smooth max-entropy of `ω` at `ε₂` is at most that of `ρ` at `r`. -/
theorem smoothMaxEntropy_center_migration_le {ρ ω : SubnormalizedState a} {r δ ε₂ : ℝ}
    (hr0 : 0 ≤ r) (hr : r < Real.sqrt ρ.matrix.trace.re) (hε₂0 : 0 ≤ ε₂)
    (hε₂ : ε₂ < Real.sqrt ω.matrix.trace.re) (hdist : ρ.purifiedDistance ω ≤ δ)
    (hrδ : r + δ ≤ ε₂) :
    ω.smoothMaxEntropy ε₂ hε₂0 hε₂ ≤ ρ.smoothMaxEntropy r hr0 hr := by
  have hsub : {h : ℝ | ∃ ρ' : SubnormalizedState a, ρ.purifiedBall r ρ' ∧
      h = ρ'.maxEntropyRaw} ⊆ {h : ℝ | ∃ ω' : SubnormalizedState a, ω.purifiedBall ε₂ ω' ∧
      h = ω'.maxEntropyRaw} := by
    rintro h ⟨ρ', hball, rfl⟩
    exact ⟨ρ', SubnormalizedState.purifiedBall_mono hrδ
      (SubnormalizedState.purifiedBall_center_migration hdist hball), rfl⟩
  have hne : {h : ℝ | ∃ ρ' : SubnormalizedState a, ρ.purifiedBall r ρ' ∧
      h = ρ'.maxEntropyRaw}.Nonempty :=
    ⟨ρ.maxEntropyRaw, ρ, SubnormalizedState.purifiedBall_self_of_nonneg ρ hr0, rfl⟩
  have hbd := smoothMaxEntropyCandidate_bddBelow_aux ω hε₂
  show sInf {h : ℝ | ∃ ω' : SubnormalizedState a, ω.purifiedBall ε₂ ω' ∧
      h = ω'.maxEntropyRaw} ≤
    sInf {h : ℝ | ∃ ρ' : SubnormalizedState a, ρ.purifiedBall r ρ' ∧ h = ρ'.maxEntropyRaw}
  exact csInf_le_csInf hbd hne hsub

namespace State

/-- Source-facing max-entropy of a normalized state: the finite real branch of the
max-entropy of the embedded subnormalized state.  A normalized state has unit
trace and hence a nonzero matrix, so the nonzero-state proof is supplied here
rather than by the caller. -/
def maxEntropy (ρ : State a) : ℝ :=
  ρ.toSubnormalized.maxEntropyFinite (by simpa using ρ.density_matrix_ne_zero)

/-- Source-facing smooth max-entropy of a normalized state, mirroring
`State.smoothConditionalMinEntropy`: candidates remain subnormalized, as in the
finite-resource convention, and the smoothing radius is measured against the
unit trace of the embedded state, so the radius condition is `ε < 1`. -/
def smoothMaxEntropy (ρ : State a) (ε : ℝ)
    (hε_nonneg : 0 ≤ ε) (hε_lt : ε < 1) : ℝ :=
  ρ.toSubnormalized.smoothMaxEntropy ε hε_nonneg
    (ρ.epsilon_lt_sqrt_toSubnormalized_trace hε_lt)

end State

/-- The single diagonal entry of a subnormalized state on the one-point system is
a nonnegative real. -/
private theorem punit_matrix_unit_re_nonneg (σ : SubnormalizedState PUnit) :
    0 ≤ (σ.matrix PUnit.unit PUnit.unit).re := by
  have h := σ.trace_nonneg
  simp only [Matrix.trace, Fintype.sum_subsingleton _ PUnit.unit] at h
  exact h

/-- The single diagonal entry of a subnormalized state on the one-point system is
at most one. -/
private theorem punit_matrix_unit_re_le_one (σ : SubnormalizedState PUnit) :
    (σ.matrix PUnit.unit PUnit.unit).re ≤ 1 := by
  have h := σ.trace_le_one
  simp only [Matrix.trace, Fintype.sum_subsingleton _ PUnit.unit] at h
  exact h

/-- A subnormalized state on the one-point system is a real scalar multiple of the
identity. -/
private theorem punit_matrix_eq_smul_one (σ : SubnormalizedState PUnit) :
    σ.matrix = ((σ.matrix PUnit.unit PUnit.unit).re : ℂ) • (1 : CMatrix PUnit) := by
  have him : (σ.matrix PUnit.unit PUnit.unit).im = 0 := by
    have h := σ.trace_im_zero
    simp only [Matrix.trace, Fintype.sum_subsingleton _ PUnit.unit] at h
    exact h
  ext i j
  rw [Subsingleton.elim i PUnit.unit, Subsingleton.elim j PUnit.unit]
  show σ.matrix PUnit.unit PUnit.unit =
    ((σ.matrix PUnit.unit PUnit.unit).re : ℂ) * (1 : CMatrix PUnit) PUnit.unit PUnit.unit
  rw [Matrix.one_apply_eq, mul_one]
  apply Complex.ext <;> simp [him]

omit [Fintype a] in
/-- The identity tensor a scalar side state on the one-point system is a scalar
multiple of the identity. -/
private theorem identityTensorStateMatrix_eq_smul_one {c : ℝ}
    {σ : SubnormalizedState PUnit} (hσ : σ.matrix = (c : ℂ) • (1 : CMatrix PUnit)) :
    SubnormalizedState.identityTensorStateMatrix (a := a) σ =
      (c : ℂ) • (1 : CMatrix (Prod a PUnit)) := by
  rw [SubnormalizedState.identityTensorStateMatrix, hσ]
  simp only [Matrix.kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one]

/-- The trace norm of the positive square root of a positive semidefinite matrix is
its half-power trace. -/
private theorem traceNorm_psdSqrt_eq_half_power_trace (M : CMatrix a) (hM : M.PosSemidef) :
    traceNorm (psdSqrt M) = psdTracePower M hM (1 / 2 : ℝ) := by
  rw [traceNorm_posSemidef_eq_trace_re _ (psdSqrt_pos M), psdTracePower_eq, psdSqrt,
    CFC.sqrt_eq_rpow]
  rfl

/-- The half-power trace of the identity on the one-point system is one. -/
private theorem psdTracePower_one_half_punit.{w} :
    psdTracePower (1 : CMatrix PUnit.{w + 1}) Matrix.PosSemidef.one (1 / 2 : ℝ) = 1 := by
  have h := psdTracePower_diagonal_ofReal (a := PUnit.{w + 1}) (fun _ => (1 : ℝ))
    (fun _ => zero_le_one) (1 / 2 : ℝ)
  simp only [Complex.ofReal_one, Matrix.diagonal_one] at h
  exact h.trans (by simp)

/-- The square of the trace norm of `√τ' · √(c • 1)` is `c` times the square of the
half-power trace of `τ'`. -/
private theorem traceNorm_psdSqrt_mul_smul_one_sq {τ' : SubnormalizedState (Prod a PUnit)}
    {c : ℝ} (hc : 0 ≤ c) :
    (traceNorm (psdSqrt τ'.matrix * psdSqrt ((c : ℂ) • (1 : CMatrix (Prod a PUnit))))) ^ 2 =
      c * psdTracePower τ'.matrix τ'.pos (1 / 2 : ℝ) ^ 2 := by
  rw [psdSqrt_real_smul_one hc, Matrix.mul_smul, Matrix.mul_one,
    traceNorm_real_smul_eq (Real.sqrt_nonneg c), traceNorm_psdSqrt_eq_half_power_trace, mul_pow,
    Real.sq_sqrt hc]

/-- `log₂ (x²) = 2 log₂ x`. -/
private theorem log2_sq_eq_two_mul_log2 (x : ℝ) : log2 (x ^ 2) = 2 * log2 x := by
  unfold log2
  rw [Real.log_pow]
  ring

/-- The conditional max-entropy of a subnormalized state on a system tensored with a
one-point system equals its max-entropy: every side state on the one-point system is a
scalar `c • 1` with `0 ≤ c ≤ 1`, and the supremum over the side states is attained at
`c = 1`. -/
private theorem conditionalMaxEntropyRaw_eq_maxEntropyRaw_punit
    (τ' : SubnormalizedState (Prod a PUnit)) :
    τ'.conditionalMaxEntropyRaw = τ'.maxEntropyRaw := by
  have ht0 : 0 ≤ psdTracePower τ'.matrix τ'.pos (1 / 2 : ℝ) := psdTracePower_nonneg _ _ _
  -- the squared trace norm of the fidelity candidate, rewritten in terms of the scalar
  have hrew : ∀ (c : ℝ) (σ : SubnormalizedState PUnit),
      σ.matrix = (c : ℂ) • (1 : CMatrix PUnit) →
      (traceNorm (psdSqrt τ'.matrix *
          psdSqrt (SubnormalizedState.identityTensorStateMatrix (a := a) σ))) ^ 2 =
        c * psdTracePower τ'.matrix τ'.pos (1 / 2 : ℝ) ^ 2 := by
    intro c σ hσ
    have hc : 0 ≤ c := by
      have h := punit_matrix_unit_re_nonneg σ
      rw [hσ] at h
      simpa using h
    rw [identityTensorStateMatrix_eq_smul_one hσ]
    exact traceNorm_psdSqrt_mul_smul_one_sq hc
  have hcand : ∀ (c : ℝ) (σ : SubnormalizedState PUnit),
      σ.matrix = (c : ℂ) • (1 : CMatrix PUnit) →
      τ'.conditionalMaxEntropyFidelityCandidate σ =
        log2 (c * psdTracePower τ'.matrix τ'.pos (1 / 2 : ℝ) ^ 2) := by
    intro c σ hσ
    unfold SubnormalizedState.conditionalMaxEntropyFidelityCandidate
    rw [hrew c σ hσ]
  -- every element of the supremum set is at most the max-entropy
  have hub : ∀ h ∈ {h : ℝ | ∃ σ : SubnormalizedState PUnit,
      0 < (traceNorm (psdSqrt τ'.matrix *
        psdSqrt (SubnormalizedState.identityTensorStateMatrix (a := a) σ))) ^ 2 ∧
      h = τ'.conditionalMaxEntropyFidelityCandidate σ},
      h ≤ 2 * log2 (psdTracePower τ'.matrix τ'.pos (1 / 2 : ℝ)) := by
    intro h hh
    obtain ⟨σ, hpos, rfl⟩ := hh
    have hσ := punit_matrix_eq_smul_one σ
    rw [hrew _ σ hσ] at hpos
    rw [hcand _ σ hσ]
    have hsq : 0 ≤ psdTracePower τ'.matrix τ'.pos (1 / 2 : ℝ) ^ 2 :=
      sq_nonneg (psdTracePower τ'.matrix τ'.pos (1 / 2 : ℝ))
    have htpos : 0 < psdTracePower τ'.matrix τ'.pos (1 / 2 : ℝ) ^ 2 := by
      rcases hsq.eq_or_lt with h | h
      · rw [← h, mul_zero] at hpos
        exact absurd hpos (lt_irrefl 0)
      · exact h
    have hle : (σ.matrix PUnit.unit PUnit.unit).re *
        psdTracePower τ'.matrix τ'.pos (1 / 2 : ℝ) ^ 2 ≤
        1 * psdTracePower τ'.matrix τ'.pos (1 / 2 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (punit_matrix_unit_re_le_one σ) hsq
    have hlog := log2_mono_of_pos hpos hle
    rw [one_mul, log2_sq_eq_two_mul_log2] at hlog
    exact hlog
  unfold SubnormalizedState.maxEntropyRaw
  rw [SubnormalizedState.conditionalMaxEntropyRaw_eq]
  by_cases htz : psdTracePower τ'.matrix τ'.pos (1 / 2 : ℝ) = 0
  · have hempty : {h : ℝ | ∃ σ : SubnormalizedState PUnit,
        0 < (traceNorm (psdSqrt τ'.matrix *
          psdSqrt (SubnormalizedState.identityTensorStateMatrix (a := a) σ))) ^ 2 ∧
        h = τ'.conditionalMaxEntropyFidelityCandidate σ} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro h hh
      obtain ⟨σ, hpos, _⟩ := hh
      rw [hrew _ σ (punit_matrix_eq_smul_one σ), htz] at hpos
      simp at hpos
    have hsup := (congrArg sSup hempty).trans Real.sSup_empty
    rw [hsup, htz]
    simp [log2]
  · have htpos : 0 < psdTracePower τ'.matrix τ'.pos (1 / 2 : ℝ) :=
      lt_of_le_of_ne ht0 (Ne.symm htz)
    have hunit : State.unit.toSubnormalized.matrix = ((1 : ℝ) : ℂ) • (1 : CMatrix PUnit) := by
      ext i j
      simp [State.toSubnormalized, State.unit]
    have hmem : 2 * log2 (psdTracePower τ'.matrix τ'.pos (1 / 2 : ℝ)) ∈
        {h : ℝ | ∃ σ : SubnormalizedState PUnit,
          0 < (traceNorm (psdSqrt τ'.matrix *
            psdSqrt (SubnormalizedState.identityTensorStateMatrix (a := a) σ))) ^ 2 ∧
          h = τ'.conditionalMaxEntropyFidelityCandidate σ} := by
      refine ⟨State.unit.toSubnormalized, ?_, ?_⟩
      · rw [hrew _ _ hunit, one_mul]
        exact sq_pos_of_pos htpos
      · rw [hcand _ _ hunit, one_mul, log2_sq_eq_two_mul_log2]
    exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

/-- Tensoring with the unit state on the one-point system as a matrix map: the
conjugation by the basis isometry `i ↦ (i, PUnit.unit)`. -/
private def prodUnitMap (a : Type u) [Fintype a] [DecidableEq a] : MatrixMap a (Prod a PUnit) :=
  MatrixMap.ofReferenceIsometry
    (ReferenceIsometry.ofInjective (fun i : a => (i, PUnit.unit))
      (fun _ _ h => (Prod.mk.inj h).1))

/-- Tensoring with a state is trace nonincreasing and completely positive. -/
private theorem prodUnitMap_traceNonincreasingCP (a : Type u) [Fintype a] [DecidableEq a] :
    (prodUnitMap a).TraceNonincreasingCP :=
  MatrixMap.ofReferenceIsometry_traceNonincreasingCP _

/-- Conjugation by the basis isometry `i ↦ (i, PUnit.unit)` tensors with the identity
on the one-point system. -/
private theorem ofInjective_prod_unit_mul_conjTranspose (X : CMatrix a) :
    (ReferenceIsometry.ofInjective (fun i : a => (i, PUnit.unit))
        (fun _ _ h => (Prod.mk.inj h).1)).matrix * X *
      Matrix.conjTranspose (ReferenceIsometry.ofInjective (fun i : a => (i, PUnit.unit))
        (fun _ _ h => (Prod.mk.inj h).1)).matrix =
    Matrix.kronecker X (1 : CMatrix PUnit) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  rw [Subsingleton.elim u PUnit.unit, Subsingleton.elim v PUnit.unit]
  show ∑ k : a, (∑ l : a, (if (i, PUnit.unit) = (l, PUnit.unit) then (1 : ℂ) else 0) * X l k) *
      starRingEnd ℂ (if (j, PUnit.unit) = (k, PUnit.unit) then (1 : ℂ) else 0) =
    X i j * (1 : CMatrix PUnit) PUnit.unit PUnit.unit
  simp

/-- Applying the tensoring map to a subnormalized state tensors it with the unit
subnormalized state. -/
private theorem applyTraceNonincreasingCP_prodUnitMap (s : SubnormalizedState a) :
    s.applyTraceNonincreasingCP (prodUnitMap a) (prodUnitMap_traceNonincreasingCP a) =
      s.prod State.unit.toSubnormalized := by
  apply SubnormalizedState.ext
  rw [SubnormalizedState.applyTraceNonincreasingCP_matrix]
  show MatrixMap.ofReferenceIsometry _ s.matrix = Matrix.kronecker s.matrix (1 : CMatrix PUnit)
  rw [MatrixMap.ofReferenceIsometry_apply]
  exact ofInjective_prod_unit_mul_conjTranspose s.matrix

/-- Tensoring both arguments with the unit state on the one-point system transports
purified-distance balls. -/
private theorem purifiedBall_prod_unit {ρ τ : SubnormalizedState a} {ε : ℝ}
    (h : ρ.purifiedBall ε τ) :
    (ρ.prod State.unit.toSubnormalized).purifiedBall ε
      (τ.prod State.unit.toSubnormalized) := by
  have hball := SubnormalizedState.purifiedBall_of_traceNonincreasingCP
    (Φ := prodUnitMap a) (prodUnitMap_traceNonincreasingCP a) h
  rw [applyTraceNonincreasingCP_prodUnitMap, applyTraceNonincreasingCP_prodUnitMap] at hball
  exact hball

/-- Embedding a product with the unit state into the subnormalized states is the
product of the embeddings. -/
private theorem toSubnormalized_prod_unit (ρ : State a) :
    (ρ.prod (State.unit : State PUnit)).toSubnormalized =
      ρ.toSubnormalized.prod State.unit.toSubnormalized := by
  apply SubnormalizedState.ext
  rfl

/-- The marginal on the first system of a product with the unit state recovers the
first factor. -/
private theorem marginalA_prod_unit (s : SubnormalizedState a) :
    (s.prod State.unit.toSubnormalized).marginalA = s := by
  apply SubnormalizedState.ext
  rw [SubnormalizedState.marginalA_matrix, SubnormalizedState.partialTraceB_prod,
    State.toSubnormalized_trace, matrixScale_one]

/-- A subnormalized state on a system tensored with a one-point system is the
product of its marginal with the identity. -/
private theorem matrix_eq_kronecker_marginalA_one (τ' : SubnormalizedState (Prod a PUnit)) :
    τ'.matrix = Matrix.kronecker τ'.marginalA.matrix (1 : CMatrix PUnit) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  rw [Subsingleton.elim u PUnit.unit, Subsingleton.elim v PUnit.unit]
  show τ'.matrix (i, PUnit.unit) (j, PUnit.unit) =
    (∑ k : PUnit, τ'.matrix (i, k) (j, k)) * (1 : CMatrix PUnit) PUnit.unit PUnit.unit
  simp

/-- The power trace does not depend on the positive semidefiniteness proof. -/
private theorem psdTracePower_congr_of_matrix_eq {M N : CMatrix a} (hM : M.PosSemidef)
    (hN : N.PosSemidef) (h : M = N) (p : ℝ) : psdTracePower M hM p = psdTracePower N hN p := by
  subst h
  rfl

/-- The max-entropy only depends on the marginal towards the nontrivial system. -/
private theorem maxEntropyRaw_marginalA (τ' : SubnormalizedState (Prod a PUnit)) :
    τ'.maxEntropyRaw = τ'.marginalA.maxEntropyRaw := by
  unfold SubnormalizedState.maxEntropyRaw
  apply congrArg (fun x : ℝ => 2 * log2 x)
  have hstep : psdTracePower (Matrix.kronecker τ'.marginalA.matrix (1 : CMatrix PUnit))
      (τ'.marginalA.pos.kronecker Matrix.PosSemidef.one) (1 / 2 : ℝ) =
      psdTracePower τ'.marginalA.matrix τ'.marginalA.pos (1 / 2 : ℝ) := by
    rw [psdTracePower_kronecker τ'.marginalA.pos Matrix.PosSemidef.one
      (by norm_num : (0 : ℝ) ≤ 1 / 2), psdTracePower_one_half_punit, mul_one]
  exact (psdTracePower_congr_of_matrix_eq τ'.pos _ (matrix_eq_kronecker_marginalA_one τ') _).trans hstep

/-- The max-entropy is unchanged by tensoring with the unit state. -/
private theorem maxEntropyRaw_prod_unit (τ : SubnormalizedState a) :
    (τ.prod State.unit.toSubnormalized).maxEntropyRaw = τ.maxEntropyRaw := by
  unfold SubnormalizedState.maxEntropyRaw
  apply congrArg (fun x : ℝ => 2 * log2 x)
  have hunit : psdTracePower State.unit.toSubnormalized.matrix
      State.unit.toSubnormalized.pos (1 / 2 : ℝ) = 1 := psdTracePower_one_half_punit
  show psdTracePower (Matrix.kronecker τ.matrix State.unit.toSubnormalized.matrix)
      (τ.pos.kronecker State.unit.toSubnormalized.pos) (1 / 2 : ℝ) =
    psdTracePower τ.matrix τ.pos (1 / 2 : ℝ)
  rw [psdTracePower_kronecker τ.pos State.unit.toSubnormalized.pos
    (by norm_num : (0 : ℝ) ≤ 1 / 2), hunit, mul_one]

namespace State

/-- The smooth max-entropy of a normalized state equals the smooth conditional
max-entropy of its product with the unit state on a one-point system.  Indeed, every
subnormalized state on `A × PUnit` is `τ_A ⊗ 1`, its conditional max-entropy is the
max-entropy of `τ_A` (the side states on the one-point system are the scalars
`c • 1`, `0 ≤ c ≤ 1`, and the supremum is attained at `c = 1`), and the purified
balls correspond through `τ ↦ τ ⊗ unit`. -/
theorem smoothMaxEntropy_eq_smoothConditionalMaxEntropy_prod_unit (ρ : State a) {ε : ℝ}
    (hε_nonneg : 0 ≤ ε) (hε_lt : ε < 1) :
    ρ.smoothMaxEntropy ε hε_nonneg hε_lt =
      (ρ.prod (State.unit : State PUnit)).smoothConditionalMaxEntropy ε hε_nonneg hε_lt := by
  have hcenter : (ρ.prod (State.unit : State PUnit)).toSubnormalized =
      ρ.toSubnormalized.prod State.unit.toSubnormalized :=
    toSubnormalized_prod_unit ρ
  have hsets : {h : ℝ | ∃ τ : SubnormalizedState a,
        ρ.toSubnormalized.purifiedBall ε τ ∧ h = τ.maxEntropyRaw} =
      {h : ℝ | ∃ τ' : SubnormalizedState (Prod a PUnit),
        (ρ.prod (State.unit : State PUnit)).toSubnormalized.purifiedBall ε τ' ∧
        h = τ'.conditionalMaxEntropyRaw} := by
    ext h
    constructor
    · rintro ⟨τ, hball, rfl⟩
      refine ⟨τ.prod State.unit.toSubnormalized, ?_, ?_⟩
      · rw [hcenter]
        exact purifiedBall_prod_unit hball
      · rw [conditionalMaxEntropyRaw_eq_maxEntropyRaw_punit, maxEntropyRaw_prod_unit]
    · rintro ⟨τ', hball, rfl⟩
      refine ⟨τ'.marginalA, ?_, ?_⟩
      · have hb := SubnormalizedState.purifiedBall_marginalA_of_purifiedBall
          (ρ := (ρ.prod (State.unit : State PUnit)).toSubnormalized) (σ := τ') hball
        rwa [hcenter, marginalA_prod_unit] at hb
      · rw [conditionalMaxEntropyRaw_eq_maxEntropyRaw_punit, maxEntropyRaw_marginalA]
  show sInf {h : ℝ | ∃ τ : SubnormalizedState a,
      ρ.toSubnormalized.purifiedBall ε τ ∧ h = τ.maxEntropyRaw} =
    sInf {h : ℝ | ∃ τ' : SubnormalizedState (Prod a PUnit),
      (ρ.prod (State.unit : State PUnit)).toSubnormalized.purifiedBall ε τ' ∧
      h = τ'.conditionalMaxEntropyRaw}
  rw [hsets]

end State

namespace SubnormalizedState

/-- The conditional min-entropy of a subnormalized state `ρ_AB` given a
normalized state `σ_B`: `H_min(A|B)_{ρ|σ} = -D_max(ρ_AB ‖ 1_A ⊗ σ_B)`, the
negated max-relative entropy with respect to the reference `1_A ⊗ σ_B`
[Tomamichel2015FiniteResources, calculus.tex:78-92], also
BertaChristandlRenner2009Qrst, QRST_v18.tex:791. -/
def conditionalMinEntropyGivenE (ρ : SubnormalizedState (Prod a b)) (σ : State b) : EReal :=
  -(ρ.maxRelativeEntropyE (identityTensorStateMatrix (a := a) σ.toSubnormalized))

/-- The reference `1_A ⊗ σ_B` of `conditionalMinEntropyGivenE` spelled with the
normalized-state constructor `State.identityTensorStateMatrix`; both spellings
denote the same matrix `1_A ⊗ σ_B.matrix`. -/
theorem conditionalMinEntropyGivenE_eq (ρ : SubnormalizedState (Prod a b))
    (σ : State b) :
    ρ.conditionalMinEntropyGivenE σ =
      -(ρ.maxRelativeEntropyE (State.identityTensorStateMatrix (a := a) σ)) :=
  rfl

/-- Feasible-scale bridge for the conditional min-entropy given a state: a
feasible order scale `lam` for `D_max(ρ_AB ‖ 1_A ⊗ σ_B)` bounds
`H_min(A|B)_{ρ|σ} = -D_max(ρ_AB ‖ 1_A ⊗ σ_B)` from below by `-lam`. -/
theorem conditionalMinEntropyGivenE_ge_of_feasible (ρ : SubnormalizedState (Prod a b))
    (σ : State b) (lam : ℝ)
    (h : ρ.maxRelativeEntropyFeasible (identityTensorStateMatrix (a := a) σ.toSubnormalized) lam) :
    -(lam : EReal) ≤ ρ.conditionalMinEntropyGivenE σ := by
  rw [conditionalMinEntropyGivenE, EReal.neg_le_neg_iff]
  exact maxRelativeEntropyE_le_candidate _ _ _ h

end SubnormalizedState

/-! ## Pinch distance bounds and the spectral filter -/

/-- Gram identity for a positive semidefinite sandwich: for any positive
semidefinite matrix `P` (no contraction hypothesis is needed), the trace norm of
the product `√ρ · √(P ρ P)` equals the real trace of `P ρ`.

Indeed `√ρ` and `√(P ρ P)` are Hermitian, so
`(√ρ √(PρP)) (√ρ √(PρP))ᴴ = √ρ (P ρ P) √ρ = (√ρ P √ρ)²`, and `√ρ P √ρ` is
positive semidefinite as a conjugate of `P`; hence `‖√ρ √(PρP)‖₁ = Tr[√ρ P √ρ]`,
which equals `Tr[P ρ]` by cyclicity of the trace and `√ρ √ρ = ρ`. -/
theorem traceNorm_psdSqrt_mul_psdSqrt_pinch (ρ : SubnormalizedState a) (P : CMatrix a)
    (hP : P.PosSemidef) :
    traceNorm (psdSqrt ρ.matrix * psdSqrt (P * ρ.matrix * P)) = (P * ρ.matrix).trace.re := by
  have hX : ρ.matrix.PosSemidef := ρ.pos
  have hY : (P * ρ.matrix * P).PosSemidef := by
    simpa only [hP.isHermitian.eq] using hX.conjTranspose_mul_mul_same P
  have hSh : (psdSqrt ρ.matrix).IsHermitian := psdSqrt_isHermitian ρ.matrix
  have hTh : (psdSqrt (P * ρ.matrix * P)).IsHermitian := psdSqrt_isHermitian _
  have hSS : psdSqrt ρ.matrix * psdSqrt ρ.matrix = ρ.matrix :=
    psdSqrt_mul_self_of_posSemidef hX
  have hTT : psdSqrt (P * ρ.matrix * P) * psdSqrt (P * ρ.matrix * P) = P * ρ.matrix * P :=
    psdSqrt_mul_self_of_posSemidef hY
  -- Step 1: `M Mᴴ = √ρ (PρP) √ρ` using that both square roots are Hermitian.
  have hMM : (psdSqrt ρ.matrix * psdSqrt (P * ρ.matrix * P)) *
      Matrix.conjTranspose (psdSqrt ρ.matrix * psdSqrt (P * ρ.matrix * P)) =
      psdSqrt ρ.matrix * (P * ρ.matrix * P) * psdSqrt ρ.matrix := by
    rw [Matrix.conjTranspose_mul, hSh.eq, hTh.eq]
    calc psdSqrt ρ.matrix * psdSqrt (P * ρ.matrix * P) *
          (psdSqrt (P * ρ.matrix * P) * psdSqrt ρ.matrix)
        = psdSqrt ρ.matrix * (psdSqrt (P * ρ.matrix * P) * psdSqrt (P * ρ.matrix * P)) *
            psdSqrt ρ.matrix := by noncomm_ring
      _ = psdSqrt ρ.matrix * (P * ρ.matrix * P) * psdSqrt ρ.matrix := by rw [hTT]
  -- Step 2: `√ρ P √ρ` is positive semidefinite as a conjugate of `P`.
  have hZ : (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).PosSemidef := by
    have h := hP.mul_mul_conjTranspose_same (psdSqrt ρ.matrix)
    rw [hSh.eq] at h
    exact h
  -- Step 3: `√ρ (PρP) √ρ = (√ρ P √ρ)²`.
  have hZZ : psdSqrt ρ.matrix * (P * ρ.matrix * P) * psdSqrt ρ.matrix =
      (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) *
        (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) := by
    calc psdSqrt ρ.matrix * (P * ρ.matrix * P) * psdSqrt ρ.matrix
        = psdSqrt ρ.matrix * (P * (psdSqrt ρ.matrix * psdSqrt ρ.matrix) * P) *
            psdSqrt ρ.matrix := by rw [hSS]
      _ = (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) *
            (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) := by noncomm_ring
  -- Step 4: the positive semidefinite square root of the square of a positive
  -- semidefinite matrix is the matrix itself.
  have hsZZ : psdSqrt ((psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) *
      (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix)) =
      psdSqrt ρ.matrix * P * psdSqrt ρ.matrix :=
    CFC.sqrt_unique rfl hZ.nonneg
  rw [traceNorm_eq_trace_psdSqrt_mul_conjTranspose, hMM, hZZ, hsZZ]
  -- Step 5: cyclicity of the trace.
  have htr : (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).trace = (P * ρ.matrix).trace := by
    rw [Matrix.trace_mul_cycle, hSS, Matrix.trace_mul_comm]
  exact congrArg Complex.re htr

omit [DecidableEq a] in
/-- Algebraic core of the pinched trace-norm identity: for Hermitian `S` and `T`
with `T * T = P * R * P` and `S * S = R`, the matrix `M = S * T` satisfies
`M * M† = (S * P * S) * (S * P * S)`. -/
private theorem mul_conjTranspose_mul_psdSqrt_pinch {S T P R : CMatrix a}
    (hSh : Matrix.conjTranspose S = S) (hTh : Matrix.conjTranspose T = T)
    (hTsq : T * T = P * R * P) (hSS : S * S = R) :
    (S * T) * Matrix.conjTranspose (S * T) = (S * P * S) * (S * P * S) := by
  rw [Matrix.conjTranspose_mul, hTh, hSh]
  calc
    S * T * (T * S) = S * (T * T) * S := by noncomm_ring
    _ = S * (P * R * P) * S := by rw [hTsq]
    _ = S * P * R * P * S := by noncomm_ring
    _ = S * P * (S * S) * P * S := by rw [← hSS]
    _ = S * P * S * (S * P * S) := by noncomm_ring

/-- Trace norm of the product of the positive square root of a positive
semidefinite matrix `R` with the positive square root of its two-sided
compression by a positive semidefinite matrix `P`: `‖√R √(P R P)‖₁ = Tr[P R]`.

Indeed, for `M = √R √(P R P)` one has `M M† = √R (P R P) √R = (√R P √R)²`, so
`‖M‖₁ = Tr √(M M†) = Tr[√R P √R] = Tr[P R]`. -/
private theorem traceNorm_psdSqrt_mul_psdSqrt_pinch_matrix {R P : CMatrix a} (hR : R.PosSemidef)
    (hP : P.PosSemidef) :
    traceNorm (psdSqrt R * psdSqrt (P * R * P)) = ((P * R).trace).re := by
  have hPRP : (P * R * P).PosSemidef := by
    have h := hR.conjTranspose_mul_mul_same P
    rwa [hP.isHermitian.eq] at h
  have hTsq : psdSqrt (P * R * P) * psdSqrt (P * R * P) = P * R * P :=
    psdSqrt_mul_self_of_posSemidef hPRP
  have hSS : psdSqrt R * psdSqrt R = R := psdSqrt_mul_self_of_posSemidef hR
  have hSh : Matrix.conjTranspose (psdSqrt R) = psdSqrt R := (psdSqrt_isHermitian R).eq
  have hSPS : (psdSqrt R * P * psdSqrt R).PosSemidef := by
    have h := hP.conjTranspose_mul_mul_same (psdSqrt R)
    rwa [hSh] at h
  have hMM := mul_conjTranspose_mul_psdSqrt_pinch hSh (psdSqrt_isHermitian (P * R * P)).eq
    hTsq hSS
  rw [traceNorm_eq_trace_psdSqrt_mul_conjTranspose, hMM]
  have hsq : psdSqrt ((psdSqrt R * P * psdSqrt R) * (psdSqrt R * P * psdSqrt R)) =
      psdSqrt R * P * psdSqrt R :=
    CFC.sqrt_unique rfl hSPS.nonneg
  rw [hsq]
  calc
    ((psdSqrt R * P * psdSqrt R).trace).re = ((P * (psdSqrt R * psdSqrt R)).trace).re := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = ((P * R).trace).re := by rw [hSS]

/-- Body of `purifiedDistance_pinch_kronecker_one_eq_marginalA` with the
positivity and contraction proofs of `PA ⊗ 1` as explicit hypotheses. -/
private theorem purifiedDistance_pinch_kronecker_one_eq_marginalA_aux
    (ρ : SubnormalizedState (Prod a b)) (PA : CMatrix a) (hPA : PA.PosSemidef)
    (hPAle : PA ≤ 1)
    (hQ : (Matrix.kronecker PA (1 : CMatrix b)).PosSemidef)
    (hQle : Matrix.kronecker PA (1 : CMatrix b) ≤ 1) :
    ρ.purifiedDistance (ρ.pinch (Matrix.kronecker PA (1 : CMatrix b)) hQ hQle)
      = ρ.marginalA.purifiedDistance (ρ.marginalA.pinch PA hPA hPAle) := by
  have htrA : ρ.marginalA.matrix.trace.re = ρ.matrix.trace.re := by
    rw [SubnormalizedState.marginalA_matrix, partialTraceB_trace]
  have htrPinch : ((PA * ρ.marginalA.matrix * PA).trace).re =
      ((Matrix.kronecker PA (1 : CMatrix b) * ρ.matrix *
        Matrix.kronecker PA (1 : CMatrix b)).trace).re := by
    have h1 : (Matrix.kronecker PA (1 : CMatrix b) * ρ.matrix *
        Matrix.kronecker PA (1 : CMatrix b)).trace =
        (PA * ρ.marginalA.matrix * PA).trace := by
      rw [SubnormalizedState.marginalA_matrix]
      calc
        (Matrix.kronecker PA (1 : CMatrix b) * ρ.matrix *
            Matrix.kronecker PA (1 : CMatrix b)).trace =
            (partialTraceB (Matrix.kronecker PA (1 : CMatrix b) * ρ.matrix *
              Matrix.kronecker PA (1 : CMatrix b))).trace :=
            (partialTraceB_trace _).symm
        _ = (PA * partialTraceB ρ.matrix * PA).trace :=
            congrArg Matrix.trace (partialTraceB_leftKroneckerOne_sandwich ρ.matrix PA)
    exact congrArg Complex.re h1.symm
  have hnorm : traceNorm (psdSqrt ρ.matrix *
        psdSqrt (Matrix.kronecker PA (1 : CMatrix b) * ρ.matrix *
          Matrix.kronecker PA (1 : CMatrix b))) =
      traceNorm (psdSqrt ρ.marginalA.matrix * psdSqrt (PA * ρ.marginalA.matrix * PA)) := by
    rw [traceNorm_psdSqrt_mul_psdSqrt_pinch_matrix ρ.pos hQ,
      traceNorm_psdSqrt_mul_psdSqrt_pinch_matrix ρ.marginalA.pos hPA]
    refine congrArg Complex.re ?_
    calc
      (Matrix.kronecker PA (1 : CMatrix b) * ρ.matrix).trace =
          (ρ.matrix * Matrix.kronecker PA (1 : CMatrix b)).trace :=
        Matrix.trace_mul_comm _ _
      _ = (partialTraceB ρ.matrix * PA).trace :=
        trace_mul_kronecker_one_right_eq_partialTraceB ρ.matrix PA
      _ = (PA * partialTraceB ρ.matrix).trace := Matrix.trace_mul_comm _ _
      _ = (PA * ρ.marginalA.matrix).trace := by
        rw [SubnormalizedState.marginalA_matrix]
  have hF : ρ.generalizedFidelity
        (ρ.pinch (Matrix.kronecker PA (1 : CMatrix b)) hQ hQle) =
      ρ.marginalA.generalizedFidelity (ρ.marginalA.pinch PA hPA hPAle) := by
    rw [SubnormalizedState.generalizedFidelity_eq, SubnormalizedState.generalizedFidelity_eq,
      SubnormalizedState.pinch_matrix, SubnormalizedState.pinch_matrix, htrA, htrPinch, hnorm]
  rw [SubnormalizedState.purifiedDistance_eq, SubnormalizedState.purifiedDistance_eq, hF]

/-- Pinching by a Kronecker product `PA ⊗ 1` with a positive semidefinite
contraction `PA` does not change the purified distance to the pinched state
when both are replaced by their marginals on the first system:
`P(ρ_AB, (PA ⊗ 1) ρ_AB (PA ⊗ 1)) = P(ρ_A, PA ρ_A PA)`
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1019-1050] (the pinch identity
at line 1046).

Indeed, the two generalized fidelities agree term by term: the trace-norm
term is `‖√ρ √(PA ρ_A PA)‖₁ = Tr[PA ρ_A]` on the marginal and
`‖√ρ_AB √((PA ⊗ 1) ρ_AB (PA ⊗ 1))‖₁ = Tr[(PA ⊗ 1) ρ_AB] = Tr[PA ρ_A]` on the
bipartite state, the marginal has the same trace as the state, and the pinched
state has the same trace as the pinched marginal because pinching by `PA ⊗ 1`
commutes with taking the marginal. -/
theorem purifiedDistance_pinch_kronecker_one_eq_marginalA (ρ : SubnormalizedState (Prod a b))
    (PA : CMatrix a) (hPA : PA.PosSemidef) (hPAle : PA ≤ 1) :
    ρ.purifiedDistance (ρ.pinch (Matrix.kronecker PA (1 : CMatrix b))
      (hPA.kronecker Matrix.PosSemidef.one)
      (by simpa [Matrix.one_kronecker_one] using kronecker_mono_left hPAle Matrix.PosSemidef.one))
      = ρ.marginalA.purifiedDistance (ρ.marginalA.pinch PA hPA hPAle) :=
  purifiedDistance_pinch_kronecker_one_eq_marginalA_aux ρ PA hPA hPAle _ _

/-- Monotonicity of the real trace of a product with a fixed positive semidefinite
matrix on the right: `Y ≤ Z` implies `Tr[Y X] ≤ Tr[Z X]` for `X ≥ 0`. -/
private theorem trace_re_mul_mono_left {X Y Z : CMatrix a} (hX : X.PosSemidef)
    (hYZ : Y ≤ Z) : (Y * X).trace.re ≤ (Z * X).trace.re := by
  have h1 : (Z - Y).PosSemidef := Matrix.le_iff.mp hYZ
  have h2 : 0 ≤ (X * (Z - Y)).trace.re := cMatrix_trace_mul_posSemidef_re_nonneg hX h1
  have h3 : (X * (Z - Y)).trace.re = (Z * X).trace.re - (Y * X).trace.re := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.trace_mul_comm X Z,
      Matrix.trace_mul_comm X Y]
  rw [h3] at h2
  linarith

/-- Root fidelity of a subnormalized state with its pinch by a positive
semidefinite contraction `P`: `‖√ρ √(P ρ P)‖₁ = Tr[P ρ]`. -/
private theorem traceNorm_psdSqrt_mul_psdSqrt_of_pinch (ρ : SubnormalizedState a)
    {P : CMatrix a} (hP : P.PosSemidef) :
    traceNorm (psdSqrt ρ.matrix * psdSqrt (P * ρ.matrix * P)) = (P * ρ.matrix).trace.re := by
  have hSsq : psdSqrt ρ.matrix * psdSqrt ρ.matrix = ρ.matrix :=
    psdSqrt_mul_self_of_posSemidef ρ.pos
  have hSherm : (psdSqrt ρ.matrix).IsHermitian := psdSqrt_isHermitian ρ.matrix
  have hTherm : (psdSqrt (P * ρ.matrix * P)).IsHermitian :=
    psdSqrt_isHermitian (P * ρ.matrix * P)
  have hTpos : (P * ρ.matrix * P).PosSemidef := by
    have h := ρ.pos.conjTranspose_mul_mul_same P
    rw [hP.isHermitian.eq] at h
    simpa [Matrix.mul_assoc] using h
  have hTsq : psdSqrt (P * ρ.matrix * P) * psdSqrt (P * ρ.matrix * P) = P * ρ.matrix * P :=
    psdSqrt_mul_self_of_posSemidef hTpos
  have hRpos : (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).PosSemidef := by
    have h := hP.conjTranspose_mul_mul_same (psdSqrt ρ.matrix)
    rw [hSherm.eq] at h
    simpa [Matrix.mul_assoc] using h
  have hkey : psdSqrt ρ.matrix * psdSqrt (P * ρ.matrix * P) *
      Matrix.conjTranspose (psdSqrt ρ.matrix * psdSqrt (P * ρ.matrix * P)) =
      (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) *
        (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) := by
    rw [Matrix.conjTranspose_mul, hSherm.eq, hTherm.eq]
    calc psdSqrt ρ.matrix * psdSqrt (P * ρ.matrix * P) *
          (psdSqrt (P * ρ.matrix * P) * psdSqrt ρ.matrix)
        = psdSqrt ρ.matrix *
            (psdSqrt (P * ρ.matrix * P) * psdSqrt (P * ρ.matrix * P)) * psdSqrt ρ.matrix := by
          simp [Matrix.mul_assoc]
      _ = psdSqrt ρ.matrix * (P * ρ.matrix * P) * psdSqrt ρ.matrix := by rw [hTsq]
      _ = psdSqrt ρ.matrix * P * ρ.matrix * P * psdSqrt ρ.matrix := by noncomm_ring
      _ = psdSqrt ρ.matrix * P *
            (psdSqrt ρ.matrix * psdSqrt ρ.matrix) * P * psdSqrt ρ.matrix := by rw [hSsq]
      _ = (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) *
            (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) := by noncomm_ring
  have hsqrt : psdSqrt ((psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) *
      (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix)) =
      psdSqrt ρ.matrix * P * psdSqrt ρ.matrix := by
    rw [psdSqrt]
    exact CFC.sqrt_unique rfl hRpos.nonneg
  have htrR : (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).trace = (P * ρ.matrix).trace := by
    calc (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).trace
        = (psdSqrt ρ.matrix * psdSqrt ρ.matrix * P).trace :=
          Matrix.trace_mul_cycle _ _ _
      _ = (P * (psdSqrt ρ.matrix * psdSqrt ρ.matrix)).trace := by
          rw [Matrix.trace_mul_comm]
      _ = (P * ρ.matrix).trace := by rw [hSsq]
  rw [traceNorm_eq_trace_psdSqrt_mul_conjTranspose, hkey, hsqrt, htrR]

/-- Real-numerical core of the projector distance bound: for traces `t ≥ s` in
`[0, 1]`, a cross trace `s ≤ x`, and `u = √((1 - t)(1 - s))`, the purified
distance `√(1 - (x + u)²)` is at most `t^{-1/2} √(t² - s²)`. -/
private theorem pinch_bound_real {t s x u : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hs0 : 0 ≤ s) (hst : s ≤ t) (hsx : s ≤ x)
    (hu0 : 0 ≤ u) (hu2 : u ^ 2 = (1 - t) * (1 - s)) :
    Real.sqrt (1 - (x + u) ^ 2) ≤ t ^ (-(1 / 2 : ℝ)) * Real.sqrt (t ^ 2 - s ^ 2) := by
  have h1t : 0 ≤ 1 - t := by linarith
  have h1s : 0 ≤ 1 - s := by linarith
  have hts : 0 ≤ t + s := by linarith
  have hA : (t + s) ^ 2 ≤ (2 * t) ^ 2 := (sq_le_sq₀ hts (by linarith)).mpr (by linarith)
  have hB : (1 - t) * (t + s) ^ 2 ≤ 4 * t ^ 2 * (1 - s) := by
    calc (1 - t) * (t + s) ^ 2 ≤ (1 - t) * (2 * t) ^ 2 := mul_le_mul_of_nonneg_left hA h1t
      _ = 4 * t ^ 2 * (1 - t) := by ring
      _ ≤ 4 * t ^ 2 * (1 - s) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hC : ((1 - t) * (t + s)) ^ 2 ≤ (2 * t * u) ^ 2 := by
    have h1 : ((1 - t) * (t + s)) ^ 2 = (1 - t) * ((1 - t) * (t + s) ^ 2) := by ring
    have h2 : (2 * t * u) ^ 2 = (1 - t) * (4 * t ^ 2 * (1 - s)) := by
      rw [mul_pow, mul_pow, hu2]
      ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hB h1t
  have hD : (1 - t) * (t + s) ≤ 2 * t * u :=
    (sq_le_sq₀ (mul_nonneg h1t hts) (mul_nonneg (by linarith) hu0)).mp hC
  have hmul := mul_le_mul_of_nonneg_left hD hs0
  have hid : t * (1 - (s + u) ^ 2) - (t ^ 2 - s ^ 2) =
      s * ((1 - t) * (t + s)) - s * (2 * t * u) - t * (u ^ 2 - (1 - t) * (1 - s)) := by ring
  have hz : u ^ 2 - (1 - t) * (1 - s) = 0 := sub_eq_zero.mpr hu2
  rw [hz, mul_zero, sub_zero] at hid
  have hE : t * (1 - (s + u) ^ 2) ≤ t ^ 2 - s ^ 2 := by linarith
  have hF : 1 - (s + u) ^ 2 ≤ (t ^ 2 - s ^ 2) / t := (le_div_iff₀ ht0).mpr (by nlinarith [hE])
  have hG : 1 - (x + u) ^ 2 ≤ (t ^ 2 - s ^ 2) / t := by
    have hxu : (s + u) ^ 2 ≤ (x + u) ^ 2 :=
      (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
    linarith
  have hH : Real.sqrt (1 - (x + u) ^ 2) ≤ Real.sqrt ((t ^ 2 - s ^ 2) / t) :=
    Real.sqrt_le_sqrt hG
  have htsq : 0 ≤ t ^ 2 - s ^ 2 := sub_nonneg.mpr ((sq_le_sq₀ hs0 ht0.le).mpr hst)
  have hI : Real.sqrt ((t ^ 2 - s ^ 2) / t) = t ^ (-(1 / 2 : ℝ)) * Real.sqrt (t ^ 2 - s ^ 2) := by
    rw [div_eq_mul_inv, Real.sqrt_mul htsq, Real.sqrt_inv,
      Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
    ring
  calc Real.sqrt (1 - (x + u) ^ 2) ≤ Real.sqrt ((t ^ 2 - s ^ 2) / t) := hH
    _ = t ^ (-(1 / 2 : ℝ)) * Real.sqrt (t ^ 2 - s ^ 2) := hI

/-- Projector distance bound (Lemma proj0) [BertaChristandlRenner2009Qrst, QRST_v18.tex:1247-1286]. -/
theorem purifiedDistance_pinch_le (ρ : SubnormalizedState a) (P : CMatrix a) (hP : P.PosSemidef) (hPle : P ≤ 1) (htr : 0 < ρ.matrix.trace.re) : ρ.purifiedDistance (ρ.pinch P hP hPle) ≤ (ρ.matrix.trace.re) ^ (-(1 / 2 : ℝ)) * Real.sqrt (ρ.matrix.trace.re ^ 2 - ((P * P * ρ.matrix).trace.re) ^ 2) := by
  have hσmat : (ρ.pinch P hP hPle).matrix = P * ρ.matrix * P :=
    SubnormalizedState.pinch_matrix ρ P hP hPle
  have hstr' : (P * ρ.matrix * P).trace.re = ((P * P) * ρ.matrix).trace.re := by
    rw [← hσmat]
    exact SubnormalizedState.pinch_trace_re ρ P hP hPle
  have hfid := traceNorm_psdSqrt_mul_psdSqrt_of_pinch ρ hP
  -- trace bounds: 0 ≤ s ≤ x and s ≤ t ≤ 1 (the bound needs no upper bound on x)
  have hs0 : 0 ≤ ((P * P) * ρ.matrix).trace.re := by
    have h := (ρ.pinch P hP hPle).trace_nonneg
    rw [SubnormalizedState.pinch_trace_re ρ P hP hPle] at h
    exact h
  have hP2le : P * P ≤ P := Matrix.le_iff.mpr (posSemidef_sub_sq_of_le_one hP hPle)
  have hsx : ((P * P) * ρ.matrix).trace.re ≤ (P * ρ.matrix).trace.re :=
    trace_re_mul_mono_left ρ.pos hP2le
  have hst : ((P * P) * ρ.matrix).trace.re ≤ ((1 : CMatrix a) * ρ.matrix).trace.re :=
    trace_re_mul_mono_left ρ.pos (le_trans hP2le hPle)
  rw [Matrix.one_mul] at hst
  -- the sqrt factor
  have h1t : 0 ≤ 1 - ρ.matrix.trace.re := by linarith [ρ.trace_le_one]
  have h1s : 0 ≤ 1 - ((P * P) * ρ.matrix).trace.re := by linarith
  have hu0 : 0 ≤ Real.sqrt ((1 - ρ.matrix.trace.re) * (1 - ((P * P) * ρ.matrix).trace.re)) :=
    Real.sqrt_nonneg _
  have hu2 : Real.sqrt ((1 - ρ.matrix.trace.re) * (1 - ((P * P) * ρ.matrix).trace.re)) ^ 2 =
      (1 - ρ.matrix.trace.re) * (1 - ((P * P) * ρ.matrix).trace.re) :=
    Real.sq_sqrt (mul_nonneg h1t h1s)
  rw [SubnormalizedState.purifiedDistance_eq, SubnormalizedState.generalizedFidelity_eq,
    hσmat, hstr', hfid]
  exact pinch_bound_real htr ρ.trace_le_one hs0 hst hsx hu0 hu2

/-- Trace norm of the product of the positive square roots of a subnormalized
state and of its pinch by an effect `P`: it equals the trace of `P ρ`. -/
private theorem traceNorm_psdSqrt_mul_psdSqrt_pinch_aux (ρ : SubnormalizedState a)
    (P : CMatrix a) (hP : P.PosSemidef) :
    traceNorm (psdSqrt ρ.matrix * psdSqrt (P * ρ.matrix * P)) = (P * ρ.matrix).trace.re := by
  have hσpos : (P * ρ.matrix * P).PosSemidef := by
    have h := ρ.pos.conjTranspose_mul_mul_same P
    rwa [hP.isHermitian.eq] at h
  have hswap :
      traceNorm (psdSqrt ρ.matrix * psdSqrt (P * ρ.matrix * P)) =
        traceNorm (psdSqrt (P * ρ.matrix * P) * psdSqrt ρ.matrix) := by
    rw [← traceNorm_conjTranspose (psdSqrt ρ.matrix * psdSqrt (P * ρ.matrix * P))]
    rw [Matrix.conjTranspose_mul, psdSqrt_isHermitian ρ.matrix,
      psdSqrt_isHermitian (P * ρ.matrix * P)]
  have hsand :
      traceNorm (psdSqrt (P * ρ.matrix * P) * psdSqrt ρ.matrix) =
        (psdSqrt (psdSqrt ρ.matrix * (P * ρ.matrix * P) * psdSqrt ρ.matrix)).trace.re := by
    rw [← traceNorm_conjTranspose (psdSqrt (P * ρ.matrix * P) * psdSqrt ρ.matrix)]
    rw [Matrix.conjTranspose_mul, psdSqrt_isHermitian (P * ρ.matrix * P),
      psdSqrt_isHermitian ρ.matrix]
    rw [traceNorm_eq_trace_psdSqrt_mul_conjTranspose]
    rw [Matrix.conjTranspose_mul, psdSqrt_isHermitian (P * ρ.matrix * P),
      psdSqrt_isHermitian ρ.matrix]
    have hinside :
        psdSqrt ρ.matrix * psdSqrt (P * ρ.matrix * P) *
            (psdSqrt (P * ρ.matrix * P) * psdSqrt ρ.matrix) =
          psdSqrt ρ.matrix * (P * ρ.matrix * P) * psdSqrt ρ.matrix := by
      calc
        psdSqrt ρ.matrix * psdSqrt (P * ρ.matrix * P) *
            (psdSqrt (P * ρ.matrix * P) * psdSqrt ρ.matrix) =
            psdSqrt ρ.matrix *
              (psdSqrt (P * ρ.matrix * P) * psdSqrt (P * ρ.matrix * P)) *
              psdSqrt ρ.matrix := by simp [Matrix.mul_assoc]
        _ = psdSqrt ρ.matrix * (P * ρ.matrix * P) * psdSqrt ρ.matrix := by
            rw [psdSqrt_mul_self_of_posSemidef hσpos]
    rw [hinside]
  have hYpos : (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).PosSemidef := by
    have h := hP.conjTranspose_mul_mul_same (psdSqrt ρ.matrix)
    rwa [psdSqrt_isHermitian ρ.matrix] at h
  have hYY : psdSqrt ρ.matrix * (P * ρ.matrix * P) * psdSqrt ρ.matrix =
      (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) *
        (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) := by
    calc
      psdSqrt ρ.matrix * (P * ρ.matrix * P) * psdSqrt ρ.matrix =
          psdSqrt ρ.matrix * P * (psdSqrt ρ.matrix * psdSqrt ρ.matrix) * P *
            psdSqrt ρ.matrix := by
            rw [psdSqrt_mul_self_of_posSemidef ρ.pos]
            noncomm_ring
      _ = (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) *
            (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) := by noncomm_ring
  have htrY :
      (psdSqrt ((psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) *
        (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix))).trace.re =
        (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).trace.re := by
    have h1 :
        traceNorm (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) =
          (psdSqrt ((psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) *
            Matrix.conjTranspose (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix))).trace.re :=
      traceNorm_eq_trace_psdSqrt_mul_conjTranspose _
    rw [hYpos.isHermitian.eq] at h1
    rw [traceNorm_posSemidef_eq_trace_re _ hYpos] at h1
    exact h1.symm
  have htrE : (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).trace = (P * ρ.matrix).trace := by
    rw [Matrix.trace_mul_cycle]
    rw [psdSqrt_mul_self_of_posSemidef ρ.pos]
    exact Matrix.trace_mul_comm _ _
  rw [hswap, hsand, hYY, htrY]
  exact congrArg Complex.re htrE

/-- Real-algebra core of the pinch bound: for traces `0 ≤ s ≤ t ≤ 1` and a
nonnegative `w` with `w² = (1 - t)(1 - s)`, the generalized-fidelity defect
`1 - (s + w)²` satisfies `(1 - (s + w)²) t ≤ t² - s²`. -/
private theorem pinch_tail_core {t s w : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s)
    (hst : s ≤ t) (hw0 : 0 ≤ w) (hw2 : w ^ 2 = (1 - t) * (1 - s)) :
    (1 - (s + w) ^ 2) * t ≤ t ^ 2 - s ^ 2 := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hA0 : 0 ≤ 2 * t * w := mul_nonneg (mul_nonneg (by norm_num) ht0) hw0
  have hB0 : 0 ≤ (1 - t) * (t + s) := mul_nonneg h1t (add_nonneg ht0 hs0)
  have hid : (1 - t) * ((t - s) * (4 * t ^ 2 + (1 - t) * (3 * t + s))) =
      (2 * t * w) ^ 2 - ((1 - t) * (t + s)) ^ 2 := by
    linear_combination -(4 * t ^ 2) * hw2
  have hfac : 0 ≤ 4 * t ^ 2 + (1 - t) * (3 * t + s) :=
    add_nonneg (by positivity) (mul_nonneg h1t (by linarith))
  have hprod : 0 ≤ (1 - t) * ((t - s) * (4 * t ^ 2 + (1 - t) * (3 * t + s))) :=
    mul_nonneg h1t (mul_nonneg hts hfac)
  have hBA : (1 - t) * (t + s) ≤ 2 * t * w := (sq_le_sq₀ hB0 hA0).mp (by linarith)
  have hid2 : t ^ 2 - s ^ 2 - (1 - (s + w) ^ 2) * t = s * (2 * t * w - (1 - t) * (t + s)) := by
    linear_combination t * hw2
  have hmul : 0 ≤ s * (2 * t * w - (1 - t) * (t + s)) := mul_nonneg hs0 (sub_nonneg.mpr hBA)
  linarith

/-- Pinching by a positive semidefinite contraction `P` moves a subnormalized
state by at most `√(2 t)` in purified distance, where `t` bounds the trace
defect `Tr ρ - Tr[P P ρ]`. -/
theorem purifiedDistance_pinch_le_sqrt_two_tail (ρ : SubnormalizedState a) (P : CMatrix a)
    (hP : P.PosSemidef) (hPle : P ≤ 1) {t : ℝ}
    (htail : ρ.matrix.trace.re - ((P * P * ρ.matrix).trace.re) ≤ t) :
    ρ.purifiedDistance (ρ.pinch P hP hPle) ≤ Real.sqrt (2 * t) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : SubnormalizedState a, σ = ρ.pinch P hP hPle := ⟨_, rfl⟩
  rw [← hσ]
  have hσmat : σ.matrix = P * ρ.matrix * P := by
    rw [hσ]; exact SubnormalizedState.pinch_matrix ρ P hP hPle
  have hstr : σ.matrix.trace.re = ((P * P) * ρ.matrix).trace.re := by
    rw [hσ]; exact SubnormalizedState.pinch_trace_re ρ P hP hPle
  have htr0 : 0 ≤ ρ.matrix.trace.re := ρ.trace_nonneg
  have htr1 : ρ.matrix.trace.re ≤ 1 := ρ.trace_le_one
  have hs0 : 0 ≤ σ.matrix.trace.re := σ.trace_nonneg
  have hPP : (P - P * P).PosSemidef := posSemidef_sub_sq_of_le_one hP hPle
  have hnn : 0 ≤ (ρ.matrix * (P - P * P)).trace.re :=
    cMatrix_trace_mul_posSemidef_re_nonneg ρ.pos hPP
  have hsplit : (ρ.matrix * (P - P * P)).trace.re =
      (P * ρ.matrix).trace.re - ((P * P) * ρ.matrix).trace.re := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
      Matrix.trace_mul_comm ρ.matrix P, Matrix.trace_mul_comm ρ.matrix (P * P)]
  rw [hsplit] at hnn
  -- `Tr[P ρ] ≤ Tr ρ` since `1 - P` is positive semidefinite
  have hPle' : (P * ρ.matrix).trace.re ≤ ρ.matrix.trace.re := by
    have h1 : (1 - P).PosSemidef := Matrix.le_iff.mp hPle
    have h2 : 0 ≤ (ρ.matrix * (1 - P)).trace.re :=
      cMatrix_trace_mul_posSemidef_re_nonneg ρ.pos h1
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_one,
      Matrix.trace_mul_comm ρ.matrix P] at h2
    linarith
  have hu : ((P * P) * ρ.matrix).trace.re ≤ (P * ρ.matrix).trace.re := by linarith
  have hst : σ.matrix.trace.re ≤ ρ.matrix.trace.re := by
    rw [hstr]
    linarith
  have hs1 : σ.matrix.trace.re ≤ 1 := σ.trace_le_one
  have hu' : traceNorm (psdSqrt ρ.matrix * psdSqrt σ.matrix) = (P * ρ.matrix).trace.re := by
    rw [hσmat]
    exact traceNorm_psdSqrt_mul_psdSqrt_pinch_aux ρ P hP
  have htpos : 0 ≤ t := by
    linarith
  -- the generalized fidelity lower bound
  have hfid : 1 - ρ.generalizedFidelity σ ≤ 2 * t := by
    rw [SubnormalizedState.generalizedFidelity_eq, hu']
    rcases eq_or_lt_of_le htr0 with h0 | hpos
    · -- zero state: both states vanish and the fidelity is one
      have hρ0 : ρ.matrix = 0 := by
        apply (Matrix.PosSemidef.trace_eq_zero_iff ρ.pos).mp
        apply Complex.ext
        · simp [h0]
        · simp [ρ.trace_im_zero]
      have hσ0 : σ.matrix = 0 := by rw [hσmat, hρ0]; simp
      rw [hρ0, hσ0]
      simp only [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, sub_zero, mul_one,
        Real.sqrt_one, zero_add, one_pow, sub_self]
      linarith
    -- the fidelity term `u` dominates `s`
    have hu0 : 0 ≤ (P * ρ.matrix).trace.re :=
      cMatrix_trace_mul_posSemidef_re_nonneg hP ρ.pos
    have hw0 : 0 ≤ Real.sqrt ((1 - ρ.matrix.trace.re) * (1 - σ.matrix.trace.re)) :=
      Real.sqrt_nonneg _
    have hw2 : Real.sqrt ((1 - ρ.matrix.trace.re) * (1 - σ.matrix.trace.re)) ^ 2 =
        (1 - ρ.matrix.trace.re) * (1 - σ.matrix.trace.re) :=
      Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr htr1) (sub_nonneg.mpr hs1))
    have hus : σ.matrix.trace.re ≤ (P * ρ.matrix).trace.re := hstr.le.trans hu
    have hFle : (σ.matrix.trace.re +
        Real.sqrt ((1 - ρ.matrix.trace.re) * (1 - σ.matrix.trace.re))) ^ 2 ≤
        ((P * ρ.matrix).trace.re +
          Real.sqrt ((1 - ρ.matrix.trace.re) * (1 - σ.matrix.trace.re))) ^ 2 := by
      have hprod := mul_nonneg (sub_nonneg.mpr hus)
        (add_nonneg (add_nonneg hu0 hs0)
          (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hw0))
      nlinarith
    have hcore := pinch_tail_core htr0 htr1 hs0 hst hw0 hw2
    have h1 : 1 - (σ.matrix.trace.re +
        Real.sqrt ((1 - ρ.matrix.trace.re) * (1 - σ.matrix.trace.re))) ^ 2 ≤
        (ρ.matrix.trace.re ^ 2 - σ.matrix.trace.re ^ 2) / ρ.matrix.trace.re :=
      (le_div_iff₀ hpos).2 hcore
    have h2 : (ρ.matrix.trace.re ^ 2 - σ.matrix.trace.re ^ 2) / ρ.matrix.trace.re ≤
        2 * (ρ.matrix.trace.re - σ.matrix.trace.re) := by
      rw [div_le_iff₀ hpos]
      have hid : ρ.matrix.trace.re ^ 2 - σ.matrix.trace.re ^ 2 =
          (ρ.matrix.trace.re - σ.matrix.trace.re) *
            (ρ.matrix.trace.re + σ.matrix.trace.re) := by ring
      rw [hid]
      have hprod := mul_nonneg (sub_nonneg.mpr hst)
        (by linarith : 0 ≤ 2 * ρ.matrix.trace.re - (ρ.matrix.trace.re + σ.matrix.trace.re))
      nlinarith
    linarith
  rw [SubnormalizedState.purifiedDistance_eq]
  refine (Real.sqrt_le_left (Real.sqrt_nonneg _)).mpr ?_
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) htpos)]
  exact hfid

/-- The real part of the trace of the signed difference `ρ - σ` of subnormalized
states against a positive semidefinite effect `0 ≤ E ≤ 1` is bounded by the
purified distance: lifting to the normalized hat extensions `ρ̂`, `σ̂` on the
failure register plus the system, the block effect `0 ⊕ E` is again an effect,
so `Tr[(ρ - σ) E] = Tr[(ρ̂ - σ̂)(0 ⊕ E)] ≤ Tr[(ρ̂ - σ̂)⁺] = D(ρ̂, σ̂)`, and the
Fuchs--van de Graaf inequality bounds the trace distance by
`√(1 - F(ρ̂, σ̂))`, which is the purified distance `P(ρ, σ)` since
`F(ρ̂, σ̂)` is the generalized fidelity of `ρ` and `σ`. -/
theorem trace_sub_mul_effect_le_purifiedDistance (ρ σ : SubnormalizedState a)
    (E : CMatrix a) (hE : E.PosSemidef) (hEle : E ≤ 1) :
    (((ρ.matrix - σ.matrix) * E).trace).re ≤ ρ.purifiedDistance σ := by
  have hÊpos : (Matrix.fromBlocks (0 : CMatrix PUnit.{u + 1}) 0 0 E :
      CMatrix (Sum PUnit.{u + 1} a)).PosSemidef :=
    Matrix.fromBlocks_diagonal_posSemidef Matrix.PosSemidef.zero hE
  have hÊle : (Matrix.fromBlocks (0 : CMatrix PUnit.{u + 1}) 0 0 E :
      CMatrix (Sum PUnit.{u + 1} a)) ≤ 1 := by
    rw [Matrix.le_iff]
    have h : (1 : CMatrix (Sum PUnit.{u + 1} a)) -
        Matrix.fromBlocks (0 : CMatrix PUnit.{u + 1}) 0 0 E =
        Matrix.fromBlocks (1 : CMatrix PUnit.{u + 1}) 0 0 ((1 : CMatrix a) - E) := by
      rw [sub_eq_iff_eq_add, Matrix.fromBlocks_add,
        sub_add_cancel (1 : CMatrix a) E]
      simp
    rw [h]
    exact Matrix.fromBlocks_diagonal_posSemidef Matrix.PosSemidef.one (Matrix.le_iff.mp hEle)
  have hH : ρ.hatExtension.matrix - σ.hatExtension.matrix =
      Matrix.fromBlocks (ρ.hatFailureBlock - σ.hatFailureBlock) 0 0
        (ρ.matrix - σ.matrix) := by
    rw [SubnormalizedState.hatExtension_matrix, SubnormalizedState.hatExtension_matrix,
      SubnormalizedState.hatExtensionMatrix, SubnormalizedState.hatExtensionMatrix]
    ext i j
    rcases i with _ | _ <;> rcases j with _ | _ <;> simp
  have hHherm : (ρ.hatExtension.matrix - σ.hatExtension.matrix).IsHermitian :=
    ρ.hatExtension.pos.isHermitian.sub σ.hatExtension.pos.isHermitian
  have htrace : ((ρ.hatExtension.matrix - σ.hatExtension.matrix) *
      (Matrix.fromBlocks (0 : CMatrix PUnit.{u + 1}) 0 0 E :
        CMatrix (Sum PUnit.{u + 1} a))).trace =
      ((ρ.matrix - σ.matrix) * E).trace := by
    rw [hH, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
    rw [Matrix.trace_fromBlocks_diagonal, Matrix.trace_zero, zero_add]
  calc
    (((ρ.matrix - σ.matrix) * E).trace).re =
        ((ρ.hatExtension.matrix - σ.hatExtension.matrix) *
          (Matrix.fromBlocks (0 : CMatrix PUnit.{u + 1}) 0 0 E :
            CMatrix (Sum PUnit.{u + 1} a))).trace.re := by
      rw [htrace]
    _ ≤ ρ.hatExtension.normalizedTraceDistance σ.hatExtension := by
      rw [State.normalizedTraceDistance_eq_posPart_trace]
      exact hermitian_trace_mul_effect_le_posPart_trace _ _ hHherm hÊpos hÊle
    _ ≤ Real.sqrt (1 - ρ.hatExtension.squaredFidelity σ.hatExtension) :=
      State.fuchs_van_de_graaf_upper _ _
    _ = ρ.purifiedDistance σ := by
      rw [SubnormalizedState.purifiedDistance_eq,
        SubnormalizedState.generalizedFidelity_eq_squaredFidelity_hatExtension]

namespace SubnormalizedState

/-- Filtered-state comparison of conditional min-entropies relative to fixed side states (Lemma kkk) [BertaChristandlRenner2009Qrst, QRST_v18.tex:1247-1286].

If the filter `P` (a positive semidefinite contraction) maps the `σ`-reference
into the `ω`-reference, `P (1_A ⊗ σ_B) P ≤ 1_A ⊗ ω_B`, then
`H_min(A|B)_{ρ|σ} ≤ H_min(A|B)_{P ρ P | ω}`: every feasible scale `λ` for
`ρ_AB` against `1_A ⊗ σ_B` is feasible for `P ρ_AB P` against `1_A ⊗ ω_B`, since
`2^λ (1_A ⊗ ω_B) - P ρ_AB P = 2^λ ((1_A ⊗ ω_B) - P (1_A ⊗ σ_B) P) +
P (2^λ (1_A ⊗ σ_B) - ρ_AB) P` is a sum of two positive semidefinite matrices. -/
theorem conditionalMinEntropyGivenE_le_pinch (ρ : SubnormalizedState (Prod a b))
    (σ ω : State b) (P : CMatrix (Prod a b)) (hP : P.PosSemidef) (hPle : P ≤ 1)
    (hord : P * State.identityTensorStateMatrix (a := a) σ * P ≤
      State.identityTensorStateMatrix (a := a) ω) :
    ρ.conditionalMinEntropyGivenE σ ≤ (pinch ρ P hP hPle).conditionalMinEntropyGivenE ω := by
  rw [conditionalMinEntropyGivenE, conditionalMinEntropyGivenE, EReal.neg_le_neg_iff]
  refine le_maxRelativeEntropyE ρ _ _ ?_
  intro lam hlam
  refine maxRelativeEntropyE_le_candidate _ _ lam ?_
  rw [maxRelativeEntropyFeasible, pinch_matrix]
  have hle : P * ρ.matrix * P ≤
      (Real.rpow 2 lam : ℂ) • State.identityTensorStateMatrix (a := a) ω := by
    rw [Matrix.le_iff]
    have h1 : (State.identityTensorStateMatrix (a := a) ω -
        P * State.identityTensorStateMatrix (a := a) σ * P).PosSemidef :=
      Matrix.le_iff.mp hord
    have h2 : ((Real.rpow 2 lam : ℂ) • State.identityTensorStateMatrix (a := a) σ -
        ρ.matrix).PosSemidef := Matrix.le_iff.mp hlam
    have h1' : ((Real.rpow 2 lam : ℂ) • (State.identityTensorStateMatrix (a := a) ω -
        P * State.identityTensorStateMatrix (a := a) σ * P)).PosSemidef :=
      h1.smul (a := Real.rpow 2 lam) (le_of_lt (Real.rpow_pos_of_pos (by norm_num) lam))
    have h2' : (P * ((Real.rpow 2 lam : ℂ) • State.identityTensorStateMatrix (a := a) σ -
        ρ.matrix) * P).PosSemidef := by
      have h := h2.conjTranspose_mul_mul_same P
      rwa [hP.isHermitian.eq] at h
    have hEq : (Real.rpow 2 lam : ℂ) • State.identityTensorStateMatrix (a := a) ω -
        P * ρ.matrix * P =
        (Real.rpow 2 lam : ℂ) • (State.identityTensorStateMatrix (a := a) ω -
          P * State.identityTensorStateMatrix (a := a) σ * P) +
        P * ((Real.rpow 2 lam : ℂ) • State.identityTensorStateMatrix (a := a) σ -
          ρ.matrix) * P := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    rw [hEq]
    exact h1'.add h2'
  exact hle

end SubnormalizedState

omit [DecidableEq a] in
/-- A two-sided sandwich by a positive semidefinite matrix is monotone in the
Loewner order. -/
private theorem posSemidef_sandwich_mono {P X Y : CMatrix a} (hP : P.PosSemidef)
    (hXY : X ≤ Y) : P * X * P ≤ P * Y * P := by
  rw [Matrix.le_iff] at hXY ⊢
  have hid : P * Y * P - P * X * P = Matrix.conjTranspose P * (Y - X) * P := by
    rw [hP.isHermitian.eq]
    noncomm_ring
  rw [hid]
  exact hXY.conjTranspose_mul_mul_same P

/-- Sandwiching `1 ⊗ Z` by `PA ⊗ 1` gives `(PA * PA) ⊗ Z`. -/
private theorem kronecker_one_sandwich (PA : CMatrix a) (Z : CMatrix b) :
    Matrix.kronecker PA (1 : CMatrix b) * Matrix.kronecker (1 : CMatrix a) Z *
      Matrix.kronecker PA (1 : CMatrix b) = Matrix.kronecker (PA * PA) Z := by
  show Matrix.kroneckerMap (fun x1 x2 => x1 * x2) PA (1 : CMatrix b) *
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : CMatrix a) Z *
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2) PA (1 : CMatrix b) =
    Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (PA * PA) Z
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul 1 PA Z 1,
    ← Matrix.mul_kronecker_mul PA (1 * PA) 1 (Z * 1)]
  simp only [one_mul, mul_one]

omit [DecidableEq a] [DecidableEq b] in
/-- Tensoring a Loewner inequality `X ≤ Y` on the left by a positive semidefinite
matrix `Z` and scaling by a nonnegative real preserves the inequality. -/
private theorem kronecker_smul_mono_left {X Y : CMatrix a} {Z : CMatrix b} (hXY : X ≤ Y)
    (hZ : Z.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c : ℂ) • Matrix.kronecker X Z ≤ (c : ℂ) • Matrix.kronecker Y Z := by
  rw [Matrix.le_iff, ← smul_sub]
  refine Matrix.PosSemidef.smul ?_ (by exact_mod_cast hc)
  have hdiff : Matrix.kronecker Y Z - Matrix.kronecker X Z = Matrix.kronecker (Y - X) Z := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp [Matrix.kronecker, Matrix.sub_apply, sub_mul]
  rw [hdiff]
  exact (Matrix.le_iff.mp hXY).kronecker hZ

/-- A-local filtering does not decrease the conditional min-entropy. -/
theorem conditionalMinEntropy_le_pinch_kronecker_one (ρ : SubnormalizedState (Prod a b)) (PA : CMatrix a) (hPA : PA.PosSemidef) (hPAle : PA ≤ 1) : ρ.conditionalMinEntropy ≤ (ρ.pinch (Matrix.kronecker PA (1 : CMatrix b)) (hPA.kronecker Matrix.PosSemidef.one) (by simpa [Matrix.one_kronecker_one] using kronecker_mono_left hPAle Matrix.PosSemidef.one)).conditionalMinEntropy := by
  have hPpos : (Matrix.kronecker PA (1 : CMatrix b)).PosSemidef :=
    hPA.kronecker Matrix.PosSemidef.one
  have hPle : Matrix.kronecker PA (1 : CMatrix b) ≤ 1 := by
    simpa [Matrix.one_kronecker_one] using kronecker_mono_left hPAle Matrix.PosSemidef.one
  have main : ∀ (ω : SubnormalizedState (Prod a b)),
      ω.matrix = Matrix.kronecker PA (1 : CMatrix b) * ρ.matrix *
        Matrix.kronecker PA (1 : CMatrix b) →
      ρ.conditionalMinEntropy ≤ ω.conditionalMinEntropy := by
    intro ω hωmat
    by_cases hω0 : ω.matrix = 0
    · rw [SubnormalizedState.conditionalMinEntropy_eq_top_of_matrix_eq_zero hω0]
      exact le_top
    · have hρ0 : ρ.matrix ≠ 0 := by
        intro hρ0
        apply hω0
        rw [hωmat, hρ0, Matrix.mul_zero, Matrix.zero_mul]
      -- both systems are nonempty since `ω ≠ 0`
      have hne : Nonempty (Prod a b) := by
        classical
        by_contra h
        have hempty : IsEmpty (Prod a b) := not_nonempty_iff.mp h
        apply hω0
        ext i j
        exact hempty.elim i
      have hna : Nonempty a := ⟨(Classical.choice hne).1⟩
      have hnb : Nonempty b := ⟨(Classical.choice hne).2⟩
      have hPA2 : PA * PA ≤ 1 := (sq_le_self_of_posSemidef_le_one hPA hPAle).trans hPAle
      -- every feasible pair for `ρ` is feasible for `ω`
      have hfeas : ∀ (σ : SubnormalizedState b) (lam : ℝ),
          SubnormalizedState.ConditionalMinEntropyFeasible (a := a) ρ σ lam →
          SubnormalizedState.ConditionalMinEntropyFeasible (a := a) ω σ lam := by
        intro σ lam h
        rw [SubnormalizedState.ConditionalMinEntropyFeasible_eq] at h ⊢
        rw [hωmat]
        calc Matrix.kronecker PA (1 : CMatrix b) * ρ.matrix *
            Matrix.kronecker PA (1 : CMatrix b)
            ≤ Matrix.kronecker PA (1 : CMatrix b) *
                ((Real.rpow 2 (-lam) : ℂ) •
                  SubnormalizedState.identityTensorStateMatrix (a := a) σ) *
                Matrix.kronecker PA (1 : CMatrix b) :=
              posSemidef_sandwich_mono hPpos h
          _ = (Real.rpow 2 (-lam) : ℂ) • Matrix.kronecker (PA * PA) σ.matrix := by
              show Matrix.kronecker PA (1 : CMatrix b) *
                  ((Real.rpow 2 (-lam) : ℂ) • Matrix.kronecker (1 : CMatrix a) σ.matrix) *
                  Matrix.kronecker PA (1 : CMatrix b) =
                (Real.rpow 2 (-lam) : ℂ) • Matrix.kronecker (PA * PA) σ.matrix
              rw [Matrix.mul_smul, Matrix.smul_mul, kronecker_one_sandwich]
          _ ≤ (Real.rpow 2 (-lam) : ℂ) •
              SubnormalizedState.identityTensorStateMatrix (a := a) σ := by
              show (Real.rpow 2 (-lam) : ℂ) • Matrix.kronecker (PA * PA) σ.matrix ≤
                (Real.rpow 2 (-lam) : ℂ) • Matrix.kronecker (1 : CMatrix a) σ.matrix
              exact kronecker_smul_mono_left hPA2 σ.pos (Real.rpow_nonneg (by norm_num) _)
      have hsub : ρ.conditionalMinEntropyFeasibleExponentValueSet (a := a) ⊆
          ω.conditionalMinEntropyFeasibleExponentValueSet (a := a) := by
        intro lam ⟨σ, hσ⟩
        exact ⟨σ, hfeas σ lam hσ⟩
      have hωtr : 0 < ω.matrix.trace.re :=
        State.posSemidef_trace_pos_of_ne_zero ω.pos hω0
      have hρtr : 0 < ρ.matrix.trace.re :=
        State.posSemidef_trace_pos_of_ne_zero ρ.pos hρ0
      -- the feasible exponents of `ω` are bounded above
      have hbdd : BddAbove (ω.conditionalMinEntropyFeasibleExponentValueSet (a := a)) := by
        refine ⟨-log2 (ω.matrix.trace.re / (Fintype.card a : ℝ)), ?_⟩
        intro lam ⟨σ, hσ⟩
        have hlb := ω.conditionalMinEntropyScaleFeasible_trace_lower_bound (a := a)
          (ω.conditionalMinEntropyScaleFeasible_of_conditionalMinEntropyFeasible hσ)
        have hle := ω.conditionalMinEntropyScaleValue_le_exponentScale_of_conditionalMinEntropyFeasible
          hσ
        have hcard : 0 < (Fintype.card a : ℝ) := by
          exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
        have hlog := log2_mono_of_pos (div_pos hωtr hcard) (hlb.trans hle)
        rw [log2_rpow_two] at hlog
        linarith
      -- the feasible exponents of `ρ` form a nonempty set
      have hne' : (ρ.conditionalMinEntropyFeasibleExponentValueSet (a := a)).Nonempty := by
        obtain ⟨t, ht⟩ := ρ.conditionalMinEntropyScaleValueSet_nonempty (a := a)
        refine ⟨-log2 t, ?_⟩
        rw [← SubnormalizedState.negLog2_image_conditionalMinEntropyScaleValueSet_eq_of_trace_pos
          (a := a) ρ hρtr]
        exact Set.mem_image_of_mem _ ht
      rw [SubnormalizedState.conditionalMinEntropy_eq_coe_finite_of_matrix_ne_zero hρ0,
        SubnormalizedState.conditionalMinEntropy_eq_coe_finite_of_matrix_ne_zero hω0,
        EReal.coe_le_coe_iff]
      show sSup (ρ.conditionalMinEntropyFeasibleExponentValueSet (a := a)) ≤
        sSup (ω.conditionalMinEntropyFeasibleExponentValueSet (a := a))
      exact csSup_le_csSup hbdd hne' hsub
  exact main _ (SubnormalizedState.pinch_matrix ρ _ hPpos hPle)

namespace SubnormalizedState

omit [DecidableEq a] [DecidableEq b] in
/-- Tensoring a Loewner inequality `X ≤ Y` on the right by a positive
semidefinite matrix `Z` preserves the inequality. -/
private theorem kronecker_mono_right {X Y : CMatrix b} {Z : CMatrix a} (hXY : X ≤ Y)
    (hZ : Z.PosSemidef) : Matrix.kronecker Z X ≤ Matrix.kronecker Z Y := by
  rw [Matrix.le_iff] at hXY ⊢
  have hid : Matrix.kronecker Z Y - Matrix.kronecker Z X = Matrix.kronecker Z (Y - X) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [Matrix.kronecker, Matrix.sub_apply, mul_sub]
  rw [hid]
  exact hZ.kronecker hXY

/-- Any feasible pair `(σ, lam)` of the conditional min-entropy order constraint
`ρ ≤ 2^{-lam} • (1 ⊗ σ)` bounds the max-information by `r - lam`, whenever the
support projector of the marginal `ρ_A` is dominated by `2^r • ρ_A`. -/
private theorem maxInformationE_le_sub_of_hRFeasible_of_conditionalMinEntropyFeasible
    (ρ : SubnormalizedState (Prod a b)) (hρ : ρ.matrix ≠ 0) (r : ℝ)
    (hr : ρ.marginalA.hRFeasible r) (σ : SubnormalizedState b) (lam : ℝ)
    (h : SubnormalizedState.ConditionalMinEntropyFeasible (a := a) ρ σ lam) :
    ρ.maxInformationE ≤ ((r - lam : ℝ) : EReal) := by
  have hσne : σ.matrix ≠ 0 := by
    intro h0
    refine hρ ?_
    change ρ.matrix ≤ (Real.rpow 2 (-lam) : ℂ) • Matrix.kronecker (1 : CMatrix a) σ.matrix at h
    have hzero : Matrix.kronecker (1 : CMatrix a) (0 : CMatrix b) = (0 : CMatrix (Prod a b)) :=
      Matrix.kronecker_zero _
    rw [h0, hzero, smul_zero] at h
    exact le_antisymm h (Matrix.nonneg_iff_posSemidef.mpr ρ.pos)
  have hσtr : σ.matrix.trace.re ≠ 0 := State.posSemidef_trace_ne_zero_of_ne_zero σ.pos hσne
  have hσtrpos : 0 < σ.matrix.trace.re := σ.trace_pos_of_trace_ne_zero hσtr
  obtain ⟨σ', hσ'⟩ : ∃ σ' : State b, σ' = σ.normalize hσtr := ⟨_, rfl⟩
  -- the normalised side state dominates the subnormalised one
  have hσle : σ.matrix ≤ σ'.toSubnormalized.matrix := by
    have hinv : (1 : ℝ) ≤ σ.matrix.trace.re⁻¹ := (one_le_inv₀ hσtrpos).mpr σ.trace_le_one
    rw [hσ', State.toSubnormalized_matrix, SubnormalizedState.normalize_matrix, Matrix.le_iff]
    have hid : (σ.matrix.trace.re)⁻¹ • σ.matrix - σ.matrix =
        ((σ.matrix.trace.re)⁻¹ - 1 : ℝ) • σ.matrix := by
      rw [sub_smul, one_smul]
    rw [hid]
    exact Matrix.PosSemidef.smul σ.pos (by linarith)
  have h1 : ρ.matrix ≤ (Real.rpow 2 (-lam) : ℂ) •
      Matrix.kronecker (1 : CMatrix a) σ'.toSubnormalized.matrix := by
    change ρ.matrix ≤ (Real.rpow 2 (-lam) : ℂ) • Matrix.kronecker (1 : CMatrix a) σ.matrix at h
    exact h.trans (cMatrix_ofReal_smul_le_smul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-lam))
      (kronecker_mono_right hσle Matrix.PosSemidef.one))
  -- the support projector of the marginal and the fact that it fixes `ρ`
  have hPpos : (SubnormalizedState.supportProjector ρ.marginalA.matrix
      ρ.marginalA.pos).PosSemidef := psdInvSqrt_support_posSemidef ρ.marginalA.pos
  have hPle : SubnormalizedState.supportProjector ρ.marginalA.matrix ρ.marginalA.pos ≤ 1 :=
    psdInvSqrt_support_le_one ρ.marginalA.pos
  have hPid : SubnormalizedState.supportProjector ρ.marginalA.matrix ρ.marginalA.pos *
      SubnormalizedState.supportProjector ρ.marginalA.matrix ρ.marginalA.pos =
      SubnormalizedState.supportProjector ρ.marginalA.matrix ρ.marginalA.pos :=
    psdInvSqrt_support_idempotent ρ.marginalA.pos
  have hprojLeft : psdInvSqrt (Matrix.kronecker ρ.marginalA.matrix (1 : CMatrix b))
        (ρ.marginalA.pos.kronecker Matrix.PosSemidef.one).isHermitian *
      Matrix.kronecker ρ.marginalA.matrix (1 : CMatrix b) *
      psdInvSqrt (Matrix.kronecker ρ.marginalA.matrix (1 : CMatrix b))
        (ρ.marginalA.pos.kronecker Matrix.PosSemidef.one).isHermitian =
      Matrix.kronecker (SubnormalizedState.supportProjector ρ.marginalA.matrix ρ.marginalA.pos)
        (1 : CMatrix b) := by
    rw [SubnormalizedState.supportProjector_kronecker ρ.marginalA.pos Matrix.PosSemidef.one,
      SubnormalizedState.supportProjector_apply]
    simp [psdInvSqrt_one]
  have hfix : Matrix.kronecker
        (SubnormalizedState.supportProjector ρ.marginalA.matrix ρ.marginalA.pos)
        (1 : CMatrix b) * ρ.matrix *
      Matrix.kronecker
        (SubnormalizedState.supportProjector ρ.marginalA.matrix ρ.marginalA.pos)
        (1 : CMatrix b) = ρ.matrix := by
    have hsand := (supports_iff_supportProjector_sandwich ρ.pos
      (ρ.marginalA.pos.kronecker Matrix.PosSemidef.one)).mp (supports_marginalA_kronecker_one ρ)
    rw [← hprojLeft]
    exact hsand
  -- drop the identity in favour of the support projector
  have h2 : ρ.matrix ≤ (Real.rpow 2 (-lam) : ℂ) • Matrix.kronecker
      (SubnormalizedState.supportProjector ρ.marginalA.matrix ρ.marginalA.pos)
      σ'.toSubnormalized.matrix :=
    (order_support_reduction hPpos σ'.toSubnormalized.pos hPle hPid hfix (Real.rpow 2 (-lam))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-lam))).mpr h1
  -- scalar bookkeeping
  have hexp : Real.rpow 2 ((r - lam) + -r) = Real.rpow 2 (-lam) := by
    congr 1
    ring
  have hrp : Real.rpow 2 (r - lam) * Real.rpow 2 (-r) = Real.rpow 2 (-lam) :=
    (Real.rpow_add (by norm_num : (0 : ℝ) < 2) (r - lam) (-r)).symm.trans hexp
  have hscal : (Real.rpow 2 (-lam) : ℂ) • Matrix.kronecker
      (SubnormalizedState.supportProjector ρ.marginalA.matrix ρ.marginalA.pos)
      σ'.toSubnormalized.matrix =
      (Real.rpow 2 (r - lam) : ℂ) • ((Real.rpow 2 (-r) : ℂ) • Matrix.kronecker
      (SubnormalizedState.supportProjector ρ.marginalA.matrix ρ.marginalA.pos)
      σ'.toSubnormalized.matrix) := by
    rw [smul_smul, ← Complex.ofReal_mul, hrp]
  -- the support projector bound, rescaled
  have hprod : Real.rpow 2 (-r) * Real.rpow 2 r = 1 := by
    have h1 : Real.rpow 2 (-r) * Real.rpow 2 r = Real.rpow 2 ((-r) + r) :=
      (Real.rpow_add (by norm_num : (0 : ℝ) < 2) (-r) r).symm
    rw [h1, neg_add_cancel]
    exact Real.rpow_zero 2
  have hPr : ((Real.rpow 2 (-r) : ℂ) •
      SubnormalizedState.supportProjector ρ.marginalA.matrix ρ.marginalA.pos) ≤
      ρ.marginalA.matrix := by
    have hr' : SubnormalizedState.supportProjector ρ.marginalA.matrix ρ.marginalA.pos ≤
        (Real.rpow 2 r : ℂ) • ρ.marginalA.matrix := hr
    have hcr : 0 ≤ Real.rpow 2 (-r) := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-r)
    have h' := cMatrix_ofReal_smul_le_smul hcr hr'
    rw [smul_smul, ← Complex.ofReal_mul, hprod, Complex.ofReal_one, one_smul] at h'
    exact h'
  have hsmul : ((Real.rpow 2 (-r) : ℂ) • Matrix.kronecker
      (SubnormalizedState.supportProjector ρ.marginalA.matrix ρ.marginalA.pos)
      σ'.toSubnormalized.matrix) = Matrix.kronecker
      ((Real.rpow 2 (-r) : ℂ) •
        SubnormalizedState.supportProjector ρ.marginalA.matrix ρ.marginalA.pos)
      σ'.toSubnormalized.matrix := (Matrix.smul_kronecker _ _ _).symm
  have hkron : ((Real.rpow 2 (-r) : ℂ) • Matrix.kronecker
      (SubnormalizedState.supportProjector ρ.marginalA.matrix ρ.marginalA.pos)
      σ'.toSubnormalized.matrix) ≤
      Matrix.kronecker ρ.marginalA.matrix σ'.toSubnormalized.matrix := by
    rw [hsmul]
    exact kronecker_mono_left hPr σ'.toSubnormalized.pos
  have hfeas : ρ.maxRelativeEntropyFeasible ((ρ.marginalA.prod σ'.toSubnormalized).matrix)
      (r - lam) := by
    show ρ.matrix ≤ (Real.rpow 2 (r - lam) : ℂ) •
      Matrix.kronecker ρ.marginalA.matrix σ'.toSubnormalized.matrix
    have hcr : 0 ≤ Real.rpow 2 (r - lam) := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (r - lam)
    exact h2.trans ((le_of_eq hscal).trans (cMatrix_ofReal_smul_le_smul hcr hkron))
  calc ρ.maxInformationE ≤ ρ.maxInformationCandidateE σ' := maxInformationE_le_candidate ρ σ'
    _ ≤ ((r - lam : ℝ) : EReal) := maxRelativeEntropyE_le_candidate ρ _ _ hfeas

/-- Entropy upper bound for the max-information by the smallest-nonzero-eigenvalue
entropy minus the conditional min-entropy.  This is the non-smooth bound preceding
the smooth statement at QRST_v18.tex:1019-1050; its printed proof chooses an
optimizer for the conditional min-entropy, whereas this order-theoretic argument
needs no optimizer. -/
theorem maxInformationE_le_HR_sub_conditionalMinEntropy [Nonempty b]
    (ρ : SubnormalizedState (Prod a b)) :
    ρ.maxInformationE ≤ ρ.marginalA.HR - ρ.conditionalMinEntropy := by
  by_cases hρ : ρ.matrix = 0
  · rw [SubnormalizedState.maxInformationE_eq_bot_of_matrix_eq_zero ρ hρ]
    exact bot_le
  · have htr : ρ.marginalA.matrix.trace = ρ.matrix.trace := by
      rw [SubnormalizedState.marginalA_matrix]
      exact partialTraceB_trace ρ.matrix
    have htrpos : 0 < ρ.marginalA.matrix.trace.re := by
      rw [htr]
      exact State.posSemidef_trace_pos_of_ne_zero ρ.pos hρ
    have hρA : ρ.marginalA.matrix ≠ 0 :=
      SubnormalizedState.matrix_ne_zero_of_trace_re_pos ρ.marginalA htrpos
    obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = QIT.log2
        ‖psdInvSqrt ρ.marginalA.matrix ρ.marginalA.pos.isHermitian *
          SubnormalizedState.supportProjector ρ.marginalA.matrix ρ.marginalA.pos *
          psdInvSqrt ρ.marginalA.matrix ρ.marginalA.pos.isHermitian‖ := ⟨_, rfl⟩
    have hHR : ρ.marginalA.HR = (r : EReal) := by
      rw [hr_def]
      exact HR_eq_log2_opNorm hρA
    have hr : ρ.marginalA.hRFeasible r := by
      have h := hRFeasible_HR_toReal hρA
      rwa [hHR, EReal.toReal_coe] at h
    have hcmin : ρ.conditionalMinEntropyFinite hρ = sSup {lam : ℝ | ∃ σ : SubnormalizedState b,
        SubnormalizedState.ConditionalMinEntropyFeasible (a := a) ρ σ lam} :=
      SubnormalizedState.conditionalMinEntropyRaw_eq ρ
    rw [hHR, SubnormalizedState.conditionalMinEntropy_eq_coe_finite_of_matrix_ne_zero hρ,
      ← EReal.coe_sub, hcmin]
    have hS_ne : {lam : ℝ | ∃ σ : SubnormalizedState b,
        SubnormalizedState.ConditionalMinEntropyFeasible (a := a) ρ σ lam}.Nonempty := by
      refine ⟨-QIT.log2 (Fintype.card b : ℝ), (State.maximallyMixed b).toSubnormalized, ?_⟩
      show ρ.matrix ≤ (Real.rpow 2 (-(-QIT.log2 (Fintype.card b : ℝ))) : ℂ) •
        SubnormalizedState.identityTensorStateMatrix (a := a) (State.maximallyMixed b).toSubnormalized
      rw [show SubnormalizedState.identityTensorStateMatrix (a := a)
          (State.maximallyMixed b).toSubnormalized =
          State.identityTensorStateMatrix (a := a) (State.maximallyMixed b) from rfl,
        State.identityTensorStateMatrix_maximallyMixed]
      have hrpow : Real.rpow 2 (-(-QIT.log2 (Fintype.card b : ℝ))) =
          (Fintype.card b : ℝ) := by
        simpa using (State.rpow_two_log2_card (b := b))
      rw [hrpow]
      have hcardC : ((Fintype.card b : ℂ) *
          (((Fintype.card b : ℝ)⁻¹ : ℝ) : ℂ)) = 1 := by
        have hcard_ne : (Fintype.card b : ℂ) ≠ 0 := by
          exact_mod_cast (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        norm_num [hcard_ne]
      simpa [smul_smul, hcardC] using ρ.matrix_le_one
    refine EReal.le_of_forall_lt_iff_le.mp ?_
    intro z hz
    have hz' := EReal.coe_lt_coe_iff.mp hz
    have hlt : r - z < sSup {lam : ℝ | ∃ σ : SubnormalizedState b,
        SubnormalizedState.ConditionalMinEntropyFeasible (a := a) ρ σ lam} := by
      linarith
    obtain ⟨mu, ⟨σ, hσ⟩, hmu⟩ := exists_lt_of_lt_csSup hS_ne hlt
    calc ρ.maxInformationE ≤ ((r - mu : ℝ) : EReal) :=
        maxInformationE_le_sub_of_hRFeasible_of_conditionalMinEntropyFeasible ρ hρ r hr σ mu hσ
      _ ≤ ((z : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)

end SubnormalizedState

/-- Order feasibility of the `H_R` constraint transports along an equality of
the underlying matrix: the constraint only sees the matrix, and the
positive-semidefiniteness proofs are irrelevant. -/
private theorem hRFeasible_of_matrix_eq (ρ : SubnormalizedState a) {M : CMatrix a}
    (hM : M.PosSemidef) (hm : ρ.matrix = M) (lam : ℝ)
    (h : SubnormalizedState.supportProjector M hM ≤ (Real.rpow 2 lam : ℂ) • M) :
    ρ.hRFeasible lam := by
  subst hm
  exact h

/-- For subnormalized states `ρ`, `σ` and an effect `0 ≤ E ≤ 1`, the real part
of `Tr[(ρ - σ) E]` is bounded by the purified distance: pass to the positive
part of the difference, lift the attaining positive spectral projector to the
normalized hat extensions, and apply Fuchs–van de Graaf there. -/
private theorem trace_sub_mul_effect_re_le_purifiedDistance
    (ρ σ : SubnormalizedState a) {E : CMatrix a} (hE : E.PosSemidef) (hEle : E ≤ 1) :
    ((ρ.matrix - σ.matrix) * E).trace.re ≤ ρ.purifiedDistance σ := by
  classical
  have hdiff : (ρ.matrix - σ.matrix).IsHermitian := ρ.pos.isHermitian.sub σ.pos.isHermitian
  have h1 : ((ρ.matrix - σ.matrix) * E).trace.re ≤ ((ρ.matrix - σ.matrix)⁺).trace.re :=
    hermitian_trace_mul_effect_le_posPart_trace _ E hdiff hE hEle
  have hScore : ((ρ.matrix - σ.matrix) *
      positiveSpectralProjector (ρ.matrix - σ.matrix) hdiff).trace.re =
      ((ρ.matrix - σ.matrix)⁺).trace.re :=
    positiveSpectralProjector_score_eq_posPart_trace _ hdiff
  have hÊpos : (Matrix.fromBlocks 0 0 0
      (positiveSpectralProjector (ρ.matrix - σ.matrix) hdiff) :
      CMatrix (Sum PUnit.{u + 1} a)).PosSemidef :=
    Matrix.fromBlocks_diagonal_posSemidef Matrix.PosSemidef.zero
      (positiveSpectralProjector_posSemidef _ hdiff)
  have hÊle : (Matrix.fromBlocks 0 0 0
      (positiveSpectralProjector (ρ.matrix - σ.matrix) hdiff) :
      CMatrix (Sum PUnit.{u + 1} a)) ≤ 1 := by
    rw [Matrix.le_iff]
    have hone : (1 : CMatrix (Sum PUnit.{u + 1} a)) =
        Matrix.fromBlocks 1 0 0 (1 : CMatrix a) := by
      apply Matrix.ext
      intro i j
      cases i <;> cases j <;>
        simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    have hsub : (1 : CMatrix (Sum PUnit.{u + 1} a)) -
        Matrix.fromBlocks 0 0 0 (positiveSpectralProjector (ρ.matrix - σ.matrix) hdiff) =
        Matrix.fromBlocks 1 0 0 (1 - positiveSpectralProjector (ρ.matrix - σ.matrix) hdiff) := by
      rw [hone]
      apply Matrix.ext
      intro i j
      cases i <;> cases j <;>
        simp [Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    rw [hsub]
    exact Matrix.fromBlocks_diagonal_posSemidef Matrix.PosSemidef.one
      (Matrix.le_iff.mp (positiveSpectralProjector_le_one _ hdiff))
  have hHatDiff : ρ.hatExtension.matrix - σ.hatExtension.matrix =
      Matrix.fromBlocks (ρ.hatFailureBlock - σ.hatFailureBlock) 0 0 (ρ.matrix - σ.matrix) := by
    have hρhat : ρ.hatExtension.matrix =
        Matrix.fromBlocks ρ.hatFailureBlock 0 0 ρ.matrix := rfl
    have hσhat : σ.hatExtension.matrix =
        Matrix.fromBlocks σ.hatFailureBlock 0 0 σ.matrix := rfl
    rw [hρhat, hσhat]
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;>
      simp [Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  have hScoreLift : ((ρ.hatExtension.matrix - σ.hatExtension.matrix) *
        Matrix.fromBlocks 0 0 0 (positiveSpectralProjector (ρ.matrix - σ.matrix) hdiff)).trace.re =
      ((ρ.matrix - σ.matrix) * positiveSpectralProjector (ρ.matrix - σ.matrix) hdiff).trace.re := by
    rw [hHatDiff, Matrix.fromBlocks_multiply]
    simp [Matrix.trace_fromBlocks_diagonal]
  have h2 : ((ρ.matrix - σ.matrix)⁺).trace.re ≤
      ρ.hatExtension.normalizedTraceDistance σ.hatExtension := by
    rw [← hScore, ← hScoreLift]
    exact (hermitian_trace_mul_effect_le_posPart_trace _
      (Matrix.fromBlocks 0 0 0 (positiveSpectralProjector (ρ.matrix - σ.matrix) hdiff))
      (ρ.hatExtension.pos.isHermitian.sub σ.hatExtension.pos.isHermitian) hÊpos hÊle).trans_eq
      (State.normalizedTraceDistance_eq_posPart_trace _ _).symm
  have h3 : ρ.hatExtension.normalizedTraceDistance σ.hatExtension ≤ ρ.purifiedDistance σ := by
    rw [SubnormalizedState.purifiedDistance_eq,
      SubnormalizedState.generalizedFidelity_eq_squaredFidelity_hatExtension]
    exact State.fuchs_van_de_graaf_upper _ _
  exact h1.trans (h2.trans h3)

/-- For `ρbar` in the purified-distance `δ`-ball around `ρ`, the trace mass of
`ρ` outside the truncation subspace (the complement `1 - P` of the spectral
projector selecting eigenvalues `≥ c` of `ρ`) is at most
`δ + √c · Tr[ρbar^{1/2}]`: split the trace along the spectral projectors `R`,
`1 - R` of `ρbar` at level `c`; on `R` the compression `Q ρ Q ≤ c • 1` gives a
`c · Tr R` contribution, and on `1 - R` the difference `ρ - ρbar` contributes
at most the purified distance.  The sum `c · Tr R + Tr[ρbar (1 - R)]` is
`Σ_j min(c, μ_j) ≤ √c · Σ_j √μ_j`. -/
private theorem tail_mass_bound_of_ball (ρ ρbar : SubnormalizedState a) {δ c : ℝ}
    (hc : 0 < c) (hball : ρ.purifiedBall δ ρbar)
    (P : CMatrix a) (hPdef : P = spectralPredicateProjector ρ.matrix ρ.pos.isHermitian
      (fun i => c ≤ ρ.pos.isHermitian.eigenvalues i)) :
    ((1 - P) * ρ.matrix).trace.re ≤
      δ + Real.sqrt c * psdTracePower ρbar.matrix ρbar.pos (1 / 2 : ℝ) := by
  classical
  have hQdef : (1 : CMatrix a) - P = spectralPredicateProjector ρ.matrix ρ.pos.isHermitian
      (fun i => ¬ c ≤ ρ.pos.isHermitian.eigenvalues i) := by
    rw [hPdef]
    exact spectralPredicateProjector_compl _ _ _
  have hQρ : (1 - P) * ρ.matrix = (1 - P) * ρ.matrix * (1 - P) := by
    have h := spectralPredicateProjector_mul_eq_sandwich ρ.matrix ρ.pos.isHermitian
      (fun i => ¬ c ≤ ρ.pos.isHermitian.eigenvalues i)
    rw [← hQdef] at h
    exact h
  have hQle : 1 - P ≤ 1 := by
    rw [hQdef]
    exact spectralPredicateProjector_le_one _ _ _
  have hQρQ_le_cQ : (1 - P) * ρ.matrix * (1 - P) ≤ (c : ℂ) • (1 - P) := by
    rw [hQdef]
    exact spectralPredicateProjector_compress_le _ _ _ (fun i hi => le_of_lt (lt_of_not_ge hi))
  have hQρQ_le_c1 : (1 - P) * ρ.matrix * (1 - P) ≤ (c : ℂ) • (1 : CMatrix a) :=
    hQρQ_le_cQ.trans (cMatrix_ofReal_smul_le_smul hc.le hQle)
  have hQρQ_le_ρ : (1 - P) * ρ.matrix * (1 - P) ≤ ρ.matrix := by
    rw [hQdef]
    exact spectralPredicateProjector_sandwich_le_self ρ.matrix ρ.pos _
  obtain ⟨R, hR⟩ : ∃ R : CMatrix a, R = spectralPredicateProjector ρbar.matrix
      ρbar.pos.isHermitian (fun j => c ≤ ρbar.pos.isHermitian.eigenvalues j) := ⟨_, rfl⟩
  have hRpos : R.PosSemidef := by rw [hR]; exact spectralPredicateProjector_posSemidef _ _ _
  have hRcompl : 1 - R = spectralPredicateProjector ρbar.matrix ρbar.pos.isHermitian
      (fun j => ¬ c ≤ ρbar.pos.isHermitian.eigenvalues j) := by
    rw [hR]; exact spectralPredicateProjector_compl _ _ _
  have hR1pos : (1 - R).PosSemidef := by
    rw [hRcompl]; exact spectralPredicateProjector_posSemidef _ _ _
  have hR1le : 1 - R ≤ 1 := by
    rw [hRcompl]; exact spectralPredicateProjector_le_one _ _ _
  have hRtrace : R.trace.re =
      ∑ j : a, (if c ≤ ρbar.pos.isHermitian.eigenvalues j then (1 : ℝ) else 0) := by
    rw [hR]; exact spectralPredicateProjector_trace_re _ _ _
  have hρbarR1 : (ρbar.matrix * (1 - R)).trace.re =
      ∑ j : a, (if ¬ c ≤ ρbar.pos.isHermitian.eigenvalues j then
        ρbar.pos.isHermitian.eigenvalues j else (0 : ℝ)) := by
    rw [hRcompl]; exact spectralPredicateProjector_trace_mul_re _ _ _
  have hQρQ_split : (1 - P) * ρ.matrix * (1 - P) * R + (1 - P) * ρ.matrix * (1 - P) * (1 - R) =
      (1 - P) * ρ.matrix * (1 - P) := by
    rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  have hsplit : ((1 - P) * ρ.matrix).trace.re =
      ((1 - P) * ρ.matrix * (1 - P) * R).trace.re +
        ((1 - P) * ρ.matrix * (1 - P) * (1 - R)).trace.re := by
    calc ((1 - P) * ρ.matrix).trace.re = ((1 - P) * ρ.matrix * (1 - P)).trace.re :=
          congrArg (fun X : CMatrix a => X.trace.re) hQρ
      _ = ((1 - P) * ρ.matrix * (1 - P) * R + (1 - P) * ρ.matrix * (1 - P) * (1 - R)).trace.re := by
            rw [hQρQ_split]
      _ = ((1 - P) * ρ.matrix * (1 - P) * R).trace.re +
            ((1 - P) * ρ.matrix * (1 - P) * (1 - R)).trace.re := by
            rw [Matrix.trace_add, Complex.add_re]
  have hTerm1 : ((1 - P) * ρ.matrix * (1 - P) * R).trace.re ≤ c * R.trace.re := by
    have h1 : (R * ((1 - P) * ρ.matrix * (1 - P))).trace.re ≤ (R * ((c : ℂ) • 1)).trace.re :=
      cMatrix_trace_mul_le_of_le_posSemidef_left hRpos hQρQ_le_c1
    have h2 : ((1 - P) * ρ.matrix * (1 - P) * R).trace.re =
        (R * ((1 - P) * ρ.matrix * (1 - P))).trace.re :=
      congrArg Complex.re (Matrix.trace_mul_comm _ _)
    have h3 : (R * ((c : ℂ) • (1 : CMatrix a))).trace.re = c * R.trace.re := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
      simp [Complex.mul_re]
    rw [h2]
    exact h1.trans_eq h3
  have hTerm2 : ((1 - P) * ρ.matrix * (1 - P) * (1 - R)).trace.re ≤
      δ + (ρbar.matrix * (1 - R)).trace.re := by
    have hle1 : ((1 - R) * ((1 - P) * ρ.matrix * (1 - P))).trace.re ≤
        ((1 - R) * ρ.matrix).trace.re :=
      cMatrix_trace_mul_le_of_le_posSemidef_left hR1pos hQρQ_le_ρ
    have hcomm1 : ((1 - P) * ρ.matrix * (1 - P) * (1 - R)).trace.re =
        ((1 - R) * ((1 - P) * ρ.matrix * (1 - P))).trace.re :=
      congrArg Complex.re (Matrix.trace_mul_comm _ _)
    have hsplitρ : ((1 - R) * ρ.matrix).trace.re =
        ((1 - R) * (ρ.matrix - ρbar.matrix)).trace.re + ((1 - R) * ρbar.matrix).trace.re := by
      have hid : (1 - R) * (ρ.matrix - ρbar.matrix) + (1 - R) * ρbar.matrix = (1 - R) * ρ.matrix := by
        rw [← Matrix.mul_add, sub_add_cancel]
      rw [← hid, Matrix.trace_add, Complex.add_re]
    have hdiffle : ((1 - R) * (ρ.matrix - ρbar.matrix)).trace.re ≤ δ := by
      have h0 := trace_sub_mul_effect_re_le_purifiedDistance ρ ρbar hR1pos hR1le
      have hcomm2 : ((1 - R) * (ρ.matrix - ρbar.matrix)).trace.re =
          ((ρ.matrix - ρbar.matrix) * (1 - R)).trace.re :=
        congrArg Complex.re (Matrix.trace_mul_comm _ _)
      have hdist : ρ.purifiedDistance ρbar ≤ δ := hball
      rw [hcomm2]
      exact h0.trans hdist
    have hcomm3 : ((1 - R) * ρbar.matrix).trace.re = (ρbar.matrix * (1 - R)).trace.re :=
      congrArg Complex.re (Matrix.trace_mul_comm _ _)
    linarith
  have hQρ_bound : ((1 - P) * ρ.matrix).trace.re ≤
      c * R.trace.re + δ + (ρbar.matrix * (1 - R)).trace.re := by
    linarith [hsplit, hTerm1, hTerm2]
  have hsum_id : c * R.trace.re + (ρbar.matrix * (1 - R)).trace.re =
      ∑ j : a, (if c ≤ ρbar.pos.isHermitian.eigenvalues j then c
        else ρbar.pos.isHermitian.eigenvalues j) := by
    rw [hRtrace, hρbarR1, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : c ≤ ρbar.pos.isHermitian.eigenvalues j <;> simp [hj]
  have hmin_le : ∀ j : a, (if c ≤ ρbar.pos.isHermitian.eigenvalues j then c
        else ρbar.pos.isHermitian.eigenvalues j) ≤
      Real.sqrt c * Real.sqrt (ρbar.pos.isHermitian.eigenvalues j) := by
    intro j
    have hνj : 0 ≤ ρbar.pos.isHermitian.eigenvalues j := ρbar.pos.eigenvalues_nonneg j
    by_cases hj : c ≤ ρbar.pos.isHermitian.eigenvalues j
    · rw [ite_eq_left hj]
      have h1 : c * c ≤ c * ρbar.pos.isHermitian.eigenvalues j :=
        mul_le_mul_of_nonneg_left hj hc.le
      have h2 : Real.sqrt (c * c) ≤ Real.sqrt (c * ρbar.pos.isHermitian.eigenvalues j) :=
        Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul_self hc.le, Real.sqrt_mul hc.le] at h2
      exact h2
    · rw [ite_eq_right hj]
      have hle : ρbar.pos.isHermitian.eigenvalues j ≤ c := le_of_not_ge hj
      have h1 : ρbar.pos.isHermitian.eigenvalues j * ρbar.pos.isHermitian.eigenvalues j ≤
          c * ρbar.pos.isHermitian.eigenvalues j := mul_le_mul_of_nonneg_right hle hνj
      have h2 : Real.sqrt (ρbar.pos.isHermitian.eigenvalues j * ρbar.pos.isHermitian.eigenvalues j) ≤
          Real.sqrt (c * ρbar.pos.isHermitian.eigenvalues j) := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul_self hνj, Real.sqrt_mul hc.le] at h2
      exact h2
  have hsum_le : (∑ j : a, (if c ≤ ρbar.pos.isHermitian.eigenvalues j then c
        else ρbar.pos.isHermitian.eigenvalues j)) ≤
      Real.sqrt c * psdTracePower ρbar.matrix ρbar.pos (1 / 2 : ℝ) := by
    have h2 : (∑ j : a, Real.sqrt c * Real.sqrt (ρbar.pos.isHermitian.eigenvalues j)) =
        Real.sqrt c * psdTracePower ρbar.matrix ρbar.pos (1 / 2 : ℝ) := by
      rw [psdTracePower_eq_sum_eigenvalues_rpow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    exact (Finset.sum_le_sum fun j _ => hmin_le j).trans_eq h2
  calc ((1 - P) * ρ.matrix).trace.re ≤ c * R.trace.re + δ + (ρbar.matrix * (1 - R)).trace.re :=
        hQρ_bound
    _ = c * R.trace.re + (ρbar.matrix * (1 - R)).trace.re + δ := by ring
    _ = (∑ j : a, (if c ≤ ρbar.pos.isHermitian.eigenvalues j then c
          else ρbar.pos.isHermitian.eigenvalues j)) + δ := by rw [hsum_id]
    _ ≤ Real.sqrt c * psdTracePower ρbar.matrix ρbar.pos (1 / 2 : ℝ) + δ := by linarith [hsum_le]
    _ = δ + Real.sqrt c * psdTracePower ρbar.matrix ρbar.pos (1 / 2 : ℝ) := by ring

/-- Self-contained spectral truncation: for a subnormalized state and an accuracy parameter there is a spectral projector whose compression is close in purified distance and whose smallest-nonzero-eigenvalue entropy is controlled by the smooth max-entropy.  This is the self-contained form of the external truncation lemma that the printed proof of the spectral filter lemma below cites; the development below re-establishes the truncation directly with a different threshold rather than applying this statement. -/
theorem exists_spectralProjector_berta_A15 (ρ : SubnormalizedState a) {δ : ℝ} (hδ0 : 0 < δ)
    (hδlt : δ < Real.sqrt ρ.matrix.trace.re) :
    ∃ P : CMatrix a, ∃ hP : P.PosSemidef, ∃ hPle : P ≤ 1,
      P * P = P ∧ ρ.matrix.trace.re - ((P * P * ρ.matrix).trace.re) ≤ 3 * δ ∧
      ((ρ.pinch P hP hPle).HR + (2 * QIT.log2 δ : EReal) ≤
        (ρ.smoothMaxEntropy δ hδ0.le hδlt : EReal)) := by
  classical
  set H : ℝ := ρ.smoothMaxEntropy δ hδ0.le hδlt with hHdef
  set c : ℝ := δ ^ 2 * 2 ^ (-H) with hcdef
  have hc_pos : 0 < c := by
    rw [hcdef]
    exact mul_pos (sq_pos_of_pos hδ0) (Real.rpow_pos_of_pos (by norm_num) _)
  set P : CMatrix a := spectralPredicateProjector ρ.matrix ρ.pos.isHermitian
    (fun i => c ≤ ρ.pos.isHermitian.eigenvalues i) with hPdef
  have hP : P.PosSemidef := by rw [hPdef]; exact spectralPredicateProjector_posSemidef _ _ _
  have hPle : P ≤ 1 := by rw [hPdef]; exact spectralPredicateProjector_le_one _ _ _
  have hPid : P * P = P := by rw [hPdef]; exact spectralPredicateProjector_idempotent _ _ _
  refine ⟨P, hP, hPle, hPid, ?_, ?_⟩
  · -- trace bound: ρ.trace.re - (P ρ).trace.re = ((1 - P) ρ).trace.re ≤ 2δ ≤ 3δ
    rw [hPid]
    have hsub : ρ.matrix.trace.re - (P * ρ.matrix).trace.re = ((1 - P) * ρ.matrix).trace.re := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
    rw [hsub]
    have htail : ((1 - P) * ρ.matrix).trace.re ≤ 2 * δ := by
      by_contra hcon
      push Not at hcon
      have hne : {h : ℝ | ∃ ρ' : SubnormalizedState a, ρ.purifiedBall δ ρ' ∧
          h = ρ'.maxEntropyRaw}.Nonempty :=
        ⟨ρ.maxEntropyRaw, ρ, SubnormalizedState.purifiedBall_self_of_nonneg ρ hδ0.le, rfl⟩
      set T : ℝ := ((1 - P) * ρ.matrix).trace.re with hTdef
      set α : ℝ := (T - δ) / δ with hαdef
      have hα1 : 1 < α := by
        rw [hαdef, lt_div_iff₀ hδ0]
        linarith
      set η : ℝ := QIT.log2 α with hηdef
      have hηpos : 0 < η := by
        rw [hηdef]
        unfold QIT.log2
        exact div_pos (Real.log_pos hα1) (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      have hex : ∃ ρbar : SubnormalizedState a, ρ.purifiedBall δ ρbar ∧ ρbar.maxEntropyRaw < H + η := by
        by_contra hcon'
        push Not at hcon'
        have hlb : H + η ≤ sInf {h : ℝ | ∃ ρ' : SubnormalizedState a, ρ.purifiedBall δ ρ' ∧
            h = ρ'.maxEntropyRaw} := by
          apply le_csInf hne
          rintro h ⟨ρ', hball', rfl⟩
          exact hcon' ρ' hball'
        rw [hHdef, SubnormalizedState.smoothMaxEntropy_eq] at hlb
        linarith
      obtain ⟨ρbar, hball, hHbarlt⟩ := hex
      have hwit : T ≤ δ + Real.sqrt c * psdTracePower ρbar.matrix ρbar.pos (1 / 2 : ℝ) := by
        have h := tail_mass_bound_of_ball ρ ρbar hc_pos hball P hPdef
        rw [← hTdef] at h
        exact h
      have hρbartr : 0 < ρbar.matrix.trace.re :=
        SubnormalizedState.purifiedBall_trace_pos_of_lt_sqrt_trace ρ ρbar hδlt hball
      have hρbarne : ρbar.matrix ≠ 0 := by
        intro h0
        rw [h0] at hρbartr
        simp at hρbartr
      have htbarpos : 0 < psdTracePower ρbar.matrix ρbar.pos (1 / 2 : ℝ) :=
        psdTracePower_pos_of_ne_zero ρbar.matrix ρbar.pos hρbarne
      have htbareq : (2 : ℝ) ^ (ρbar.maxEntropyRaw / 2) = psdTracePower ρbar.matrix ρbar.pos (1 / 2 : ℝ) := by
        have hdef : ρbar.maxEntropyRaw = 2 * QIT.log2 (psdTracePower ρbar.matrix ρbar.pos (1 / 2 : ℝ)) :=
          rfl
        rw [hdef, show 2 * QIT.log2 (psdTracePower ρbar.matrix ρbar.pos (1 / 2 : ℝ)) / 2 =
            QIT.log2 (psdTracePower ρbar.matrix ρbar.pos (1 / 2 : ℝ)) by ring]
        exact QIT.rpow_two_log2_pos htbarpos
      set β : ℝ := (2 : ℝ) ^ (η / 2) with hβdef
      have hβpos : 0 < β := by
        rw [hβdef]
        exact Real.rpow_pos_of_pos (by norm_num) _
      have hβsq : β ^ 2 = α := by
        rw [pow_two, hβdef, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show η / 2 + η / 2 = η by ring, hηdef]
        exact QIT.rpow_two_log2_pos (lt_trans zero_lt_one hα1)
      have hβ1 : 1 < β := by
        have h0 : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ (η / 2) :=
          (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr (by linarith)
        rw [Real.rpow_zero] at h0
        rw [hβdef]
        exact h0
      have hlte : psdTracePower ρbar.matrix ρbar.pos (1 / 2 : ℝ) < (2 : ℝ) ^ (H / 2) * β := by
        have hexp : ρbar.maxEntropyRaw / 2 < H / 2 + η / 2 := by linarith
        have h1 : (2 : ℝ) ^ (ρbar.maxEntropyRaw / 2) < (2 : ℝ) ^ (H / 2 + η / 2) :=
          (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hexp
        have h2 : (2 : ℝ) ^ (H / 2 + η / 2) = (2 : ℝ) ^ (H / 2) * (2 : ℝ) ^ (η / 2) :=
          Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _
        rw [← htbareq, hβdef, ← h2]
        exact h1
      have hsqrtc : Real.sqrt c = δ * (2 : ℝ) ^ (-H / 2) := by
        have h1 : (δ * (2 : ℝ) ^ (-H / 2)) ^ 2 = c := by
          rw [hcdef, mul_pow]
          congr 1
          rw [pow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            show -H / 2 + -H / 2 = -H by ring]
        rw [← h1]
        exact Real.sqrt_sq (mul_nonneg hδ0.le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le)
      have hβlt : β < α := by
        nlinarith [hβsq, hβ1, hβpos]
      have hδα : δ * α = T - δ := by
        rw [hαdef, mul_comm, div_mul_cancel₀ _ hδ0.ne']
      have hchain : T < T := by
        calc T ≤ δ + Real.sqrt c * psdTracePower ρbar.matrix ρbar.pos (1 / 2 : ℝ) := hwit
          _ < δ + Real.sqrt c * ((2 : ℝ) ^ (H / 2) * β) := by
                have hlt : Real.sqrt c * psdTracePower ρbar.matrix ρbar.pos (1 / 2 : ℝ) <
                    Real.sqrt c * ((2 : ℝ) ^ (H / 2) * β) :=
                  mul_lt_mul_of_pos_left hlte (Real.sqrt_pos_of_pos hc_pos)
                linarith
          _ = δ + δ * β := by
                have hsc : Real.sqrt c * (2 : ℝ) ^ (H / 2) = δ := by
                  rw [hsqrtc, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                    show -H / 2 + H / 2 = (0 : ℝ) by ring, Real.rpow_zero, mul_one]
                rw [show Real.sqrt c * ((2 : ℝ) ^ (H / 2) * β) =
                    (Real.sqrt c * (2 : ℝ) ^ (H / 2)) * β by ring, hsc]
          _ < δ + δ * α := by linarith [mul_lt_mul_of_pos_left hβlt hδ0]
          _ = T := by linarith [hδα]
      exact lt_irrefl T hchain
    linarith [htail, hδ0.le]
  · -- entropy clause: HR (P ρ P) + 2 log2 δ ≤ H
    have hPρPpos : (P * ρ.matrix * P).PosSemidef := by
      simpa [hP.isHermitian.eq, Matrix.mul_assoc] using ρ.pos.conjTranspose_mul_mul_same P
    have hpinch_matrix : (ρ.pinch P hP hPle).matrix = P * ρ.matrix * P :=
      SubnormalizedState.pinch_matrix ρ P hP hPle
    have hcompress : (c : ℂ) • P ≤ P * ρ.matrix * P := by
      rw [hPdef]
      exact spectralPredicateProjector_compress_ge _ _ _ (fun i hi => hi)
    have hsupp : SubnormalizedState.supportProjector (P * ρ.matrix * P) hPρPpos ≤ P :=
      supportProjector_le_projector_of_sandwich ρ.pos hP hPid
    have hrpow : (2 : ℝ) ^ (-QIT.log2 c) = c⁻¹ := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      exact QIT.rpow_two_log2_pos hc_pos
    have hP_le : P ≤ (Real.rpow 2 (-QIT.log2 c) : ℂ) • (P * ρ.matrix * P) := by
      have hsc : ((Real.rpow 2 (-QIT.log2 c) : ℝ) : ℂ) = ((c⁻¹ : ℝ) : ℂ) := by
        exact_mod_cast hrpow
      have hscale : ((c⁻¹ : ℝ) : ℂ) • (P * ρ.matrix * P) - P =
          ((c⁻¹ : ℝ) : ℂ) • (P * ρ.matrix * P - ((c : ℝ) : ℂ) • P) := by
        rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne',
          Complex.ofReal_one, one_smul]
      rw [hsc, Matrix.le_iff, hscale]
      rw [Matrix.le_iff] at hcompress
      exact hcompress.smul (by exact_mod_cast inv_nonneg.mpr hc_pos.le)
    have hfeasM : SubnormalizedState.supportProjector (P * ρ.matrix * P) hPρPpos ≤
        (Real.rpow 2 (-QIT.log2 c) : ℂ) • (P * ρ.matrix * P) :=
      hsupp.trans hP_le
    have hfeas : (ρ.pinch P hP hPle).hRFeasible (-QIT.log2 c) :=
      hRFeasible_of_matrix_eq (ρ.pinch P hP hPle) hPρPpos hpinch_matrix _ hfeasM
    have hHR : (ρ.pinch P hP hPle).HR ≤ ((-QIT.log2 c : ℝ) : EReal) :=
      SubnormalizedState.HR_le_of_feasible _ hfeas
    have hlog2δ2 : QIT.log2 (δ ^ 2) = 2 * QIT.log2 δ := by
      unfold QIT.log2
      rw [Real.log_pow]
      ring
    have hlog2c : QIT.log2 c = 2 * QIT.log2 δ - H := by
      rw [hcdef, QIT.log2_mul (sq_pos_of_pos hδ0).ne'
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne', QIT.log2_two_rpow, hlog2δ2]
      ring
    calc (ρ.pinch P hP hPle).HR + (2 * QIT.log2 δ : EReal)
        = (ρ.pinch P hP hPle).HR + ((2 * QIT.log2 δ : ℝ) : EReal) := by
          congr 1
      _ ≤ ((-QIT.log2 c : ℝ) : EReal) + ((2 * QIT.log2 δ : ℝ) : EReal) :=
          add_le_add hHR le_rfl
      _ = (((-QIT.log2 c) + 2 * QIT.log2 δ : ℝ) : EReal) := (EReal.coe_add _ _).symm
      _ = (H : EReal) := by
          congr 1
          linarith [hlog2c]

omit [DecidableEq a] in
/-- Trace monotonicity in the Loewner order on finite complex matrices. -/
private theorem efb_trace_re_mono {A B : CMatrix a} (hAB : A ≤ B) :
    A.trace.re ≤ B.trace.re := by
  have hd := Matrix.PosSemidef.trace_nonneg (Matrix.le_iff.mp hAB)
  rw [Matrix.trace_sub] at hd
  have hd' : (0 : ℝ) ≤ B.trace.re - A.trace.re := by
    have h1 := hd.1
    rw [Complex.sub_re] at h1
    exact h1
  linarith

omit [DecidableEq a] in
/-- Frobenius Cauchy–Schwarz: `|Tr(XY)| ≤ √(Tr(XXᴴ)) √(Tr(YᴴY))`. -/
private theorem efb_abs_trace_mul_le (X Y : CMatrix a) :
    Complex.abs (X * Y).trace ≤
      Real.sqrt (X * Matrix.conjTranspose X).trace.re *
        Real.sqrt (Matrix.conjTranspose Y * Y).trace.re := by
  classical
  have hexp : (X * Y).trace = ∑ i : a, ∑ j : a, X i j * Y j i := by
    rw [Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => Matrix.mul_apply
  have hXX : (X * Matrix.conjTranspose X).trace =
      ∑ i : a, ∑ j : a, (Complex.normSq (X i j) : ℂ) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => Matrix.mul_apply.trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, show star (X i j) = (starRingEnd ℂ) (X i j) from rfl,
      Complex.mul_conj]
  have hYY : (Matrix.conjTranspose Y * Y).trace =
      ∑ i : a, ∑ j : a, (Complex.normSq (Y j i) : ℂ) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => Matrix.mul_apply.trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, mul_comm,
      show star (Y j i) = (starRingEnd ℂ) (Y j i) from rfl, Complex.mul_conj]
  have habs : Complex.abs (X * Y).trace ≤ ∑ i : a, ∑ j : a, ‖X i j‖ * ‖Y j i‖ := by
    rw [hexp]
    calc Complex.abs (∑ i : a, ∑ j : a, X i j * Y j i)
        = ‖∑ i : a, ∑ j : a, X i j * Y j i‖ := rfl
      _ ≤ ∑ i : a, ‖∑ j : a, X i j * Y j i‖ := norm_sum_le _ _
      _ ≤ ∑ i : a, ∑ j : a, ‖X i j * Y j i‖ :=
          Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ i : a, ∑ j : a, ‖X i j‖ * ‖Y j i‖ :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => norm_mul _ _
  have hXre : (X * Matrix.conjTranspose X).trace.re = ∑ i : a, ∑ j : a, ‖X i j‖ ^ 2 := by
    have h1 : (X * Matrix.conjTranspose X).trace =
        ((∑ i : a, ∑ j : a, Complex.normSq (X i j) : ℝ) : ℂ) := by
      rw [hXX]
      simp only [← Complex.ofReal_sum]
    rw [h1, Complex.ofReal_re]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Complex.normSq_eq_norm_sq _
  have hYre : (Matrix.conjTranspose Y * Y).trace.re = ∑ i : a, ∑ j : a, ‖Y j i‖ ^ 2 := by
    have h1 : (Matrix.conjTranspose Y * Y).trace =
        ((∑ i : a, ∑ j : a, Complex.normSq (Y j i) : ℝ) : ℂ) := by
      rw [hYY]
      simp only [← Complex.ofReal_sum]
    rw [h1, Complex.ofReal_re]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Complex.normSq_eq_norm_sq _
  have hcs : (∑ i : a, ∑ j : a, ‖X i j‖ * ‖Y j i‖) ^ 2 ≤
      (∑ i : a, ∑ j : a, ‖X i j‖ ^ 2) * (∑ i : a, ∑ j : a, ‖Y j i‖ ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ (α := a × a))
      (fun p : a × a => ‖X p.1 p.2‖) (fun p : a × a => ‖Y p.2 p.1‖)
    simpa only [Fintype.sum_prod_type] using h
  have hA_nn : 0 ≤ ∑ i : a, ∑ j : a, ‖X i j‖ * ‖Y j i‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hP_nn : 0 ≤ ∑ i : a, ∑ j : a, ‖X i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  calc Complex.abs (X * Y).trace ≤ ∑ i : a, ∑ j : a, ‖X i j‖ * ‖Y j i‖ := habs
    _ = Real.sqrt ((∑ i : a, ∑ j : a, ‖X i j‖ * ‖Y j i‖) ^ 2) := (Real.sqrt_sq hA_nn).symm
    _ ≤ Real.sqrt ((∑ i : a, ∑ j : a, ‖X i j‖ ^ 2) * (∑ i : a, ∑ j : a, ‖Y j i‖ ^ 2)) :=
        Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∑ i : a, ∑ j : a, ‖X i j‖ ^ 2) *
          Real.sqrt (∑ i : a, ∑ j : a, ‖Y j i‖ ^ 2) := Real.sqrt_mul hP_nn _
    _ = Real.sqrt (X * Matrix.conjTranspose X).trace.re *
          Real.sqrt (Matrix.conjTranspose Y * Y).trace.re := by rw [hXre, hYre]

/-- Triangle inequality for the trace norm, from the variational
characterization. -/
private theorem efb_traceNorm_add_le (X Y : CMatrix a) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨U, hU⟩ := traceNorm_variational_exists_unitary_abs_trace (X + Y)
  rw [← hU]
  calc Complex.abs (((X + Y) * (U : CMatrix a)).trace)
      = Complex.abs ((X * (U : CMatrix a)).trace + (Y * (U : CMatrix a)).trace) := by
        rw [Matrix.add_mul, Matrix.trace_add]
    _ ≤ Complex.abs ((X * (U : CMatrix a)).trace) +
          Complex.abs ((Y * (U : CMatrix a)).trace) := Complex.norm_add_le' _ _
    _ ≤ traceNorm X + traceNorm Y :=
        add_le_add (traceNorm_variational_unitary_abs_trace_le X U)
          (traceNorm_variational_unitary_abs_trace_le Y U)

/-- Trace-norm Cauchy–Schwarz: `‖XY‖₁ ≤ √(Tr(XXᴴ)) √(Tr(YᴴY))`. -/
private theorem efb_traceNorm_mul_le (X Y : CMatrix a) :
    traceNorm (X * Y) ≤
      Real.sqrt (X * Matrix.conjTranspose X).trace.re *
        Real.sqrt (Matrix.conjTranspose Y * Y).trace.re := by
  obtain ⟨U, hU⟩ := traceNorm_variational_exists_unitary_abs_trace (X * Y)
  rw [← hU]
  have hcs := efb_abs_trace_mul_le X (Y * (U : CMatrix a))
  have hYU : (Matrix.conjTranspose (Y * (U : CMatrix a)) *
      (Y * (U : CMatrix a))).trace.re = (Matrix.conjTranspose Y * Y).trace.re := by
    have hU1 : (U : CMatrix a) * Matrix.conjTranspose (U : CMatrix a) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.coe_mul_star_self U
    have hmat : Matrix.conjTranspose (Y * (U : CMatrix a)) * (Y * (U : CMatrix a)) =
        Matrix.conjTranspose (U : CMatrix a) *
          ((Matrix.conjTranspose Y * Y) * (U : CMatrix a)) := by
      rw [Matrix.conjTranspose_mul]
      noncomm_ring
    rw [hmat, Matrix.trace_mul_comm, Matrix.mul_assoc, hU1, Matrix.mul_one]
  calc Complex.abs ((X * Y * (U : CMatrix a)).trace)
      = Complex.abs ((X * (Y * (U : CMatrix a))).trace) := by rw [Matrix.mul_assoc]
    _ ≤ Real.sqrt (X * Matrix.conjTranspose X).trace.re *
          Real.sqrt (Matrix.conjTranspose (Y * (U : CMatrix a)) *
            (Y * (U : CMatrix a))).trace.re := hcs
    _ = Real.sqrt (X * Matrix.conjTranspose X).trace.re *
          Real.sqrt (Matrix.conjTranspose Y * Y).trace.re := by rw [hYU]

/-- The half-power trace is the trace of the positive square root. -/
private theorem efb_psdTracePower_half_eq {M : CMatrix a} (hM : M.PosSemidef) :
    psdTracePower M hM (1 / 2 : ℝ) = (psdSqrt M).trace.re := by
  have h2 : psdSqrt M = CFC.rpow M (1 / 2 : ℝ) := CFC.sqrt_eq_rpow
  rw [psdTracePower_eq, h2]

/-- The support projector does not depend on the positive-semidefiniteness
proof. -/
private theorem efb_supportProjector_congr {M N : CMatrix a} (hM : M.PosSemidef)
    (hN : N.PosSemidef) (h : M = N) :
    SubnormalizedState.supportProjector M hM = SubnormalizedState.supportProjector N hN := by
  subst h
  rfl

/-- The trace norm of `√ρ · √(PρP)` for a positive semidefinite `P` is the
compressed trace `Tr(√ρ P √ρ) = Tr(ρ P)`. -/
private theorem efb_traceNorm_psdSqrt_mul_psdSqrt_pinch (ρ : SubnormalizedState a)
    {P : CMatrix a} (hP : P.PosSemidef) :
    traceNorm (psdSqrt ρ.matrix * psdSqrt (P * ρ.matrix * P)) =
      (ρ.matrix * P).trace.re := by
  have hσpos : (P * ρ.matrix * P).PosSemidef := by
    simpa [hP.isHermitian.eq, Matrix.mul_assoc] using ρ.pos.conjTranspose_mul_mul_same P
  have hW : (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).PosSemidef := by
    have h := hP.conjTranspose_mul_mul_same (psdSqrt ρ.matrix)
    rw [(psdSqrt_isHermitian ρ.matrix).eq] at h
    exact h
  have hSS : psdSqrt ρ.matrix * psdSqrt ρ.matrix = ρ.matrix :=
    psdSqrt_mul_self_of_posSemidef ρ.pos
  have hσSS : psdSqrt (P * ρ.matrix * P) * psdSqrt (P * ρ.matrix * P) = P * ρ.matrix * P :=
    psdSqrt_mul_self_of_posSemidef hσpos
  rw [traceNorm_eq_trace_psdSqrt_mul_conjTranspose]
  have hZZ : (psdSqrt ρ.matrix * psdSqrt (P * ρ.matrix * P)) *
      Matrix.conjTranspose (psdSqrt ρ.matrix * psdSqrt (P * ρ.matrix * P)) =
      (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) ^ 2 := by
    rw [Matrix.conjTranspose_mul, (psdSqrt_isHermitian _).eq, (psdSqrt_isHermitian _).eq, sq]
    calc psdSqrt ρ.matrix * psdSqrt (P * ρ.matrix * P) *
          (psdSqrt (P * ρ.matrix * P) * psdSqrt ρ.matrix)
        = psdSqrt ρ.matrix * (psdSqrt (P * ρ.matrix * P) * psdSqrt (P * ρ.matrix * P)) *
            psdSqrt ρ.matrix := by noncomm_ring
      _ = psdSqrt ρ.matrix * (P * ρ.matrix * P) * psdSqrt ρ.matrix := by rw [hσSS]
      _ = psdSqrt ρ.matrix * P * ρ.matrix * P * psdSqrt ρ.matrix := by noncomm_ring
      _ = psdSqrt ρ.matrix * P * (psdSqrt ρ.matrix * psdSqrt ρ.matrix) * P *
            psdSqrt ρ.matrix := by rw [hSS]
      _ = (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) *
            (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) := by noncomm_ring
  rw [hZZ]
  have hsqrt : psdSqrt ((psdSqrt ρ.matrix * P * psdSqrt ρ.matrix) ^ 2) =
      psdSqrt ρ.matrix * P * psdSqrt ρ.matrix :=
    CFC.sqrt_sq _ hW.nonneg
  rw [hsqrt]
  have htr : (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).trace = (ρ.matrix * P).trace := by
    calc (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).trace
        = (psdSqrt ρ.matrix * psdSqrt ρ.matrix * P).trace := Matrix.trace_mul_cycle _ _ _
      _ = (ρ.matrix * P).trace := by rw [hSS]
  rw [htr]

/-- For a projector `P` (positive semidefinite idempotent effect), the purified
distance between `ρ` and its pinch is bounded by the tail mass:
`P(ρ, PρP) ≤ √(2 Tr(ρ(1-P)))`.  This is the subnormalized-state fidelity
computation [BertaChristandlRenner2009Qrst, QRST_v18.tex:1247-1286] step that
evaluates `F̄(ρ, PρP) = (Tr(ρP) + √((1-Trρ)(1-Tr(PρP))))²`. -/
private theorem efb_purifiedDistance_pinch_le (ρ : SubnormalizedState a)
    {P : CMatrix a} (hP : P.PosSemidef) (hPle : P ≤ 1) (hPid : P * P = P) :
    ρ.purifiedDistance (ρ.pinch P hP hPle) ≤
      Real.sqrt (2 * (ρ.matrix * (1 - P)).trace.re) := by
  classical
  have hσpm : (ρ.pinch P hP hPle).matrix = P * ρ.matrix * P :=
    SubnormalizedState.pinch_matrix ρ P hP hPle
  have hb' : (P * ρ.matrix * P).trace.re = (ρ.matrix * P).trace.re := by
    have h1 : (P * ρ.matrix * P).trace = (P * P * ρ.matrix).trace :=
      Matrix.trace_mul_cycle P ρ.matrix P
    rw [hPid] at h1
    have h2 : (P * ρ.matrix).trace = (ρ.matrix * P).trace := Matrix.trace_mul_comm _ _
    rw [h1, h2]
  have hW : (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).PosSemidef := by
    have h := hP.conjTranspose_mul_mul_same (psdSqrt ρ.matrix)
    rw [(psdSqrt_isHermitian ρ.matrix).eq] at h
    exact h
  have hx_eq : (ρ.matrix * P).trace.re =
      (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).trace.re := by
    have htr : (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).trace = (ρ.matrix * P).trace := by
      calc (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).trace
          = (psdSqrt ρ.matrix * psdSqrt ρ.matrix * P).trace := Matrix.trace_mul_cycle _ _ _
        _ = (ρ.matrix * P).trace := by rw [psdSqrt_mul_self_of_posSemidef ρ.pos]
    rw [htr]
  have hW2 : (psdSqrt ρ.matrix * (1 - P) * psdSqrt ρ.matrix).PosSemidef := by
    have h := (Matrix.le_iff.mp hPle).conjTranspose_mul_mul_same (psdSqrt ρ.matrix)
    rw [(psdSqrt_isHermitian ρ.matrix).eq] at h
    exact h
  have hT_eq : (ρ.matrix * (1 - P)).trace.re =
      (psdSqrt ρ.matrix * (1 - P) * psdSqrt ρ.matrix).trace.re := by
    have htr : (ρ.matrix * (1 - P)).trace =
        (psdSqrt ρ.matrix * (1 - P) * psdSqrt ρ.matrix).trace := by
      calc (ρ.matrix * (1 - P)).trace
          = (psdSqrt ρ.matrix * psdSqrt ρ.matrix * (1 - P)).trace := by
            rw [psdSqrt_mul_self_of_posSemidef ρ.pos]
        _ = ((1 - P) * psdSqrt ρ.matrix * psdSqrt ρ.matrix).trace :=
            Matrix.trace_mul_cycle _ _ _
        _ = (psdSqrt ρ.matrix * (1 - P) * psdSqrt ρ.matrix).trace :=
            Matrix.trace_mul_cycle _ _ _
    rw [htr]
  have hxnn : 0 ≤ (ρ.matrix * P).trace.re := by
    rw [hx_eq]
    exact (Matrix.PosSemidef.trace_nonneg hW).1
  have hTnn : 0 ≤ (ρ.matrix * (1 - P)).trace.re := by
    rw [hT_eq]
    exact (Matrix.PosSemidef.trace_nonneg hW2).1
  have hsx : ρ.matrix.trace.re =
      (ρ.matrix * P).trace.re + (ρ.matrix * (1 - P)).trace.re := by
    have hsplit : ρ.matrix = ρ.matrix * P + ρ.matrix * (1 - P) := by
      rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    have h1 := congrArg Matrix.trace hsplit
    rw [Matrix.trace_add] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.add_re] at h2
    exact h2
  simp only [SubnormalizedState.purifiedDistance_eq, SubnormalizedState.generalizedFidelity_eq]
  rw [hσpm, efb_traceNorm_psdSqrt_mul_psdSqrt_pinch ρ hP, hb']
  set s := ρ.matrix.trace.re with hsdef
  set x := (ρ.matrix * P).trace.re with hxdef
  set T := (ρ.matrix * (1 - P)).trace.re with hTdef
  have hs1 : s ≤ 1 := ρ.trace_le_one
  have h1s : (0 : ℝ) ≤ 1 - s := by linarith
  have hxles : x ≤ s := by linarith
  have h11 : (1 : ℝ) - s ≤ 1 - x := by linarith
  have hya : (1 - s) ≤ Real.sqrt ((1 - s) * (1 - x)) := by
    have h4 : (1 - s) * (1 - s) ≤ (1 - s) * (1 - x) := mul_le_mul_of_nonneg_left h11 h1s
    have h5 : Real.sqrt ((1 - s) * (1 - s)) ≤ Real.sqrt ((1 - s) * (1 - x)) :=
      Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_mul_self h1s] at h5
  have hstep : (x + (1 - s)) ^ 2 ≤ (x + Real.sqrt ((1 - s) * (1 - x))) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (add_le_add_right hya x) 2
  have hfin : 1 - (x + Real.sqrt ((1 - s) * (1 - x))) ^ 2 ≤ 2 * T := by
    have h2 : 1 - (x + (1 - s)) ^ 2 = T * (2 - T) := by
      have hsx' : s = x + T := by linarith
      rw [hsx']
      ring
    have h3 : T * (2 - T) ≤ T * 2 := mul_le_mul_of_nonneg_left (by linarith) hTnn
    have h4 : 1 - (x + Real.sqrt ((1 - s) * (1 - x))) ^ 2 ≤ 1 - (x + (1 - s)) ^ 2 :=
      sub_le_sub_left hstep 1
    linarith
  exact Real.sqrt_le_sqrt hfin

/-- The real-analysis core of the tail estimate: with
`γ := √(1-δ²) - √((1-s)(1-q))`, one has `q (s - 3δ) ≤ (max (γ - δ) 0)²`
whenever `s, q ∈ [0,1]` and `0 < δ`. -/
private theorem efb_real_key {s q δ : ℝ} (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hδ0 : 0 < δ) :
    q * (s - 3 * δ) ≤
      (max (Real.sqrt (1 - δ ^ 2) - Real.sqrt ((1 - s) * (1 - q)) - δ) 0) ^ 2 := by
  by_cases h3 : s ≤ 3 * δ
  · have hLHS : q * (s - 3 * δ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq0 (by linarith)
    exact hLHS.trans (sq_nonneg _)
  have h3 : 3 * δ < s := lt_of_not_ge h3
  have hδ3 : δ < 1 / 3 := by linarith
  have h13 : (0 : ℝ) ≤ 1 - 3 * δ := by linarith
  have h1δ : (0 : ℝ) ≤ 1 - δ ^ 2 := by
    nlinarith [hδ0, hδ3, mul_pos hδ0 (show (0 : ℝ) < 1 / 3 - δ by linarith)]
  have hX : (0 : ℝ) ≤ q * (s - 3 * δ) := mul_nonneg hq0 (by linarith)
  have hY : (0 : ℝ) ≤ (1 - s) * (1 - q) := mul_nonneg (by linarith) (by linarith)
  have hu : (0 : ℝ) ≤ (s - 3 * δ) * (1 - q) := mul_nonneg (by linarith) (by linarith)
  have hv : (0 : ℝ) ≤ q * (1 - s) := mul_nonneg hq0 (by linarith)
  have hamgm : 2 * Real.sqrt (q * (s - 3 * δ) * ((1 - s) * (1 - q))) ≤
      (s - 3 * δ) * (1 - q) + q * (1 - s) := by
    have huv : q * (s - 3 * δ) * ((1 - s) * (1 - q)) =
        (s - 3 * δ) * (1 - q) * (q * (1 - s)) := by ring
    rw [huv]
    have hsq := sq_nonneg (Real.sqrt ((s - 3 * δ) * (1 - q)) - Real.sqrt (q * (1 - s)))
    have h1 := Real.sq_sqrt hu
    have h2 := Real.sq_sqrt hv
    have h3' := Real.sqrt_mul hu (q * (1 - s))
    nlinarith
  have hstep1 : (Real.sqrt (q * (s - 3 * δ)) + Real.sqrt ((1 - s) * (1 - q))) ^ 2 ≤
      1 - 3 * δ := by
    have h1 := Real.sq_sqrt hX
    have h2 := Real.sq_sqrt hY
    have h3' := Real.sqrt_mul hX ((1 - s) * (1 - q))
    nlinarith [hamgm]
  have hstep2 : Real.sqrt (q * (s - 3 * δ)) + Real.sqrt ((1 - s) * (1 - q)) ≤
      Real.sqrt (1 - 3 * δ) := by
    have h := Real.sqrt_le_sqrt hstep1
    rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h
  have hstep3 : Real.sqrt (1 - 3 * δ) + δ ≤ Real.sqrt (1 - δ ^ 2) := by
    have hA : 2 * Real.sqrt (1 - 3 * δ) ≤ 3 - 2 * δ := by
      have hsq : (2 * Real.sqrt (1 - 3 * δ)) ^ 2 ≤ (3 - 2 * δ) ^ 2 := by
        have h1 := Real.sq_sqrt h13
        nlinarith [sq_nonneg (2 * δ)]
      have hB0 : (0 : ℝ) ≤ 3 - 2 * δ := by linarith
      have hA0 : (0 : ℝ) ≤ 2 * Real.sqrt (1 - 3 * δ) :=
        mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      have h2 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hA0, Real.sqrt_sq hB0] at h2
    have hsq : (Real.sqrt (1 - 3 * δ) + δ) ^ 2 ≤ (Real.sqrt (1 - δ ^ 2)) ^ 2 := by
      have h1 := Real.sq_sqrt h13
      have h2 := Real.sq_sqrt h1δ
      nlinarith [mul_le_mul_of_nonneg_left hA hδ0.le]
    have hB0 : (0 : ℝ) ≤ Real.sqrt (1 - δ ^ 2) := Real.sqrt_nonneg _
    have hA0 : (0 : ℝ) ≤ Real.sqrt (1 - 3 * δ) + δ :=
      add_nonneg (Real.sqrt_nonneg _) hδ0.le
    have h2 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hA0, Real.sqrt_sq hB0] at h2
  have hstep4 : Real.sqrt (q * (s - 3 * δ)) ≤
      Real.sqrt (1 - δ ^ 2) - Real.sqrt ((1 - s) * (1 - q)) - δ := by linarith
  have hmax : max (Real.sqrt (1 - δ ^ 2) - Real.sqrt ((1 - s) * (1 - q)) - δ) 0 =
      Real.sqrt (1 - δ ^ 2) - Real.sqrt ((1 - s) * (1 - q)) - δ :=
    max_eq_left (le_trans (Real.sqrt_nonneg _) hstep4)
  rw [hmax]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hstep4 2
  rwa [Real.sq_sqrt hX] at hsq

/-- Candidate values of the smoothed half-power trace: the values `Tr[ω^{1/2}]`
as `ω` ranges over the purified-distance ball of radius `δ`. -/
private def efbCandTraces (ρ : SubnormalizedState a) (δ : ℝ) : Set ℝ :=
  {t : ℝ | ∃ ω : SubnormalizedState a, ρ.purifiedBall δ ω ∧
    t = psdTracePower ω.matrix ω.pos (1 / 2 : ℝ)}

private theorem efb_candTraces_nonempty (ρ : SubnormalizedState a) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (efbCandTraces ρ δ).Nonempty :=
  ⟨psdTracePower ρ.matrix ρ.pos (1 / 2 : ℝ), ρ,
    SubnormalizedState.purifiedBall_self_of_nonneg ρ hδ0, rfl⟩

/-- Every candidate half-power trace is at least `√(Tr ρ) − δ`. -/
private theorem efb_sqrt_trace_sub_le (ρ : SubnormalizedState a) {δ : ℝ}
    (hδlt : δ < Real.sqrt ρ.matrix.trace.re) :
    ∀ t ∈ efbCandTraces ρ δ, Real.sqrt ρ.matrix.trace.re - δ ≤ t := by
  intro t ht
  obtain ⟨ω, hball, rfl⟩ := ht
  have h1 := SubnormalizedState.purifiedBall_trace_lower_bound ρ ω hδlt hball
  have h2 := sqrt_trace_re_le_psdTracePower_half ω.pos
  have h3 : Real.sqrt ρ.matrix.trace.re - δ =
      Real.sqrt ((Real.sqrt ρ.matrix.trace.re - δ) ^ 2) := by
    rw [Real.sqrt_sq (by linarith)]
  rw [h3]
  exact (Real.sqrt_le_sqrt h1).trans h2

private theorem efb_candTraces_bddBelow (ρ : SubnormalizedState a) {δ : ℝ}
    (hδlt : δ < Real.sqrt ρ.matrix.trace.re) : BddBelow (efbCandTraces ρ δ) :=
  ⟨Real.sqrt ρ.matrix.trace.re - δ, fun b hb => efb_sqrt_trace_sub_le ρ hδlt b hb⟩

/-- The infimum of the candidate half-power traces is positive. -/
private theorem efb_M_pos (ρ : SubnormalizedState a) {δ : ℝ} (hδ0 : 0 < δ)
    (hδlt : δ < Real.sqrt ρ.matrix.trace.re) : 0 < sInf (efbCandTraces ρ δ) := by
  have h4 : Real.sqrt ρ.matrix.trace.re - δ ≤ sInf (efbCandTraces ρ δ) :=
    le_csInf (efb_candTraces_nonempty ρ hδ0.le) (efb_sqrt_trace_sub_le ρ hδlt)
  have h5 : (0 : ℝ) < Real.sqrt ρ.matrix.trace.re - δ := by linarith [hδlt]
  linarith

/-- Near-optimizers for the smoothed half-power trace exist at every slack. -/
private theorem efb_M_near (ρ : SubnormalizedState a) {δ : ℝ} (hδ0 : 0 < δ)
    (_hδlt : δ < Real.sqrt ρ.matrix.trace.re) {η : ℝ} (hη : 0 < η) :
    ∃ ω : SubnormalizedState a, ρ.purifiedBall δ ω ∧
      psdTracePower ω.matrix ω.pos (1 / 2 : ℝ) < sInf (efbCandTraces ρ δ) + η := by
  by_contra hcon
  have hlb : ∀ t ∈ efbCandTraces ρ δ, sInf (efbCandTraces ρ δ) + η ≤ t := by
    intro t ht
    obtain ⟨ω, hball, rfl⟩ := ht
    exact le_of_not_gt fun hlt => hcon ⟨ω, hball, hlt⟩
  have h := le_csInf (efb_candTraces_nonempty ρ hδ0.le) hlb
  linarith

/-- Conjugate-sandwich monotonicity of the Loewner order. -/
private theorem efb_sandwich_mono {A B C : CMatrix a} (hAB : A ≤ B) :
    Matrix.conjTranspose C * A * C ≤ Matrix.conjTranspose C * B * C := by
  rw [Matrix.le_iff] at hAB ⊢
  have h : (Matrix.conjTranspose C * B * C - Matrix.conjTranspose C * A * C) =
      Matrix.conjTranspose C * (B - A) * C := by noncomm_ring
  rw [h]
  exact hAB.conjTranspose_mul_mul_same C

/-- The real part of `Tr(ρP)` is nonnegative for a positive semidefinite `P`. -/
private theorem efb_trace_mul_re_nonneg (ρ : SubnormalizedState a) {P : CMatrix a}
    (hP : P.PosSemidef) : 0 ≤ (ρ.matrix * P).trace.re := by
  have hW : (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).PosSemidef := by
    have h := hP.conjTranspose_mul_mul_same (psdSqrt ρ.matrix)
    rw [(psdSqrt_isHermitian ρ.matrix).eq] at h
    exact h
  have htr : (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).trace = (ρ.matrix * P).trace := by
    calc (psdSqrt ρ.matrix * P * psdSqrt ρ.matrix).trace
        = (psdSqrt ρ.matrix * psdSqrt ρ.matrix * P).trace := Matrix.trace_mul_cycle _ _ _
      _ = (ρ.matrix * P).trace := by rw [psdSqrt_mul_self_of_posSemidef ρ.pos]
  rw [← htr]
  exact (Matrix.PosSemidef.trace_nonneg hW).1

/-- Local composite C⋆-algebra instance on finite complex matrices, mirroring
`QIT.States.PosSqrtOrder.instCMatrixNonUnitalCStarAlgebra`; declared privately so
that `CFC.sqrt` monotonicity applies without importing the state-order layer. -/
private noncomputable instance instCMatrixNonUnitalCStarAlgebraLocal (n : Type u)
    [Fintype n] [DecidableEq n] : NonUnitalCStarAlgebra (Matrix n n ℂ) := ⟨⟩

/-- Splitting `Tr‖√ρ √ω‖₁` along `1 = P + (1-P)` for a projector `P`: the main
block contributes at most `√(Tr(ρP)) √(Tr ω)`, and the tail block contributes
at most `√μ · Tr[ω^{1/2}]` whenever `(1-P) ρ (1-P) ≤ μ • 1`. -/
private theorem efb_traceNorm_sqrt_sqrt_split (ρ ω : SubnormalizedState a)
    {P : CMatrix a} (hP : P.PosSemidef) (hPid : P * P = P)
    {μ : ℝ} (hμ : 0 ≤ μ) (hcompress : (1 - P) * ρ.matrix * (1 - P) ≤ (μ : ℂ) • 1) :
    traceNorm (psdSqrt ρ.matrix * psdSqrt ω.matrix) ≤
      Real.sqrt (ρ.matrix * P).trace.re * Real.sqrt ω.matrix.trace.re +
        Real.sqrt μ * psdTracePower ω.matrix ω.pos (1 / 2 : ℝ) := by
  have hPherm : Matrix.conjTranspose P = P := hP.isHermitian.eq
  have hQherm : Matrix.conjTranspose (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPherm]
  have hsr : Matrix.conjTranspose (psdSqrt ρ.matrix) = psdSqrt ρ.matrix :=
    (psdSqrt_isHermitian ρ.matrix).eq
  have hso : Matrix.conjTranspose (psdSqrt ω.matrix) = psdSqrt ω.matrix :=
    (psdSqrt_isHermitian ω.matrix).eq
  have hSSρ : psdSqrt ρ.matrix * psdSqrt ρ.matrix = ρ.matrix :=
    psdSqrt_mul_self_of_posSemidef ρ.pos
  have hSSω : psdSqrt ω.matrix * psdSqrt ω.matrix = ω.matrix :=
    psdSqrt_mul_self_of_posSemidef ω.pos
  have hsplit : psdSqrt ρ.matrix * psdSqrt ω.matrix =
      psdSqrt ρ.matrix * P * psdSqrt ω.matrix +
        psdSqrt ρ.matrix * (1 - P) * psdSqrt ω.matrix := by
    have h1 : (P : CMatrix a) + (1 - P) = 1 := add_sub_cancel P 1
    calc psdSqrt ρ.matrix * psdSqrt ω.matrix
        = psdSqrt ρ.matrix * (P + (1 - P)) * psdSqrt ω.matrix := by
          rw [h1, Matrix.mul_one]
      _ = (psdSqrt ρ.matrix * P + psdSqrt ρ.matrix * (1 - P)) * psdSqrt ω.matrix := by
          rw [Matrix.mul_add]
      _ = psdSqrt ρ.matrix * P * psdSqrt ω.matrix +
            psdSqrt ρ.matrix * (1 - P) * psdSqrt ω.matrix := by rw [Matrix.add_mul]
  rw [hsplit]
  have hmain : traceNorm (psdSqrt ρ.matrix * P * psdSqrt ω.matrix) ≤
      Real.sqrt (ρ.matrix * P).trace.re * Real.sqrt ω.matrix.trace.re := by
    have hXX : (psdSqrt ρ.matrix * P) * Matrix.conjTranspose (psdSqrt ρ.matrix * P) =
        psdSqrt ρ.matrix * P * psdSqrt ρ.matrix := by
      rw [Matrix.conjTranspose_mul, hPherm, hsr]
      calc psdSqrt ρ.matrix * P * (P * psdSqrt ρ.matrix)
          = psdSqrt ρ.matrix * (P * P) * psdSqrt ρ.matrix := by noncomm_ring
        _ = psdSqrt ρ.matrix * P * psdSqrt ρ.matrix := by rw [hPid]
    have htrX : ((psdSqrt ρ.matrix * P) *
        Matrix.conjTranspose (psdSqrt ρ.matrix * P)).trace.re = (ρ.matrix * P).trace.re := by
      rw [hXX, Matrix.trace_mul_cycle, hSSρ]
    have hYY : (Matrix.conjTranspose (psdSqrt ω.matrix) * psdSqrt ω.matrix).trace.re =
        ω.matrix.trace.re := by
      rw [hso, hSSω]
    calc traceNorm (psdSqrt ρ.matrix * P * psdSqrt ω.matrix)
        ≤ Real.sqrt ((psdSqrt ρ.matrix * P) *
              Matrix.conjTranspose (psdSqrt ρ.matrix * P)).trace.re *
            Real.sqrt (Matrix.conjTranspose (psdSqrt ω.matrix) * psdSqrt ω.matrix).trace.re :=
          efb_traceNorm_mul_le (psdSqrt ρ.matrix * P) (psdSqrt ω.matrix)
      _ = Real.sqrt (ρ.matrix * P).trace.re * Real.sqrt ω.matrix.trace.re := by
          rw [htrX, hYY]
  have htail : traceNorm (psdSqrt ρ.matrix * (1 - P) * psdSqrt ω.matrix) ≤
      Real.sqrt μ * psdTracePower ω.matrix ω.pos (1 / 2 : ℝ) := by
    rw [← traceNorm_conjTranspose (psdSqrt ρ.matrix * (1 - P) * psdSqrt ω.matrix),
      traceNorm_eq_trace_psdSqrt_mul_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have hZ : Matrix.conjTranspose (psdSqrt ρ.matrix * (1 - P) * psdSqrt ω.matrix) *
        (psdSqrt ρ.matrix * (1 - P) * psdSqrt ω.matrix) =
        Matrix.conjTranspose (psdSqrt ω.matrix) * ((1 - P) * ρ.matrix * (1 - P)) *
          psdSqrt ω.matrix := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQherm, hsr]
      calc Matrix.conjTranspose (psdSqrt ω.matrix) *
            ((1 - P) * psdSqrt ρ.matrix) * (psdSqrt ρ.matrix * (1 - P) * psdSqrt ω.matrix)
          = Matrix.conjTranspose (psdSqrt ω.matrix) *
              ((1 - P) * (psdSqrt ρ.matrix * psdSqrt ρ.matrix) * (1 - P)) *
                psdSqrt ω.matrix := by noncomm_ring
        _ = Matrix.conjTranspose (psdSqrt ω.matrix) * ((1 - P) * ρ.matrix * (1 - P)) *
              psdSqrt ω.matrix := by rw [hSSρ]
    rw [hZ]
    have hle1 : Matrix.conjTranspose (psdSqrt ω.matrix) * ((1 - P) * ρ.matrix * (1 - P)) *
        psdSqrt ω.matrix ≤
        Matrix.conjTranspose (psdSqrt ω.matrix) * ((μ : ℂ) • 1) * psdSqrt ω.matrix :=
      efb_sandwich_mono hcompress
    have hscal : Matrix.conjTranspose (psdSqrt ω.matrix) * ((μ : ℂ) • (1 : CMatrix a)) *
        psdSqrt ω.matrix = (μ : ℂ) • ω.matrix := by
      rw [hso, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSSω]
    have hpsd : psdSqrt (Matrix.conjTranspose (psdSqrt ω.matrix) *
        ((1 - P) * ρ.matrix * (1 - P)) * psdSqrt ω.matrix) ≤
        psdSqrt ((μ : ℂ) • ω.matrix) :=
      CFC.sqrt_le_sqrt _ _ (hle1.trans_eq hscal)
    have htrle := efb_trace_re_mono hpsd
    have hsmul : psdSqrt ((μ : ℂ) • ω.matrix) =
        (↑(Real.sqrt μ) : ℂ) • psdSqrt ω.matrix :=
      psdSqrt_real_smul hμ ω.pos
    rw [hsmul] at htrle
    have htre : ((↑(Real.sqrt μ) : ℂ) • psdSqrt ω.matrix).trace.re =
        Real.sqrt μ * (psdSqrt ω.matrix).trace.re := by
      rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [htre] at htrle
    rw [efb_psdTracePower_half_eq ω.pos]
    exact htrle
  calc traceNorm (psdSqrt ρ.matrix * P * psdSqrt ω.matrix +
        psdSqrt ρ.matrix * (1 - P) * psdSqrt ω.matrix)
      ≤ traceNorm (psdSqrt ρ.matrix * P * psdSqrt ω.matrix) +
          traceNorm (psdSqrt ρ.matrix * (1 - P) * psdSqrt ω.matrix) :=
        efb_traceNorm_add_le _ _
    _ ≤ Real.sqrt (ρ.matrix * P).trace.re * Real.sqrt ω.matrix.trace.re +
          Real.sqrt μ * psdTracePower ω.matrix ω.pos (1 / 2 : ℝ) :=
        add_le_add hmain htail

/-- The tail mass `Tr(ρ(1-P))` of the spectral filter at threshold `(δ/M)²`,
where `M` is the infimum of `Tr[ω^{1/2}]` over the purified-distance ball, is
at most `3δ`.  This is the real-analysis core of
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1247-1286]. -/
private theorem efb_tail_le (ρ : SubnormalizedState a) {δ : ℝ} (hδ0 : 0 < δ)
    (hδlt : δ < Real.sqrt ρ.matrix.trace.re) :
    (ρ.matrix * (1 - spectralPredicateProjector ρ.matrix ρ.pos.isHermitian
      (fun i => (δ / sInf (efbCandTraces ρ δ)) ^ 2 ≤
        ρ.pos.isHermitian.eigenvalues i))).trace.re ≤ 3 * δ := by
  classical
  set P₀ := spectralPredicateProjector ρ.matrix ρ.pos.isHermitian
    (fun i => (δ / sInf (efbCandTraces ρ δ)) ^ 2 ≤ ρ.pos.isHermitian.eigenvalues i)
    with hP₀def
  set M := sInf (efbCandTraces ρ δ) with hMdef
  set μ := (δ / M) ^ 2 with hμdef
  set s := ρ.matrix.trace.re with hsdef
  set T := (ρ.matrix * (1 - P₀)).trace.re with hTdef
  have hMpos : 0 < M := by rw [hMdef]; exact efb_M_pos ρ hδ0 hδlt
  have hμpos : 0 < μ := by rw [hμdef]; exact sq_pos_of_pos (div_pos hδ0 hMpos)
  have hPpsd : P₀.PosSemidef := by
    rw [hP₀def]; exact spectralPredicateProjector_posSemidef _ _ _
  have hPid : P₀ * P₀ = P₀ := by
    rw [hP₀def]; exact spectralPredicateProjector_idempotent _ _ _
  have hcompressQ : (1 - P₀) * ρ.matrix * (1 - P₀) ≤ (μ : ℂ) • (1 : CMatrix a) := by
    have hQeq : (1 : CMatrix a) - P₀ = spectralPredicateProjector ρ.matrix ρ.pos.isHermitian
        (fun i => ¬ μ ≤ ρ.pos.isHermitian.eigenvalues i) := by
      rw [hP₀def]
      exact spectralPredicateProjector_compl _ _ _
    have h1 := spectralPredicateProjector_compress_le ρ.matrix ρ.pos.isHermitian
      (fun i => ¬ μ ≤ ρ.pos.isHermitian.eigenvalues i)
      (fun i hi => le_of_lt (not_le.mp hi))
    rw [← hQeq] at h1
    refine h1.trans (cMatrix_ofReal_smul_le_smul hμpos.le ?_)
    rw [hQeq]
    exact spectralPredicateProjector_le_one _ _ _
  by_contra hTcon
  have hTgt : 3 * δ < T := lt_of_not_ge hTcon
  have hqpos0 : (0 : ℝ) < (Real.sqrt s - δ) ^ 2 := by
    have h1 : (0 : ℝ) < Real.sqrt s - δ := by linarith [hδlt]
    exact sq_pos_of_pos h1
  have key : ∀ ω : SubnormalizedState a, ρ.purifiedBall δ ω → ∀ η : ℝ, 0 < η →
      psdTracePower ω.matrix ω.pos (1 / 2 : ℝ) < M + η →
      T ≤ 3 * δ + (2 * Real.sqrt μ / (Real.sqrt s - δ) ^ 2) * η := by
    intro ω hball η hη hnear
    set q := ω.matrix.trace.re with hqdef
    set x := (ρ.matrix * P₀).trace.re with hxdef
    set tω := psdTracePower ω.matrix ω.pos (1 / 2 : ℝ) with htωdef
    have hq0 : 0 ≤ q := ω.trace_nonneg
    have hq1 : q ≤ 1 := ω.trace_le_one
    have hs0 : 0 ≤ s := ρ.trace_nonneg
    have hs1 : s ≤ 1 := ρ.trace_le_one
    have hx0 : 0 ≤ x := efb_trace_mul_re_nonneg ρ hPpsd
    have hsx : s = x + T := by
      have hsplit : ρ.matrix = ρ.matrix * P₀ + ρ.matrix * (1 - P₀) := by
        rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
      have h1 := congrArg Matrix.trace hsplit
      rw [Matrix.trace_add] at h1
      have h2 := congrArg Complex.re h1
      rw [Complex.add_re] at h2
      rw [hsdef, hxdef, hTdef]
      exact h2
    have hqge : (Real.sqrt s - δ) ^ 2 ≤ q :=
      SubnormalizedState.purifiedBall_trace_lower_bound ρ ω hδlt hball
    have hqpos : 0 < q := lt_of_lt_of_le hqpos0 hqge
    have hF : ρ.purifiedDistance ω ≤ δ := hball
    rw [SubnormalizedState.purifiedDistance_eq] at hF
    have hFδ : 1 - ρ.generalizedFidelity ω ≤ δ ^ 2 := (Real.sqrt_le_left hδ0.le).mp hF
    have hsqrtF : Real.sqrt (ρ.generalizedFidelity ω) =
        traceNorm (psdSqrt ρ.matrix * psdSqrt ω.matrix) +
          Real.sqrt ((1 - s) * (1 - q)) := by
      have e : ρ.generalizedFidelity ω =
          (traceNorm (psdSqrt ρ.matrix * psdSqrt ω.matrix) +
            Real.sqrt ((1 - s) * (1 - q))) ^ 2 :=
        SubnormalizedState.generalizedFidelity_eq ρ ω
      rw [e]
      exact Real.sqrt_sq (add_nonneg (traceNorm_nonneg _) (Real.sqrt_nonneg _))
    have hγ : Real.sqrt (1 - δ ^ 2) - Real.sqrt ((1 - s) * (1 - q)) ≤
        traceNorm (psdSqrt ρ.matrix * psdSqrt ω.matrix) := by
      have h1 : Real.sqrt (1 - δ ^ 2) ≤ Real.sqrt (ρ.generalizedFidelity ω) :=
        Real.sqrt_le_sqrt (by linarith)
      rw [hsqrtF] at h1
      linarith
    have hRle := efb_traceNorm_sqrt_sqrt_split ρ ω hPpsd hPid hμpos.le hcompressQ
    rw [← hxdef, ← hqdef, ← htωdef] at hRle
    have hμM : Real.sqrt μ * M = δ := by
      have hμsqrt : Real.sqrt μ = δ / M := by
        rw [hμdef, Real.sqrt_sq (div_pos hδ0 hMpos).le]
      rw [hμsqrt, div_mul_cancel₀ _ hMpos.ne']
    have hγR : Real.sqrt (1 - δ ^ 2) - Real.sqrt ((1 - s) * (1 - q)) - δ - Real.sqrt μ * η ≤
        Real.sqrt x * Real.sqrt q := by
      have h2 : Real.sqrt μ * tω ≤ Real.sqrt μ * (M + η) :=
        mul_le_mul_of_nonneg_left hnear.le (Real.sqrt_nonneg _)
      have h3 : Real.sqrt μ * (M + η) = δ + Real.sqrt μ * η := by rw [mul_add, hμM]
      linarith [hγ, hRle, h2, h3]
    set A := Real.sqrt (1 - δ ^ 2) - Real.sqrt ((1 - s) * (1 - q)) - δ with hAdef
    have hxq : (max (A - Real.sqrt μ * η) 0) ^ 2 ≤ q * (s - T) := by
      have hqx : q * (s - T) = q * x := by rw [hsx]; ring
      rw [hqx]
      by_cases hγδ : A - Real.sqrt μ * η ≤ 0
      · rw [max_eq_right hγδ, zero_pow two_ne_zero]
        exact mul_nonneg hq0 hx0
      · have hγδ' : 0 < A - Real.sqrt μ * η := lt_of_not_ge hγδ
        rw [max_eq_left hγδ'.le]
        have hsqq : (Real.sqrt x * Real.sqrt q) ^ 2 = q * x := by
          rw [← Real.sqrt_mul hx0 q, Real.sq_sqrt (mul_nonneg hx0 hq0), mul_comm]
        rw [← hsqq]
        exact pow_le_pow_left₀ hγδ'.le hγR 2
    have hkey := efb_real_key hs0 hs1 hq0 hq1 hδ0
    rw [← hAdef] at hkey
    have hM0le : max A 0 ≤ 1 := by
      rw [hAdef]
      apply max_le _ zero_le_one
      have h1 : Real.sqrt (1 - δ ^ 2) ≤ 1 := by
        have hh : Real.sqrt (1 - δ ^ 2) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg δ])
        rwa [Real.sqrt_one] at hh
      have h2 : (0 : ℝ) ≤ Real.sqrt ((1 - s) * (1 - q)) := Real.sqrt_nonneg _
      linarith
    have hmle : max (A - Real.sqrt μ * η) 0 ≤ max A 0 :=
      max_le_max (sub_le_self _ (mul_nonneg (Real.sqrt_nonneg _) hη.le)) le_rfl
    have hdiff : max A 0 - max (A - Real.sqrt μ * η) 0 ≤ Real.sqrt μ * η := by
      by_cases hA : A ≤ 0
      · rw [max_eq_right hA]
        have hnn := mul_nonneg (Real.sqrt_nonneg μ) hη.le
        have hm0 := le_max_right (A - Real.sqrt μ * η) (0 : ℝ)
        linarith
      · have hA' : 0 < A := lt_of_not_ge hA
        rw [max_eq_left hA'.le]
        by_cases hB : A - Real.sqrt μ * η ≤ 0
        · rw [max_eq_right hB]
          linarith [mul_nonneg (Real.sqrt_nonneg μ) hη.le]
        · have hB' : 0 < A - Real.sqrt μ * η := lt_of_not_ge hB
          rw [max_eq_left hB'.le]
          linarith
    have hsqdiff : (max A 0) ^ 2 - (max (A - Real.sqrt μ * η) 0) ^ 2 ≤
        2 * Real.sqrt μ * η := by
      have hm0 : (0 : ℝ) ≤ max (A - Real.sqrt μ * η) 0 := le_max_right _ _
      have hM00 : (0 : ℝ) ≤ max A 0 := le_max_right _ _
      have h1 : (max A 0) ^ 2 - (max (A - Real.sqrt μ * η) 0) ^ 2 =
          (max A 0 - max (A - Real.sqrt μ * η) 0) *
            (max A 0 + max (A - Real.sqrt μ * η) 0) := by ring
      rw [h1]
      have h2 : max A 0 + max (A - Real.sqrt μ * η) 0 ≤ 2 := by linarith
      calc (max A 0 - max (A - Real.sqrt μ * η) 0) * (max A 0 + max (A - Real.sqrt μ * η) 0)
          ≤ (Real.sqrt μ * η) * (max A 0 + max (A - Real.sqrt μ * η) 0) :=
            mul_le_mul_of_nonneg_right hdiff (add_nonneg hM00 hm0)
        _ ≤ (Real.sqrt μ * η) * 2 :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.sqrt_nonneg _) hη.le)
        _ = 2 * Real.sqrt μ * η := by ring
    have hqT : -(2 * Real.sqrt μ * η) ≤ q * (3 * δ - T) := by
      have e1 : q * (3 * δ - T) = q * (s - T) - q * (s - 3 * δ) := by ring
      rw [e1]
      linarith [hxq, hkey, hsqdiff]
    have e2 : T - 3 * δ ≤ (2 * Real.sqrt μ * η) / q := by
      rw [le_div_iff₀ hqpos]
      linarith [hqT]
    have hc1 : (0 : ℝ) ≤ 2 * Real.sqrt μ * η :=
      mul_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _)) hη.le
    have e3 : (2 * Real.sqrt μ * η) / q ≤ (2 * Real.sqrt μ * η) / (Real.sqrt s - δ) ^ 2 :=
      div_le_div_of_nonneg_left hc1 hqpos0 hqge
    have e4 : (2 * Real.sqrt μ * η) / (Real.sqrt s - δ) ^ 2 =
        (2 * Real.sqrt μ / (Real.sqrt s - δ) ^ 2) * η := (div_mul_eq_mul_div _ _ _).symm
    linarith [e2, e3, e4]
  set c₀ := 2 * Real.sqrt μ / (Real.sqrt s - δ) ^ 2 with hc₀def
  have hc₀ : 0 < c₀ := by
    rw [hc₀def]
    exact div_pos (mul_pos two_pos (Real.sqrt_pos.mpr hμpos)) hqpos0
  obtain ⟨ω, hball, hnear⟩ := efb_M_near ρ hδ0 hδlt
    (show (0 : ℝ) < (T - 3 * δ) / (2 * c₀) from div_pos (sub_pos.mpr hTgt) (mul_pos two_pos hc₀))
  rw [← hMdef] at hnear
  have hfin := key ω hball ((T - 3 * δ) / (2 * c₀))
    (div_pos (sub_pos.mpr hTgt) (mul_pos two_pos hc₀)) hnear
  have e3 : c₀ * ((T - 3 * δ) / (2 * c₀)) = (T - 3 * δ) / 2 := by
    rw [← div_div, ← mul_div_assoc]
    exact mul_div_cancel_left₀ _ hc₀.ne'
  rw [e3] at hfin
  linarith [hfin, hTgt]

/-- Twice the log of the smoothed half-power-trace infimum bounds the smooth
max-entropy: `2 log₂ M ≤ H_max^δ(ρ)`. -/
private theorem efb_two_mul_log2_M_le (ρ : SubnormalizedState a) {δ : ℝ} (hδ0 : 0 < δ)
    (hδlt : δ < Real.sqrt ρ.matrix.trace.re) :
    2 * QIT.log2 (sInf (efbCandTraces ρ δ)) ≤ ρ.smoothMaxEntropyRaw δ := by
  have hMpos := efb_M_pos ρ hδ0 hδlt
  show 2 * QIT.log2 (sInf (efbCandTraces ρ δ)) ≤
    sInf {h : ℝ | ∃ ρ' : SubnormalizedState a, ρ.purifiedBall δ ρ' ∧ h = ρ'.maxEntropyRaw}
  apply le_csInf
  · exact ⟨SubnormalizedState.maxEntropyRaw ρ, ρ,
      SubnormalizedState.purifiedBall_self_of_nonneg ρ hδ0.le, rfl⟩
  · intro h hh
    obtain ⟨ω, hball, rfl⟩ := hh
    have ht : psdTracePower ω.matrix ω.pos (1 / 2 : ℝ) ∈ efbCandTraces ρ δ := ⟨ω, hball, rfl⟩
    have hle : sInf (efbCandTraces ρ δ) ≤ psdTracePower ω.matrix ω.pos (1 / 2 : ℝ) :=
      csInf_le (efb_candTraces_bddBelow ρ hδlt) ht
    show 2 * QIT.log2 (sInf (efbCandTraces ρ δ)) ≤ SubnormalizedState.maxEntropyRaw ω
    show 2 * QIT.log2 (sInf (efbCandTraces ρ δ)) ≤
      2 * QIT.log2 (psdTracePower ω.matrix ω.pos (1 / 2 : ℝ))
    exact mul_le_mul_of_nonneg_left (log2_mono_of_pos hMpos hle) two_pos.le

/-- The spectral filter at threshold `(δ/M)²` makes the pinched state
order-feasible at scale `2 log₂ (M/δ)`, giving
`H_R(PρP) + 2 log₂ δ ≤ H_max^δ(ρ)` over the extended reals
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1247-1286]. -/
private theorem efb_HR_add_le (ρ : SubnormalizedState a) {δ : ℝ} (hδ0 : 0 < δ)
    (hδlt : δ < Real.sqrt ρ.matrix.trace.re) (P : CMatrix a) (hP : P.PosSemidef)
    (hPle : P ≤ 1)
    (hPdef : P = spectralPredicateProjector ρ.matrix ρ.pos.isHermitian
      (fun i => (δ / sInf (efbCandTraces ρ δ)) ^ 2 ≤ ρ.pos.isHermitian.eigenvalues i)) :
    (ρ.pinch P hP hPle).HR + (2 * QIT.log2 δ : EReal) ≤
      (ρ.smoothMaxEntropyRaw δ : EReal) := by
  have hMpos0 : 0 < sInf (efbCandTraces ρ δ) := efb_M_pos ρ hδ0 hδlt
  set M := sInf (efbCandTraces ρ δ) with hMdef
  set μ := (δ / M) ^ 2 with hμdef
  have hMpos : 0 < M := hMpos0
  have hμpos : 0 < μ := by rw [hμdef]; exact sq_pos_of_pos (div_pos hδ0 hMpos)
  have hPid : P * P = P := by rw [hPdef]; exact spectralPredicateProjector_idempotent _ _ _
  have hcomp : (μ : ℂ) • P ≤ P * ρ.matrix * P := by
    rw [hPdef]
    exact spectralPredicateProjector_compress_ge ρ.matrix ρ.pos.isHermitian _
      (fun i hi => hi)
  have hPle' : P ≤ ((1 / μ : ℝ) : ℂ) • (P * ρ.matrix * P) := by
    have h1 := cMatrix_ofReal_smul_le_smul (one_div_nonneg.mpr hμpos.le) hcomp
    have h2 : ((1 / μ : ℝ) : ℂ) • ((μ : ℂ) • P) = P := by
      rw [smul_smul, ← Complex.ofReal_mul, one_div_mul_cancel hμpos.ne', Complex.ofReal_one,
        one_smul]
    rw [h2] at h1
    exact h1
  have hX : (P * ρ.matrix * P).PosSemidef := by
    simpa [hP.isHermitian.eq, Matrix.mul_assoc] using ρ.pos.conjTranspose_mul_mul_same P
  have hfeas : (ρ.pinch P hP hPle).hRFeasible (2 * QIT.log2 (M / δ)) := by
    have hcong := efb_supportProjector_congr (ρ.pinch P hP hPle).pos hX
      (SubnormalizedState.pinch_matrix ρ P hP hPle)
    show SubnormalizedState.supportProjector (ρ.pinch P hP hPle).matrix
        (ρ.pinch P hP hPle).pos ≤
      (Real.rpow 2 (2 * QIT.log2 (M / δ)) : ℂ) • (ρ.pinch P hP hPle).matrix
    rw [hcong, SubnormalizedState.pinch_matrix]
    calc SubnormalizedState.supportProjector (P * ρ.matrix * P) hX
        ≤ P := supportProjector_le_projector_of_sandwich ρ.pos hP hPid
      _ ≤ ((1 / μ : ℝ) : ℂ) • (P * ρ.matrix * P) := hPle'
      _ = (Real.rpow 2 (2 * QIT.log2 (M / δ)) : ℂ) • (P * ρ.matrix * P) := by
          congr 1
          norm_cast
          have hMδ : 0 < M / δ := div_pos hMpos hδ0
          have e2 : Real.rpow 2 (2 * QIT.log2 (M / δ)) = (M / δ) ^ 2 := by
            have e1 : Real.rpow 2 (2 * QIT.log2 (M / δ)) =
                Real.rpow 2 (QIT.log2 (M / δ)) * Real.rpow 2 (QIT.log2 (M / δ)) := by
              rw [show (2 : ℝ) * QIT.log2 (M / δ) = QIT.log2 (M / δ) + QIT.log2 (M / δ)
                by ring]
              exact Real.rpow_add (show (0 : ℝ) < 2 by norm_num) _ _
            rw [rpow_two_log2_pos hMδ] at e1
            rw [e1, sq]
          rw [hμdef, e2, one_div, ← inv_pow, inv_div]
  have hHR := SubnormalizedState.HR_le_of_feasible (ρ.pinch P hP hPle) hfeas
  have hraw : 2 * QIT.log2 M ≤ ρ.smoothMaxEntropyRaw δ :=
    efb_two_mul_log2_M_le ρ hδ0 hδlt
  have e1 : (2 * QIT.log2 (M / δ) : EReal) + (2 * QIT.log2 δ : EReal) =
      (2 * QIT.log2 M : EReal) := by
    have h1 : QIT.log2 (M / δ) = QIT.log2 M - QIT.log2 δ := by
      rw [div_eq_mul_inv, log2_mul hMpos.ne' (inv_pos.mpr hδ0).ne', inv_eq_one_div,
        log2_one_div]
      ring
    simp only [show ∀ x : ℝ, (2 * QIT.log2 x : EReal) = ((2 * QIT.log2 x : ℝ) : EReal) from
      fun _ => rfl]
    rw [← EReal.coe_add]
    norm_cast
    rw [h1]
    ring
  calc (ρ.pinch P hP hPle).HR + (2 * QIT.log2 δ : EReal)
      ≤ (2 * QIT.log2 (M / δ) : EReal) + (2 * QIT.log2 δ : EReal) :=
        add_le_add_left hHR _
    _ = (2 * QIT.log2 M : EReal) := e1
    _ ≤ (ρ.smoothMaxEntropyRaw δ : EReal) := (EReal.coe_le_coe_iff).mpr hraw

/-- Spectral filter controlling the smallest-nonzero-eigenvalue entropy by the smooth max-entropy [BertaChristandlRenner2009Qrst, QRST_v18.tex:1247-1286]. -/
theorem exists_filter_smoothMaxEntropy_ge_HR (ρ : SubnormalizedState a) {ε : ℝ} (hε0 : 0 < ε) (hεlt : ε ^ 2 / 6 < Real.sqrt ρ.matrix.trace.re) : ∃ P : CMatrix a, ∃ hP : P.PosSemidef, ∃ hPle : P ≤ 1, ρ.purifiedDistance (ρ.pinch P hP hPle) ≤ ε ∧ ((ρ.pinch P hP hPle).HR + (2 * QIT.log2 (ε ^ 2 / 6) : EReal) ≤ (ρ.smoothMaxEntropy (ε ^ 2 / 6) (by positivity) hεlt : EReal)) := by
  set δ := ε ^ 2 / 6 with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; exact div_pos (sq_pos_of_pos hε0) (by norm_num)
  have hδlt : δ < Real.sqrt ρ.matrix.trace.re := hεlt
  set P₀ := spectralPredicateProjector ρ.matrix ρ.pos.isHermitian
    (fun i => (δ / sInf (efbCandTraces ρ δ)) ^ 2 ≤ ρ.pos.isHermitian.eigenvalues i)
    with hP₀def
  have hP₀psd : P₀.PosSemidef := by
    rw [hP₀def]; exact spectralPredicateProjector_posSemidef _ _ _
  have hP₀le : P₀ ≤ 1 := by rw [hP₀def]; exact spectralPredicateProjector_le_one _ _ _
  have hPid : P₀ * P₀ = P₀ := by
    rw [hP₀def]; exact spectralPredicateProjector_idempotent _ _ _
  refine ⟨P₀, hP₀psd, hP₀le, ?_, ?_⟩
  · have hT : (ρ.matrix * (1 - P₀)).trace.re ≤ 3 * δ := by
      rw [hP₀def]; exact efb_tail_le ρ hδ0 hδlt
    have hdist := efb_purifiedDistance_pinch_le ρ hP₀psd hP₀le hPid
    refine hdist.trans ?_
    have e6 : 6 * δ = ε ^ 2 := by rw [hδdef]; ring
    have h2T : 2 * (ρ.matrix * (1 - P₀)).trace.re ≤ ε ^ 2 := by linarith
    exact (Real.sqrt_le_sqrt h2T).trans_eq (Real.sqrt_sq hε0.le)
  · have h := efb_HR_add_le ρ hδ0 hδlt P₀ hP₀psd hP₀le hP₀def
    simp only [SubnormalizedState.smoothMaxEntropy_eq_raw]
    exact h

/-! ## The entropy bound for the smooth max-information -/

namespace State

/-- Entropy measure upper bound for the smooth max-information [BertaChristandlRenner2009Qrst, QRST_v18.tex:1019-1050]. -/
theorem smoothMaxInformationE_le_smoothMaxEntropy_sub_smoothConditionalMinEntropy
    (ρ : State (Prod a b)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ρ.toSubnormalized.smoothMaxInformationE ε hε0.le ≤
      (((ρ.marginalA.smoothMaxEntropy (ε ^ 2 / 48) (by positivity) (by nlinarith) -
          ρ.smoothConditionalMinEntropy (ε ^ 2 / 48) (by positivity) (by nlinarith) -
            2 * QIT.log2 (ε ^ 2 / 24) : ℝ) : EReal)) := by
  obtain ⟨x⟩ := ρ.nonempty
  have hna : Nonempty a := ⟨x.1⟩
  have hnb : Nonempty b := ⟨x.2⟩
  have hεsqε : ε ^ 2 < ε := by
    have h := mul_lt_mul_of_pos_left hε1 hε0
    rwa [mul_one, ← pow_two] at h
  have hεsq : ε ^ 2 < 1 := hεsqε.trans hε1
  have hε48 : (0 : ℝ) ≤ ε ^ 2 / 48 := by positivity
  have hε48lt : ε ^ 2 / 48 < 1 := by linarith [hεsq]
  have hε24pos : (0 : ℝ) ≤ ε ^ 2 / 24 := by positivity
  -- Step 1: the conditional-min-entropy optimizer at radius `ε²/48`.
  obtain ⟨ω, -, hωne, hballω, -, -, hHmin, -⟩ :=
    SubnormalizedState.smoothConditionalMinEntropy_exists_scale_optimizer ρ.toSubnormalized
      hε48 (ρ.epsilon_lt_sqrt_toSubnormalized_trace hε48lt)
  have hcmin_eq : ρ.smoothConditionalMinEntropy (ε ^ 2 / 48) hε48 hε48lt =
      ω.conditionalMinEntropyFinite hωne := hHmin
  -- Step 2: trace lower bounds for the optimizer and its marginal.
  have htrρ : ρ.toSubnormalized.matrix.trace.re = 1 := by
    rw [State.toSubnormalized_trace ρ, Complex.one_re]
  have htr_lb : (1 - ε ^ 2 / 48) ^ 2 ≤ ω.matrix.trace.re := by
    have h := SubnormalizedState.purifiedBall_trace_lower_bound ρ.toSubnormalized ω
      (ρ.epsilon_lt_sqrt_toSubnormalized_trace hε48lt) hballω
    rwa [htrρ, Real.sqrt_one] at h
  have hsqrt_lb : 1 - ε ^ 2 / 48 ≤ Real.sqrt ω.matrix.trace.re := by
    have h2 := Real.sqrt_le_sqrt htr_lb
    rwa [Real.sqrt_sq (by linarith [hε48lt])] at h2
  have htrA : ω.marginalA.matrix.trace.re = ω.matrix.trace.re := by
    rw [SubnormalizedState.marginalA_matrix, partialTraceB_trace]
  have hε24_lt : ε ^ 2 / 24 < Real.sqrt ω.marginalA.matrix.trace.re := by
    rw [htrA]
    have hkey : ε ^ 2 / 24 < 1 - ε ^ 2 / 48 := by linarith [hεsq]
    exact hkey.trans_le hsqrt_lb
  -- Step 3: the spectral filter on the marginal at radius `ε/2`.
  obtain ⟨PA, hPA, hPAle, hdistA, hHRA⟩ :=
    exists_filter_smoothMaxEntropy_ge_HR ω.marginalA (show (0 : ℝ) < ε / 2 by positivity)
      (by rw [show (ε / 2) ^ 2 / 6 = ε ^ 2 / 24 by ring]; exact hε24_lt)
  have heq : (ε / 2) ^ 2 / 6 = ε ^ 2 / 24 := by ring
  -- Normalize the filter conclusion: gather the scalar `2` into the coercion
  -- and unfold the smooth max-entropy to its proof-term-free raw form, so that
  -- the radius rewrite is motive-correct.
  have hHRA2 : (ω.marginalA.pinch PA hPA hPAle).HR +
        ((2 * QIT.log2 ((ε / 2) ^ 2 / 6) : ℝ) : EReal) ≤
      ((ω.marginalA.smoothMaxEntropyRaw ((ε / 2) ^ 2 / 6) : ℝ) : EReal) := by
    have hm : ((2 * QIT.log2 ((ε / 2) ^ 2 / 6) : ℝ) : EReal) =
        2 * (QIT.log2 ((ε / 2) ^ 2 / 6) : EReal) := by
      rw [EReal.coe_mul]
      rfl
    rw [hm]
    exact hHRA
  rw [heq] at hHRA2
  -- Step 4: the bipartite lift by `PA ⊗ 1`.
  set ρ' := ω.pinch (Matrix.kronecker PA (1 : CMatrix b)) (hPA.kronecker Matrix.PosSemidef.one)
    (kronecker_one_le_one_of_le_one hPAle)
  have hmarg : ρ'.marginalA = ω.marginalA.pinch PA hPA hPAle :=
    marginalA_pinch_kronecker_one_of_le_one ω PA hPA hPAle
  have hdistω : ω.purifiedDistance ρ' ≤ ε / 2 :=
    (purifiedDistance_pinch_kronecker_one_eq_marginalA ω PA hPA hPAle).le.trans hdistA
  -- Step 5: the lifted state lies in the `ε`-ball of `ρ`.
  have hdistρρ' : ρ.toSubnormalized.purifiedDistance ρ' ≤ ε ^ 2 / 48 + ε / 2 :=
    (SubnormalizedState.purifiedDistance_triangle ρ.toSubnormalized ω ρ').trans
      (add_le_add hballω hdistω)
  have hballρ' : ρ.toSubnormalized.purifiedBall ε ρ' := by
    refine hdistρρ'.trans ?_
    linarith [hεsqε, hε0]
  have hImax : ρ.toSubnormalized.smoothMaxInformationE ε hε0.le ≤ ρ'.maxInformationE :=
    sInf_le ⟨ρ', hballρ', rfl⟩
  -- Step 6: the entropy chain through the auxiliary entropy `H_R`.
  have hkleber : ρ'.maxInformationE ≤ ρ'.marginalA.HR - ρ'.conditionalMinEntropy :=
    SubnormalizedState.maxInformationE_le_HR_sub_conditionalMinEntropy ρ'
  have hkkk : ω.conditionalMinEntropy ≤ ρ'.conditionalMinEntropy :=
    conditionalMinEntropy_le_pinch_kronecker_one ω PA hPA hPAle
  have hωcoe : ω.conditionalMinEntropy = (ω.conditionalMinEntropyFinite hωne : EReal) :=
    SubnormalizedState.conditionalMinEntropy_eq_coe_finite_of_matrix_ne_zero hωne
  have hHRle : ρ'.marginalA.HR ≤
      (((ω.marginalA.smoothMaxEntropy (ε ^ 2 / 24) hε24pos hε24_lt -
          2 * QIT.log2 (ε ^ 2 / 24)) : ℝ) : EReal) := by
    rw [hmarg, EReal.coe_sub]
    refine (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot (2 * QIT.log2 (ε ^ 2 / 24))))
      (Or.inl (EReal.coe_ne_top (2 * QIT.log2 (ε ^ 2 / 24))))).mpr ?_
    exact hHRA2
  -- Step 7: reverse centre migration of the smooth max-entropy.
  have hdist_marg : ρ.marginalA.toSubnormalized.purifiedDistance ω.marginalA ≤ ε ^ 2 / 48 :=
    (SubnormalizedState.purifiedDistance_marginalA_le ρ.toSubnormalized ω).trans hballω
  have hmig : ω.marginalA.smoothMaxEntropy (ε ^ 2 / 24) hε24pos hε24_lt ≤
      ρ.marginalA.smoothMaxEntropy (ε ^ 2 / 48) hε48 hε48lt :=
    smoothMaxEntropy_center_migration_le hε48
      (ρ.marginalA.epsilon_lt_sqrt_toSubnormalized_trace hε48lt) hε24pos hε24_lt hdist_marg
      (by linarith)
  -- Combine with extended-real arithmetic.
  calc ρ.toSubnormalized.smoothMaxInformationE ε hε0.le
      ≤ ρ'.maxInformationE := hImax
    _ ≤ ρ'.marginalA.HR - ρ'.conditionalMinEntropy := hkleber
    _ ≤ (((ω.marginalA.smoothMaxEntropy (ε ^ 2 / 24) hε24pos hε24_lt -
            2 * QIT.log2 (ε ^ 2 / 24)) : ℝ) : EReal) - ω.conditionalMinEntropy :=
        EReal.sub_le_sub hHRle hkkk
    _ = (((ω.marginalA.smoothMaxEntropy (ε ^ 2 / 24) hε24pos hε24_lt -
            2 * QIT.log2 (ε ^ 2 / 24)) : ℝ) : EReal) -
          (ω.conditionalMinEntropyFinite hωne : EReal) := by
        rw [hωcoe]
    _ = (((ω.marginalA.smoothMaxEntropy (ε ^ 2 / 24) hε24pos hε24_lt -
            2 * QIT.log2 (ε ^ 2 / 24)) - ω.conditionalMinEntropyFinite hωne : ℝ) : EReal) :=
        (EReal.coe_sub _ _).symm
    _ ≤ (((ρ.marginalA.smoothMaxEntropy (ε ^ 2 / 48) hε48 hε48lt -
            2 * QIT.log2 (ε ^ 2 / 24)) - ω.conditionalMinEntropyFinite hωne : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (sub_le_sub_right (sub_le_sub_right hmig _) _)
    _ = (((ρ.marginalA.smoothMaxEntropy (ε ^ 2 / 48) hε48 hε48lt -
            ρ.smoothConditionalMinEntropy (ε ^ 2 / 48) hε48 hε48lt -
            2 * QIT.log2 (ε ^ 2 / 24)) : ℝ) : EReal) := by
        congr 1
        rw [hcmin_eq]
        ring

end State

end

end QIT
