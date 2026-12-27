/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.OneShot.MaxInformation.DataProcessing
public import QIT.Classical.CQState
public import QIT.States.SubnormalizedConvexity

/-!
# Classical branches and finite mixtures of max-information

Positive classical branches bound the flagged max-information from below, and
finite probability mixtures satisfy the smooth max-information upper bound with
a logarithmic cardinality overhead. The constructions retain subnormalized
smoothed witnesses and avoid optimizer attainment.
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1088-1151]
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder NNReal

namespace QIT

universe u v w

noncomputable section

namespace SubnormalizedState

variable {a : Type u} {b : Type v} {ι : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype ι] [DecidableEq ι]

/-- A finite nonnegative weighted sum whose weighted trace is at most one. -/
def weightedSum (p : ι → ℝ) (ρ : ι → SubnormalizedState a)
    (hp : ∀ i, 0 ≤ p i)
    (htrace : ∑ i, p i * (ρ i).matrix.trace.re ≤ 1) :
    SubnormalizedState a where
  matrix := ∑ i, (p i : ℂ) • (ρ i).matrix
  pos := Matrix.posSemidef_sum Finset.univ fun i _ =>
    (ρ i).pos.smul (by exact_mod_cast hp i)
  trace_le_one := by
    simp only [Matrix.trace_sum, Matrix.trace_smul]
    simpa [Complex.mul_re, (ρ _).trace_im_zero] using htrace

omit [DecidableEq ι] in
@[simp]
theorem weightedSum_matrix (p : ι → ℝ) (ρ : ι → SubnormalizedState a)
    (hp : ∀ i, 0 ≤ p i)
    (htrace : ∑ i, p i * (ρ i).matrix.trace.re ≤ 1) :
    (weightedSum p ρ hp htrace).matrix = ∑ i, (p i : ℂ) • (ρ i).matrix :=
  rfl

omit [DecidableEq ι] in
@[simp]
theorem weightedSum_trace_re (p : ι → ℝ) (ρ : ι → SubnormalizedState a)
    (hp : ∀ i, 0 ≤ p i)
    (htrace : ∑ i, p i * (ρ i).matrix.trace.re ≤ 1) :
    (weightedSum p ρ hp htrace).matrix.trace.re =
      ∑ i, p i * (ρ i).matrix.trace.re := by
  simp [weightedSum, Matrix.trace_sum, Matrix.trace_smul, Complex.mul_re,
    (ρ _).trace_im_zero]

/-- A finite probability mixture of subnormalized states. -/
def convexMixture (p : ι → ℝ) (ρ : ι → SubnormalizedState a)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) : SubnormalizedState a :=
  weightedSum p ρ hp (by
    calc
      (∑ i, p i * (ρ i).matrix.trace.re) ≤ ∑ i, p i := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa using mul_le_mul_of_nonneg_left (ρ i).trace_le_one (hp i)
      _ = 1 := hsum)

omit [DecidableEq ι] in
@[simp]
theorem convexMixture_matrix (p : ι → ℝ) (ρ : ι → SubnormalizedState a)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    (convexMixture p ρ hp hsum).matrix = ∑ i, (p i : ℂ) • (ρ i).matrix :=
  rfl

omit [DecidableEq ι] in
@[simp]
theorem convexMixture_trace_re (p : ι → ℝ) (ρ : ι → SubnormalizedState a)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    (convexMixture p ρ hp hsum).matrix.trace.re =
      ∑ i, p i * (ρ i).matrix.trace.re := by
  exact weightedSum_trace_re p ρ hp _

/-- Reassociate a classical flag on `ι × (A × B)` as `AC : B`. -/
def flaggedEquiv (a : Type u) (b : Type v) (ι : Type w) :
    Prod ι (Prod a b) ≃ Prod (Prod a ι) b where
  toFun x := ((x.2.1, x.1), x.2.2)
  invFun x := (x.1.2, (x.1.1, x.2))
  left_inv := by rintro ⟨j, x, y⟩; rfl
  right_inv := by rintro ⟨⟨x, j⟩, y⟩; rfl

/-- The block-diagonal flagged state before reassociating its registers. -/
def flaggedBlocks (p : ι → ℝ) (ρ : ι → SubnormalizedState (Prod a b))
    (hp : ∀ i, 0 ≤ p i)
    (htrace : ∑ i, p i * (ρ i).matrix.trace.re ≤ 1) :
    SubnormalizedState (Prod ι (Prod a b)) where
  matrix := Classical.blockDiagonal fun j => (p j : ℂ) • (ρ j).matrix
  pos := Classical.blockDiagonal_posSemidef _ fun j =>
    (ρ j).pos.smul (by exact_mod_cast hp j)
  trace_le_one := by
    change (Classical.blockDiagonal
      (fun j => (p j : ℂ) • (ρ j).matrix)).trace.re ≤ 1
    rw [Classical.blockDiagonal_trace]
    simpa [Matrix.trace_smul, Complex.mul_re, (ρ _).trace_im_zero] using htrace

/-- A finite nonnegative weighted CQ state, arranged as `AC : B`. -/
def flaggedState (p : ι → ℝ) (ρ : ι → SubnormalizedState (Prod a b))
    (hp : ∀ i, 0 ≤ p i)
    (htrace : ∑ i, p i * (ρ i).matrix.trace.re ≤ 1) :
    SubnormalizedState (Prod (Prod a ι) b) :=
  (flaggedBlocks p ρ hp htrace).reindex (flaggedEquiv a b ι)

private theorem flaggedState_matrix_submatrix
    (p : ι → ℝ) (ρ : ι → SubnormalizedState (Prod a b))
    (hp : ∀ i, 0 ≤ p i)
    (htrace : ∑ i, p i * (ρ i).matrix.trace.re ≤ 1) :
    (flaggedState p ρ hp htrace).matrix.submatrix
        (flaggedEquiv a b ι) (flaggedEquiv a b ι) =
      Classical.blockDiagonal (fun j => (p j : ℂ) • (ρ j).matrix) := by
  simp [flaggedState, flaggedBlocks, SubnormalizedState.reindex]

private theorem flaggedState_marginalA_submatrix
    (p : ι → ℝ) (ρ : ι → SubnormalizedState (Prod a b))
    (hp : ∀ i, 0 ≤ p i)
    (htrace : ∑ i, p i * (ρ i).matrix.trace.re ≤ 1) :
    (flaggedState p ρ hp htrace).marginalA.matrix.submatrix
        (Equiv.prodComm ι a) (Equiv.prodComm ι a) =
      Classical.blockDiagonal
        (fun j => (p j : ℂ) • (ρ j).marginalA.matrix) := by
  ext ⟨j, x⟩ ⟨j', x'⟩
  have hmatrix (y : b) :
      (flaggedState p ρ hp htrace).matrix ((x, j), y) ((x', j'), y) =
        Classical.blockDiagonal (fun j => (p j : ℂ) • (ρ j).matrix)
          (j, (x, y)) (j', (x', y)) := by
    have h := congrFun (congrFun
      (flaggedState_matrix_submatrix p ρ hp htrace) (j, (x, y))) (j', (x', y))
    simpa [flaggedEquiv] using h
  change (∑ y : b, (flaggedState p ρ hp htrace).matrix
      ((x, j), y) ((x', j'), y)) =
    Classical.blockDiagonal (fun j => (p j : ℂ) • (ρ j).marginalA.matrix)
      (j, x) (j', x')
  simp_rw [hmatrix]
  simp only [Classical.blockDiagonal, Matrix.sum_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  change (∑ y : b, Matrix.single k k (1 : ℂ) j j' *
      ((p k : ℂ) * (ρ k).matrix (x, y) (x', y))) =
    Matrix.single k k (1 : ℂ) j j' *
      ((p k : ℂ) * ∑ y : b, (ρ k).matrix (x, y) (x', y))
  rw [Finset.mul_sum, Finset.mul_sum]

private theorem flaggedState_reference_submatrix
    (p : ι → ℝ) (ρ : ι → SubnormalizedState (Prod a b))
    (hp : ∀ i, 0 ≤ p i)
    (htrace : ∑ i, p i * (ρ i).matrix.trace.re ≤ 1) (σ : State b) :
    ((flaggedState p ρ hp htrace).marginalA.prod σ.toSubnormalized).matrix.submatrix
        (flaggedEquiv a b ι) (flaggedEquiv a b ι) =
      Classical.blockDiagonal (fun j =>
        Matrix.kronecker ((p j : ℂ) • (ρ j).marginalA.matrix) σ.matrix) := by
  ext ⟨j, x, y⟩ ⟨j', x', y'⟩
  have hmarg := congrFun (congrFun
    (flaggedState_marginalA_submatrix p ρ hp htrace) (j, x)) (j', x')
  simp only [Matrix.submatrix_apply, SubnormalizedState.prod,
    State.toSubnormalized_matrix, Matrix.kronecker, Matrix.kroneckerMap_apply]
  change (flaggedState p ρ hp htrace).marginalA.matrix (x, j) (x', j') *
    σ.matrix y y' = _
  have hmarg' : (flaggedState p ρ hp htrace).marginalA.matrix (x, j) (x', j') =
      Classical.blockDiagonal (fun j => (p j : ℂ) • (ρ j).marginalA.matrix)
        (j, x) (j', x') := by
    simpa using hmarg
  rw [hmarg']
  simp [Classical.blockDiagonal, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.sum_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem flaggedState_feasible_block
    (p : ι → ℝ) (ρ : ι → SubnormalizedState (Prod a b))
    (hp : ∀ i, 0 ≤ p i)
    (htrace : ∑ i, p i * (ρ i).matrix.trace.re ≤ 1)
    (σ : State b) (lam : ℝ)
    (h : (flaggedState p ρ hp htrace).maxRelativeEntropyFeasible
      ((flaggedState p ρ hp htrace).marginalA.prod σ.toSubnormalized).matrix lam)
    (j : ι) :
    (p j : ℂ) • (ρ j).matrix ≤
      (Real.rpow 2 lam : ℂ) •
        Matrix.kronecker ((p j : ℂ) • (ρ j).marginalA.matrix) σ.matrix := by
  have hsource :
      Classical.blockDiagonal (fun j => (p j : ℂ) • (ρ j).matrix) ≤
        Classical.blockDiagonal (fun j => (Real.rpow 2 lam : ℂ) •
          Matrix.kronecker ((p j : ℂ) • (ρ j).marginalA.matrix) σ.matrix) := by
    have htarget :
        Classical.blockDiagonal (fun j => (Real.rpow 2 lam : ℂ) •
            Matrix.kronecker ((p j : ℂ) • (ρ j).marginalA.matrix) σ.matrix) -
          Classical.blockDiagonal (fun j => (p j : ℂ) • (ρ j).matrix) =
        (((Real.rpow 2 lam : ℂ) •
            ((flaggedState p ρ hp htrace).marginalA.prod σ.toSubnormalized).matrix -
          (flaggedState p ρ hp htrace).matrix).submatrix
            (flaggedEquiv a b ι) (flaggedEquiv a b ι)) := by
      calc
        _ = (Real.rpow 2 lam : ℂ) •
              (((flaggedState p ρ hp htrace).marginalA.prod
                σ.toSubnormalized).matrix.submatrix
                  (flaggedEquiv a b ι) (flaggedEquiv a b ι)) -
            (flaggedState p ρ hp htrace).matrix.submatrix
              (flaggedEquiv a b ι) (flaggedEquiv a b ι) := by
          rw [flaggedState_reference_submatrix, flaggedState_matrix_submatrix,
            Classical.blockDiagonal_smul]
        _ = _ := rfl
    rw [Matrix.le_iff, htarget]
    exact (Matrix.le_iff.mp h).submatrix (flaggedEquiv a b ι)
  simpa only [Classical.blockDiagonal_block_self] using
    Classical.block_le_block_of_le hsource j

private theorem smul_order_cancel_of_pos {X Y : CMatrix a} {r u : ℝ}
    (hr : 0 < r) :
    ((r : ℂ) • X) ≤ (((r * u : ℝ) : ℂ) • Y) ↔ X ≤ (u : ℂ) • Y := by
  constructor
  · intro h
    have h' := cMatrix_ofReal_smul_le_smul (inv_nonneg.mpr hr.le) h
    have hscalar : r⁻¹ * (r * u) = u := by field_simp
    simpa only [smul_smul, ← Complex.ofReal_mul, hscalar,
      inv_mul_cancel₀ (ne_of_gt hr), Complex.ofReal_one, one_smul] using h'
  · intro h
    have h' := cMatrix_ofReal_smul_le_smul hr.le h
    simpa only [smul_smul, ← Complex.ofReal_mul] using h'

private theorem flaggedState_maxRelativeEntropyFeasible_branch
    (p : ι → ℝ) (ρ : ι → SubnormalizedState (Prod a b))
    (hp : ∀ i, 0 ≤ p i)
    (htrace : ∑ i, p i * (ρ i).matrix.trace.re ≤ 1)
    {j : ι} (hj : 0 < p j) (σ : State b) (lam : ℝ)
    (h : (flaggedState p ρ hp htrace).maxRelativeEntropyFeasible
      ((flaggedState p ρ hp htrace).marginalA.prod σ.toSubnormalized).matrix lam) :
    (ρ j).maxRelativeEntropyFeasible
      ((ρ j).marginalA.prod σ.toSubnormalized).matrix lam := by
  change (ρ j).matrix ≤ (Real.rpow 2 lam : ℂ) •
    Matrix.kronecker (ρ j).marginalA.matrix σ.matrix
  have hblock := flaggedState_feasible_block p ρ hp htrace σ lam h j
  have hscaled : (p j : ℂ) • (ρ j).matrix ≤
      (((p j * Real.rpow 2 lam : ℝ) : ℂ)) •
        Matrix.kronecker (ρ j).marginalA.matrix σ.matrix := by
    rw [Matrix.le_iff] at hblock ⊢
    convert hblock using 1
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply]
    ring
  exact (smul_order_cancel_of_pos
    (X := (ρ j).matrix)
    (Y := Matrix.kronecker (ρ j).marginalA.matrix σ.matrix)
    (r := p j) (u := Real.rpow 2 lam) hj).mp hscaled

private theorem maxInformationE_le_of_fixedSide_feasible
    (τ : SubnormalizedState (Prod a b))
    (ω : SubnormalizedState (Prod (Prod a ι) b)) [Nonempty b]
    (h : ∀ (σ : State b) (lam : ℝ),
      ω.maxRelativeEntropyFeasible
          (ω.marginalA.prod σ.toSubnormalized).matrix lam →
        τ.maxRelativeEntropyFeasible
          (τ.marginalA.prod σ.toSubnormalized).matrix lam) :
    τ.maxInformationE ≤ ω.maxInformationE := by
  refine le_maxInformationE ω _ ?_
  intro σ
  change τ.maxInformationE ≤
    ω.maxRelativeEntropyE (ω.marginalA.prod σ.toSubnormalized).matrix
  refine le_maxRelativeEntropyE ω _ _ ?_
  intro lam hlam
  exact (τ.maxInformationE_le_candidate σ).trans
    (τ.maxRelativeEntropyE_le_candidate _ lam (h σ lam hlam))

/-- Every positive-weight branch has max-information at most that of the
flagged `AC : B` state. Zero-weight branches are deliberately excluded.
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1088-1151] -/
theorem maxInformationE_positiveBranch_le_flaggedState
    (p : ι → ℝ) (ρ : ι → SubnormalizedState (Prod a b))
    (hp : ∀ i, 0 ≤ p i)
    (htrace : ∑ i, p i * (ρ i).matrix.trace.re ≤ 1) [Nonempty b]
    {j : ι} (hj : 0 < p j) :
    (ρ j).maxInformationE ≤ (flaggedState p ρ hp htrace).maxInformationE := by
  exact maxInformationE_le_of_fixedSide_feasible (ρ j) (flaggedState p ρ hp htrace)
    (fun σ lam h =>
      flaggedState_maxRelativeEntropyFeasible_branch p ρ hp htrace hj σ lam h)

/-- The extended-real supremum over the positive-support branches is bounded
by the flagged max-information; the empty supremum is bottom.
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1088-1151] -/
theorem iSup_maxInformationE_positiveBranch_le_flaggedState
    (p : ι → ℝ) (ρ : ι → SubnormalizedState (Prod a b))
    (hp : ∀ i, 0 ≤ p i)
    (htrace : ∑ i, p i * (ρ i).matrix.trace.re ≤ 1) [Nonempty b] :
    (⨆ j : {j : ι // 0 < p j}, (ρ j.1).maxInformationE) ≤
      (flaggedState p ρ hp htrace).maxInformationE := by
  refine iSup_le ?_
  rintro ⟨j, hj⟩
  exact maxInformationE_positiveBranch_le_flaggedState p ρ hp htrace hj

private def hatState (ρ : SubnormalizedState a) : State (Sum PUnit.{1} a) :=
  ρ.hatExtension

private def hatEnsemble (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (ρ : ι → SubnormalizedState a) :
    Ensemble ι (Sum PUnit.{1} a) where
  probs i := ⟨p i, hp i⟩
  weights_sum := by
    apply NNReal.eq
    calc
      ((∑ i, ⟨p i, hp i⟩ : ℝ≥0) : ℝ) =
          ∑ i, ((⟨p i, hp i⟩ : ℝ≥0) : ℝ) :=
        NNReal.coe_sum Finset.univ _
      _ = 1 := hsum
  states i := hatState (ρ i)

omit [DecidableEq ι] in
private theorem convexMixture_hatFailureMass
    (p : ι → ℝ) (ρ : ι → SubnormalizedState a)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    (convexMixture p ρ hp hsum).hatFailureMass =
      ∑ i, p i * (ρ i).hatFailureMass := by
  rw [hatFailureMass, convexMixture_trace_re]
  calc
    1 - ∑ i, p i * (ρ i).matrix.trace.re =
        (∑ i, p i) - ∑ i, p i * (ρ i).matrix.trace.re := by rw [hsum]
    _ = ∑ i, (p i - p i * (ρ i).matrix.trace.re) := by
      rw [Finset.sum_sub_distrib]
    _ = ∑ i, p i * (ρ i).hatFailureMass := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [hatFailureMass]
      ring

omit [DecidableEq ι] in
private theorem hatExtension_convexMixture
    (p : ι → ℝ) (ρ : ι → SubnormalizedState a)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    hatState (convexMixture p ρ hp hsum) =
      (hatEnsemble p hp hsum ρ).averageState := by
  apply State.ext
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · cases i
    cases j
    simp only [hatState, hatExtension_matrix, hatExtensionMatrix_fail_fail,
      Ensemble.averageState_matrix, Matrix.sum_apply, Matrix.smul_apply]
    change (((convexMixture p ρ hp hsum).hatFailureMass : ℝ) : ℂ) =
      ∑ k, ((p k : ℝ) : ℂ) * (((ρ k).hatFailureMass : ℝ) : ℂ)
    rw [convexMixture_hatFailureMass]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  · simp only [hatState, hatExtension_matrix, hatExtensionMatrix_fail_state,
      Ensemble.averageState_matrix, Matrix.sum_apply]
    symm
    apply Finset.sum_eq_zero
    intro k _
    change ((p k : ℂ) • (ρ k).hatExtension.matrix) (Sum.inl i) (Sum.inr j) = 0
    simp [hatExtensionMatrix]
  · simp only [hatState, hatExtension_matrix, hatExtensionMatrix_state_fail,
      Ensemble.averageState_matrix, Matrix.sum_apply]
    symm
    apply Finset.sum_eq_zero
    intro k _
    change ((p k : ℂ) • (ρ k).hatExtension.matrix) (Sum.inr i) (Sum.inl j) = 0
    simp [hatExtensionMatrix]
  · simp only [hatState, hatExtension_matrix, hatExtensionMatrix_state_state,
      Ensemble.averageState_matrix, convexMixture_matrix, Matrix.sum_apply,
      Matrix.smul_apply]
    apply Finset.sum_congr rfl
    intro k _
    change (p k : ℂ) * (ρ k).matrix i j = _
    rfl

private theorem traceNorm_psdSqrt_same_real_smul
    {r : ℝ} (hr : 0 ≤ r) {A B : CMatrix a}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    traceNorm (psdSqrt ((r : ℂ) • A) * psdSqrt ((r : ℂ) • B)) =
      r * traceNorm (psdSqrt A * psdSqrt B) := by
  rw [psdSqrt_real_smul hr hA, psdSqrt_real_smul hr hB,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsqrt_sq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr
  rw [show ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) = (r : ℂ) by
    exact_mod_cast hsqrt_sq]
  exact traceNorm_real_smul_eq hr _

private theorem cqState_fidelity_hatEnsemble
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (ρ σ : ι → SubnormalizedState a) :
    (hatEnsemble p hp hsum ρ).cqState.fidelity
        (hatEnsemble p hp hsum σ).cqState =
      ∑ i, p i * (hatState (ρ i)).fidelity (hatState (σ i)) := by
  rw [State.fidelity_eq_traceNorm_sqrtMatrix_mul_sqrtMatrix]
  change traceNorm
      (psdSqrt (hatEnsemble p hp hsum ρ).cqState.matrix *
        psdSqrt (hatEnsemble p hp hsum σ).cqState.matrix) = _
  rw [Classical.cqState_eq_blockDiagonal, Classical.cqState_eq_blockDiagonal]
  rw [Classical.traceNorm_psdSqrt_blockDiagonal_mul_psdSqrt_blockDiagonal]
  · apply Finset.sum_congr rfl
    intro i _
    change traceNorm
        (psdSqrt ((p i : ℂ) • (hatState (ρ i)).matrix) *
          psdSqrt ((p i : ℂ) • (hatState (σ i)).matrix)) =
      p i * (hatState (ρ i)).fidelity (hatState (σ i))
    calc
      traceNorm
          (psdSqrt ((p i : ℂ) • (hatState (ρ i)).matrix) *
            psdSqrt ((p i : ℂ) • (hatState (σ i)).matrix)) =
          p i * traceNorm (psdSqrt (hatState (ρ i)).matrix *
            psdSqrt (hatState (σ i)).matrix) :=
        traceNorm_psdSqrt_same_real_smul (hp i)
          (hatState (ρ i)).pos (hatState (σ i)).pos
      _ = p i * (hatState (ρ i)).fidelity (hatState (σ i)) := rfl
  · intro i
    exact (hatState (ρ i)).pos.smul (by exact_mod_cast hp i)
  · intro i
    exact (hatState (σ i)).pos.smul (by exact_mod_cast hp i)

private theorem generalizedFidelity_eq_hatState_squaredFidelity
    (ρ σ : SubnormalizedState a) :
    ρ.generalizedFidelity σ = (hatState ρ).squaredFidelity (hatState σ) := by
  exact generalizedFidelity_eq_squaredFidelity_hatExtension ρ σ

private theorem sum_hatFidelity_le_convexMixture_hatFidelity [Nonempty ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (ρ σ : ι → SubnormalizedState a) :
    (∑ i, p i * (hatState (ρ i)).fidelity (hatState (σ i))) ≤
      (hatState (convexMixture p ρ hp hsum)).fidelity
        (hatState (convexMixture p σ hp hsum)) := by
  have hmono := State.squaredFidelity_le_marginalB_squaredFidelity
    (hatEnsemble p hp hsum ρ).cqState (hatEnsemble p hp hsum σ).cqState
  rw [State.squaredFidelity_eq_fidelity_sq, State.squaredFidelity_eq_fidelity_sq,
    Ensemble.cqState_marginalB_eq_averageState,
    Ensemble.cqState_marginalB_eq_averageState,
    ← hatExtension_convexMixture p ρ hp hsum,
    ← hatExtension_convexMixture p σ hp hsum,
    cqState_fidelity_hatEnsemble] at hmono
  have hsum0 : 0 ≤ ∑ i, p i * (hatState (ρ i)).fidelity (hatState (σ i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (State.fidelity_nonneg _ _)
  have hmix0 : 0 ≤ (hatState (convexMixture p ρ hp hsum)).fidelity
      (hatState (convexMixture p σ hp hsum)) := State.fidelity_nonneg _ _
  nlinarith

private theorem one_sub_generalizedFidelity_le_sq_of_purifiedBall
    (ρ σ : SubnormalizedState a) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hball : ρ.purifiedBall ε σ) : 1 - ρ.generalizedFidelity σ ≤ ε ^ 2 := by
  have hF1 : ρ.generalizedFidelity σ ≤ 1 := by
    rw [generalizedFidelity_eq_hatState_squaredFidelity]
    exact State.squaredFidelity_le_one_of_uhlmann _ _
  rw [purifiedBall_eq, purifiedDistance_eq] at hball
  have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg _) hε0).mpr hball
  rw [Real.sq_sqrt (sub_nonneg.mpr hF1)] at hsquare
  exact hsquare

private theorem sqrt_one_sub_sq_le_hatFidelity_of_purifiedBall
    (ρ σ : SubnormalizedState a) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hball : ρ.purifiedBall ε σ) :
    Real.sqrt (1 - ε ^ 2) ≤ (hatState ρ).fidelity (hatState σ) := by
  have hF := one_sub_generalizedFidelity_le_sq_of_purifiedBall ρ σ hε0 hball
  rw [generalizedFidelity_eq_hatState_squaredFidelity,
    State.squaredFidelity_eq_fidelity_sq] at hF
  have hs : 0 ≤ 1 - ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hsquare : (Real.sqrt (1 - ε ^ 2)) ^ 2 ≤
      ((hatState ρ).fidelity (hatState σ)) ^ 2 := by
    rw [Real.sq_sqrt hs]
    nlinarith
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (State.fidelity_nonneg _ _)).mp hsquare

private theorem purifiedBall_convexMixture_of_le_one [Nonempty ι]
    (p : ι → ℝ) (ρ σ : ι → SubnormalizedState a)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hball : ∀ i, (ρ i).purifiedBall ε (σ i)) :
    (convexMixture p ρ hp hsum).purifiedBall ε (convexMixture p σ hp hsum) := by
  apply purifiedBall_of_one_sub_generalizedFidelity_le_sq _ _ hε0
  have hroot_mix : Real.sqrt (1 - ε ^ 2) ≤
      (hatState (convexMixture p ρ hp hsum)).fidelity
        (hatState (convexMixture p σ hp hsum)) := by
    calc
      Real.sqrt (1 - ε ^ 2) = (∑ i, p i) * Real.sqrt (1 - ε ^ 2) := by
        rw [hsum, one_mul]
      _ = ∑ i, p i * Real.sqrt (1 - ε ^ 2) := Finset.sum_mul _ _ _
      _ ≤ ∑ i, p i * (hatState (ρ i)).fidelity (hatState (σ i)) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (sqrt_one_sub_sq_le_hatFidelity_of_purifiedBall
            (ρ i) (σ i) hε0 hε1 (hball i)) (hp i)
      _ ≤ _ := sum_hatFidelity_le_convexMixture_hatFidelity p hp hsum ρ σ
  rw [generalizedFidelity_eq_hatState_squaredFidelity,
    State.squaredFidelity_eq_fidelity_sq]
  have hs : 0 ≤ 1 - ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg _) (State.fidelity_nonneg _ _)).mpr
    hroot_mix
  rw [Real.sq_sqrt hs] at hsquare
  nlinarith

private theorem purifiedBall_of_one_le_subnormalized
    (ρ σ : SubnormalizedState a) {ε : ℝ} (hε : 1 ≤ ε) :
    ρ.purifiedBall ε σ := by
  rw [purifiedBall_eq, purifiedDistance_eq]
  have hF0 : 0 ≤ ρ.generalizedFidelity σ := by
    rw [generalizedFidelity_eq_hatState_squaredFidelity]
    exact State.squaredFidelity_nonneg _ _
  calc
    Real.sqrt (1 - ρ.generalizedFidelity σ) ≤ Real.sqrt 1 :=
      Real.sqrt_le_sqrt (by linarith)
    _ = 1 := Real.sqrt_one
    _ ≤ ε := hε

/-- A finite probability mixture of compatible subnormalized purified-ball
witnesses lies in the ball around the corresponding mixed center. The witnesses
are mixed directly, without normalization or optimizer attainment.
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1088-1151] -/
theorem purifiedBall_convexMixture [Nonempty ι]
    (p : ι → ℝ) (ρ σ : ι → SubnormalizedState a)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hball : ∀ i, (ρ i).purifiedBall ε (σ i)) :
    (convexMixture p ρ hp hsum).purifiedBall ε (convexMixture p σ hp hsum) := by
  by_cases hε1 : ε ≤ 1
  · exact purifiedBall_convexMixture_of_le_one p ρ σ hp hsum hε0 hε1 hball
  · exact purifiedBall_of_one_le_subnormalized _ _ (le_of_not_ge hε1)

/-- For a subnormalized center and radius at least one, the zero state makes
smooth max-information bottom. -/
theorem smoothMaxInformationE_eq_bot_of_one_le_subnormalized
    (ρ : SubnormalizedState (Prod a b)) [Nonempty b]
    {ε : ℝ} (_hε0 : 0 ≤ ε) (hε : 1 ≤ ε) :
    ρ.smoothMaxInformationE ε _hε0 = ⊥ := by
  have hmax : (zero (Prod a b)).maxInformationE = ⊥ :=
    (zero (Prod a b)).maxInformationE_eq_bot_of_matrix_eq_zero rfl
  apply le_antisymm
  · exact sInf_le ⟨zero (Prod a b),
      purifiedBall_of_one_le_subnormalized ρ (zero (Prod a b)) hε, hmax.symm⟩
  · exact bot_le

omit [Fintype a] [DecidableEq a] [DecidableEq ι] in
private theorem weightedSum_le_weightedSum_of_le
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) {X Y : ι → CMatrix a}
    (h : ∀ i, X i ≤ Y i) :
    (∑ i, (p i : ℂ) • X i) ≤ ∑ i, (p i : ℂ) • Y i := by
  rw [Matrix.le_iff]
  have hdiff : (∑ i, (p i : ℂ) • Y i) - (∑ i, (p i : ℂ) • X i) =
      ∑ i, (p i : ℂ) • (Y i - X i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_sub]
  rw [hdiff]
  exact Matrix.posSemidef_sum Finset.univ fun i _ =>
    (Matrix.le_iff.mp (h i)).smul (by exact_mod_cast hp i)

omit [Fintype a] [DecidableEq a] in
private theorem real_smul_le_real_smul_of_posSemidef
    {r t : ℝ} (hrt : r ≤ t) {N : CMatrix a} (hN : N.PosSemidef) :
    (r : ℂ) • N ≤ (t : ℂ) • N := by
  rw [Matrix.le_iff]
  have hpsd := hN.smul (show (0 : ℂ) ≤ (((t - r : ℝ) : ℂ)) by
    exact_mod_cast sub_nonneg.mpr hrt)
  simpa [sub_smul] using hpsd

private def uniformSideState [Nonempty ι] (σ : ι → State b) : State b where
  matrix := (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i, (σ i).matrix
  pos := Matrix.PosSemidef.smul
    (Matrix.posSemidef_sum Finset.univ fun i _ => (σ i).pos) (by
      exact_mod_cast inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι)))
  trace_eq_one := by
    simp [Matrix.trace_sum, Matrix.trace_smul, (σ _).trace_eq_one]

omit [DecidableEq ι] in
private theorem uniformSideState_card_smul [Nonempty ι] (σ : ι → State b) :
    (Fintype.card ι : ℂ) • (uniformSideState σ).matrix = ∑ i, (σ i).matrix := by
  simp [uniformSideState, smul_smul]

private theorem le_uniformSideState_card_smul [Nonempty ι]
    (σ : ι → State b) (i : ι) :
    (σ i).matrix ≤ (Fintype.card ι : ℂ) • (uniformSideState σ).matrix := by
  rw [uniformSideState_card_smul, Matrix.le_iff]
  have hdiff : (∑ j, (σ j).matrix) - (σ i).matrix =
      ∑ j ∈ Finset.univ.erase i, (σ j).matrix := by
    rw [← Finset.sum_erase_add Finset.univ (fun j => (σ j).matrix) (Finset.mem_univ i)]
    abel
  rw [hdiff]
  exact Matrix.posSemidef_sum _ fun j _ => (σ j).pos

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
private theorem kronecker_le_kronecker_of_right
    {A : CMatrix a} (hA : A.PosSemidef) {N N' : CMatrix b} (h : N ≤ N') :
    Matrix.kronecker A N ≤ Matrix.kronecker A N' := by
  rw [Matrix.le_iff] at h ⊢
  have hk := hA.kronecker h
  convert hk using 1
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, mul_sub]

omit [DecidableEq ι] in
@[simp]
theorem convexMixture_marginalA_matrix
    (p : ι → ℝ) (ρ : ι → SubnormalizedState (Prod a b))
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    (convexMixture p ρ hp hsum).marginalA.matrix =
      ∑ i, (p i : ℂ) • (ρ i).marginalA.matrix := by
  ext x x'
  simp only [marginalA_matrix, convexMixture_matrix, partialTraceB,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

omit [DecidableEq ι] in
private theorem sum_weighted_kronecker
    (p : ι → ℝ) (ρ : ι → SubnormalizedState (Prod a b)) (N : CMatrix b) :
    (∑ i, (p i : ℂ) • Matrix.kronecker (ρ i).marginalA.matrix N) =
      Matrix.kronecker (∑ i, (p i : ℂ) • (ρ i).marginalA.matrix) N := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem convexMixture_maxRelativeEntropyFeasible_uniform [Nonempty ι]
    (p : ι → ℝ) (τ : ι → SubnormalizedState (Prod a b))
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (σ : ι → State b) (lam : ι → ℝ) (M : ℝ)
    (hM : ∀ i, lam i ≤ M)
    (hfeas : ∀ i, (τ i).maxRelativeEntropyFeasible
      ((τ i).marginalA.prod (σ i).toSubnormalized).matrix (lam i)) :
    (convexMixture p τ hp hsum).maxRelativeEntropyFeasible
      ((convexMixture p τ hp hsum).marginalA.prod
        (uniformSideState σ).toSubnormalized).matrix
      (M + QIT.log2 (Fintype.card ι : ℝ)) := by
  have hscale (i : ι) : (τ i).matrix ≤ (Real.rpow 2 M : ℂ) •
      ((τ i).marginalA.prod (σ i).toSubnormalized).matrix := by
    exact (hfeas i).trans (real_smul_le_real_smul_of_posSemidef
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hM i))
      ((τ i).marginalA.prod (σ i).toSubnormalized).pos)
  have hfirst := weightedSum_le_weightedSum_of_le p hp
    (X := fun i => (τ i).matrix)
    (Y := fun i => (Real.rpow 2 M : ℂ) •
      ((τ i).marginalA.prod (σ i).toSubnormalized).matrix) hscale
  have hsecond :
      (∑ i, (p i : ℂ) • ((Real.rpow 2 M : ℂ) •
        ((τ i).marginalA.prod (σ i).toSubnormalized).matrix)) ≤
      ∑ i, (p i : ℂ) • ((Real.rpow 2 M : ℂ) •
        ((Fintype.card ι : ℂ) •
          Matrix.kronecker (τ i).marginalA.matrix (uniformSideState σ).matrix)) := by
    apply weightedSum_le_weightedSum_of_le p hp
      (X := fun i => (Real.rpow 2 M : ℂ) •
        ((τ i).marginalA.prod (σ i).toSubnormalized).matrix)
      (Y := fun i => (Real.rpow 2 M : ℂ) • ((Fintype.card ι : ℂ) •
        Matrix.kronecker (τ i).marginalA.matrix (uniformSideState σ).matrix))
    intro i
    apply cMatrix_ofReal_smul_le_smul (a := Prod a b) (c := Real.rpow 2 M)
      (le_of_lt (Real.rpow_pos_of_pos (x := (2 : ℝ)) (by norm_num) M))
    have hkr := kronecker_le_kronecker_of_right (τ i).marginalA.pos
      (le_uniformSideState_card_smul σ i)
    rw [Matrix.le_iff] at hkr ⊢
    convert hkr using 1
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp [SubnormalizedState.prod, Matrix.kronecker, Matrix.kroneckerMap_apply]
    ring
  have hchain := hfirst.trans hsecond
  have hcardpos : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hrpow : Real.rpow 2 (M + QIT.log2 (Fintype.card ι : ℝ)) =
      Real.rpow 2 M * Fintype.card ι := by
    calc
      Real.rpow 2 (M + QIT.log2 (Fintype.card ι : ℝ)) =
          Real.rpow 2 M * Real.rpow 2 (QIT.log2 (Fintype.card ι : ℝ)) :=
        Real.rpow_add (x := (2 : ℝ)) (by norm_num) _ _
      _ = Real.rpow 2 M * Fintype.card ι := by rw [rpow_two_log2_pos hcardpos]
  have hfinal :
      (∑ i, (p i : ℂ) • ((Real.rpow 2 M : ℂ) •
        ((Fintype.card ι : ℂ) •
          Matrix.kronecker (τ i).marginalA.matrix (uniformSideState σ).matrix))) =
      (Real.rpow 2 (M + QIT.log2 (Fintype.card ι : ℝ)) : ℂ) •
        Matrix.kronecker (∑ i, (p i : ℂ) • (τ i).marginalA.matrix)
          (uniformSideState σ).matrix := by
    calc
      _ = (((Real.rpow 2 M * Fintype.card ι : ℝ) : ℂ)) •
          ∑ i, (p i : ℂ) •
            Matrix.kronecker (τ i).marginalA.matrix (uniformSideState σ).matrix := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp [smul_smul, Complex.ofReal_mul, mul_comm]
        module
      _ = (((Real.rpow 2 M * Fintype.card ι : ℝ) : ℂ)) •
          Matrix.kronecker (∑ i, (p i : ℂ) • (τ i).marginalA.matrix)
            (uniformSideState σ).matrix := by
        rw [sum_weighted_kronecker]
      _ = _ := by rw [hrpow]
  rw [hfinal] at hchain
  change (convexMixture p τ hp hsum).matrix ≤
    (Real.rpow 2 (M + QIT.log2 (Fintype.card ι : ℝ)) : ℂ) •
      Matrix.kronecker (convexMixture p τ hp hsum).marginalA.matrix
        (uniformSideState σ).matrix
  rw [convexMixture_matrix, convexMixture_marginalA_matrix]
  exact hchain

private theorem le_iSup_sInf_add_coe_of_forall
    {ι : Type w} [Finite ι] (S : ι → Set EReal) (L : EReal) (K : ℝ)
    (h : ∀ x : (i : ι) → S i, L ≤ (⨆ i, (x i : EReal)) + (K : EReal)) :
    L ≤ (⨆ i, sInf (S i)) + (K : EReal) := by
  have hminimax : (⨆ i, sInf (S i)) =
      ⨅ x : (i : ι) → S i, ⨆ i, (x i : EReal) := by
    simpa only [sInf_eq_iInf'] using
      (iSup_iInf_eq_of_finite (α := EReal) (ι := ι)
        (f := fun i (x : S i) => (x : EReal)))
  rw [hminimax, ← EReal.sub_le_iff_le_add (b := (K : EReal))
    (.inl (EReal.coe_ne_bot K)) (.inl (EReal.coe_ne_top K))]
  exact le_iInf fun x => EReal.sub_le_of_le_add (h x)

private theorem maxInformationE_convexMixture_le_iSup_add_log2_card
    [Nonempty ι] [Nonempty b]
    (p : ι → ℝ) (τ : ι → SubnormalizedState (Prod a b))
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    (convexMixture p τ hp hsum).maxInformationE ≤
      (⨆ i, (τ i).maxInformationE) +
        (QIT.log2 (Fintype.card ι : ℝ) : EReal) := by
  rw [maxInformationE_eq_sInf]
  unfold maxInformationE
  apply le_iSup_sInf_add_coe_of_forall
  intro xσ
  choose σ hσ using fun i => (xσ i).property
  refine ((convexMixture p τ hp hsum).maxInformationE_le_candidate
    (uniformSideState σ)).trans ?_
  simp_rw [← hσ]
  unfold maxInformationCandidateE maxRelativeEntropyE
  apply le_iSup_sInf_add_coe_of_forall
  intro xlam
  choose lam hlam using fun i => (xlam i).property
  by_cases hall : ∀ i, (τ i).maxRelativeEntropyFeasible
      ((τ i).marginalA.prod (σ i).toSubnormalized).matrix (lam i)
  · have hlamval (i : ι) : (xlam i : EReal) = (lam i : EReal) := by
      rw [← hlam i]
      simp [hall i]
    simp_rw [hlamval]
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite
      (α := EReal) (f := fun i => (lam i : EReal))
    have hM (i : ι) : lam i ≤ lam j :=
      EReal.coe_le_coe_iff.mp ((le_iSup (fun i => (lam i : EReal)) i).trans_eq hj.symm)
    have hfeasMix := convexMixture_maxRelativeEntropyFeasible_uniform
      p τ hp hsum σ lam (lam j) hM hall
    calc
      sInf ((convexMixture p τ hp hsum).maxRelativeEntropyValueSet
          ((convexMixture p τ hp hsum).marginalA.prod
            (uniformSideState σ).toSubnormalized).matrix) ≤
          ((lam j + QIT.log2 (Fintype.card ι : ℝ) : ℝ) : EReal) :=
        maxRelativeEntropyE_le_candidate _ _ _ hfeasMix
      _ = (⨆ i, (lam i : EReal)) +
          (QIT.log2 (Fintype.card ι : ℝ) : EReal) := by
        rw [EReal.coe_add, hj]
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hxi : (xlam i : EReal) = ⊤ := by
      rw [← hlam i]
      simp [hi]
    have hsup : (⨆ i, (xlam i : EReal)) = ⊤ := by
      apply top_unique
      rw [← hxi]
      exact le_iSup (fun i => (xlam i : EReal)) i
    rw [hsup, EReal.top_add_coe]
    exact le_top

/-- Smooth max-information of a finite probability mixture is bounded by the
supremum of the branch values plus the logarithm of the index cardinality.
The proof mixes arbitrary compatible subnormalized witnesses and does not
assume that any infimum is attained.
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1088-1151] -/
theorem smoothMaxInformationE_convexMixture_le_iSup_add_log2_card
    [Nonempty ι] [Nonempty b]
    (p : ι → ℝ) (ρ : ι → SubnormalizedState (Prod a b))
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    (convexMixture p ρ hp hsum).smoothMaxInformationE ε hε0 ≤
      (⨆ i, (ρ i).smoothMaxInformationE ε hε0) +
        (QIT.log2 (Fintype.card ι : ℝ) : EReal) := by
  unfold smoothMaxInformationE
  apply le_iSup_sInf_add_coe_of_forall
  intro xτ
  choose τ hτball hxτ using fun i => (xτ i).property
  simp_rw [hxτ]
  calc
    sInf {v : EReal | ∃ τ', (convexMixture p ρ hp hsum).purifiedBall ε τ' ∧
        v = τ'.maxInformationE} ≤ (convexMixture p τ hp hsum).maxInformationE :=
      sInf_le ⟨convexMixture p τ hp hsum,
        purifiedBall_convexMixture p ρ τ hp hsum hε0 hτball, rfl⟩
    _ ≤ (⨆ i, (τ i).maxInformationE) +
        (QIT.log2 (Fintype.card ι : ℝ) : EReal) :=
      maxInformationE_convexMixture_le_iSup_add_log2_card p τ hp hsum

end SubnormalizedState

end

end QIT
