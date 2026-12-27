/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Core.Map
public import QIT.Core.Map.QuantumOperation
public import QIT.Core.State
public import QIT.OneShot.MaxInformation.Basic
public import QIT.Protocols.StateSplitting.SpectralBinning
public import QIT.States.Subnormalized
public import QIT.Util.Matrix

/-!
# Scaling invariance for subnormalized max-information

This file isolates the elementary scaling calculations used by one-shot
state-splitting arguments.  The scaled-state carrier has an explicit trace
bound; no normalization or optimizer attainment is assumed.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section

namespace SubnormalizedState

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Multiply a subnormalized state by a nonnegative real scalar, with the
trace bound needed for the result to remain subnormalized. -/
def scale (ρ : SubnormalizedState a) (w : ℝ) (hw0 : 0 ≤ w)
    (hw : w * ρ.matrix.trace.re ≤ 1) : SubnormalizedState a where
  matrix := (w : ℂ) • ρ.matrix
  pos := Matrix.PosSemidef.smul ρ.pos
    (Complex.nonneg_iff.mpr ⟨hw0, by simp⟩)
  trace_le_one := by
    rw [Matrix.trace_smul]
    simpa [smul_eq_mul, Complex.mul_re, ρ.trace_im_zero] using hw

@[simp]
theorem scale_matrix (ρ : SubnormalizedState a) (w : ℝ) (hw0 : 0 ≤ w)
    (hw : w * ρ.matrix.trace.re ≤ 1) :
    (ρ.scale w hw0 hw).matrix = (w : ℂ) • ρ.matrix :=
  rfl

@[simp]
theorem scale_trace_re (ρ : SubnormalizedState a) (w : ℝ) (hw0 : 0 ≤ w)
    (hw : w * ρ.matrix.trace.re ≤ 1) :
    (ρ.scale w hw0 hw).matrix.trace.re = w * ρ.matrix.trace.re := by
  rw [scale_matrix, Matrix.trace_smul]
  simp [smul_eq_mul, Complex.mul_re, ρ.trace_im_zero]

/-- Positive real scalar multiplication cancels in the positive-semidefinite
matrix order. -/
theorem ofReal_smul_le_smul_iff {X Y : CMatrix a} {w : ℝ} (hw : 0 < w) :
    (w : ℂ) • X ≤ (w : ℂ) • Y ↔ X ≤ Y := by
  constructor
  · intro h
    have h' := cMatrix_ofReal_smul_le_smul (inv_nonneg.mpr hw.le) h
    simpa only [smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (ne_of_gt hw), Complex.ofReal_one, one_smul] using h'
  · exact cMatrix_ofReal_smul_le_smul hw.le

/-- Scaling the state and its reference by the same positive weight leaves
max-relative-entropy order feasibility unchanged. -/
theorem scale_maxRelativeEntropyFeasible_iff
    (ρ : SubnormalizedState a) (σ : CMatrix a) (w : ℝ) (hw : 0 < w)
    (hbound : w * ρ.matrix.trace.re ≤ 1) (lam : ℝ) :
    (ρ.scale w hw.le hbound).maxRelativeEntropyFeasible ((w : ℂ) • σ) lam ↔
      ρ.maxRelativeEntropyFeasible σ lam := by
  unfold maxRelativeEntropyFeasible
  rw [scale_matrix]
  have hrhs : (Real.rpow 2 lam : ℂ) • ((w : ℂ) • σ) =
      (w : ℂ) • ((Real.rpow 2 lam : ℂ) • σ) :=
    smul_comm _ _ _
  rw [hrhs]
  exact ofReal_smul_le_smul_iff hw

/-- Equal positive scaling of a state and its reference leaves max-relative
entropy unchanged, including all infeasible-scale conventions. -/
theorem scale_maxRelativeEntropyE
    (ρ : SubnormalizedState a) (σ : CMatrix a) (w : ℝ) (hw : 0 < w)
    (hbound : w * ρ.matrix.trace.re ≤ 1) :
    (ρ.scale w hw.le hbound).maxRelativeEntropyE ((w : ℂ) • σ) =
      ρ.maxRelativeEntropyE σ := by
  unfold maxRelativeEntropyE
  apply congrArg sInf
  unfold maxRelativeEntropyValueSet
  apply congrArg Set.range
  funext lam
  by_cases h : ρ.maxRelativeEntropyFeasible σ lam
  · have h' := (scale_maxRelativeEntropyFeasible_iff ρ σ w hw hbound lam).mpr h
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : ¬ (ρ.scale w hw.le hbound).maxRelativeEntropyFeasible
        ((w : ℂ) • σ) lam := by
      simpa only [scale_maxRelativeEntropyFeasible_iff ρ σ w hw hbound lam] using h
    rw [ite_eq_right h', ite_eq_right h]

/-- The first marginal of a positively scaled bipartite state is the scaled
first marginal at the matrix level. -/
theorem scale_marginalA_matrix (ρ : SubnormalizedState (Prod a b))
    (w : ℝ) (hw0 : 0 ≤ w) (hbound : w * ρ.matrix.trace.re ≤ 1) :
    (ρ.scale w hw0 hbound).marginalA.matrix = (w : ℂ) • ρ.marginalA.matrix := by
  rw [marginalA_matrix, scale_matrix, partialTraceB_smul, marginalA_matrix]

/-- The product reference used by max-information scales by the same weight as
the candidate state. -/
theorem scale_maxInformationReference_matrix
    (ρ : SubnormalizedState (Prod a b)) (σ : State b)
    (w : ℝ) (hw0 : 0 ≤ w) (hbound : w * ρ.matrix.trace.re ≤ 1) :
    ((ρ.scale w hw0 hbound).marginalA.prod σ.toSubnormalized).matrix =
      (w : ℂ) • (ρ.marginalA.prod σ.toSubnormalized).matrix := by
  change Matrix.kronecker (ρ.scale w hw0 hbound).marginalA.matrix σ.matrix = _
  rw [scale_marginalA_matrix]
  exact Matrix.smul_kronecker (w : ℂ) ρ.marginalA.matrix σ.matrix

/-- Every fixed-side max-information candidate is invariant under equal
positive scaling. -/
theorem scale_maxInformationCandidateE
    (ρ : SubnormalizedState (Prod a b)) (σ : State b)
    (w : ℝ) (hw : 0 < w) (hbound : w * ρ.matrix.trace.re ≤ 1) :
    (ρ.scale w hw.le hbound).maxInformationCandidateE σ =
      ρ.maxInformationCandidateE σ := by
  unfold maxInformationCandidateE
  rw [scale_maxInformationReference_matrix]
  exact scale_maxRelativeEntropyE ρ
    (ρ.marginalA.prod σ.toSubnormalized).matrix w hw hbound

/-- Max-information is invariant under positive scaling whenever the scaled
state remains subnormalized. -/
theorem scale_maxInformationE
    (ρ : SubnormalizedState (Prod a b)) (w : ℝ) (hw : 0 < w)
    (hbound : w * ρ.matrix.trace.re ≤ 1) :
    (ρ.scale w hw.le hbound).maxInformationE = ρ.maxInformationE := by
  unfold maxInformationE
  apply congrArg sInf
  unfold maxInformationValueSet
  apply congrArg Set.range
  funext σ
  exact scale_maxInformationCandidateE ρ σ w hw hbound

/-- The real-valued max-information wrapper used by spectral state splitting
is likewise scale invariant. -/
theorem scale_maxInformationReal
    (ρ : SubnormalizedState (Prod a b)) (w : ℝ) (hw : 0 < w)
    (hbound : w * ρ.matrix.trace.re ≤ 1) :
    (ρ.scale w hw.le hbound).maxInformationReal = ρ.maxInformationReal := by
  unfold maxInformationReal
  rw [scale_maxInformationE ρ w hw hbound]

/-- If `0 ≤ w ≤ 1`, scaling any subnormalized state by `w` automatically
satisfies the trace bound in `scale`. -/
theorem scale_trace_bound_of_le_one (ρ : SubnormalizedState a) {w : ℝ}
    (_hw0 : 0 ≤ w) (hw1 : w ≤ 1) : w * ρ.matrix.trace.re ≤ 1 := by
  calc
    w * ρ.matrix.trace.re ≤ 1 * 1 :=
      mul_le_mul hw1 ρ.trace_le_one ρ.trace_nonneg zero_le_one
    _ = 1 := one_mul 1

end SubnormalizedState

end

end QIT
