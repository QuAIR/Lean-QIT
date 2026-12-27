/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.SelectedAssembly
public import QIT.Protocols.StateSplitting.PositiveBins
public import QIT.Protocols.StateSplitting.PositiveMeasurement
public import QIT.Protocols.StateSplitting.ProjectedBranch
public import QIT.Protocols.StateSplitting.RetainedVector
public import QIT.Protocols.StateSplitting.Direct

/-!
# Coherent splitting for normalized sources

The completion of the positive retained outcomes acts on the normalized
projection exactly as the original spectral measurement. Zero-weight outcomes
vanish on every amplitude slice, so neither their labels nor a tail flag are
sent to the receiver.
-/

@[expose] public section

namespace QIT.SplittingReversal

open scoped ComplexOrder MatrixOrder _root_.Matrix
open SpectralBinning SpectralBinning.Quaternary SplittingLocalProtocol

noncomputable section

variable {a ap r : Type} [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap]
variable [Fintype r] [DecidableEq r]
variable (ψ : PureVector (Prod (Prod a ap) r))

section

local notation "μ" => stateSplittingAPrimeRMarginal ψ.state.toSubnormalized
local notation "P" => binMeasurement μ
local notation "D" => completeMeasurement P (positiveBinOutcome μ)
abbrev retainedProjection := quaternaryRetainedProjector (μ).marginalA.matrix (μ).marginalA.pos.isHermitian

variable [hne : Nonempty (PositiveBin (stateSplittingAPrimeRMarginal ψ.state.toSubnormalized))]

theorem completed_projection (i : PositiveBin μ) (s : a) (l : r) :
    ((D).effects i) *ᵥ (retainedProjection ψ *ᵥ (fun z ↦ ψ.amp ((s, z), l))) =
      ((P).effects i.val.castSucc) *ᵥ (fun z ↦ ψ.amp ((s, z), l)) := by
  rw [retainedProjection, ← sum_binMeasurement_effects μ, Matrix.sum_mulVec, Matrix.mulVec_sum,
    Finset.sum_eq_single i.val]
  · erw [Matrix.mulVec_mulVec, completeMeasurement_mul_effect P (positiveBinOutcome μ) i i,
      ite_eq_left rfl]
    rfl
  · intro j _ hj
    by_cases hp : 0 < (P).jointBranchWeight μ j.castSucc
    · let k : PositiveBin μ := ⟨j, hp⟩
      have hik : i ≠ k := fun h ↦ hj (congrArg Subtype.val h.symm)
      erw [Matrix.mulVec_mulVec, completeMeasurement_mul_effect P (positiveBinOutcome μ) i k,
        ite_eq_right hik, Matrix.zero_mulVec]
    · have hz := le_antisymm (not_lt.mp hp) ((P).jointBranchWeight_nonneg μ j.castSucc)
      have hv : (P).effects j.castSucc *ᵥ (fun z ↦ ψ.amp ((s, z), l)) = 0 :=
        funext fun t ↦ projected_zero_of_weight_zero ψ P hz s t l
      rw [hv, Matrix.mulVec_zero]
  · simp

/-- The relative phases are fixed by projection of the same original pure vector. -/
def spectralEnsemble (φ : PureVector (Prod (Prod a ap) r))
    (hU : 0 < quaternaryNormalizer μ)
    (hφ : ∀ s t l, (Real.sqrt (quaternaryNormalizer μ) : ℂ) * φ.amp ((s, t), l) =
      ∑ z, retainedProjection ψ t z * ψ.amp ((s, z), l)) : ProjectedEnsemble (PositiveBin μ) φ where
  p i := (P).jointBranchWeight μ i.val.castSucc
  positive i := i.property
  branch i := projectedBranch ψ P i.property
  measurement := D
  flag := by
    intro i s t l
    have ht : (μ).matrix.trace.re = 1 := by
      rw [stateSplittingAPrimeRMarginal_trace, State.toSubnormalized_trace, Complex.one_re]
    have hv : (Real.sqrt (quaternaryNormalizer μ) : ℂ) • (fun z ↦ φ.amp ((s, z), l)) =
        retainedProjection ψ *ᵥ (fun z ↦ ψ.amp ((s, z), l)) := funext fun z ↦ hφ s z l
    have hh := completed_projection ψ i s l
    rw [← hv, Matrix.mulVec_smul] at hh
    rw [sum_positiveBin_weights μ ht, Real.sqrt_div i.property.le, Complex.ofReal_div,
      div_mul_eq_mul_div, projectedBranch_amp, div_eq_iff
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hU).ne'), mul_comm]
    exact (congrFun hh t).symm

end

variable [Nonempty a] [Nonempty ap] [Nonempty r]

/-- The normalized construction has no assumed branch, resource or circuit. -/
theorem normalizedSplitting (hd : 2 ≤ Fintype.card ap) : NormalizedSplitting a ap r := by
  intro ε hε hε' m ψ
  obtain ⟨hU, φ, hη, hφ⟩ := exists_retainedVector ψ hd
  let μ := stateSplittingAPrimeRMarginal ψ.state.toSubnormalized
  have ht : μ.matrix.trace.re = 1 := by
    unfold μ
    rw [stateSplittingAPrimeRMarginal_trace, State.toSubnormalized_trace, Complex.one_re]
  have hm : μ.matrix ≠ 0 := by
    intro hz
    rw [hz, Matrix.trace_zero, Complex.zero_re] at ht
    exact zero_ne_one ht
  have := positiveBin_nonempty μ ht hd
  exact (spectralEnsemble ψ φ hU hφ).achievable ψ μ hm hd hε hε' m
    (positiveBinLabel μ) (fun i ↦ i.property) (fun i ↦ projectedBranch_marginal ψ (binMeasurement μ) i.property) hη

end

end QIT.SplittingReversal
