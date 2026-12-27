/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.MaximallyEntangled
public import QIT.Protocols.StateSplitting.SpectralBinning
import QIT.Coding.Quantum.BlowingUp.Entropy

/-!
# Pure source branches of a projective measurement

After projecting the transferred register, the kept register still purifies the
joint branch of the transferred register and the reference. Taking a trace of
this identity gives the normalization factor, including the zero-weight case.
-/

@[expose] public section

namespace QIT.SplittingReversal

noncomputable section

open SpectralBinning
open scoped ComplexOrder

universe u v

variable {a ap r : Type u} {κ : Type v}
variable [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap]
variable [Fintype r] [DecidableEq r] [Fintype κ]
variable (ψ : PureVector (Prod (Prod a ap) r)) (P : ProjectiveMeasurement κ ap)

/-- Project without normalizing, keeping the purifying register first. -/
def projectedAmplitude (i : κ) : Prod a (Prod ap r) → ℂ :=
  (Matrix.kronecker (1 : CMatrix a) (P.jointEffect (b := r) i)).mulVec
    (ψ.reindex (Equiv.prodAssoc a ap r)).amp

/-- The projection acts on each slice with fixed kept and reference coordinates. -/
theorem projectedAmplitude_apply (i : κ) (s : a) (t : ap) (l : r) :
    projectedAmplitude ψ P i (s, t, l) = ∑ z, P.effects i t z * ψ.amp ((s, z), l) := by
  simp [projectedAmplitude, ProjectiveMeasurement.jointEffect, Matrix.mulVec, dotProduct,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- Discarding the purifying register commutes with branch projection. -/
theorem projectedAmplitude_marginal (i : κ) :
    partialTraceA (rankOneMatrix (projectedAmplitude ψ P i)) =
      P.jointBranchMatrix (stateSplittingAPrimeRMarginal ψ.state.toSubnormalized) i := by
  let ξ := ψ.reindex (Equiv.prodAssoc a ap r)
  have hm : partialTraceA (rankOneMatrix ξ.amp) =
      (stateSplittingAPrimeRMarginal ψ.state.toSubnormalized).matrix := by
    ext ⟨x, s⟩ ⟨y, t⟩
    simp [ξ, partialTraceA, rankOneMatrix_apply, PureVector.state_matrix_apply,
      stateSplittingAPrimeRMarginal_matrix_apply]
  have h := partialTraceA_kronecker_one_conjugation (rankOneMatrix ξ.amp)
    (P.jointEffect (b := r) i)
  rw [hm] at h
  rw [projectedAmplitude, rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose]
  simpa only [Matrix.kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    (P.jointEffect_posSemidef (b := r) i).isHermitian.eq, ProjectiveMeasurement.jointBranchMatrix]
    using h

/-- The squared norm of the projected source is the branch weight. -/
theorem projectedAmplitude_mass (i : κ) :
    (rankOneMatrix (projectedAmplitude ψ P i)).trace.re =
      P.jointBranchWeight (stateSplittingAPrimeRMarginal ψ.state.toSubnormalized) i := by
  rw [ProjectiveMeasurement.jointBranchWeight, ← projectedAmplitude_marginal, partialTraceA_trace]

variable {i : κ}

/-- A branch of probability zero has vanishing projected amplitudes. -/
theorem projected_zero_of_weight_zero
    (h : P.jointBranchWeight (stateSplittingAPrimeRMarginal ψ.state.toSubnormalized) i = 0)
    (s : a) (t : ap) (l : r) :
    (∑ z, P.effects i t z * ψ.amp ((s, z), l)) = 0 := by
  rw [← projectedAmplitude_apply]
  have ht : (rankOneMatrix (projectedAmplitude ψ P i)).trace = 0 := by
    apply Complex.ext
    · exact (projectedAmplitude_mass ψ P i).trans h
    · exact (rankOneMatrix_pos (projectedAmplitude ψ P i)).trace_nonneg.2.symm
  have hz := (Matrix.PosSemidef.trace_eq_zero_iff (rankOneMatrix_pos _)).mp ht
  simpa [rankOneMatrix_apply] using congrFun (congrFun hz (s, t, l)) (s, t, l)

variable (h : 0 < P.jointBranchWeight (stateSplittingAPrimeRMarginal ψ.state.toSubnormalized) i)

/-- The normalized pure source after observing a positive-probability outcome. -/
def projectedBranch : PureVector (Prod (Prod a ap) r) :=
  (PureVector.normalize (projectedAmplitude ψ P i)
    ((projectedAmplitude_mass ψ P i).symm ▸ h)).reindex (Equiv.prodAssoc a ap r).symm

/-- The reference marginal agrees with the normalized joint projective branch. -/
theorem projectedBranch_marginal :
    stateSplittingReferenceMarginal (projectedBranch ψ P h) =
      P.jointBranchState (stateSplittingAPrimeRMarginal ψ.state.toSubnormalized) h := by
  apply State.ext
  let ξ := PureVector.normalize (projectedAmplitude ψ P i)
    ((projectedAmplitude_mass ψ P i).symm ▸ h)
  have hm : partialTraceA ξ.state.matrix =
      (P.jointBranchState (stateSplittingAPrimeRMarginal ψ.state.toSubnormalized) h).matrix := by
    unfold ξ
    rw [PureVector.normalize_state_matrix, partialTraceA_smul, projectedAmplitude_marginal,
      projectedAmplitude_mass, ProjectiveMeasurement.jointBranchState_matrix,
      ProjectiveMeasurement.jointBranch_matrix]
  rw [← hm]
  ext ⟨x, s⟩ ⟨y, t⟩
  simp [stateSplittingReferenceMarginal, coherentMergingReferenceMarginal,
    adhwFQSWARState, State.coherentTransferReferenceState, ξ,
    projectedBranch, stateSplittingMergingSource, stateSplittingMergingEquiv,
    PureVector.reindex_state, State.reindex, partialTraceA, PureVector.state_matrix_apply]

/-- Restoring the square root of the probability recovers the unnormalized projection. -/
theorem projectedBranch_amp (s : a) (t : ap) (l : r) :
    (Real.sqrt (P.jointBranchWeight (stateSplittingAPrimeRMarginal ψ.state.toSubnormalized) i) : ℂ) *
      (projectedBranch ψ P h).amp ((s, t), l) =
        ∑ z, P.effects i t z * ψ.amp ((s, z), l) := by
  rw [← projectedAmplitude_apply]
  unfold projectedBranch PureVector.normalize
  simp only [PureVector.reindex_amp, Equiv.symm_symm, Equiv.prodAssoc_apply,
    projectedAmplitude_mass, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr h).ne', Complex.ofReal_one, one_mul]

end

end QIT.SplittingReversal
