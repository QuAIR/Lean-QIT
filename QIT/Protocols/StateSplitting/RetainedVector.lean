/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.CorePackaging
public import QIT.Protocols.StateSplitting.QuaternaryBinning

/-!
# Normalized retained source for state splitting

For unit input weight the retained mass equals the truncation normalizer.
We transport the pure truncation back to the physical register order and
identify its amplitudes using only the transferred register's projector.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT.SplittingReversal

open CorePackaging SpectralBinning SpectralBinning.Quaternary

noncomputable section

variable {a ap r : Type}
variable [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap]
variable [Fintype r] [DecidableEq r]

private theorem retained_marginal (ψ : PureVector (Prod (Prod a ap) r)) :
    (ψ.reindex (sourceAssociatedEquiv a ap r).symm).state.toSubnormalized.marginalA =
      (stateSplittingAPrimeRMarginal ψ.state.toSubnormalized).marginalA := by
  apply SubnormalizedState.ext
  ext x y
  simp only [SubnormalizedState.marginalA_matrix, partialTraceB, Fintype.sum_prod_type,
    stateSplittingAPrimeRMarginal_matrix_apply, State.toSubnormalized_matrix,
    PureVector.state_matrix_apply, PureVector.reindex_amp, Equiv.symm_symm]
  rw [Finset.sum_comm]
  rfl

private theorem retained_ball (Ψ : PureVector (Prod ap r)) (hd : 2 ≤ Fintype.card ap)
    (hU : 0 < quaternaryStateRetainedMass Ψ.state.toSubnormalized Ψ.amp)
    (hm : quaternaryStateRetainedMass Ψ.state.toSubnormalized Ψ.amp =
      quaternaryNormalizer Ψ.state.toSubnormalized) :
    Ψ.state.toSubnormalized.purifiedBall ((Fintype.card ap : ℝ) ^ (-(1 / 2) : ℝ) / 2)
      (quaternaryRetainedPure Ψ.state.toSubnormalized Ψ.amp hU).state.toSubnormalized := by
  let ρ := Ψ.state.toSubnormalized
  have hρ : ρ.matrix = rankOneMatrix Ψ.amp := rfl
  have h := two_mul_purifiedDistance_quaternaryTruncatedState_le ρ Ψ.amp hd hρ
  have he : quaternaryTruncatedState ρ Ψ.amp hd hρ =
      (quaternaryRetainedPure ρ Ψ.amp hU).state.toSubnormalized := by
    rw [quaternaryTruncatedState_eq_scaledRetainedPure ρ Ψ.amp hd hρ hU]
    apply SubnormalizedState.ext
    rw [SubnormalizedState.ofStateScale_matrix, hm, div_self (quaternaryNormalizer_pos ρ hd).ne',
      one_smul, State.toSubnormalized_matrix]
  rw [he, mul_comm] at h
  exact (le_div_iff₀ zero_lt_two).mpr h

private theorem scaled_ball_reindex (e : a ≃ r) (ψ : PureVector a) (Φ : PureVector r)
    {η : ℝ} (hη : (ψ.reindex e).state.toSubnormalized.purifiedBall η Φ.state.toSubnormalized) :
    (SubnormalizedState.ofStateScale ψ.state 1 zero_le_one le_rfl).purifiedBall η
      (SubnormalizedState.ofStateScale (Φ.reindex e.symm).state 1 zero_le_one le_rfl) := by
  have hs (τ : State a) :
      SubnormalizedState.ofStateScale τ 1 zero_le_one le_rfl = τ.toSubnormalized := by
    apply SubnormalizedState.ext
    rw [SubnormalizedState.ofStateScale_matrix, one_smul, State.toSubnormalized_matrix]
  rw [hs, hs, PureVector.reindex_state]
  have h := State.toSubnormalized_purifiedBall_reindex e.symm hη
  rw [PureVector.reindex_state, State.reindex_reindex_symm] at h
  exact h

private theorem apply_retained (ρ : SubnormalizedState (Prod ap r)) (Ψ : PureVector (Prod ap r))
    (hU : 0 < quaternaryStateRetainedMass ρ Ψ.amp) (t : ap) (j : r) :
    (Real.sqrt (quaternaryStateRetainedMass ρ Ψ.amp) : ℂ) *
      (quaternaryRetainedPure ρ Ψ.amp hU).amp (t, j) =
      ∑ z, quaternaryRetainedProjector ρ.marginalA.matrix ρ.marginalA.pos.isHermitian t z *
        Ψ.amp (z, j) := by
  change (Real.sqrt (quaternaryStateRetainedMass ρ Ψ.amp) : ℂ) *
    ((((Real.sqrt (quaternaryStateRetainedMass ρ Ψ.amp))⁻¹ : ℝ) : ℂ) *
      (jointQuaternaryRetainedProjector ρ).mulVec Ψ.amp (t, j)) = _
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hU).ne',
    Complex.ofReal_one, one_mul, jointQuaternaryRetainedProjector]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker,
    Matrix.one_apply]

/-- A pure retained vector in physical order, with simultaneous truncation error
and amplitude identities. The two smoothing radii together cost at most
the inverse square root of the dimension of the transferred register. -/
theorem exists_retainedVector (ψ : PureVector (Prod (Prod a ap) r))
    (hd : 2 ≤ Fintype.card ap) :
    let μ := stateSplittingAPrimeRMarginal ψ.state.toSubnormalized
    let U := 1 - quaternaryDiscardedMass μ.marginalA.matrix μ.marginalA.pos.isHermitian
    0 < U ∧ ∃ φ : PureVector (Prod (Prod a ap) r),
      (SubnormalizedState.ofStateScale ψ.state 1 zero_le_one le_rfl).purifiedBall
        ((Fintype.card ap : ℝ) ^ (-(1 / 2) : ℝ) / 2)
        (SubnormalizedState.ofStateScale φ.state 1 zero_le_one le_rfl) ∧
      ∀ s t l, (Real.sqrt U : ℂ) * φ.amp ((s, t), l) =
        ∑ z, quaternaryRetainedProjector μ.marginalA.matrix μ.marginalA.pos.isHermitian t z *
          ψ.amp ((s, z), l) := by
  intro μ U
  let e := (sourceAssociatedEquiv a ap r).symm
  let Ψ := ψ.reindex e
  let ρ := Ψ.state.toSubnormalized
  have htr : (rankOneMatrix Ψ.amp).trace.re = 1 := Ψ.state.trace_re_eq_one
  have hm : quaternaryStateRetainedMass ρ Ψ.amp = quaternaryNormalizer ρ := by
    have h := sourceTrace_sub_quaternaryRetainedMass ρ Ψ.amp rfl htr rfl
    unfold quaternaryNormalizer
    linarith only [h]
  have hU : 0 < quaternaryStateRetainedMass ρ Ψ.amp :=
    hm.symm ▸ quaternaryNormalizer_pos ρ hd
  have hμ : ρ.marginalA = μ.marginalA := retained_marginal ψ
  have hUm : U = quaternaryStateRetainedMass ρ Ψ.amp := by
    rw [hm]
    exact congrArg (fun τ : SubnormalizedState ap =>
      1 - quaternaryDiscardedMass τ.matrix τ.pos.isHermitian) hμ.symm
  let Φ := quaternaryRetainedPure ρ Ψ.amp hU
  refine ⟨quaternaryNormalizer_pos μ hd, Φ.reindex e.symm, ?_, ?_⟩
  · exact scaled_ball_reindex e ψ Φ (retained_ball Ψ hd hU hm)
  · intro s t l
    have hp := congrArg (fun τ : SubnormalizedState ap =>
      quaternaryRetainedProjector τ.matrix τ.pos.isHermitian) hμ
    rw [hUm, ← hp]
    exact apply_retained ρ Ψ hU t (s, l)

end

end QIT.SplittingReversal
