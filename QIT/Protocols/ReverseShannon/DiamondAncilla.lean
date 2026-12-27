/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Channels.DiamondNorm
public import QIT.Symmetry.DeFinetti.RennerProjectors
public import QIT.States.Purification.ReferenceIsometry
public import QIT.States.TraceNorm.Variational
public import QIT.States.TraceNorm.PositivePart

/-!
# The diamond norm dominates every finite-ancilla comparison

The diamond trace distance is defined as a supremum over input states on
`Prod a a`, i.e. with the reference system chosen to be a copy of the input.
This module proves the ancilla bridge in the other direction: for an
arbitrary finite reference system `r` and any input state `ω` on
`Prod a r`, the normalized trace distance between the outputs of
`Φ ⊗ id_r` and `Ψ ⊗ id_r` on `ω` is bounded by the diamond trace distance.
Hence the reference system in the diamond norm may be taken as large as the
input without loss, and every finite-ancilla operational score is controlled
by the source-shaped diamond value.

The proof spectrally decomposes `ω` into pure eigenvector states, pads each
reference with a copy of `a` via the right-summand reference isometry
`ReferenceIsometry.sumInr` (an exact trace-norm isometry), applies the
pure-state CKR reduction to pass to the canonical purification of the input
marginal, and finishes with the defining supremum.  An unhalved
`diamondNorm` bound and an effect-score bound with the `1 / 2` convention
are derived as corollaries.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section

namespace Channel

variable {a : Type u} {b : Type v} {r : Type w}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
variable [Fintype r] [DecidableEq r]

omit [Nonempty a] in
/-- The normalized trace distance between two output-reference states is at
most one. -/
private theorem normalizedTraceDistance_le_one (ρ σ : State (Prod b a)) :
    ρ.normalizedTraceDistance σ ≤ 1 := by
  have hρ : traceNorm ρ.matrix = 1 := by
    rw [traceNorm_posSemidef_eq_trace_re _ ρ.pos, ρ.trace_re_eq_one]
  have hσ : traceNorm σ.matrix = 1 := by
    rw [traceNorm_posSemidef_eq_trace_re _ σ.pos, σ.trace_re_eq_one]
  have hsub : traceNorm (ρ.matrix - σ.matrix) ≤ 2 := by
    calc traceNorm (ρ.matrix - σ.matrix)
        ≤ traceNorm ρ.matrix + traceNorm (-σ.matrix) := by
          rw [sub_eq_add_neg]
          exact traceNorm_add_le _ _
      _ = 2 := by rw [traceNorm_neg, hρ, hσ]; norm_num
  calc ρ.normalizedTraceDistance σ
      = (1 / 2 : ℝ) * traceNorm (ρ.matrix - σ.matrix) := rfl
    _ ≤ (1 / 2 : ℝ) * 2 := mul_le_mul_of_nonneg_left hsub (by norm_num)
    _ = 1 := by norm_num

omit [Nonempty a] in
/-- The input-reference family defining the diamond trace distance is bounded
above by one. -/
private theorem diamondTraceDistance_rangeBddAbove (Φ Ψ : Channel a b) :
    BddAbove (Set.range fun ω : State (Prod a a) =>
      ((Φ.prod (Channel.idChannel a)).applyState ω).normalizedTraceDistance
        ((Ψ.prod (Channel.idChannel a)).applyState ω)) :=
  ⟨1, by
    rintro _ ⟨ω, rfl⟩
    exact normalizedTraceDistance_le_one
      ((Φ.prod (Channel.idChannel a)).applyState ω)
      ((Ψ.prod (Channel.idChannel a)).applyState ω)⟩

/-- Pure-state ancilla bound: the normalized channel-difference action on a
pure input-reference state is at most the diamond trace distance.  The
reference is padded to `Sum a r`, where the CKR reduction replaces the state
by the canonical purification of its input marginal; the padding is trace-norm
exact, and the input marginal is unchanged. -/
private theorem ancillaNormalizedTraceAction_pure_state_le_diamondTraceDistance
    (Φ Ψ : Channel a b) (Ω : PureVector (Prod a r)) :
    MatrixMap.ancillaNormalizedTraceAction (MatrixMap.channelDifference Φ Ψ) Ω.state ≤
      Channel.diamondTraceDistance Φ Ψ := by
  have hcard : Fintype.card a ≤ Fintype.card (Sum a r) := by
    rw [Fintype.card_sum]
    exact Nat.le_add_right _ _
  have hexact :
      MatrixMap.ancillaNormalizedTraceAction (MatrixMap.channelDifference Φ Ψ)
          ((ReferenceIsometry.sumInr a r).applyPureVectorRight Ω).state =
        MatrixMap.ancillaNormalizedTraceAction (MatrixMap.channelDifference Φ Ψ) Ω.state := by
    show (1 / 2 : ℝ) * traceNorm (MatrixMap.kron (MatrixMap.channelDifference Φ Ψ)
          (Channel.idChannel (Sum a r)).map
          ((ReferenceIsometry.sumInr a r).applyPureVectorRight Ω).state.matrix) =
        (1 / 2 : ℝ) * traceNorm (MatrixMap.kron (MatrixMap.channelDifference Φ Ψ)
          (Channel.idChannel r).map Ω.state.matrix)
    rw [MatrixMap.channelDifference_kron_id_apply_applyPureVectorRight]
    rw [ReferenceIsometry.traceNorm_applyMatrixRight_sumInr]
  have hckr := PureVector.channelDifference_normalizedAction_le_canonicalOfMarginalA_of_card_le
    Φ Ψ ((ReferenceIsometry.sumInr a r).applyPureVectorRight Ω) hcard
  rw [ReferenceIsometry.marginalA_applyPureVectorRight] at hckr
  have hmem :
      MatrixMap.ancillaNormalizedTraceAction (MatrixMap.channelDifference Φ Ψ)
          ((Ω.state.marginalA.canonicalPurification.reindex (Equiv.prodComm a a)).state) ≤
        Channel.diamondTraceDistance Φ Ψ := by
    rw [← ancillaChannelTraceDistance_eq_channelDifferenceAction]
    exact le_csSup (diamondTraceDistance_rangeBddAbove Φ Ψ) ⟨_, rfl⟩
  calc MatrixMap.ancillaNormalizedTraceAction (MatrixMap.channelDifference Φ Ψ) Ω.state
      = MatrixMap.ancillaNormalizedTraceAction (MatrixMap.channelDifference Φ Ψ)
          ((ReferenceIsometry.sumInr a r).applyPureVectorRight Ω).state := hexact.symm
    _ ≤ MatrixMap.ancillaNormalizedTraceAction (MatrixMap.channelDifference Φ Ψ)
          ((Ω.state.marginalA.canonicalPurification.reindex (Equiv.prodComm a a)).state) := hckr
    _ ≤ Channel.diamondTraceDistance Φ Ψ := hmem

/-- The ancilla bridge: the diamond trace distance, defined with the
reference equal to a copy of the input, bounds the normalized trace distance
of the outputs for an arbitrary finite reference system `r`. -/
theorem normalizedTraceDistance_applyState_prod_id_le_diamondTraceDistance
    (Φ Ψ : Channel a b) (ω : State (Prod a r)) :
    ((Φ.prod (Channel.idChannel r)).applyState ω).normalizedTraceDistance
      ((Ψ.prod (Channel.idChannel r)).applyState ω) ≤
      Channel.diamondTraceDistance Φ Ψ := by
  rw [ancillaChannelTraceDistance_eq_channelDifferenceAction]
  have hspec :
      (MatrixMap.kron (MatrixMap.channelDifference Φ Ψ) (Channel.idChannel r).map) ω.matrix =
        ∑ i : Prod a r, ((ω.pos.isHermitian.eigenvalues i : ℝ) : ℂ) •
          ((MatrixMap.kron (MatrixMap.channelDifference Φ Ψ) (Channel.idChannel r).map)
            ((ω.spectralPureVector i).state.matrix)) := by
    conv_lhs => rw [State.matrix_eq_sum_spectralPureVector ω]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hnn : ∀ i : Prod a r, 0 ≤ ω.pos.isHermitian.eigenvalues i :=
    fun i => ω.pos.eigenvalues_nonneg i
  have hsumEig : ∑ i : Prod a r, ω.pos.isHermitian.eigenvalues i = 1 :=
    State.sum_eigenvalues_eq_one ω
  have htri :
      traceNorm ((MatrixMap.kron (MatrixMap.channelDifference Φ Ψ)
          (Channel.idChannel r).map) ω.matrix) ≤
        ∑ i : Prod a r, ω.pos.isHermitian.eigenvalues i *
          traceNorm ((MatrixMap.kron (MatrixMap.channelDifference Φ Ψ)
            (Channel.idChannel r).map) ((ω.spectralPureVector i).state.matrix)) := by
    rw [hspec]
    calc traceNorm (∑ i : Prod a r, ((ω.pos.isHermitian.eigenvalues i : ℝ) : ℂ) •
            ((MatrixMap.kron (MatrixMap.channelDifference Φ Ψ) (Channel.idChannel r).map)
              ((ω.spectralPureVector i).state.matrix)))
        ≤ ∑ i : Prod a r, traceNorm (((ω.pos.isHermitian.eigenvalues i : ℝ) : ℂ) •
            ((MatrixMap.kron (MatrixMap.channelDifference Φ Ψ) (Channel.idChannel r).map)
              ((ω.spectralPureVector i).state.matrix))) :=
          traceNorm_sum_le_sum_traceNorm Finset.univ _
      _ ≤ ∑ i : Prod a r, ω.pos.isHermitian.eigenvalues i *
            traceNorm ((MatrixMap.kron (MatrixMap.channelDifference Φ Ψ)
              (Channel.idChannel r).map) ((ω.spectralPureVector i).state.matrix)) :=
          Finset.sum_le_sum fun i _ => traceNorm_real_smul_le (hnn i) _
  calc MatrixMap.ancillaNormalizedTraceAction (MatrixMap.channelDifference Φ Ψ) ω
      = (1 / 2 : ℝ) * traceNorm ((MatrixMap.kron (MatrixMap.channelDifference Φ Ψ)
          (Channel.idChannel r).map) ω.matrix) := rfl
    _ ≤ (1 / 2 : ℝ) * ∑ i : Prod a r, ω.pos.isHermitian.eigenvalues i *
          traceNorm ((MatrixMap.kron (MatrixMap.channelDifference Φ Ψ)
            (Channel.idChannel r).map) ((ω.spectralPureVector i).state.matrix)) :=
        mul_le_mul_of_nonneg_left htri (by norm_num)
    _ = ∑ i : Prod a r, ω.pos.isHermitian.eigenvalues i *
          ((1 / 2 : ℝ) * traceNorm ((MatrixMap.kron (MatrixMap.channelDifference Φ Ψ)
            (Channel.idChannel r).map) ((ω.spectralPureVector i).state.matrix))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i : Prod a r, ω.pos.isHermitian.eigenvalues i *
          Channel.diamondTraceDistance Φ Ψ := by
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left
            (ancillaNormalizedTraceAction_pure_state_le_diamondTraceDistance Φ Ψ
              (ω.spectralPureVector i))
            (hnn i)
    _ = (∑ i : Prod a r, ω.pos.isHermitian.eigenvalues i) *
          Channel.diamondTraceDistance Φ Ψ :=
        (Finset.sum_mul _ _ _).symm
    _ = Channel.diamondTraceDistance Φ Ψ := by rw [hsumEig, one_mul]

/-- Unhalved form of the ancilla bridge: the trace-norm distance of the
outputs for an arbitrary finite reference is bounded by the unhalved
diamond value. -/
theorem traceNormDistance_matrix_prod_id_le_diamondNorm
    (Φ Ψ : Channel a b) (ω : State (Prod a r)) :
    traceNormDistance
      ((Φ.prod (Channel.idChannel r)).applyState ω).matrix
      ((Ψ.prod (Channel.idChannel r)).applyState ω).matrix ≤
      Channel.diamondNorm Φ Ψ := by
  have h1 := normalizedTraceDistance_applyState_prod_id_le_diamondTraceDistance Φ Ψ ω
  have h2 : traceNormDistance
        ((Φ.prod (Channel.idChannel r)).applyState ω).matrix
        ((Ψ.prod (Channel.idChannel r)).applyState ω).matrix =
      2 * (((Φ.prod (Channel.idChannel r)).applyState ω).normalizedTraceDistance
        ((Ψ.prod (Channel.idChannel r)).applyState ω)) := by
    rw [State.normalizedTraceDistance_eq_matrix, normalizedTraceDistance_eq]
    ring
  rw [diamondNorm_eq_two_mul_diamondTraceDistance, h2]
  exact mul_le_mul_of_nonneg_left h1 zero_le_two

/-- Effect-score form of the ancilla bridge: for any effect `F` on the
output-reference system, the real-part score gap between the two
ancilla-extended channels on one input state is at most half the unhalved
diamond value. -/
theorem abs_trace_re_mul_effect_sub_le_half_diamondNorm
    (Φ Ψ : Channel a b) (ω : State (Prod a r))
    {F : CMatrix (Prod b r)} (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    |(((Φ.prod (Channel.idChannel r)).map ω.matrix) * F).trace.re -
      (((Ψ.prod (Channel.idChannel r)).map ω.matrix) * F).trace.re| ≤
      Channel.diamondNorm Φ Ψ / 2 := by
  show |((((Φ.prod (Channel.idChannel r)).applyState ω).matrix) * F).trace.re -
      ((((Ψ.prod (Channel.idChannel r)).applyState ω).matrix) * F).trace.re| ≤
      Channel.diamondNorm Φ Ψ / 2
  set ρΦ : State (Prod b r) := (Φ.prod (Channel.idChannel r)).applyState ω with hρΦ
  set ρΨ : State (Prod b r) := (Ψ.prod (Channel.idChannel r)).applyState ω with hρΨ
  set H : CMatrix (Prod b r) := ρΦ.matrix - ρΨ.matrix with hHdef
  have hFpos : F.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hF0
  have h1Fpos : (1 : CMatrix (Prod b r)) - F |>.PosSemidef := Matrix.le_iff.mp hF1
  have h1Fle : (1 : CMatrix (Prod b r)) - F ≤ 1 := by
    rw [Matrix.le_iff, sub_sub_cancel]
    exact hFpos
  have hHherm : H.IsHermitian := by
    rw [hHdef]
    exact ρΦ.pos.isHermitian.sub ρΨ.pos.isHermitian
  have htr : H.trace = 0 := by
    rw [hHdef, Matrix.trace_sub, ρΦ.trace_eq_one, ρΨ.trace_eq_one, sub_self]
  have hfwd : (H * F).trace.re ≤ (H⁺).trace.re :=
    hermitian_trace_mul_effect_le_posPart_trace H F hHherm hFpos hF1
  have hbwd : (H * (1 - F)).trace.re ≤ (H⁺).trace.re :=
    hermitian_trace_mul_effect_le_posPart_trace H (1 - F) hHherm h1Fpos h1Fle
  have hdecomp : (H * F).trace.re + (H * (1 - F)).trace.re = 0 := by
    have h1 : H * F + H * (1 - F) = H := by
      rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    have h2 : (H * F + H * (1 - F)).trace = 0 := by rw [h1, htr]
    rw [Matrix.trace_add] at h2
    have h3 := congrArg Complex.re h2
    simp only [Complex.add_re, Complex.zero_re] at h3
    exact h3
  have habs : |(H * F).trace.re| ≤ (H⁺).trace.re := abs_le.mpr ⟨by linarith, hfwd⟩
  have hlink : ((ρΦ.matrix * F).trace).re - ((ρΨ.matrix * F).trace).re =
      (H * F).trace.re := by
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.sub_mul, ← hHdef]
  calc |((ρΦ.matrix * F).trace).re - ((ρΨ.matrix * F).trace).re|
      = |(H * F).trace.re| := by rw [hlink]
    _ ≤ (H⁺).trace.re := habs
    _ = ρΦ.normalizedTraceDistance ρΨ :=
        (State.normalizedTraceDistance_eq_posPart_trace ρΦ ρΨ).symm
    _ ≤ Channel.diamondTraceDistance Φ Ψ :=
        normalizedTraceDistance_applyState_prod_id_le_diamondTraceDistance Φ Ψ ω
    _ = Channel.diamondNorm Φ Ψ / 2 := by
        rw [diamondNorm_eq_two_mul_diamondTraceDistance]
        ring

end Channel

end

end QIT
