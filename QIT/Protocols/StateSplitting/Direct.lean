/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.Transport
public import QIT.Protocols.StateSplitting.Scaling
public import QIT.Protocols.StateSplitting.Boundary
public import QIT.Protocols.StateSplitting.QuaternaryBinning

/-!
# From normalized splitting circuits to smoothed state splitting

In the one-shot bound of [BertaChristandlRenner2009Qrst, QRST_v18.tex:392-411],
scaling the source after constructing the circuit avoids imposing any positive
retained mass assumption on a subnormalized candidate. This reduction needs circuits
only for normalized inputs. It keeps the fixed-reference and unrestricted balls distinct.
-/

@[expose] public section

namespace QIT.SplittingLocalProtocol

open CorePackaging SubnormalizedState SpectralBinning SpectralBinning.Quaternary
open SplittingFixedReference SplittingSmoothing

noncomputable section

variable {a ap r : Type} [Fintype a] [DecidableEq a] [Nonempty a]
variable [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]

/-- Running a normalized splitting circuit at a smaller weight contracts the error. -/
theorem canSplit_weight {ψ : PureVector (Prod (Prod a ap) r)} {t η cost : ℝ}
    {d : WithTop ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (h : CanSplit ψ 1 η cost d) : CanSplit ψ t η cost d := by
  obtain ⟨k, hk, hc⟩ := h
  refine ⟨k, ?_, hc⟩
  cases hk with
  | intro P he ha =>
    let Q := changeSource P ψ ht ht'
    let W : MatrixMap (Prod (Prod a ap) r) (Prod (Prod a ap) r) := weightMap t
    have hW : MatrixMap.TraceNonincreasingCP W := weightMap_traceNonincreasingCP ht ht'
    have hsrc : Q.sourceState = P.sourceState.applyTraceNonincreasingCP W hW := by
      apply SubnormalizedState.ext
      rw [sourceState_eq, applyTraceNonincreasingCP_matrix, sourceState_eq,
        ofStateScale_matrix, ofStateScale_matrix, one_smul, weightMap_apply t ht,
        real_smul_matrix_eq_ofReal_smul]
    have hout : Q.outputState = P.outputState.applyTraceNonincreasingCP W hW := by
      apply SubnormalizedState.ext
      rw [outputState_eq_apply_aliceInducedMap Q, outputState_eq_apply_aliceInducedMap P]
      simp only [applyTraceNonincreasingCP_matrix, hsrc]
      unfold W
      rw [weightMap_apply t ht, weightMap_apply t ht, map_smul]
      rfl
    refine .intro Q (le_trans ?_ he) ha
    change Q.outputState.purifiedDistance Q.sourceState ≤ _
    rw [hout, hsrc]
    exact purifiedDistance_mono_traceNonincreasingCP _ _ _ _

omit [Nonempty a] in
/-- The factor in the first marginal of max-information scales with the source. -/
theorem splittingMarginal_maxInformation_weight (ψ : PureVector (Prod (Prod a ap) r))
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (stateSplittingAPrimeRMarginal (ofStateScale ψ.state t ht.le ht')).maxInformationReal =
      (stateSplittingAPrimeRMarginal ψ.state.toSubnormalized).maxInformationReal := by
  let μ := stateSplittingAPrimeRMarginal ψ.state.toSubnormalized
  have h := scale_trace_bound_of_le_one μ ht.le ht'
  have e : stateSplittingAPrimeRMarginal (ofStateScale ψ.state t ht.le ht') =
      μ.scale t ht.le h := by
    apply SubnormalizedState.ext
    rw [scale_matrix]
    unfold μ stateSplittingAPrimeRMarginal
    rw [applyTraceNonincreasingCP_matrix, applyTraceNonincreasingCP_matrix,
      ofStateScale_matrix, real_smul_matrix_eq_ofReal_smul, map_smul]
    rfl
  rw [e, scale_maxInformationReal μ t ht h]

/-- The finite, unsmoothed circuit obligation at unit trace. The length of the
cyclic resource is specified before the input. -/
def NormalizedSplitting (a ap r : Type) [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r] : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ (m : ℕ) (φ : PureVector (Prod (Prod a ap) r)),
    CanSplit φ 1
      (ε + (cyclicShiftEmbezzlingResource m).accuracy * log2 (Fintype.card ap : ℝ) +
        (Fintype.card ap : ℝ) ^ (-(1 / 2) : ℝ))
      ((stateSplittingAPrimeRMarginal φ.state.toSubnormalized).maxInformationReal / 2 +
        2 * log2 (1 / ε) + 4 + log2 (log2 (Fintype.card ap : ℝ)))
      (cyclicShiftEmbezzlingResource m).accuracy

/-- Absorb the resource term when an arbitrarily accurate finite resource is
available. For each positive cost slack we reduce the unsmoothed tolerance and
choose a finite resource of strictly positive accuracy. A least wire cardinality
removes the cost slack while retaining the given upper bound on accuracy. -/
theorem canSplit_absorb_accuracy {ψ : PureVector (Prod (Prod a ap) r)}
    {t ε δ η tail L c k : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hL : 0 < L)
    (h : ∀ e : ℝ, 0 < e → e ≤ ε → ∀ d : ℝ, 0 < d →
      CanSplit ψ t (e + η + d * L + tail) (c + 2 * log2 (1 / e) + k + log2 L) d) :
    CanSplit ψ t (ε + η + tail) (c + 2 * log2 (1 / ε) + k + log2 L) δ := by
  apply canSplit_of_forall_pos
  intro s hs
  let u := (2 : ℝ) ^ (s / 2)
  have hu : 1 < u := Real.one_lt_rpow one_lt_two (half_pos hs)
  let e := ε / u
  have he : 0 < e := div_pos hε (zero_lt_one.trans hu)
  have he' : e < ε := div_lt_self hε hu
  let d := min δ ((ε - e) / L)
  have hd : 0 < d := lt_min hδ (div_pos (sub_pos.mpr he') hL)
  have hdL : d * L ≤ ε - e := (le_div_iff₀ hL).mp (min_le_right _ _)
  obtain ⟨m, hw, hc⟩ := h e he he'.le d hd
  refine ⟨m, ?_, ?_⟩
  · cases hw with
    | intro P hp ha =>
      exact .intro P (hp.trans (by linarith only [hdL]))
        (ha.trans (WithTop.coe_le_coe.mpr (min_le_left _ _)))
  · have hlog : log2 (1 / e) = s / 2 + log2 (1 / ε) := by
      rw [show 1 / e = u * (1 / ε) by simp [e, div_eq_mul_inv, mul_comm],
        log2_mul (zero_lt_one.trans hu).ne' (one_div_pos.mpr hε).ne', log2_two_rpow]
    rw [hlog] at hc
    linarith only [hc]

variable {ε δ ρ : ℝ}

/-- Select an actual resource length and handle arbitrarily small positive trace. -/
theorem family_of_normalized (hd : 2 ≤ Fintype.card ap) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hδ : 0 < δ) (hn : NormalizedSplitting a ap r) :
    SplittingFamily a ap r
      (ε + δ * log2 (Fintype.card ap : ℝ) + (Fintype.card ap : ℝ) ^ (-(1 / 2) : ℝ))
      (2 * log2 (1 / ε) + 4 + log2 (log2 (Fintype.card ap : ℝ))) δ := by
  obtain ⟨m, hm⟩ := exists_cyclicShift_accuracy_le δ hδ
  intro φ w hw hw'
  rw [splittingMarginal_maxInformation_weight φ hw hw', ← add_assoc, ← add_assoc]
  apply canSplit_weight hw.le hw'
  obtain ⟨k, hk, hc⟩ := hn ε hε hε' m φ
  refine ⟨k, ?_, hc⟩
  cases hk with
  | intro P he ha =>
    have hlog := zero_le_one.trans (one_le_log2_of_two_le hd)
    exact .intro P (he.trans (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm hlog)) le_rfl))
      (ha.trans (WithTop.coe_le_coe.mpr hm))

variable (ψ : PureVector (Prod (Prod a ap) r)) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
variable (hd : 2 ≤ Fintype.card ap) (hε : 0 < ε) (hε' : ε ≤ 1) (hδ : 0 < δ)
variable (hρ : 0 ≤ ρ) (hdom : ρ < Real.sqrt
  (stateSplittingAPrimeRMarginal (ofStateScale ψ.state t ht ht')).matrix.trace.re)
variable (hn : NormalizedSplitting (ACPlusReference ap r a) ap r)

include hd hε hε' hδ hρ hdom hn in
/-- Fixed reference marginal, one smoothing radius and the original kept register. -/
theorem fixedReference_of_normalized :
    CanSplit ψ t (ε + ρ + δ * log2 (Fintype.card ap : ℝ) +
      (Fintype.card ap : ℝ) ^ (-(1 / 2) : ℝ))
      (fixedRSmoothMaxInformationReal (stateSplittingAPrimeRMarginal
        (ofStateScale ψ.state t ht ht')) ρ / 2 + 2 * log2 (1 / ε) + 4 +
          log2 (log2 (Fintype.card ap : ℝ))) δ := by
  apply canSplit_of_padded
  convert canSplit_fixedReference_of_family ψ t ht ht' hρ hdom
    (family_of_normalized hd hε hε' hδ hn) using 1 <;> ring

include hd hε hε' hδ hρ hdom hn in
/-- Unrestricted smooth max-information, two radii and the original kept register. -/
theorem smooth_of_normalized [Nonempty ap] [Nonempty r] :
    CanSplit ψ t (ε + 2 * ρ + δ * log2 (Fintype.card ap : ℝ) +
      (Fintype.card ap : ℝ) ^ (-(1 / 2) : ℝ))
      (smoothMaxInformationReal (stateSplittingAPrimeRMarginal
        (ofStateScale ψ.state t ht ht')) ρ hρ / 2 + 2 * log2 (1 / ε) + 4 +
          log2 (log2 (Fintype.card ap : ℝ))) δ := by
  apply canSplit_of_padded
  convert canSplit_smooth_of_family ψ t ht ht' hρ hdom
    (family_of_normalized hd hε hε' hδ hn) using 1 <;> ring

include hd hε hε' hδ hρ hdom hn in
/-- The unrestricted smoothing bound with the extraction error absorbed into ε. -/
theorem smooth_of_normalized_absorb [Nonempty ap] [Nonempty r] :
    CanSplit ψ t (ε + 2 * ρ + (Fintype.card ap : ℝ) ^ (-(1 / 2) : ℝ))
      (smoothMaxInformationReal (stateSplittingAPrimeRMarginal
        (ofStateScale ψ.state t ht ht')) ρ hρ / 2 + 2 * log2 (1 / ε) + 4 +
          log2 (log2 (Fintype.card ap : ℝ))) δ := by
  apply canSplit_absorb_accuracy hε hδ (zero_lt_one.trans_le (one_le_log2_of_two_le hd))
  intro e he he' d hd'
  exact smooth_of_normalized ψ t ht ht' hd he (he'.trans hε') hd' hρ hdom hn

end

end QIT.SplittingLocalProtocol
