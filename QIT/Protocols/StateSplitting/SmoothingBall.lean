/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.OneShot.MaxInformation.Basic
public import QIT.Protocols.StateSplitting.SpectralBinning
public import QIT.OneShot.Smooth

/-!
# Admissible smoothing radii for state splitting
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT.SplittingSmoothing

open QIT

universe u v

section Domain

variable {a : Type u} [Fintype a] [DecidableEq a]
variable {b : Type v} [Fintype b] [DecidableEq b]

/-- The zero state lies in the radius-`r` purified ball exactly when `r` is at
least the square root of the trace. -/
theorem zero_mem_purifiedBall_iff (ρ : SubnormalizedState a) (r : ℝ) :
    ρ.purifiedBall r (SubnormalizedState.zero a) ↔
      Real.sqrt ρ.matrix.trace.re ≤ r := by
  rw [SubnormalizedState.purifiedBall_eq, SubnormalizedState.purifiedDistance_zero]

/-- Once the smoothing radius reaches `sqrt (Tr ρ)`, the zero candidate is
admissible and smooth max-information bottoms out. -/
theorem smoothMaxInformationE_eq_bot_of_sqrt_trace_le
    (ρ : SubnormalizedState (Prod a b)) [Nonempty b] {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt ρ.matrix.trace.re ≤ r) :
    ρ.smoothMaxInformationE r hr0 = ⊥ := by
  have hmax : (SubnormalizedState.zero (Prod a b)).maxInformationE = ⊥ :=
    (SubnormalizedState.zero (Prod a b)).maxInformationE_eq_bot_of_matrix_eq_zero rfl
  apply le_antisymm
  · exact sInf_le ⟨SubnormalizedState.zero (Prod a b),
      (zero_mem_purifiedBall_iff ρ r).mpr hr, hmax.symm⟩
  · exact bot_le

/-- Exact real-valued smoothing domain: smooth max-information is not bottom
exactly below the square-root-trace radius. -/
theorem smoothMaxInformationE_ne_bot_iff_sqrt_trace_lt
    (ρ : SubnormalizedState (Prod a b)) [Nonempty b] {r : ℝ} (hr0 : 0 ≤ r) :
    ρ.smoothMaxInformationE r hr0 ≠ ⊥ ↔ r < Real.sqrt ρ.matrix.trace.re := by
  constructor
  · intro h
    by_contra hge
    exact h (smoothMaxInformationE_eq_bot_of_sqrt_trace_le ρ hr0 (le_of_not_gt hge))
  · exact SpectralBinning.smoothMaxInformationE_ne_bot_of_radius_lt_sqrt_trace ρ hr0

/-- Smoothing is antitone in the radius: the infimum over a larger ball is at
most the infimum over a smaller ball. -/
theorem smoothMaxInformationE_antitone_radius
    (ρ : SubnormalizedState (Prod a b)) {r s : ℝ} (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hrs : r ≤ s) :
    ρ.smoothMaxInformationE s hs0 ≤ ρ.smoothMaxInformationE r hr0 := by
  unfold SubnormalizedState.smoothMaxInformationE
  apply sInf_le_sInf
  rintro v ⟨τ, hball, rfl⟩
  exact ⟨τ, SubnormalizedState.purifiedBall_mono hrs hball, rfl⟩

/-- Even without optimizer attainment, every real value strictly above the
smooth max-information is achieved by a concrete ball candidate. -/
theorem exists_purifiedBall_maxInformationReal_le_smooth_add
    (ρ : SubnormalizedState (Prod a b)) [Nonempty a] [Nonempty b]
    {r : ℝ} (hr0 : 0 ≤ r)
    (hbot : ρ.smoothMaxInformationE r hr0 ≠ ⊥) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ : SubnormalizedState (Prod a b),
      ρ.purifiedBall r τ ∧
        τ.maxInformationReal ≤
          SpectralBinning.smoothMaxInformationReal ρ r hr0 + δ := by
  classical
  have hne : (SpectralBinning.smoothInformationRealSet ρ r).Nonempty := by
    refine ⟨ρ.maxInformationReal, ?_⟩
    refine ⟨ρ.maxInformationE, ?_, ?_⟩
    · exact ⟨ρ, ρ.purifiedBall_self_of_nonneg hr0, rfl⟩
    · simp [SubnormalizedState.maxInformationReal]
  have hEq := SpectralBinning.smoothMaxInformationReal_eq_sInf ρ hr0 hbot
  have hlt : sInf (SpectralBinning.smoothInformationRealSet ρ r) <
      SpectralBinning.smoothMaxInformationReal ρ r hr0 + δ := by
    rw [hEq]
    linarith
  obtain ⟨x, hx, hxlt⟩ := exists_lt_of_csInf_lt hne hlt
  rcases hx with ⟨v, ⟨τ, hτball, rfl⟩, rfl⟩
  refine ⟨τ, hτball, ?_⟩
  simpa [SubnormalizedState.maxInformationReal] using hxlt.le

/-- The monotonicity direction of smooth max-information: shrinking the
smoothing radius from `ε'` to `ε'/2` can only increase the value by the
extended-real infimum order.  In particular, a bound proved with
`I_max^{ε'/2}` cannot be rewritten as a bound with `I_max^{ε'}`. -/
theorem smoothMaxInformationE_half_radius_ge
    (ρ : SubnormalizedState (Prod a b)) {ε' : ℝ} (hε' : 0 ≤ ε') :
    ρ.smoothMaxInformationE ε' hε' ≤
      ρ.smoothMaxInformationE (ε' / 2) (show 0 ≤ ε' / 2 by linarith) :=
  smoothMaxInformationE_antitone_radius ρ (show 0 ≤ ε' / 2 by linarith) hε'
    (by linarith)

/-- Real-valued form of the half-radius monotonicity inequality, valid on the
explicit domain `ε' < sqrt (Tr ρ)`. -/
theorem smoothMaxInformationReal_half_radius_ge
    (ρ : SubnormalizedState (Prod a b)) [Nonempty a] [Nonempty b]
    {ε' : ℝ} (hε' : 0 ≤ ε')
    (hdom : ε' < Real.sqrt ρ.matrix.trace.re) :
    SpectralBinning.smoothMaxInformationReal ρ ε' hε' ≤
      SpectralBinning.smoothMaxInformationReal ρ (ε' / 2)
        (show 0 ≤ ε' / 2 by linarith) := by
  have hEr := smoothMaxInformationE_half_radius_ge (ρ := ρ) hε'
  have hbot_r : ρ.smoothMaxInformationE ε' hε' ≠ ⊥ :=
    SpectralBinning.smoothMaxInformationE_ne_bot_of_radius_lt_sqrt_trace ρ hε' hdom
  have hbot_h : ρ.smoothMaxInformationE (ε' / 2) (show 0 ≤ ε' / 2 by linarith) ≠ ⊥ :=
    SpectralBinning.smoothMaxInformationE_ne_bot_of_radius_lt_sqrt_trace ρ
      (show 0 ≤ ε' / 2 by linarith) (by linarith)
  have htop_r : ρ.smoothMaxInformationE ε' hε' ≠ ⊤ :=
    ne_of_lt (SpectralBinning.smoothInformationValueSet_sInf_lt_top ρ hε')
  have htop_h : ρ.smoothMaxInformationE (ε' / 2) (show 0 ≤ ε' / 2 by linarith) ≠ ⊤ :=
    ne_of_lt (SpectralBinning.smoothInformationValueSet_sInf_lt_top ρ
      (show 0 ≤ ε' / 2 by linarith))
  apply EReal.coe_le_coe_iff.mp
  simp only [SpectralBinning.smoothMaxInformationReal]
  rw [EReal.coe_toReal htop_r hbot_r, EReal.coe_toReal htop_h hbot_h]
  exact hEr

end Domain

section Transfer

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- Generic smoothing transfer: if `ρhat` is within `r` of `ρ` and a
trace-nonincreasing CP map is `η`-good on `ρhat`, then applying the same map
to `ρ` is `η + 2 r`-good.  The factor two is the two appearances of the
smoothing distance in the triangle inequality. -/
theorem purifiedDistance_transfer_le
    (ρ ρhat : SubnormalizedState a) (Φ : MatrixMap a a)
    (hΦ : MatrixMap.TraceNonincreasingCP Φ)
    {r η : ℝ}
    (hr : ρ.purifiedDistance ρhat ≤ r)
    (hη : (ρhat.applyTraceNonincreasingCP Φ hΦ).purifiedDistance ρhat ≤ η) :
    (ρ.applyTraceNonincreasingCP Φ hΦ).purifiedDistance ρ ≤ η + 2 * r := by
  let Eρ := ρ.applyTraceNonincreasingCP Φ hΦ
  let Eρhat := ρhat.applyTraceNonincreasingCP Φ hΦ
  have hstep : Eρ.purifiedDistance Eρhat ≤ r :=
    (SubnormalizedState.purifiedDistance_mono_traceNonincreasingCP ρ ρhat Φ hΦ).trans hr
  have htri1 := SubnormalizedState.purifiedDistance_triangle Eρ Eρhat ρ
  have htri2 := SubnormalizedState.purifiedDistance_triangle Eρhat ρhat ρ
  have hr' : ρhat.purifiedDistance ρ ≤ r := by
    rw [SubnormalizedState.purifiedDistance_comm]
    exact hr
  linarith

/-- Using the half-radius candidate (`ε'/2`) preserves a single `ε'` error
term in the smoothing transfer. -/
theorem purifiedDistance_transfer_half_radius_le
    (ρ ρhat : SubnormalizedState a) (Φ : MatrixMap a a)
    (hΦ : MatrixMap.TraceNonincreasingCP Φ)
    {ε' η : ℝ}
    (hr : ρ.purifiedDistance ρhat ≤ ε' / 2)
    (hη : (ρhat.applyTraceNonincreasingCP Φ hΦ).purifiedDistance ρhat ≤ η) :
    (ρ.applyTraceNonincreasingCP Φ hΦ).purifiedDistance ρ ≤ η + ε' := by
  have h := purifiedDistance_transfer_le ρ ρhat Φ hΦ hr hη
  linarith

/-- Composed transfer through an intermediate smoothed candidate and a
truncated state: `η + 2 α + 2 r`. -/
theorem purifiedDistance_two_transfer_le
    (ρ ρhat τ : SubnormalizedState a) (Φ : MatrixMap a a)
    (hΦ : MatrixMap.TraceNonincreasingCP Φ)
    {r α η : ℝ}
    (hr : ρ.purifiedDistance ρhat ≤ r)
    (hα : ρhat.purifiedDistance τ ≤ α)
    (hη : (τ.applyTraceNonincreasingCP Φ hΦ).purifiedDistance τ ≤ η) :
    (ρ.applyTraceNonincreasingCP Φ hΦ).purifiedDistance ρ ≤ η + 2 * α + 2 * r := by
  let E := fun σ : SubnormalizedState a => σ.applyTraceNonincreasingCP Φ hΦ
  have hρτ : ρ.purifiedDistance τ ≤ r + α :=
    (SubnormalizedState.purifiedDistance_triangle ρ ρhat τ).trans
      (add_le_add hr hα)
  have h1 : (E ρ).purifiedDistance (E τ) ≤ r + α :=
    (SubnormalizedState.purifiedDistance_mono_traceNonincreasingCP ρ τ Φ hΦ).trans hρτ
  have hτρ : τ.purifiedDistance ρ ≤ α + r := by
    rw [SubnormalizedState.purifiedDistance_comm]
    exact hρτ.trans_eq (by ring)
  have h2 : (E τ).purifiedDistance ρ ≤ η + α + r := by
    have htri := SubnormalizedState.purifiedDistance_triangle (E τ) τ ρ
    have hsum : (E τ).purifiedDistance τ + τ.purifiedDistance ρ ≤ η + (α + r) :=
      add_le_add hη hτρ
    linarith
  have htri := SubnormalizedState.purifiedDistance_triangle (E ρ) (E τ) ρ
  linarith

end Transfer

end QIT.SplittingSmoothing
