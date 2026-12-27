/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.PurificationLift
public import QIT.Protocols.StateSplitting.LocalTransfer

/-!
# Smoothing with a fixed reference marginal
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT.SplittingFixedReference

open QIT
open QIT.SubnormalizedState
open QIT.SpectralBinning

universe u v w

noncomputable section

variable {A : Type u} {A' : Type v} {R : Type w}
variable [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
variable [Fintype R] [DecidableEq R]

/-! ## Restricted smoothing infimum -/

/-- The purified ball around `μ` restricted to candidates with the same
reference (`R`) marginal. -/
def fixedRMarginalBall (μ : SubnormalizedState (Prod A' R)) (radius : ℝ)
    (τ : SubnormalizedState (Prod A' R)) : Prop :=
  μ.purifiedBall radius τ ∧ τ.marginalB = μ.marginalB

/-- Extended-real smooth max-information infimum over the fixed-R-marginal ball. -/
def fixedRSmoothMaxInformationE (μ : SubnormalizedState (Prod A' R)) (radius : ℝ) :
    EReal :=
  sInf {v | ∃ τ : SubnormalizedState (Prod A' R),
    fixedRMarginalBall μ radius τ ∧ v = τ.maxInformationE}

/-- Real-valued restricted smooth max-information infimum. -/
def fixedRSmoothMaxInformationReal (μ : SubnormalizedState (Prod A' R)) (radius : ℝ) :
    ℝ :=
  sInf {x : ℝ | ∃ τ : SubnormalizedState (Prod A' R),
    fixedRMarginalBall μ radius τ ∧ x = τ.maxInformationReal}

/-- The full smooth value set contains the fixed-R-marginal value set, so the
full smooth max-information is at most the restricted one. -/
theorem smoothMaxInformationE_le_fixedRSmoothMaxInformationE
    (μ : SubnormalizedState (Prod A' R)) (radius : ℝ) (hradius0 : 0 ≤ radius) :
    μ.smoothMaxInformationE radius hradius0 ≤ fixedRSmoothMaxInformationE μ radius := by
  apply sInf_le_sInf
  rintro v ⟨τ, hτ, rfl⟩
  exact ⟨τ, hτ.1, rfl⟩

/-- The fixed-R-marginal real infimum is nonempty (the center is feasible). -/
theorem fixedRSmoothMaxInformationReal_set_nonempty
    (μ : SubnormalizedState (Prod A' R)) {radius : ℝ} (hradius0 : 0 ≤ radius) :
    {x : ℝ | ∃ τ : SubnormalizedState (Prod A' R),
      fixedRMarginalBall μ radius τ ∧ x = τ.maxInformationReal}.Nonempty :=
  ⟨μ.maxInformationReal, μ, ⟨μ.purifiedBall_self_of_nonneg hradius0, rfl⟩, rfl⟩

/-- Every real value above the restricted infimum is achieved by a concrete
fixed-R-marginal ball candidate. -/
theorem exists_fixedRMarginal_candidate_le_add
    (μ : SubnormalizedState (Prod A' R)) {radius : ℝ} (hradius0 : 0 ≤ radius)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ : SubnormalizedState (Prod A' R),
      fixedRMarginalBall μ radius τ ∧
      τ.maxInformationReal ≤ fixedRSmoothMaxInformationReal μ radius + δ := by
  classical
  let S : Set ℝ := {x : ℝ | ∃ τ : SubnormalizedState (Prod A' R),
    fixedRMarginalBall μ radius τ ∧ x = τ.maxInformationReal}
  have hne : S.Nonempty := fixedRSmoothMaxInformationReal_set_nonempty μ hradius0
  have hlt : sInf S < fixedRSmoothMaxInformationReal μ radius + δ := by
    dsimp [fixedRSmoothMaxInformationReal]
    linarith
  obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt hne hlt
  rcases hxS with ⟨τ, hτball, rfl⟩
  exact ⟨τ, hτball, hxlt.le⟩

/-! ## Linear marginals of `ofStateScale` -/

/-- Scaling commutes with the first marginal. -/
theorem ofStateScale_marginalA
    {a : Type*} {b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (ofStateScale ρ t ht0 ht1).marginalA =
      ofStateScale ρ.marginalA t ht0 ht1 := by
  apply SubnormalizedState.ext
  ext x z
  simp [SubnormalizedState.marginalA_matrix,
    ofStateScale_matrix, State.marginalA, partialTraceB, Complex.real_smul,
    Finset.mul_sum]

/-- Scaling commutes with the second marginal. -/
theorem ofStateScale_marginalB
    {a : Type*} {b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (ofStateScale ρ t ht0 ht1).marginalB =
      ofStateScale ρ.marginalB t ht0 ht1 := by
  apply SubnormalizedState.ext
  ext x z
  simp [SubnormalizedState.marginalB_matrix,
    ofStateScale_matrix, State.marginalB, partialTraceA, Complex.real_smul,
    Finset.mul_sum]

/-! ## Reference marginal collapses through the QRST A'R marginal -/

/-- Tracing `A'` out of the `A'R` marginal equals tracing both `A` and `A'`
out of the original tripartite source. -/
theorem stateSplittingAPrimeRMarginal_marginalB
    (ρ : SubnormalizedState (Prod (Prod A A') R)) :
    (stateSplittingAPrimeRMarginal ρ).marginalB = ρ.marginalB := by
  apply SubnormalizedState.ext
  ext r s
  rw [SubnormalizedState.marginalB_matrix, SubnormalizedState.marginalB_matrix]
  simp only [partialTraceA, stateSplittingAPrimeRMarginal_matrix_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- The padded original pure source has the same `A'R` marginal as the
original scaled source. -/
theorem stateSplittingAPrimeRMarginal_qrstPaddedOriginalPure
    (ψ : PureVector (Prod (Prod A A') R)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    stateSplittingAPrimeRMarginal
        (ofStateScale (QIT.SplittingSmoothing.qrstPaddedOriginalPure ψ).state t ht0 ht1) =
      stateSplittingAPrimeRMarginal (ofStateScale ψ.state t ht0 ht1) := by
  classical
  let ψin : PureVector (Prod (Prod A' R) A) :=
    ψ.reindex (QIT.SplittingSmoothing.qrstAssemblyInputEquiv A A' R)
  let Aplus := ACPlusReference A' R A
  let padded : PureVector (Prod (Prod A' R) Aplus) :=
    (ReferenceIsometry.sumInr (ABHat A' R) A).applyPureVectorRight ψin
  have hpadded : QIT.SplittingSmoothing.qrstPaddedOriginalPure ψ =
      padded.reindex (QIT.SplittingSmoothing.qrstAssemblyOutputEquiv A' R Aplus) := rfl
  have hreindex :=
    QIT.SplittingSmoothing.qrstAPrimeRMarginal_reindex_output (A' := A') (R := R)
      (Aplus := Aplus) padded t ht0 ht1
  rw [hpadded, hreindex]
  have hmA : (ofStateScale padded.state t ht0 ht1).marginalA =
      ofStateScale padded.state.marginalA t ht0 ht1 :=
    ofStateScale_marginalA padded.state t ht0 ht1
  rw [hmA]
  have hpadMarg : padded.state.marginalA = ψin.state.marginalA := by
    simpa [padded] using
      (ReferenceIsometry.sumInr (ABHat A' R) A).marginalA_applyPureVectorRight ψin
  have hψinMarg : ψin.state.marginalA = ψin.state.marginalAB := rfl
  rw [hpadMarg, hψinMarg]
  change abMarginalFromScaledTripartitePure (a := A') (b := R) (c := A)
      (ψ.reindex (QIT.SplittingSmoothing.qrstAssemblyInputEquiv A A' R)) t ht0 ht1 =
    stateSplittingAPrimeRMarginal (ofStateScale ψ.state t ht0 ht1)
  exact QIT.SplittingSmoothing.qrstScaledAPrimeRMarginal_reindex
    (A := A) (A' := A') (R := R) ψ t ht0 ht1

/-- Taking traces through a fixed reference marginal preserves the total
trace. -/
lemma trace_re_of_marginalB_eq
    {τ μ : SubnormalizedState (Prod A' R)} (hR : τ.marginalB = μ.marginalB) :
    τ.matrix.trace.re = μ.matrix.trace.re := by
  have h := congrArg (fun σ : SubnormalizedState R => σ.matrix.trace.re) hR
  simpa [SubnormalizedState.marginalB_matrix, partialTraceA_trace] using h

/-- The padded original pure source has the same reference marginal as the
original scaled source. -/
theorem qrstPaddedOriginalPure_marginalB
    (ψ : PureVector (Prod (Prod A A') R)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (ofStateScale (QIT.SplittingSmoothing.qrstPaddedOriginalPure ψ).state t ht0 ht1).marginalB =
      (ofStateScale ψ.state t ht0 ht1).marginalB := by
  have hρ := stateSplittingAPrimeRMarginal_qrstPaddedOriginalPure ψ t ht0 ht1
  have h0 := stateSplittingAPrimeRMarginal_marginalB
    (ofStateScale (QIT.SplittingSmoothing.qrstPaddedOriginalPure ψ).state t ht0 ht1)
  have h1 := stateSplittingAPrimeRMarginal_marginalB
    (ofStateScale ψ.state t ht0 ht1)
  rw [← h0, ← h1, hρ]

/-- Equal scaled reference marginals at equal positive weights imply equal
normalized reference marginals. -/
lemma marginalB_eq_of_ofStateScale_eq
    {X : Type u} {r : Type v} [Fintype X] [DecidableEq X]
    [Fintype r] [DecidableEq r]
    (φ ψ : PureVector (Prod X r))
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (htpos : 0 < a) (hab : a = b)
    (h : (ofStateScale φ.state a ha0 ha1).marginalB =
      (ofStateScale ψ.state b hb0 hb1).marginalB) :
    φ.state.marginalB = ψ.state.marginalB := by
  subst b
  apply State.ext
  have hm := congrArg SubnormalizedState.matrix h
  rw [ofStateScale_marginalB, ofStateScale_marginalB] at hm
  rw [SubnormalizedState.ofStateScale_matrix,
    SubnormalizedState.ofStateScale_matrix] at hm
  ext i j
  have hentry := congrFun (congrFun hm i) j
  simp only [Matrix.smul_apply, Complex.real_smul] at hentry
  have htne : (a : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt htpos)
  exact mul_left_cancel₀ htne hentry

/-- The fixed-R-marginal candidate lift.  A candidate in the restricted
smoothing ball lifts to a normalized pure source on
`ACPlusReference A' R A × A' × R` whose scaled reference marginal agrees with
the padded original source, and the two normalized sources are related by an
Alice-local Uhlmann isometry. -/
theorem exists_lifted_fixedRMarginal_candidate
    (ψ : PureVector (Prod (Prod A A') R)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {ε' : ℝ} (_hε'0 : 0 ≤ ε')
    {τ : SubnormalizedState (Prod A' R)}
    (hball : (stateSplittingAPrimeRMarginal (ofStateScale ψ.state t ht0 ht1)).purifiedBall ε' τ)
    (hR : τ.marginalB =
      (stateSplittingAPrimeRMarginal (ofStateScale ψ.state t ht0 ht1)).marginalB)
    (hτpos : 0 < τ.matrix.trace.re) :
    ∃ (φ : PureVector (Prod (Prod (ACPlusReference A' R A) A') R)),
      stateSplittingAPrimeRMarginal
          (ofStateScale φ.state τ.matrix.trace.re hτpos.le τ.trace_le_one) = τ ∧
        (ofStateScale (QIT.SplittingSmoothing.qrstPaddedOriginalPure ψ).state t ht0 ht1).purifiedBall
          ε' (ofStateScale φ.state τ.matrix.trace.re hτpos.le τ.trace_le_one) ∧
        τ.matrix.trace.re = t ∧
        φ.state.marginalB =
          (QIT.SplittingSmoothing.qrstPaddedOriginalPure ψ).state.marginalB ∧
        ∃ V : ReferenceIsometry
            (Prod (ACPlusReference A' R A) A')
            (Prod (ACPlusReference A' R A) A'),
          φ = V.applyPureVector (QIT.SplittingSmoothing.qrstPaddedOriginalPure ψ) := by
  classical
  let ρ0 := ofStateScale ψ.state t ht0 ht1
  let μ0 := stateSplittingAPrimeRMarginal ρ0
  obtain ⟨φ, hmarg, hsource⟩ :=
    QIT.SplittingSmoothing.exists_qrst_scaledPureSource_of_purifiedBall
      (A := A) (A' := A') (R := R) ψ t ht0 ht1 hball hτpos
  have hμtrace : μ0.matrix.trace.re = t := by
    dsimp [μ0, ρ0]
    rw [stateSplittingAPrimeRMarginal_trace]
    exact SubnormalizedState.ofStateScale_trace_re ψ.state t ht0 ht1
  have htrace : τ.matrix.trace.re = t :=
    (trace_re_of_marginalB_eq hR).trans hμtrace
  have hscaledR_cand :
      (ofStateScale φ.state τ.matrix.trace.re hτpos.le τ.trace_le_one).marginalB =
        τ.marginalB := by
    rw [← stateSplittingAPrimeRMarginal_marginalB
      (ofStateScale φ.state τ.matrix.trace.re hτpos.le τ.trace_le_one), hmarg]
  have hpadR := qrstPaddedOriginalPure_marginalB (A := A) (A' := A') (R := R)
    ψ t ht0 ht1
  have hμR : μ0.marginalB = ρ0.marginalB :=
    stateSplittingAPrimeRMarginal_marginalB ρ0
  have hscaled_eq :
      (ofStateScale φ.state τ.matrix.trace.re hτpos.le τ.trace_le_one).marginalB =
        (ofStateScale (QIT.SplittingSmoothing.qrstPaddedOriginalPure ψ).state t ht0 ht1).marginalB := by
    calc
      (ofStateScale φ.state τ.matrix.trace.re hτpos.le τ.trace_le_one).marginalB
          = τ.marginalB := hscaledR_cand
      _ = μ0.marginalB := hR
      _ = ρ0.marginalB := hμR
      _ = (ofStateScale (QIT.SplittingSmoothing.qrstPaddedOriginalPure ψ).state
            t ht0 ht1).marginalB := hpadR.symm
  have hnormMarg :
      φ.state.marginalB =
        (QIT.SplittingSmoothing.qrstPaddedOriginalPure ψ).state.marginalB :=
    marginalB_eq_of_ofStateScale_eq
      (X := Prod (ACPlusReference A' R A) A') (r := R)
      φ (QIT.SplittingSmoothing.qrstPaddedOriginalPure ψ)
      hτpos.le τ.trace_le_one ht0 ht1 hτpos htrace hscaled_eq
  obtain ⟨V, hV⟩ := exists_referenceIsometry_of_marginalB_eq
    (QIT.SplittingSmoothing.qrstPaddedOriginalPure ψ) φ hnormMarg.symm
  exact ⟨φ, hmarg, hsource, htrace, hnormMarg, V, hV⟩

/-- Version selecting a concrete fixed-R-marginal ball candidate close to the
restricted infimum, and then lifting it to the pure source with Uhlmann
isometry.  The cost profile is the `A'R` max-information of the candidate,
bounded by `fixedRSmoothMaxInformationReal + δ`. -/
theorem exists_lifted_fixedRMarginal_candidate_with_cost_bound
    (ψ : PureVector (Prod (Prod A A') R)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {ε' : ℝ} (hε'0 : 0 ≤ ε')
    (hdom : ε' < Real.sqrt
      (stateSplittingAPrimeRMarginal (ofStateScale ψ.state t ht0 ht1)).matrix.trace.re)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (τ : SubnormalizedState (Prod A' R))
      (hτpos : 0 < τ.matrix.trace.re)
      (φ : PureVector (Prod (Prod (ACPlusReference A' R A) A') R)),
      fixedRMarginalBall
          (stateSplittingAPrimeRMarginal (ofStateScale ψ.state t ht0 ht1)) ε' τ ∧
        stateSplittingAPrimeRMarginal
            (ofStateScale φ.state τ.matrix.trace.re hτpos.le τ.trace_le_one) = τ ∧
        (ofStateScale (QIT.SplittingSmoothing.qrstPaddedOriginalPure ψ).state t ht0 ht1).purifiedBall
          ε' (ofStateScale φ.state τ.matrix.trace.re hτpos.le τ.trace_le_one) ∧
        τ.maxInformationReal ≤
          fixedRSmoothMaxInformationReal
            (stateSplittingAPrimeRMarginal (ofStateScale ψ.state t ht0 ht1)) ε' + δ ∧
        τ.matrix.trace.re = t ∧
        φ.state.marginalB =
          (QIT.SplittingSmoothing.qrstPaddedOriginalPure ψ).state.marginalB ∧
        ∃ V : ReferenceIsometry
            (Prod (ACPlusReference A' R A) A')
            (Prod (ACPlusReference A' R A) A'),
          φ = V.applyPureVector (QIT.SplittingSmoothing.qrstPaddedOriginalPure ψ) := by
  classical
  let μ0 := stateSplittingAPrimeRMarginal (ofStateScale ψ.state t ht0 ht1)
  obtain ⟨τ, hτball, hτcost⟩ :=
    exists_fixedRMarginal_candidate_le_add μ0 hε'0 hδ
  have hτpos : 0 < τ.matrix.trace.re :=
    SubnormalizedState.purifiedBall_trace_pos_of_lt_sqrt_trace μ0 τ hdom hτball.1
  obtain ⟨φ, hmarg, hsource, htrace, hnormMarg, V, hV⟩ :=
    exists_lifted_fixedRMarginal_candidate (A := A) (A' := A') (R := R)
      ψ t ht0 ht1 hε'0 hτball.1 hτball.2 hτpos
  exact ⟨τ, hτpos, φ, hτball, hmarg, hsource, hτcost, htrace, hnormMarg, V, hV⟩

end

end QIT.SplittingFixedReference
