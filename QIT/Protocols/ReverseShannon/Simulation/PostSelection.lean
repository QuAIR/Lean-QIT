/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Simulation.ErrorBounds
public import QIT.Protocols.ReverseShannon.Simulation.Dilation
public import QIT.Protocols.ReverseShannon.Rate.Schedule

/-!
# Reverse Shannon simulation — Post Selection
-/

@[expose] public section

open QIT QIT.ReverseShannonSimulation TeleportationSimulation
open QIT.ReverseShannonEstimates
open QIT.ReverseShannonRate
open scoped ComplexOrder MatrixOrder BigOperators

namespace QIT.ReverseShannonPostSelection

noncomputable section

universe u v w x y z s t p

variable {a : Type u} {b : Type v} {q : Type w} {tA : Type x} {tB : Type y}
  {ea : Type z} {eb : Type s} {pa : Type t} {pb : Type p}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
variable [Fintype q] [DecidableEq q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]

/-! ## Schedule and budget algebra (shared by all assembly endpoints) -/

section Algebra

/-- The CKR post-selection factor is exactly the SmoothingSchedule polynomial factor. -/
theorem postSelectionFactor_eq_polyFactor (a : Type u) [Fintype a] (n : ℕ) :
    postSelectionFactor a n = ((n : ℝ) + 1) ^ (ckrPolyExponent a) := by
  unfold postSelectionFactor ckrPolyExponent
  rfl

/-- The raw smoothing radius is exactly the right-hand side of the radius-budget
inequality, so the canonical raw radius attains the budget with equality. -/
theorem rawRadius_eq_radius_budget_rhs (a : Type u) [Fintype a] (b : Type v) [Fintype b]
    (β : ℝ) (n : ℕ) :
    rawRadius a b β n =
      (1 / 6 : ℝ) * β * (postSelectionFactor a n)⁻¹ -
        (1 / 3 : ℝ) * dimensionDecay b n := by
  have hX : ((n : ℝ) + 1) ^ (ckrPolyExponent a) ≠ 0 :=
    ne_of_gt (poly_factor_pos a n)
  rw [rawRadius, postSelectionFactor_eq_polyFactor, dimensionDecay]
  field_simp [hX]

/-- The raw radius always satisfies the radius-budget inequality. -/
theorem rawRadius_le_radius_budget (a : Type u) [Fintype a] (b : Type v) [Fintype b]
    (β : ℝ) (n : ℕ) :
    rawRadius a b β n ≤
      (1 / 6 : ℝ) * β * (postSelectionFactor a n)⁻¹ -
        (1 / 3 : ℝ) * dimensionDecay b n :=
  le_of_eq (rawRadius_eq_radius_budget_rhs a b β n)

/-- Twice the source-schedule state-splitting envelope is
`6 * radius + 2 * |b|^(-n/2)`. -/
theorem two_mul_stateSplittingErrorEnvelope_source_schedule
    (b : Type v) [Fintype b] (n : ℕ) (radius : ℝ) (hn : 1 ≤ n)
    (hb : 2 ≤ Fintype.card b) :
    2 * stateSplittingErrorEnvelope b n radius radius
        (radius / ((n : ℝ) * log2 (Fintype.card b : ℝ))) =
      6 * radius + 2 * dimensionDecay b n := by
  rw [stateSplittingErrorEnvelope_source_schedule b n radius hn hb]
  ring

/-- The source-schedule identity expressed through `scheduleRadius` and
`blockDelta`. -/
theorem stateSplittingErrorEnvelope_scheduleRadius_blockDelta
    (a : Type u) [Fintype a] (b : Type v) [Fintype b] (β : ℝ) (n : ℕ)
    (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b) :
    stateSplittingErrorEnvelope b n
        (scheduleRadius a b β n) (scheduleRadius a b β n)
        (blockDelta a b β n) =
      3 * scheduleRadius a b β n + dimensionDecay b n := by
  unfold blockDelta
  exact stateSplittingErrorEnvelope_source_schedule b n
    (scheduleRadius a b β n) hn hb

/-- At the raw radius the source-schedule envelope is exactly
`β / (2 (n+1)^k)`. -/
theorem two_mul_stateSplittingErrorEnvelope_rawRadius_eq_poly
    (a : Type u) [Fintype a] (b : Type v) [Fintype b] (β : ℝ) (n : ℕ)
    (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b) :
    2 * stateSplittingErrorEnvelope b n
        (rawRadius a b β n) (rawRadius a b β n)
        (rawRadius a b β n / ((n : ℝ) * log2 (Fintype.card b : ℝ))) =
      β / ((n : ℝ) + 1) ^ (ckrPolyExponent a) := by
  rw [two_mul_stateSplittingErrorEnvelope_source_schedule b n
    (rawRadius a b β n) hn hb]
  exact six_mul_rawRadius_add_two_mul_dimTail a b β n

/-- Multiplying the raw-radius envelope by the post-selection factor gives
exactly the error budget `β`. -/
theorem postSelectionFactor_mul_two_mul_stateSplittingErrorEnvelope_rawRadius
    (a : Type u) [Fintype a] (b : Type v) [Fintype b] (β : ℝ) (n : ℕ)
    (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b) :
    postSelectionFactor a n *
        (2 * stateSplittingErrorEnvelope b n
          (rawRadius a b β n) (rawRadius a b β n)
          (rawRadius a b β n / ((n : ℝ) * log2 (Fintype.card b : ℝ)))) = β := by
  rw [two_mul_stateSplittingErrorEnvelope_rawRadius_eq_poly a b β n hn hb,
    postSelectionFactor_eq_polyFactor]
  have hX : ((n : ℝ) + 1) ^ (ckrPolyExponent a) ≠ 0 :=
    ne_of_gt (poly_factor_pos a n)
  field_simp [hX]

/-- The raw source error identity holds at the patched schedule if and only if
the patched schedule agrees with the raw radius on that blocklength. -/
theorem six_mul_scheduleRadius_add_two_mul_dimDecay_eq_source_iff
    (a : Type u) [Fintype a] (b : Type v) [Fintype b] (β : ℝ) (n : ℕ) :
    6 * scheduleRadius a b β n + 2 * dimensionDecay b n =
        β / ((n : ℝ) + 1) ^ (ckrPolyExponent a) ↔
      scheduleRadius a b β n = rawRadius a b β n := by
  have hraw := six_mul_rawRadius_add_two_mul_dimTail a b β n
  change 6 * rawRadius a b β n + 2 * dimensionDecay b n =
    β / ((n : ℝ) + 1) ^ (ckrPolyExponent a) at hraw
  constructor
  · intro h
    have h6 : 6 * scheduleRadius a b β n = 6 * rawRadius a b β n := by linarith
    linarith
  · intro h
    rw [h, ← hraw]

/-- The radius-budget inequality at `scheduleRadius` holds if and only if the
patched schedule agrees with the raw radius. -/
theorem scheduleRadius_le_rawRadius_iff_radius_budget
    (a : Type u) [Fintype a] (b : Type v) [Fintype b] (β : ℝ) (n : ℕ) :
    scheduleRadius a b β n ≤
        (1 / 6 : ℝ) * β * (postSelectionFactor a n)⁻¹ -
          (1 / 3 : ℝ) * dimensionDecay b n ↔
      scheduleRadius a b β n = rawRadius a b β n := by
  rw [← rawRadius_eq_radius_budget_rhs a b β n]
  constructor
  · intro h
    exact le_antisymm h (le_max_left _ _)
  · intro h
    rw [h]

/-- Under the radius-budget inequality, the patched schedule must coincide with
the raw radius. -/
theorem scheduleRadius_eq_rawRadius_of_radius_budget
    (a : Type u) [Fintype a] (b : Type v) [Fintype b] (β : ℝ) (n : ℕ)
    (hradius : scheduleRadius a b β n ≤
      (1 / 6 : ℝ) * β * (postSelectionFactor a n)⁻¹ -
        (1 / 3 : ℝ) * dimensionDecay b n) :
    scheduleRadius a b β n = rawRadius a b β n :=
  (scheduleRadius_le_rawRadius_iff_radius_budget a b β n).mp hradius

/-- Conversely, agreement of the patched schedule with the raw radius gives the
radius-budget inequality. -/
theorem radius_budget_of_scheduleRadius_eq_rawRadius
    (a : Type u) [Fintype a] (b : Type v) [Fintype b] (β : ℝ) (n : ℕ)
    (h : scheduleRadius a b β n = rawRadius a b β n) :
    scheduleRadius a b β n ≤
      (1 / 6 : ℝ) * β * (postSelectionFactor a n)⁻¹ -
        (1 / 3 : ℝ) * dimensionDecay b n := by
  rw [h]
  exact rawRadius_le_radius_budget a b β n

/-- The ideal shared-permutation law has zero total-variation defect. -/
theorem permutationL1Defect_idealPermutationWeights (n : ℕ) :
    permutationL1Defect n (Channel.idealPermutationWeights n) = 0 := by
  simp [permutationL1Defect]

/-- For every positive stage budget there is a threshold beyond which the
patched schedule equals the raw radius. -/
theorem exists_scheduleRadius_eq_rawRadius_thresholds
    (a : Type u) [Fintype a] (b : Type v) [Fintype b]
    {β : ℕ → ℝ} (hβ0 : ∀ j, 0 < β j) (hb : 2 ≤ Fintype.card b) :
    ∃ M : ℕ → ℕ, ∀ j, ∀ n ≥ M j,
      scheduleRadius a b (β j) n = rawRadius a b (β j) n := by
  have h : ∀ j, ∃ m : ℕ, ∀ n ≥ m,
      scheduleRadius a b (β j) n = rawRadius a b (β j) n := fun j =>
    Filter.eventually_atTop.mp (eventually_scheduleRadius_eq_rawRadius a b (hβ0 j) hb)
  exact ⟨fun j => Classical.choose (h j), fun j => Classical.choose_spec (h j)⟩

end Algebra

/-! ## Exact A4-to-Conditional output bridge -/

section Bridge

variable [Nonempty b]
variable (N : Channel a b) (n : ℕ)
variable (P : StateSplittingProtocol (TensorPower (Prod a b) n) (TensorPower b n)
  (Prod (TensorPower a n) (ckrPurifyingRegister a n)) q tA tB ea eb pa pb
  (FiniteBlock.ckrStateSplittingSourceVector N n) 1)

/-- Local `DecidableEq` instances only break typeclass-search depth on the two
deeply nested source layouts; they are compositional instances, not new
mathematical assumptions. -/
local instance ckrSourceWithResourceDecidableEq :
    DecidableEq (Prod
      (Prod (Prod (TensorPower (Prod a b) n) (TensorPower b n))
        (Prod (TensorPower a n) (ckrPurifyingRegister a n)))
      (Prod ea eb)) := instDecidableEqProd

local instance ckrAttachedSourceDecidableEq :
    DecidableEq (Prod
      (Prod (Prod (Prod (TensorPower (Prod a b) n) (TensorPower b n)) ea) eb)
      (Prod (TensorPower a n) (ckrPurifyingRegister a n))) := instDecidableEqProd

local instance ckrSourceResourceReferenceDecidableEq :
    DecidableEq (Prod
      (Prod (Prod (TensorPower (Prod a b) n) (TensorPower b n)) (Prod ea eb))
      (Prod (TensorPower a n) (ckrPurifyingRegister a n))) := instDecidableEqProd

/-- Attaching the protocol resource to the purified CKR dilation source, with
the CKR reference carried by the identity, is the expected pure-state
reindexing.  This is the Dilation lemma re-proved without the unused
`[Nonempty q]` section hypothesis. -/
theorem ckrStateSplittingAttachedSourceState_generalWire :
    (((StateSplittingProtocol.attachResource P).prod
      (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n)))).applyState
        (FiniteBlock.ckrStateSplittingSourceVector N n).state) =
      (((FiniteBlock.ckrStateSplittingSourceVector N n).state.prod P.resource.resourceState).reindex
        (stateSplittingAttachReferenceEquiv
          (TensorPower (Prod a b) n) (TensorPower b n) ea eb
          (Prod (TensorPower a n) (ckrPurifyingRegister a n)))) := by
  unfold StateSplittingProtocol.attachResource
  rw [qr_prod_comp_id_right]
  rw [qr_prod_reindex_id_left]
  rw [Channel.applyState_comp, pureResourceAttach_prod_id_applyState,
    Channel.reindex_applyState]
  apply State.ext
  ext z z'
  rcases z with ⟨⟨⟨x, ea0⟩, eb0⟩, r0⟩
  rcases z' with ⟨⟨⟨y, ea1⟩, eb1⟩, r1⟩
  rfl

/-- Subnormalized form of the attached-source identity, without the unused
`[Nonempty q]` hypothesis. -/
theorem ckrStateSplittingAttachedSourceState_toSubnormalized_generalWire :
    ((((StateSplittingProtocol.attachResource P).prod
      (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n)))).applyState
        (FiniteBlock.ckrStateSplittingSourceVector N n).state)).toSubnormalized =
      P.initialState := by
  rw [ckrStateSplittingAttachedSourceState_generalWire]
  apply SubnormalizedState.ext
  simp [StateSplittingProtocol.initialState, StateSplittingProtocol.sourceState,
    State.toSubnormalized_reindex_eq, SubnormalizedState.reindex_matrix,
    SubnormalizedState.applyTraceNonincreasingCP_matrix,
    Channel.reindex_map_submatrix, SubnormalizedState.prod, State.prod]

/-- Exact fixed-reference output equation for the A4 simulator, without the
unused `[Nonempty q]` hypothesis. -/
theorem ckrStateSplittingSimulationChannel_applyReference_generalWire :
    (((ckrStateSplittingSimulationChannel N n P).prod
      (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n)))).applyState
        (ckrPostSelectionPurifiedReferenceState (a := a) n)).toSubnormalized =
      P.outputState.applyChannel
        ((Channel.traceOutLeft (TensorPower (Prod a b) n) (TensorPower b n)).prod
          (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n)))) := by
  unfold ckrStateSplittingSimulationChannel StateSplittingProtocol.discardedRealization
  rw [← ckrPostSelectionPurifiedReferenceVector_state]
  simp only [channel_prod_id_applyState_comp]
  rw [Channel.ofReferenceIsometry_prod_id_applyState]
  rw [show (FiniteBlock.ckrStateSplittingDilation N n).applyPureVector
    (ckrPostSelectionPurifiedReferenceVector (a := a) n) =
      FiniteBlock.ckrStateSplittingSourceVector N n from rfl]
  apply SubnormalizedState.ext
  have hattached := congrArg SubnormalizedState.matrix
    (ckrStateSplittingAttachedSourceState_toSubnormalized_generalWire N n P)
  rw [SubnormalizedState.applyChannel_matrix]
  change (((StateSplittingProtocol.attachResource P).prod
    (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n)))).map
      (FiniteBlock.ckrStateSplittingSourceVector N n).state.matrix) = P.initialState.matrix at hattached
  simp only [Channel.applyState, State.toSubnormalized_matrix]
  rw [hattached]
  rfl

/-- **Goal 1.** The adapted state-splitting output marginal is exactly the
subnormalized CKR reference output of the A4 simulator channel.  The identity
holds for an arbitrary protocol `P` on the fixed normalized CKR source and
requires no `[Nonempty q]` hypothesis. -/
theorem adaptedStateSplittingOutputMarginal_eq_referenceOutput :
    adaptedStateSplittingOutputMarginal N n P =
      (ckrReferenceOutput (ckrStateSplittingSimulationChannel N n P)).toSubnormalized := by
  unfold adaptedStateSplittingOutputMarginal ckrReferenceOutput
  exact (ckrStateSplittingSimulationChannel_applyReference_generalWire N n P).symm

/-- The reference trace error of the A4 simulator is at most twice the protocol
purified error, derived through the exact output bridge. -/
theorem ckrReferenceTraceError_ckrStateSplittingSimulationChannel_le :
    ckrReferenceTraceError (N.tensorPower n) (ckrStateSplittingSimulationChannel N n P) ≤
      2 * P.purifiedError :=
  ckrReferenceTraceError_le_two_mul_adaptedStateSplittingError N n P
    (ckrStateSplittingSimulationChannel N n P)
    (adaptedStateSplittingOutputMarginal_eq_referenceOutput N n P)

/-- Adapted purified-distance bridge stated with `ckrReferenceOutput`. -/
theorem ckrReferenceOutput_purifiedDistance_le :
    (ckrReferenceOutput (ckrStateSplittingSimulationChannel N n P)).toSubnormalized.purifiedDistance
        (FiniteBlock.ckrIdealStateSplittingTargetMarginal N n).toSubnormalized ≤
      P.purifiedError := by
  rw [← adaptedStateSplittingOutputMarginal_eq_referenceOutput]
  exact adaptedStateSplittingOutputMarginal_purifiedDistance_le N n P

/-- **Goal 2.** Instantiate Conditional's adapted diamond theorem with the A4
simulator as both candidate and ideal quantum-message channel (`T = 0` via
`diamondNorm_self`).  The result is the channel-level full-diamond bound for
the randomly permuted simulator channel, with the general envelope parameters
kept explicit. -/
theorem diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_le_of_error
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ σ, 0 ≤ r σ) (hrsum : ∑ σ, r σ = 1)
    {eps eps' delta : ℝ}
    (hsplitting : P.purifiedError ≤
      stateSplittingErrorEnvelope b n eps eps' delta) :
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n (ckrStateSplittingSimulationChannel N n P)
          r hr hrsum) ≤
      postSelectionFactor a n *
          (2 * stateSplittingErrorEnvelope b n eps eps' delta) +
        permutationL1Defect n r := by
  have hself :
      (ckrStateSplittingSimulationChannel N n P).diamondNorm
        (ckrStateSplittingSimulationChannel N n P) ≤ 0 :=
    le_of_eq (diamondNorm_self (ckrStateSplittingSimulationChannel N n P))
  have hmain := diamondNorm_randomlyPermuted_le_of_adaptedStateSplittingProtocol
    (N := N) (n := n) (S := P)
    (P := ckrStateSplittingSimulationChannel N n P)
    (I := ckrStateSplittingSimulationChannel N n P)
    (r := r) (hr := hr) (hrsum := hrsum)
    (eps := eps) (eps' := eps') (delta := delta) (T := 0)
    (adaptedStateSplittingOutputMarginal_eq_referenceOutput N n P)
    hsplitting hself
  simpa using hmain

/-- **Goal 3, source schedule.** With `ε = ε' = radius` and
`δ = radius / (n log₂ |b|)`, the envelope is `3 radius + |b|^(-n/2)`; the
randomly permuted simulator channel is at most
`postSelectionFactor * (6 radius + 2 |b|^(-n/2)) + L1` from `N^⊗n`. -/
theorem diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_le_source_schedule
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ σ, 0 ≤ r σ) (hrsum : ∑ σ, r σ = 1)
    {radius : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hsplitting : P.purifiedError ≤
      stateSplittingErrorEnvelope b n radius radius
        (radius / ((n : ℝ) * log2 (Fintype.card b : ℝ)))) :
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n (ckrStateSplittingSimulationChannel N n P)
          r hr hrsum) ≤
      postSelectionFactor a n * (6 * radius + 2 * dimensionDecay b n) +
        permutationL1Defect n r := by
  have h := diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_le_of_error
    (N := N) (n := n) (P := P) r hr hrsum
    (eps := radius) (eps' := radius)
    (delta := radius / ((n : ℝ) * log2 (Fintype.card b : ℝ)))
    hsplitting
  calc
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n (ckrStateSplittingSimulationChannel N n P)
          r hr hrsum) ≤
      postSelectionFactor a n *
          (2 * stateSplittingErrorEnvelope b n radius radius
            (radius / ((n : ℝ) * log2 (Fintype.card b : ℝ)))) +
        permutationL1Defect n r := h
    _ = postSelectionFactor a n * (6 * radius + 2 * dimensionDecay b n) +
        permutationL1Defect n r := by
      rw [two_mul_stateSplittingErrorEnvelope_source_schedule b n radius hn hb]

/-- Radius-budgeted source-schedule bound `β + L1` for the randomly permuted
simulator channel. -/
theorem diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_le_beta_of_radius_budget
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ σ, 0 ≤ r σ) (hrsum : ∑ σ, r σ = 1)
    {β radius : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hsplitting : P.purifiedError ≤
      stateSplittingErrorEnvelope b n radius radius
        (radius / ((n : ℝ) * log2 (Fintype.card b : ℝ))))
    (hradius : radius ≤
      (1 / 6 : ℝ) * β * (postSelectionFactor a n)⁻¹ -
        (1 / 3 : ℝ) * dimensionDecay b n) :
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n (ckrStateSplittingSimulationChannel N n P)
          r hr hrsum) ≤
      β + permutationL1Defect n r := by
  have hschedule :=
    diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_le_source_schedule
      (N := N) (n := n) (P := P) r hr hrsum hn hb hsplitting
  have hbudget := postSelection_schedule_le_of_radius_budget a b n (T := 0) hradius
  have hbudget' : postSelectionFactor a n * (6 * radius + 2 * dimensionDecay b n) ≤ β := by
    simpa using hbudget
  exact hschedule.trans (add_le_add hbudget' (le_rfl))

/-- Factored radius-budgeted bound `β + postSelectionFactor * L1`. -/
theorem diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_le_beta_add_factor_mul
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ σ, 0 ≤ r σ) (hrsum : ∑ σ, r σ = 1)
    {β radius : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hsplitting : P.purifiedError ≤
      stateSplittingErrorEnvelope b n radius radius
        (radius / ((n : ℝ) * log2 (Fintype.card b : ℝ))))
    (hradius : radius ≤
      (1 / 6 : ℝ) * β * (postSelectionFactor a n)⁻¹ -
        (1 / 3 : ℝ) * dimensionDecay b n) :
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n (ckrStateSplittingSimulationChannel N n P)
          r hr hrsum) ≤
      β + postSelectionFactor a n * permutationL1Defect n r := by
  have hstrong :=
    diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_le_beta_of_radius_budget
      (N := N) (n := n) (P := P) r hr hrsum hn hb hsplitting hradius
  have hK : 1 ≤ postSelectionFactor a n := one_le_postSelectionFactor a n
  have hL : 0 ≤ permutationL1Defect n r := permutationL1Defect_nonneg n r
  have hKL : permutationL1Defect n r ≤ postSelectionFactor a n * permutationL1Defect n r := by
    simpa using mul_le_mul_of_nonneg_right hK hL
  linarith

/-- At the raw radius, the budget hypothesis is automatic and the bound is
`β` whenever the permutation law has zero defect. -/
theorem diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_rawRadius_le_beta
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ σ, 0 ≤ r σ) (hrsum : ∑ σ, r σ = 1)
    {β : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hsplitting : P.purifiedError ≤
      stateSplittingErrorEnvelope b n (rawRadius a b β n) (rawRadius a b β n)
        (rawRadius a b β n / ((n : ℝ) * log2 (Fintype.card b : ℝ))))
    (hL1 : permutationL1Defect n r = 0) :
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n (ckrStateSplittingSimulationChannel N n P)
          r hr hrsum) ≤ β := by
  have hmain :=
    diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_le_beta_of_radius_budget
      (N := N) (n := n) (P := P) r hr hrsum hn hb hsplitting
      (rawRadius_le_radius_budget a b β n)
  rw [hL1, add_zero] at hmain
  exact hmain

/-- Exact `β` bound at the raw radius for the ideal shared-permutation law. -/
theorem diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_rawRadius_ideal_le_beta
    {β : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hsplitting : P.purifiedError ≤
      stateSplittingErrorEnvelope b n (rawRadius a b β n) (rawRadius a b β n)
        (rawRadius a b β n / ((n : ℝ) * log2 (Fintype.card b : ℝ)))) :
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n (ckrStateSplittingSimulationChannel N n P)
          (Channel.idealPermutationWeights n)
          (Channel.idealPermutationWeights_nonneg n)
          (Channel.idealPermutationWeights_sum n)) ≤ β :=
  diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_rawRadius_le_beta
    (N := N) (n := n) (P := P)
    (r := Channel.idealPermutationWeights n)
    (hr := Channel.idealPermutationWeights_nonneg n)
    (hrsum := Channel.idealPermutationWeights_sum n)
    hn hb hsplitting (permutationL1Defect_idealPermutationWeights n)

/-- The radius-budgeted bound expressed with `scheduleRadius` and `blockDelta`
from SmoothingSchedule (the radius-budget hypothesis forces the patched
schedule to agree with the raw radius). -/
theorem diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_le_beta_of_scheduleRadius_budget
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ σ, 0 ≤ r σ) (hrsum : ∑ σ, r σ = 1)
    {β : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hsplitting : P.purifiedError ≤
      stateSplittingErrorEnvelope b n (scheduleRadius a b β n) (scheduleRadius a b β n)
        (blockDelta a b β n))
    (hradius : scheduleRadius a b β n ≤
      (1 / 6 : ℝ) * β * (postSelectionFactor a n)⁻¹ -
        (1 / 3 : ℝ) * dimensionDecay b n) :
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n (ckrStateSplittingSimulationChannel N n P)
          r hr hrsum) ≤
      β + permutationL1Defect n r := by
  have hsplitting' : P.purifiedError ≤
      stateSplittingErrorEnvelope b n (scheduleRadius a b β n) (scheduleRadius a b β n)
        (scheduleRadius a b β n / ((n : ℝ) * log2 (Fintype.card b : ℝ))) := by
    simpa [blockDelta] using hsplitting
  exact diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_le_beta_of_radius_budget
    (N := N) (n := n) (P := P) r hr hrsum hn hb hsplitting' hradius

/-- Symmetrized simulator bound at the ideal shared-permutation law and raw
radius: the full diamond error is at most `β`. -/
theorem diamondNorm_symmetrizedChannel_ckrStateSplittingSimulationChannel_rawRadius_le_beta
    {β : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hsplitting : P.purifiedError ≤
      stateSplittingErrorEnvelope b n (rawRadius a b β n) (rawRadius a b β n)
        (rawRadius a b β n / ((n : ℝ) * log2 (Fintype.card b : ℝ)))) :
    (N.tensorPower n).diamondNorm
        (Channel.symmetrizedChannel n (ckrStateSplittingSimulationChannel N n P)) ≤ β := by
  rw [← Channel.randomlyPermutedChannel_ideal n (ckrStateSplittingSimulationChannel N n P)]
  exact diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_rawRadius_ideal_le_beta
    (N := N) (n := n) (P := P) hn hb hsplitting

/-- Symmetrized simulator bound under the radius-budget hypothesis: at most `β`. -/
theorem diamondNorm_symmetrizedChannel_ckrStateSplittingSimulationChannel_le_beta_of_radius_budget
    {β radius : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hsplitting : P.purifiedError ≤
      stateSplittingErrorEnvelope b n radius radius
        (radius / ((n : ℝ) * log2 (Fintype.card b : ℝ))))
    (hradius : radius ≤
      (1 / 6 : ℝ) * β * (postSelectionFactor a n)⁻¹ -
        (1 / 3 : ℝ) * dimensionDecay b n) :
    (N.tensorPower n).diamondNorm
        (Channel.symmetrizedChannel n (ckrStateSplittingSimulationChannel N n P)) ≤ β := by
  have hmain :=
    diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_le_beta_of_radius_budget
      (N := N) (n := n) (P := P)
      (r := Channel.idealPermutationWeights n)
      (hr := Channel.idealPermutationWeights_nonneg n)
      (hrsum := Channel.idealPermutationWeights_sum n)
      hn hb hsplitting hradius
  rw [permutationL1Defect_idealPermutationWeights n, add_zero] at hmain
  rw [← Channel.randomlyPermutedChannel_ideal n (ckrStateSplittingSimulationChannel N n P)]
  exact hmain

/-- Symmetrized simulator bound with the patched `scheduleRadius`/`blockDelta`
envelope at blocklengths where the patch agrees with the raw radius. -/
theorem diamondNorm_symmetrizedChannel_ckrStateSplittingSimulationChannel_scheduleRadius_le_beta_of_eq_raw
    {β : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hsched : scheduleRadius a b β n = rawRadius a b β n)
    (hsplitting : P.purifiedError ≤
      stateSplittingErrorEnvelope b n (scheduleRadius a b β n) (scheduleRadius a b β n)
        (blockDelta a b β n)) :
    (N.tensorPower n).diamondNorm
        (Channel.symmetrizedChannel n (ckrStateSplittingSimulationChannel N n P)) ≤ β := by
  have hsplitting' : P.purifiedError ≤
      stateSplittingErrorEnvelope b n (rawRadius a b β n) (rawRadius a b β n)
        (rawRadius a b β n / ((n : ℝ) * log2 (Fintype.card b : ℝ))) := by
    simpa [blockDelta, hsched] using hsplitting
  exact diamondNorm_symmetrizedChannel_ckrStateSplittingSimulationChannel_rawRadius_le_beta
    (N := N) (n := n) (P := P) hn hb hsplitting'

/-- Symmetrized simulator bound with the patched schedule under its explicit
radius-budget hypothesis. -/
theorem diamondNorm_symmetrizedChannel_ckrStateSplittingSimulationChannel_le_beta_of_scheduleRadius_budget
    {β : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hsplitting : P.purifiedError ≤
      stateSplittingErrorEnvelope b n (scheduleRadius a b β n) (scheduleRadius a b β n)
        (blockDelta a b β n))
    (hradius : scheduleRadius a b β n ≤
      (1 / 6 : ℝ) * β * (postSelectionFactor a n)⁻¹ -
        (1 / 3 : ℝ) * dimensionDecay b n) :
    (N.tensorPower n).diamondNorm
        (Channel.symmetrizedChannel n (ckrStateSplittingSimulationChannel N n P)) ≤ β := by
  have hmain :=
    diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_le_beta_of_scheduleRadius_budget
      (N := N) (n := n) (P := P)
      (r := Channel.idealPermutationWeights n)
      (hr := Channel.idealPermutationWeights_nonneg n)
      (hrsum := Channel.idealPermutationWeights_sum n)
      hn hb hsplitting hradius
  rw [permutationL1Defect_idealPermutationWeights n, add_zero] at hmain
  rw [← Channel.randomlyPermutedChannel_ideal n (ckrStateSplittingSimulationChannel N n P)]
  exact hmain

end Bridge

end

end QIT.ReverseShannonPostSelection
