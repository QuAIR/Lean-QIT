/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.Core
public import QIT.States.Purification.Uhlmann
public import QIT.States.Purification.Conditioning
public import QIT.Channels.Diamond

/-!
# One-radius transfer by a local Uhlmann isometry
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT.SplittingFixedReference

open QIT
open QIT.SubnormalizedState

universe u v w

noncomputable section

/-! ## Fixed-R-marginal Uhlmann isometry -/

/-- Two normalized pure sources on `X × R` with the same `R` marginal are
related by an Alice-local reference isometry on `X`. -/
theorem exists_referenceIsometry_of_marginalB_eq
    {X : Type u} {R : Type v}
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (ψ φ : PureVector (Prod X R))
    (hmarg : ψ.state.marginalB = φ.state.marginalB) :
    ∃ V : ReferenceIsometry X X, φ = V.applyPureVector ψ := by
  have hψ : ψ.Purifies ψ.state.marginalB := PureVector.purifies_marginalB ψ
  have hφ : φ.Purifies φ.state.marginalB := PureVector.purifies_marginalB φ
  rw [← hmarg] at hφ
  exact PureVector.exists_referenceIsometry_applyPureVector_eq_of_purifies_same_state
    hψ hφ le_rfl

/-- Applying a reference isometry to the first factor of a pure source is
exactly applying the corresponding channel tensor the identity on `R`. -/
theorem ofReferenceIsometry_prod_id_applyState_pure_eq
    {X : Type u} {R : Type v}
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (V : ReferenceIsometry X X) (ψ : PureVector (Prod X R)) :
    ((Channel.ofReferenceIsometry V).prod (Channel.idChannel R)).applyState ψ.state =
      (V.applyPureVector ψ).state := by
  apply State.ext
  rw [Channel.ofReferenceIsometry_prod_id_applyState_matrix]
  change V.applyMatrix ψ.state.matrix =
    (V.applyPureVector ψ).state.matrix
  rw [PureVector.state_matrix, PureVector.state_matrix,
    ReferenceIsometry.applyPureVector_amp]
  exact (V.rankOne_applyAmp ψ.amp).symm

/-- Matrix form of the same identity, convenient for tensor-product maps. -/
theorem kron_ofReferenceIsometry_idChannel_applyPureVector
    {X : Type u} {R : Type v}
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (V : ReferenceIsometry X X) (ψ : PureVector (Prod X R)) :
    MatrixMap.kron (Channel.ofReferenceIsometry V).map (Channel.idChannel R).map
        ψ.state.matrix =
      (V.applyPureVector ψ).state.matrix := by
  have h := congrArg State.matrix
    (ofReferenceIsometry_prod_id_applyState_pure_eq (X := X) (R := R) V ψ)
  simpa [Channel.applyState, Channel.prod] using h

/-! ## Local single-radius transfer -/

/-- Apply an Alice-local map to a pure bipartite source. -/
def localApply
    {X : Type u} {R : Type v}
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (E : MatrixMap X X) (hE : MatrixMap.TraceNonincreasingCP E)
    (ψ : PureVector (Prod X R)) : SubnormalizedState (Prod X R) :=
  ψ.state.toSubnormalized.applyTraceNonincreasingCP
    (MatrixMap.kron E (Channel.idChannel R).map)
    (MatrixMap.traceNonincreasingCP_kron_id (a := R) hE)

/-- The precomposed Alice-local map `E ∘ V` on `X`. -/
def precomposeLocal
    {X : Type u} [Fintype X] [DecidableEq X]
    (E : MatrixMap X X) (V : ReferenceIsometry X X) : MatrixMap X X :=
  E.comp (Channel.ofReferenceIsometry V).map

theorem precomposeLocal_traceNonincreasingCP
    {X : Type u} [Fintype X] [DecidableEq X]
    (E : MatrixMap X X) (hE : MatrixMap.TraceNonincreasingCP E)
    (V : ReferenceIsometry X X) :
    MatrixMap.TraceNonincreasingCP (precomposeLocal E V) :=
  hE.comp (Channel.ofReferenceIsometry V).traceNonincreasingCP_map

/-- If `φ = V ψ`, then running the Alice-local map `E ∘ V` on `ψ` gives
exactly the output of running `E` on `φ`. -/
theorem localApply_precompose_eq
    {X : Type u} {R : Type v}
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (ψ φ : PureVector (Prod X R)) (V : ReferenceIsometry X X)
    (hφ : φ = V.applyPureVector ψ)
    (E : MatrixMap X X) (hE : MatrixMap.TraceNonincreasingCP E) :
    localApply (precomposeLocal E V) (precomposeLocal_traceNonincreasingCP E hE V) ψ =
      localApply E hE φ := by
  apply SubnormalizedState.ext
  simp only [localApply, SubnormalizedState.applyTraceNonincreasingCP_matrix,
    State.toSubnormalized_matrix]
  have hkron :
      MatrixMap.kron (precomposeLocal E V) (Channel.idChannel R).map
          ψ.state.matrix =
        MatrixMap.kron E (Channel.idChannel R).map (φ.state.matrix) := by
    have hmat : φ.state.matrix = (V.applyPureVector ψ).state.matrix := by rw [hφ]
    rw [hmat]
    change MatrixMap.kron
        (E.comp (Channel.ofReferenceIsometry V).map)
        (Channel.idChannel R).map ψ.state.matrix =
      MatrixMap.kron E (Channel.idChannel R).map
        ((V.applyPureVector ψ).state.matrix)
    have hid : (Channel.idChannel R).map.comp (Channel.idChannel R).map =
        (Channel.idChannel R).map := by
      ext X i j
      simp [Channel.idChannel, MatrixMap.ofKraus]
    have hgen := MatrixMap.kron_comp_apply_general
      E (Channel.idChannel R).map
      (Channel.ofReferenceIsometry V).map (Channel.idChannel R).map
      ψ.state.matrix
    rw [hid] at hgen
    rw [← hgen]
    rw [kron_ofReferenceIsometry_idChannel_applyPureVector]
  exact hkron

/-- **Valid single-radius structural transfer.**  Suppose `φ = V ψ` for an
Alice-local isometry `V` (equivalently, `ψ` and `φ` have the same reference
marginal), and an Alice-local trace-nonincreasing CP map `E` is `η`-accurate
on `φ`.  Then the precomposed map `E ∘ V` is `η + P(ψ,φ)`-accurate on `ψ`.
No second smoothing radius appears. -/
theorem single_radius_AliceLocal_transfer
    {X : Type u} {R : Type v}
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (ψ φ : PureVector (Prod X R)) (V : ReferenceIsometry X X)
    (hφ : φ = V.applyPureVector ψ)
    (E : MatrixMap X X) (hE : MatrixMap.TraceNonincreasingCP E)
    {η : ℝ}
    (hη : (localApply E hE φ).purifiedDistance φ.state.toSubnormalized ≤ η) :
    (localApply (precomposeLocal E V)
        (precomposeLocal_traceNonincreasingCP E hE V) ψ).purifiedDistance
        ψ.state.toSubnormalized ≤
      η + ψ.state.toSubnormalized.purifiedDistance φ.state.toSubnormalized := by
  rw [localApply_precompose_eq ψ φ V hφ E hE]
  have htri := SubnormalizedState.purifiedDistance_triangle
    (localApply E hE φ) φ.state.toSubnormalized ψ.state.toSubnormalized
  have hd : φ.state.toSubnormalized.purifiedDistance ψ.state.toSubnormalized =
      ψ.state.toSubnormalized.purifiedDistance φ.state.toSubnormalized :=
    SubnormalizedState.purifiedDistance_comm _ _
  linarith

/-- Fixed-reference-marginal form: if `ψ` and `φ` have the same `R` marginal,
the external isometry hypothesis can be discharged without naming `V`. -/
theorem single_radius_equalR_transfer
    {X : Type u} {R : Type v}
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (ψ φ : PureVector (Prod X R))
    (hmarg : ψ.state.marginalB = φ.state.marginalB)
    (E : MatrixMap X X) (hE : MatrixMap.TraceNonincreasingCP E)
    {η : ℝ}
    (hη : (localApply E hE φ).purifiedDistance φ.state.toSubnormalized ≤ η) :
    ∃ V : ReferenceIsometry X X,
      φ = V.applyPureVector ψ ∧
      (localApply (precomposeLocal E V)
        (precomposeLocal_traceNonincreasingCP E hE V) ψ).purifiedDistance
        ψ.state.toSubnormalized ≤
      η + ψ.state.toSubnormalized.purifiedDistance φ.state.toSubnormalized := by
  obtain ⟨V, hV⟩ := exists_referenceIsometry_of_marginalB_eq ψ φ hmarg
  exact ⟨V, hV, single_radius_AliceLocal_transfer ψ φ V hV E hE hη⟩

/-- Radius form of the fixed-reference-marginal single-radius transfer: if
`ψ` and `φ` are within `ε'`, the precomposed Alice-local map is `η + ε'`
accurate, never `η + 2 ε'`. -/
theorem exists_precomposed_AliceLocal_single_radius
    {X : Type u} {R : Type v}
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (ψ φ : PureVector (Prod X R))
    (hmarg : ψ.state.marginalB = φ.state.marginalB)
    (E : MatrixMap X X) (hE : MatrixMap.TraceNonincreasingCP E)
    {η ε' : ℝ}
    (hη : (localApply E hE φ).purifiedDistance φ.state.toSubnormalized ≤ η)
    (hdist : ψ.state.toSubnormalized.purifiedDistance φ.state.toSubnormalized ≤ ε') :
    ∃ (E' : MatrixMap X X) (hE' : MatrixMap.TraceNonincreasingCP E'),
      (localApply E' hE' ψ).purifiedDistance ψ.state.toSubnormalized ≤ η + ε' := by
  obtain ⟨V, _hV, hbound⟩ :=
    single_radius_equalR_transfer ψ φ hmarg E hE hη
  refine ⟨precomposeLocal E V, precomposeLocal_traceNonincreasingCP E hE V, ?_⟩
  exact hbound.trans (add_le_add (le_refl η) hdist)

/-! ## Scaled (subnormalized) single-radius transfer -/

/-- Two scaled copies of the same normalized pure state with equal weights
are the same subnormalized state, whatever the proof arguments. -/
theorem ofStateScale_eq_of_trace_eq
    {X : Type u} [Fintype X] [DecidableEq X]
    (χ : PureVector X) {w t : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hwt : w = t) :
    SubnormalizedState.ofStateScale χ.state w hw0 hw1 =
      SubnormalizedState.ofStateScale χ.state t ht0 ht1 := by
  apply SubnormalizedState.ext
  simp only [SubnormalizedState.ofStateScale_matrix]
  rw [hwt]

/-- Scaled form of `localApply_precompose_eq`: running `E ∘ V ⊗ id` on a
scaled pure source gives exactly the output of `E ⊗ id` on the scaled
candidate `φ = V ψ`. -/
theorem scaled_localApply_precompose_eq
    {X : Type u} {R : Type v}
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (ψ φ : PureVector (Prod X R)) (V : ReferenceIsometry X X)
    (hφ : φ = V.applyPureVector ψ)
    (E : MatrixMap X X) (hE : MatrixMap.TraceNonincreasingCP E)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (SubnormalizedState.ofStateScale ψ.state s hs0 hs1).applyTraceNonincreasingCP
        (MatrixMap.kron (precomposeLocal E V) (Channel.idChannel R).map)
        (MatrixMap.traceNonincreasingCP_kron_id (a := R)
          (precomposeLocal_traceNonincreasingCP E hE V)) =
      (SubnormalizedState.ofStateScale φ.state s hs0 hs1).applyTraceNonincreasingCP
        (MatrixMap.kron E (Channel.idChannel R).map)
        (MatrixMap.traceNonincreasingCP_kron_id (a := R) hE) := by
  apply SubnormalizedState.ext
  simp only [SubnormalizedState.applyTraceNonincreasingCP_matrix,
    SubnormalizedState.ofStateScale_matrix, LinearMap.map_smul_of_tower]
  have hmat := congrArg SubnormalizedState.matrix
    (localApply_precompose_eq ψ φ V hφ E hE)
  simp only [localApply, SubnormalizedState.applyTraceNonincreasingCP_matrix,
    State.toSubnormalized_matrix] at hmat
  rw [hmat]

/-- **Scaled single-radius structural transfer.**  The subnormalized form of
`single_radius_AliceLocal_transfer`: for scaled pure sources `s • ψ`, `s • φ`
with `φ = V ψ` for an Alice-local isometry `V`, an Alice-local trace-
nonincreasing CP map `E` that is `η`-accurate on `s • φ` yields, after
precomposition with `V`, a map that is `η + P(s•ψ, s•φ)`-accurate on `s • ψ`.
No second smoothing radius appears. -/
theorem scaled_single_radius_AliceLocal_transfer
    {X : Type u} {R : Type v}
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (ψ φ : PureVector (Prod X R)) (V : ReferenceIsometry X X)
    (hφ : φ = V.applyPureVector ψ)
    (E : MatrixMap X X) (hE : MatrixMap.TraceNonincreasingCP E)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {η : ℝ}
    (hη : ((SubnormalizedState.ofStateScale φ.state s hs0 hs1).applyTraceNonincreasingCP
        (MatrixMap.kron E (Channel.idChannel R).map)
        (MatrixMap.traceNonincreasingCP_kron_id (a := R) hE)).purifiedDistance
        (SubnormalizedState.ofStateScale φ.state s hs0 hs1) ≤ η) :
    ((SubnormalizedState.ofStateScale ψ.state s hs0 hs1).applyTraceNonincreasingCP
        (MatrixMap.kron (precomposeLocal E V) (Channel.idChannel R).map)
        (MatrixMap.traceNonincreasingCP_kron_id (a := R)
          (precomposeLocal_traceNonincreasingCP E hE V))).purifiedDistance
        (SubnormalizedState.ofStateScale ψ.state s hs0 hs1) ≤
      η + (SubnormalizedState.ofStateScale ψ.state s hs0 hs1).purifiedDistance
        (SubnormalizedState.ofStateScale φ.state s hs0 hs1) := by
  rw [scaled_localApply_precompose_eq ψ φ V hφ E hE hs0 hs1]
  have htri := SubnormalizedState.purifiedDistance_triangle
    ((SubnormalizedState.ofStateScale φ.state s hs0 hs1).applyTraceNonincreasingCP
      (MatrixMap.kron E (Channel.idChannel R).map)
      (MatrixMap.traceNonincreasingCP_kron_id (a := R) hE))
    (SubnormalizedState.ofStateScale φ.state s hs0 hs1)
    (SubnormalizedState.ofStateScale ψ.state s hs0 hs1)
  have hd := SubnormalizedState.purifiedDistance_comm
    (SubnormalizedState.ofStateScale φ.state s hs0 hs1)
    (SubnormalizedState.ofStateScale ψ.state s hs0 hs1)
  linarith

/-- Radius form of the scaled single-radius transfer: if the scaled sources
are within `ε'`, the precomposed Alice-local map is `η + ε'` accurate on the
scaled original, never `η + 2 ε'`. -/
theorem scaled_exists_precomposed_AliceLocal_single_radius
    {X : Type u} {R : Type v}
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (ψ φ : PureVector (Prod X R)) (V : ReferenceIsometry X X)
    (hφ : φ = V.applyPureVector ψ)
    (E : MatrixMap X X) (hE : MatrixMap.TraceNonincreasingCP E)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {η ε' : ℝ}
    (hη : ((SubnormalizedState.ofStateScale φ.state s hs0 hs1).applyTraceNonincreasingCP
        (MatrixMap.kron E (Channel.idChannel R).map)
        (MatrixMap.traceNonincreasingCP_kron_id (a := R) hE)).purifiedDistance
        (SubnormalizedState.ofStateScale φ.state s hs0 hs1) ≤ η)
    (hdist : (SubnormalizedState.ofStateScale ψ.state s hs0 hs1).purifiedDistance
        (SubnormalizedState.ofStateScale φ.state s hs0 hs1) ≤ ε') :
    ((SubnormalizedState.ofStateScale ψ.state s hs0 hs1).applyTraceNonincreasingCP
        (MatrixMap.kron (precomposeLocal E V) (Channel.idChannel R).map)
        (MatrixMap.traceNonincreasingCP_kron_id (a := R)
          (precomposeLocal_traceNonincreasingCP E hE V))).purifiedDistance
        (SubnormalizedState.ofStateScale ψ.state s hs0 hs1) ≤ η + ε' := by
  have h := scaled_single_radius_AliceLocal_transfer ψ φ V hφ E hE hs0 hs1 hη
  linarith

end

end QIT.SplittingFixedReference
