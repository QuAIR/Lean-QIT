/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Asymptotic.MaxInformationAEP
public import QIT.Coding.EntanglementAssisted.Basic
public import QIT.Coding.EntanglementAssisted.Renyi.Petz.Additivity
public import QIT.Core.Channel
public import QIT.Core.Pure
public import QIT.Core.State
public import QIT.Protocols.StateSplitting.Converse
public import QIT.Protocols.ReverseShannon.Rate.Schedule

/-!
# Branchwise AEP at the schedule, output-first orientation

Orientation convention.  For `ρ : SubnormalizedState (Prod α β)` the library's
`SubnormalizedState.smoothMaxInformationE` is `I_max(α : β)_ρ = inf_{σ_β} D_max(ρ ‖ ρ_α ⊗ σ_β)`:
the **first** system `α` keeps its own marginal, the second system `β` is replaced by the
product side state.  In `finiteNAEP_max_information_uniform_o_of_ge` the state is
`ρ.tensorPowerBipartite n : State (Prod (TensorPower a n) (TensorPower b n))`, so the
first system is `a` and the dimension constant is `log₂ (2 √|a| + 1)`.  The state-splitting
cost bounds of [BertaChristandlRenner2009Qrst, QRST_v18.tex:631-696] need `I_max(B : A R')`
with the channel output `B` first, so the AEP is applied with `a := B` (output) and
`b := A` (reference); the output dimension, not the input dimension, governs the constant.

The CKR branches `ω : PureVector (Prod a a)` are fed to `N^{⊗n} ⊗ id` with the **first**
factor of each copy through the channel (the layout of
`QIT.FiniteBlock.ckrIdealStateSplittingTargetMarginal`), so the single-copy branch output in
the output-first orientation is `(N ⊗ id_a)(ω.state) : State (Prod b a)`.

-/

@[expose] public section

open Filter

namespace QIT.ReverseShannonRate

noncomputable section

universe u v w

section Branch

variable {a : Type u} {b : Type v} {r : Type w}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b] [Nonempty b]
variable [Fintype r] [DecidableEq r]

/-! ### (2.1) The AEP at the schedule, output first -/

omit [DecidableEq a] [Nonempty a] in
/-- The finite-block AEP at the patched schedule, with the channel output `b`
as the first (conditioning) system: for `0 < β ≤ 1` and every `μ > 0` there is a
threshold, depending only on `μ`, `β`, `a`, `b`, from which on the `scheduleRadius`-smooth
max-information `I_max^{ε_n}(b^n : r^n)` of every product state `ρ^{⊗ n}` is at most
`n (I(ρ) + μ)`.  (`|B| ≥ 2` is not needed here: the patched schedule is an admissible
radius for every `|B|`; only its identification with the raw radius needs `|B| ≥ 2`.) -/
theorem aep_schedule_outputFirst {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ρ : State (Prod b r),
      (ρ.tensorPowerBipartite n).toSubnormalized.smoothMaxInformationE
          (scheduleRadius a b β n) (le_of_lt (scheduleRadius_pos a b hβ0 n)) ≤
        ↑((n : ℝ) * (mutualInformation ρ + μ)) := by
  have hβ0' : 0 < β / 2 := by linarith
  have hβ1' : β / 2 ≤ 1 := by linarith
  exact finiteNAEP_max_information_uniform_o_of_ge (a := b) (b := r) hβ0' hβ1' hμ
    (fun n => scheduleRadius_pos a b hβ0 n) (fun n => scheduleRadius_lt_one a b hβ1 n)
    (Filter.Eventually.of_forall fun n => halfPoly_le_scheduleRadius a b β n)

/-! ### (2.2) Mutual information of a branch output -/

omit [Nonempty a] [Nonempty b] in
/-- Swapping the two systems leaves the mutual information unchanged. -/
theorem mutualInformation_reindex_prodComm (ρ : State (Prod a b)) :
    mutualInformation (ρ.reindex (Equiv.prodComm a b)) = mutualInformation ρ := by
  have hA : (ρ.reindex (Equiv.prodComm a b)).marginalA = ρ.marginalB := by
    apply State.ext
    ext i j
    simp [State.marginalA, State.marginalB, State.reindex, partialTraceB, partialTraceA,
      Equiv.prodComm]
  have hB : (ρ.reindex (Equiv.prodComm a b)).marginalB = ρ.marginalA := by
    apply State.ext
    ext i j
    simp [State.marginalA, State.marginalB, State.reindex, partialTraceB, partialTraceA,
      Equiv.prodComm]
  unfold mutualInformation
  rw [hA, hB, State.vonNeumann_reindex, add_comm]

/-- Applying a channel to a normalized state, viewed as a subnormalized state. -/
theorem toSubnormalized_applyChannel {α : Type u} {γ : Type w} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] (ρ : State α) (Φ : Channel α γ) :
    ρ.toSubnormalized.applyChannel Φ = (Φ.applyState ρ).toSubnormalized := by
  apply SubnormalizedState.ext
  rfl

/-- The single-copy branch output in the channel-output-first orientation `B : A`: the
channel acts on the first factor of the branch and the reference copy is the second
factor, matching the input layout of `N.tensorPower n ⊗ id` on the CKR branches. -/
def branchOutputState (N : Channel a b) (ω : PureVector (Prod a a)) : State (Prod b a) :=
  (N.prod (Channel.idChannel a)).applyState ω.state

omit [Nonempty a] [Nonempty b] in
/-- Swapping input and output: `(N ⊗ id)(ω)` is the swapped image of the
reference-first output of `N` on the swapped branch. -/
theorem branchOutputState_reindex_prodComm (N : Channel a b)
    (ω : PureVector (Prod a a)) :
    (branchOutputState N ω).reindex (Equiv.prodComm b a) =
      N.entanglementAssistedOutputState (ω.reindex (Equiv.prodComm a a)) := by
  have h := applyChannel_prod_reindex_prodComm (A := a) (B := a) (C := b) (D := a)
    (ρ := ω.state.toSubnormalized) (Φ := N) (Ψ := Channel.idChannel a)
  have h1 : ω.state.toSubnormalized.applyChannel (N.prod (Channel.idChannel a)) =
      (branchOutputState N ω).toSubnormalized :=
    toSubnormalized_applyChannel _ _
  have h3state : ((Channel.idChannel a).prod N).applyState
      (ω.state.reindex (Equiv.prodComm a a)) =
      N.entanglementAssistedOutputState (ω.reindex (Equiv.prodComm a a)) := by
    unfold Channel.entanglementAssistedOutputState
    rw [PureVector.reindex_state]
  have h3 : (ω.state.toSubnormalized.reindex (Equiv.prodComm a a)).applyChannel
      ((Channel.idChannel a).prod N) =
      (N.entanglementAssistedOutputState (ω.reindex (Equiv.prodComm a a))).toSubnormalized := by
    rw [← State.toSubnormalized_reindex, toSubnormalized_applyChannel, h3state]
  rw [h1, h3] at h
  rw [← State.toSubnormalized_reindex] at h
  exact State.ext (congrArg SubnormalizedState.matrix h)

omit [Nonempty b] in
/-- The mutual information of the output-first single-copy branch output is at
most the entanglement-assisted information `I(N)`.  The branch is swapped into the
reference-first layout of `Channel.entanglementAssistedOutputState`, and the supremum
defining `I(N)` ranges over all pure states, swapped ones included. -/
theorem mutualInformation_branchOutputState_le (N : Channel a b)
    (ω : PureVector (Prod a a)) :
    mutualInformation (branchOutputState N ω) ≤ N.entanglementAssistedInformation := by
  rw [← mutualInformation_reindex_prodComm (a := b) (b := a) (branchOutputState N ω),
    branchOutputState_reindex_prodComm]
  exact N.entanglementAssistedMutualInformation_le_information _

/-! ### (2.3) Tensor-power identification -/

omit [Nonempty a] [Nonempty b] in
/-- One more block of the output-first branch output: applying `N^{⊗(n+1)} ⊗ id` to a
regrouped product equals the regrouped product of the one-copy and `n`-copy outputs. -/
theorem applyState_prod_idChannel_succ_reindex (N : Channel a b) (n : ℕ)
    (ρ : State (Prod a a)) (σ : State (Prod (TensorPower a n) (TensorPower a n))) :
    ((N.tensorPower (n + 1)).prod (Channel.idChannel (TensorPower a (n + 1)))).applyState
        ((ρ.prod σ).reindex (State.tensorPowerBipartiteSuccEquiv a a n)) =
      (((N.prod (Channel.idChannel a)).applyState ρ).prod
        (((N.tensorPower n).prod (Channel.idChannel (TensorPower a n))).applyState σ)).reindex
        (State.tensorPowerBipartiteSuccEquiv b a n) := by
  set_option maxHeartbeats 800000 in
  apply State.ext
  ext x y
  rcases x with ⟨xB, xR⟩
  rcases y with ⟨yB, yR⟩
  rcases xB with ⟨xB0, xBs⟩
  rcases xR with ⟨xR0, xRs⟩
  rcases yB with ⟨yB0, yBs⟩
  rcases yR with ⟨yR0, yRs⟩
  simp only [Channel.applyState, Channel.prod, State.reindex_matrix,
    State.prod_matrix_kronecker, Matrix.submatrix_apply]
  rw [Channel.tensorPower_succ]
  rw [MatrixMap.kron_idChannel_apply_slice]
  have hslice :
      (fun i i' => Matrix.kronecker ρ.matrix σ.matrix |>.submatrix
          (State.tensorPowerBipartiteSuccEquiv a a n).symm
          (State.tensorPowerBipartiteSuccEquiv a a n).symm (i, (xR0, xRs)) (i', (yR0, yRs))) =
        Matrix.kronecker
          (fun i i' => ρ.matrix (i, xR0) (i', yR0))
          (fun is is' => σ.matrix (is, xRs) (is', yRs)) := by
    ext ⟨i0, is⟩ ⟨i'0, is'⟩
    rfl
  rw [hslice]
  change MatrixMap.kron N.map (N.tensorPower n).map
      (Matrix.kronecker (fun i i' => ρ.matrix (i, xR0) (i', yR0))
        (fun is is' => σ.matrix (is, xRs) (is', yRs))) (xB0, xBs) (yB0, yBs) = _
  have hk : MatrixMap.kron N.map (N.tensorPower n).map
      (Matrix.kronecker (fun i i' => ρ.matrix (i, xR0) (i', yR0))
        (fun is is' => σ.matrix (is, xRs) (is', yRs))) (xB0, xBs) (yB0, yBs) =
      (N.map (fun i i' => ρ.matrix (i, xR0) (i', yR0)) xB0 yB0) *
        ((N.tensorPower n).map (fun is is' => σ.matrix (is, xRs) (is', yRs)) xBs yBs) :=
    congrFun (congrFun
      (MatrixMap.kron_apply_kronecker N.map (N.tensorPower n).map _ _) (xB0, xBs)) (yB0, yBs)
  rw [hk]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply,
    MatrixMap.kron_idChannel_apply_slice]
  rfl

omit [Nonempty a] [Nonempty b] in
/-- Tensor-power identification, output first: the output of
`N^{⊗ n} ⊗ id_{A^n}` on the `n`-th bipartite tensor power of the branch is exactly the
`n`-th bipartite tensor power of the output-first single-copy branch state
`(N ⊗ id_a)(ω.state) : State (Prod b a)`, both on `B^n × A^n`.  No unproved rewrite is
involved: this is the entrywise induction of
`Channel.hypothesisTestingOutputState_tensorPowerBipartite` carried out in the swapped
orientation. -/
theorem tensorPower_branchOutputState (N : Channel a b) (ω : PureVector (Prod a a))
    (n : ℕ) :
    ((N.tensorPower n).prod (Channel.idChannel (TensorPower a n))).applyState
        (ω.state.tensorPowerBipartite n) =
      (branchOutputState N ω).tensorPowerBipartite n := by
  induction n with
  | zero => exact State.prod_punit_ext _ _
  | succ n ih =>
    rw [State.tensorPowerBipartite_succ, applyState_prod_idChannel_succ_reindex, ih,
      State.tensorPowerBipartite_succ]
    rfl

/-! ### (2.4) Branchwise uniform bound -/

/-- Branchwise uniform AEP bound at the schedule, output first: for every
`μ > 0` there is a threshold `n₀` depending only on `μ`, `β`, `a`, `b` such that for all
`n ≥ n₀` and **every** pure branch `ω`, the `scheduleRadius`-smooth max-information
`I_max^{ε_n}(B^n : A^n)` of the branch output is at most `n (I(N) + μ)`.  The uniformity
over `ω` is explicit: the threshold is chosen before `ω`. -/
theorem aep_branchOutput_schedule {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (N : Channel a b) {μ : ℝ} (hμ : 0 < μ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ω : PureVector (Prod a a),
      (((N.tensorPower n).prod (Channel.idChannel (TensorPower a n))).applyState
          (ω.state.tensorPowerBipartite n)).toSubnormalized.smoothMaxInformationE
          (scheduleRadius a b β n) (le_of_lt (scheduleRadius_pos a b hβ0 n)) ≤
        ↑((n : ℝ) * (N.entanglementAssistedInformation + μ)) := by
  obtain ⟨n₀, hn₀⟩ := aep_schedule_outputFirst (a := a) (b := b) (r := a) hβ0 hβ1 hμ
  refine ⟨n₀, fun n hn ω => ?_⟩
  have h1 := hn₀ n hn (branchOutputState N ω)
  rw [← tensorPower_branchOutputState N ω n] at h1
  refine h1.trans ?_
  rw [EReal.coe_le_coe_iff]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mutualInformation_branchOutputState_le N ω) (le_refl μ)) (by positivity)

end Branch

end

end QIT.ReverseShannonRate
