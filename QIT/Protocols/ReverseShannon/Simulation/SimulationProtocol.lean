/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Simulation.SymmetrizedProtocol
public import QIT.Protocols.ReverseShannon.Simulation.PostSelection
public import QIT.Protocols.ReverseShannon.Simulation.ErrorLimit

/-!
# Reverse Shannon simulation — Simulation Protocol
-/

@[expose] public section

open QIT QIT.ReverseShannonPermutation QIT.ReverseShannonSimulation QIT.ReverseShannonPostSelection TeleportationSimulation
open QIT.ReverseShannonEstimates
open QIT.ReverseShannonRate
open scoped ComplexOrder MatrixOrder BigOperators

noncomputable section

namespace QIT.ReverseShannonPermutation

universe u v w x y z s t m o p l

/-! ### Diamond-norm symmetry and retargeting -/

section Retarget

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The unhalved diamond value is symmetric in its two channels (local
helper; the library exposes no `diamondNorm_comm`). -/
theorem diamondNorm_comm [Nonempty a] (Φ Ψ : Channel a b) :
    Φ.diamondNorm Ψ = Ψ.diamondNorm Φ := by
  unfold Channel.diamondNorm
  have hrange :
      (Set.range fun ω : State (Prod a a) =>
        traceNormDistance ((Φ.prod (Channel.idChannel a)).applyState ω).matrix
          ((Ψ.prod (Channel.idChannel a)).applyState ω).matrix) =
      (Set.range fun ω : State (Prod a a) =>
        traceNormDistance ((Ψ.prod (Channel.idChannel a)).applyState ω).matrix
          ((Φ.prod (Channel.idChannel a)).applyState ω).matrix) := by
    apply Set.ext
    intro r
    constructor
    · rintro ⟨ω, rfl⟩
      exact ⟨ω, traceNormDistance_comm _ _⟩
    · rintro ⟨ω, rfl⟩
      exact ⟨ω, (traceNormDistance_comm _ _).symm⟩
  rw [hrange]

/-- Congruence of the diamond value in its first argument. -/
theorem diamondNorm_congr_left [Nonempty a] {Φ Ψ : Channel a b} (h : Φ = Ψ)
    (Θ : Channel a b) : Φ.diamondNorm Θ = Ψ.diamondNorm Θ :=
  congrArg (fun X : Channel a b => X.diamondNorm Θ) h

variable {x : Type w} {q : Type y} {tA : Type z} {tB : Type s}
variable {ea : Type t} {eb : Type m} {pa : Type o} {pb : Type p}
variable [Fintype x] [Fintype q] [DecidableEq q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable {E E' : Channel a b}

/-- Change only the reference channel of a one-shot protocol; every physical
field (resource, instrument, Bob channels, realization and its pinning proof)
is copied unchanged. -/
def retarget (E : Channel a b)
    (Q : ReverseShannonOneShotProtocol E' x q tA tB ea eb pa pb) :
    ReverseShannonOneShotProtocol E x q tA tB ea eb pa pb where
  resource := Q.resource
  aliceInstrument := Q.aliceInstrument
  bobChannel := Q.bobChannel
  realization := Q.realization
  realization_map := Q.realization_map

@[simp] theorem retarget_inducedChannel (E : Channel a b)
    (Q : ReverseShannonOneShotProtocol E' x q tA tB ea eb pa pb) :
    (retarget E Q).inducedChannel = Q.realization := rfl

theorem retarget_diamondError [Nonempty a] (E : Channel a b)
    (Q : ReverseShannonOneShotProtocol E' x q tA tB ea eb pa pb) :
    (retarget E Q).diamondError = Channel.diamondNorm Q.realization E := rfl

theorem retarget_quantumCommunicationCost (E : Channel a b)
    (Q : ReverseShannonOneShotProtocol E' x q tA tB ea eb pa pb) :
    (retarget E Q).quantumCommunicationCost = Q.quantumCommunicationCost := rfl

theorem retarget_classicalCommunicationCost (E : Channel a b)
    (Q : ReverseShannonOneShotProtocol E' x q tA tB ea eb pa pb) :
    (retarget E Q).classicalCommunicationCost = Q.classicalCommunicationCost := rfl

theorem retarget_embezzlingAccuracy (E : Channel a b)
    (Q : ReverseShannonOneShotProtocol E' x q tA tB ea eb pa pb) :
    (retarget E Q).embezzlingAccuracy = Q.embezzlingAccuracy := rfl

end Retarget

/-! ### The symmetrized CKR state-splitting simulator as a physical protocol -/

section CKRApply

variable {a : Type u} {b : Type v} {q : Type w} {tA : Type x} {tB : Type y}
variable {ea : Type z} {eb : Type s} {pa : Type t} {pb : Type p}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b] [Nonempty b]
variable [Fintype q] [DecidableEq q] [Nonempty q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable (N : Channel a b) (n : ℕ)
variable (S : StateSplittingProtocol
  (TensorPower (Prod a b) n) (TensorPower b n)
  (Prod (TensorPower a n) (ckrPurifyingRegister a n))
  q tA tB ea eb pa pb (FiniteBlock.ckrStateSplittingSourceVector N n) 1)

/-- The A4 simulator's realization is literally the A4 simulator channel. -/
theorem ckrStateSplittingSimulationProtocol_realization :
    (ckrStateSplittingSimulationProtocol N n S).realization =
      ckrStateSplittingSimulationChannel N n S :=
  (ReverseShannonOneShotProtocol.inducedChannel_eq _).trans
    (ckrStateSplittingSimulationProtocol_inducedChannel N n S)

/-- The shared-seed lift of the A4 simulator driven by an arbitrary joint law
`r` on the pair of shared permutations, retargeted at `N^⊗n`.  The transcript
and the quantum wire are those of the A4 protocol; the seed pair lives in the
augmented resource registers, not on any communication wire. -/
def ckrRandomlyPermutedSimulationProtocol
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ) (hr : ∀ σ, 0 ≤ r σ)
    (hrsum : ∑ σ, r σ = 1) :
    ReverseShannonOneShotProtocol (N.tensorPower n) (TeleportationTranscript q) PUnit.{w + 1}
      (Prod (TensorPower (Prod a b) n) tA) tB
      (Prod (Prod ea q) (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)))
      (Prod (Prod eb q) (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))) pa pb :=
  retarget (N.tensorPower n)
    (liftProtocol (ckrStateSplittingSimulationProtocol N n S) r hr hrsum Prod.fst
      (fun σ => σ.2⁻¹))

set_option maxHeartbeats 1600000 in
/-- The realization of the lifted A4 protocol equals the randomly permuted A4
simulator channel (definitional core of the induced-channel identity). -/
theorem liftProtocol_ckr_realization (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ σ, 0 ≤ r σ) (hrsum : ∑ σ, r σ = 1) :
    (liftProtocol (ckrStateSplittingSimulationProtocol N n S) r hr hrsum Prod.fst
      (fun σ => σ.2⁻¹)).realization =
      Channel.randomlyPermutedChannel n (ckrStateSplittingSimulationChannel N n S) r hr hrsum :=
  (liftRealization_eq_randomlyPermutedChannel (ckrStateSplittingSimulationProtocol N n S) r hr hrsum).trans
    (congrArg
      (fun Φ : Channel (TensorPower a n) (TensorPower b n) =>
        Channel.randomlyPermutedChannel n Φ r hr hrsum)
      (ckrStateSplittingSimulationProtocol_realization N n S))

theorem ckrRandomlyPermutedSimulationProtocol_inducedChannel
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ) (hr : ∀ σ, 0 ≤ r σ)
    (hrsum : ∑ σ, r σ = 1) :
    (ckrRandomlyPermutedSimulationProtocol N n S r hr hrsum).inducedChannel =
      Channel.randomlyPermutedChannel n (ckrStateSplittingSimulationChannel N n S) r hr hrsum :=
  liftProtocol_ckr_realization N n S r hr hrsum

theorem ckrRandomlyPermutedSimulationProtocol_diamondError
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ) (hr : ∀ σ, 0 ≤ r σ)
    (hrsum : ∑ σ, r σ = 1) :
    (ckrRandomlyPermutedSimulationProtocol N n S r hr hrsum).diamondError =
      (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n (ckrStateSplittingSimulationChannel N n S) r hr hrsum) :=
  (diamondNorm_congr_left (liftProtocol_ckr_realization N n S r hr hrsum) (N.tensorPower n)).trans
    (diamondNorm_comm _ _)

/-- The transcript is the A4 Bell transcript and the quantum wire is trivial:
the seed lift changes neither. -/
theorem ckrRandomlyPermutedSimulationProtocol_quantumCommunicationCost
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ) (hr : ∀ σ, 0 ≤ r σ)
    (hrsum : ∑ σ, r σ = 1) :
    (ckrRandomlyPermutedSimulationProtocol N n S r hr hrsum).quantumCommunicationCost = 0 :=
  (liftProtocol_quantumCommunicationCost (ckrStateSplittingSimulationProtocol N n S) r hr hrsum Prod.fst (fun σ => σ.2⁻¹)).trans
    (ckrStateSplittingSimulationProtocol_quantumCost N n S)

theorem ckrRandomlyPermutedSimulationProtocol_classicalCommunicationCost
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ) (hr : ∀ σ, 0 ≤ r σ)
    (hrsum : ∑ σ, r σ = 1) :
    (ckrRandomlyPermutedSimulationProtocol N n S r hr hrsum).classicalCommunicationCost =
      2 * log2 (Fintype.card q : ℝ) :=
  (liftProtocol_classicalCommunicationCost (ckrStateSplittingSimulationProtocol N n S) r hr hrsum Prod.fst (fun σ => σ.2⁻¹)).trans
    (ckrStateSplittingSimulationProtocol_classicalCost N n S)

theorem ckrRandomlyPermutedSimulationProtocol_embezzlingAccuracy
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ) (hr : ∀ σ, 0 ≤ r σ)
    (hrsum : ∑ σ, r σ = 1) :
    (ckrRandomlyPermutedSimulationProtocol N n S r hr hrsum).embezzlingAccuracy =
      S.resource.accuracy :=
  (liftProtocol_embezzlingAccuracy (ckrStateSplittingSimulationProtocol N n S) r hr hrsum Prod.fst (fun σ => σ.2⁻¹)).trans
    (ckrStateSplittingSimulationProtocol_embezzlingAccuracy N n S)

/-- **Full unhalved diamond error of the physical protocol**, general law: the
post-selection factor times twice the state-splitting envelope, plus the
permutation-law `L¹` defect.  The error is that of the actual protocol against
`N^⊗n`; the hypothesis is the explicit state-splitting error bound. -/
theorem ckrRandomlyPermutedSimulationProtocol_diamondError_le_of_error
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ) (hr : ∀ σ, 0 ≤ r σ)
    (hrsum : ∑ σ, r σ = 1) {eps eps' delta : ℝ}
    (hsplitting : S.purifiedError ≤ stateSplittingErrorEnvelope b n eps eps' delta) :
    (ckrRandomlyPermutedSimulationProtocol N n S r hr hrsum).diamondError ≤
      postSelectionFactor a n * (2 * stateSplittingErrorEnvelope b n eps eps' delta) +
        permutationL1Defect n r := by
  rw [ckrRandomlyPermutedSimulationProtocol_diamondError N n S r hr hrsum]
  exact diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_le_of_error
    (N := N) (n := n) (P := S) r hr hrsum hsplitting

/-- Source-schedule form of the error bound for the physical protocol. -/
theorem ckrRandomlyPermutedSimulationProtocol_diamondError_le_source_schedule
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ) (hr : ∀ σ, 0 ≤ r σ)
    (hrsum : ∑ σ, r σ = 1) {radius : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hsplitting : S.purifiedError ≤
      stateSplittingErrorEnvelope b n radius radius
        (radius / ((n : ℝ) * log2 (Fintype.card b : ℝ)))) :
    (ckrRandomlyPermutedSimulationProtocol N n S r hr hrsum).diamondError ≤
      postSelectionFactor a n * (6 * radius + 2 * dimensionDecay b n) +
        permutationL1Defect n r := by
  rw [ckrRandomlyPermutedSimulationProtocol_diamondError N n S r hr hrsum]
  exact diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_le_source_schedule
    (N := N) (n := n) (P := S) r hr hrsum hn hb hsplitting

/-- Radius-budgeted `β + L¹` bound for the physical protocol. -/
theorem ckrRandomlyPermutedSimulationProtocol_diamondError_le_beta_of_radius_budget
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ) (hr : ∀ σ, 0 ≤ r σ)
    (hrsum : ∑ σ, r σ = 1) {β radius : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hsplitting : S.purifiedError ≤
      stateSplittingErrorEnvelope b n radius radius
        (radius / ((n : ℝ) * log2 (Fintype.card b : ℝ))))
    (hradius : radius ≤
      (1 / 6 : ℝ) * β * (postSelectionFactor a n)⁻¹ - (1 / 3 : ℝ) * dimensionDecay b n) :
    (ckrRandomlyPermutedSimulationProtocol N n S r hr hrsum).diamondError ≤
      β + permutationL1Defect n r := by
  rw [ckrRandomlyPermutedSimulationProtocol_diamondError N n S r hr hrsum]
  exact diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_le_beta_of_radius_budget
    (N := N) (n := n) (P := S) r hr hrsum hn hb hsplitting hradius

/-- The ideal shared-randomness law: Alice and Bob share the maximally
entangled seed on the permutation group and apply the same permutation. -/
def ckrSymmetrizedSimulationProtocol :
    ReverseShannonOneShotProtocol (N.tensorPower n) (TeleportationTranscript q) PUnit.{w + 1}
      (Prod (TensorPower (Prod a b) n) tA) tB
      (Prod (Prod ea q) (Equiv.Perm (Fin n))) (Prod (Prod eb q) (Equiv.Perm (Fin n))) pa pb :=
  retarget (N.tensorPower n)
    (liftProtocol (ckrStateSplittingSimulationProtocol N n S)
      (Channel.uniformPermutationWeights n) (Channel.uniformPermutationWeights_nonneg n)
      (Channel.uniformPermutationWeights_sum n) id (fun σ => σ⁻¹))

set_option maxHeartbeats 1600000 in
/-- The realization of the ideally lifted A4 protocol equals the symmetrized A4
simulator channel. -/
theorem liftProtocol_ckr_realization_ideal :
    (liftProtocol (ckrStateSplittingSimulationProtocol N n S)
      (Channel.uniformPermutationWeights n) (Channel.uniformPermutationWeights_nonneg n)
      (Channel.uniformPermutationWeights_sum n) id (fun σ => σ⁻¹)).realization =
      Channel.symmetrizedChannel n (ckrStateSplittingSimulationChannel N n S) :=
  (liftRealization_symmetrizedChannel (ckrStateSplittingSimulationProtocol N n S)).trans
    (congrArg
      (fun Φ : Channel (TensorPower a n) (TensorPower b n) =>
        Channel.symmetrizedChannel n Φ)
      (ckrStateSplittingSimulationProtocol_realization N n S))

theorem ckrSymmetrizedSimulationProtocol_inducedChannel :
    (ckrSymmetrizedSimulationProtocol N n S).inducedChannel =
      Channel.symmetrizedChannel n (ckrStateSplittingSimulationChannel N n S) :=
  liftProtocol_ckr_realization_ideal N n S

theorem ckrSymmetrizedSimulationProtocol_diamondError :
    (ckrSymmetrizedSimulationProtocol N n S).diamondError =
      (N.tensorPower n).diamondNorm
        (Channel.symmetrizedChannel n (ckrStateSplittingSimulationChannel N n S)) :=
  (diamondNorm_congr_left (liftProtocol_ckr_realization_ideal N n S) (N.tensorPower n)).trans
    (diamondNorm_comm _ _)

theorem ckrSymmetrizedSimulationProtocol_quantumCommunicationCost :
    (ckrSymmetrizedSimulationProtocol N n S).quantumCommunicationCost = 0 :=
  (liftProtocol_quantumCommunicationCost (ckrStateSplittingSimulationProtocol N n S) (Channel.uniformPermutationWeights n) (Channel.uniformPermutationWeights_nonneg n) (Channel.uniformPermutationWeights_sum n) id (fun σ => σ⁻¹)).trans
    (ckrStateSplittingSimulationProtocol_quantumCost N n S)

theorem ckrSymmetrizedSimulationProtocol_classicalCommunicationCost :
    (ckrSymmetrizedSimulationProtocol N n S).classicalCommunicationCost =
      2 * log2 (Fintype.card q : ℝ) :=
  (liftProtocol_classicalCommunicationCost (ckrStateSplittingSimulationProtocol N n S) (Channel.uniformPermutationWeights n) (Channel.uniformPermutationWeights_nonneg n) (Channel.uniformPermutationWeights_sum n) id (fun σ => σ⁻¹)).trans
    (ckrStateSplittingSimulationProtocol_classicalCost N n S)

theorem ckrSymmetrizedSimulationProtocol_embezzlingAccuracy :
    (ckrSymmetrizedSimulationProtocol N n S).embezzlingAccuracy = S.resource.accuracy :=
  (liftProtocol_embezzlingAccuracy (ckrStateSplittingSimulationProtocol N n S) (Channel.uniformPermutationWeights n) (Channel.uniformPermutationWeights_nonneg n) (Channel.uniformPermutationWeights_sum n) id (fun σ => σ⁻¹)).trans
    (ckrStateSplittingSimulationProtocol_embezzlingAccuracy N n S)

/-- **Full unhalved diamond error of the symmetrized physical protocol**: with
the raw-radius source-schedule envelope satisfied by the state-splitting
protocol, the error against `N^⊗n` is at most `β` (the `L¹` defect vanishes for
the ideal law). -/
theorem ckrSymmetrizedSimulationProtocol_diamondError_le_rawRadius
    {β : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hsplitting : S.purifiedError ≤
      stateSplittingErrorEnvelope b n (rawRadius a b β n) (rawRadius a b β n)
        (rawRadius a b β n / ((n : ℝ) * log2 (Fintype.card b : ℝ)))) :
    (ckrSymmetrizedSimulationProtocol N n S).diamondError ≤ β := by
  rw [ckrSymmetrizedSimulationProtocol_diamondError N n S]
  exact diamondNorm_symmetrizedChannel_ckrStateSplittingSimulationChannel_rawRadius_le_beta
    (N := N) (n := n) (P := S) hn hb hsplitting

/-- Radius-budgeted form for the symmetrized physical protocol. -/
theorem ckrSymmetrizedSimulationProtocol_diamondError_le_beta_of_radius_budget
    {β radius : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hsplitting : S.purifiedError ≤
      stateSplittingErrorEnvelope b n radius radius
        (radius / ((n : ℝ) * log2 (Fintype.card b : ℝ))))
    (hradius : radius ≤
      (1 / 6 : ℝ) * β * (postSelectionFactor a n)⁻¹ - (1 / 3 : ℝ) * dimensionDecay b n) :
    (ckrSymmetrizedSimulationProtocol N n S).diamondError ≤ β := by
  rw [ckrSymmetrizedSimulationProtocol_diamondError N n S]
  exact diamondNorm_symmetrizedChannel_ckrStateSplittingSimulationChannel_le_beta_of_radius_budget
    (N := N) (n := n) (P := S) hn hb hsplitting hradius

/-- Patched-schedule form for the symmetrized physical protocol. -/
theorem ckrSymmetrizedSimulationProtocol_diamondError_scheduleRadius_le_beta
    {β : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hsched : scheduleRadius a b β n = rawRadius a b β n)
    (hsplitting : S.purifiedError ≤
      stateSplittingErrorEnvelope b n (scheduleRadius a b β n) (scheduleRadius a b β n)
        (blockDelta a b β n)) :
    (ckrSymmetrizedSimulationProtocol N n S).diamondError ≤ β := by
  rw [ckrSymmetrizedSimulationProtocol_diamondError N n S]
  exact diamondNorm_symmetrizedChannel_ckrStateSplittingSimulationChannel_scheduleRadius_le_beta_of_eq_raw
    (N := N) (n := n) (P := S) hn hb hsched hsplitting

/-! ### Protocol-level asymptotic corollary -/

/-- The symmetrized A4 protocols over a chosen family of state-splitting
protocols form a reverse Shannon simulation sequence for `N`: the transcript is
the `2·log₂|q|` Bell transcript, the quantum wire is trivial, and the shared
permutation seed lives in the augmented resource.  The hypotheses are explicit:
a nontrivial output alphabet, a vanishing budget `β`, and the raw-radius envelope
for every blocklength `n ≥ 1`. -/
def ckrSymmetrizedSimulationSequence
    (hb : 2 ≤ Fintype.card b) {β : ℕ → ℝ}
    (hβ : Filter.Tendsto β Filter.atTop (nhds 0))
    (S : (n : ℕ) → StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (Prod (TensorPower a n) (ckrPurifyingRegister a n))
      q tA tB ea eb pa pb (FiniteBlock.ckrStateSplittingSourceVector N n) 1)
    (hP : ∀ n : ℕ, 1 ≤ n → (S n).purifiedError ≤
      stateSplittingErrorEnvelope b n (rawRadius a b (β n) n) (rawRadius a b (β n) n)
        (rawRadius a b (β n) n / ((n : ℝ) * log2 (Fintype.card b : ℝ)))) :
    ReverseShannonSimulationSequence N (fun _ => TeleportationTranscript q)
      (fun _ => PUnit.{w + 1}) (fun n => Prod (TensorPower (Prod a b) n) tA) (fun _ => tB)
      (fun n => Prod (Prod ea q) (Equiv.Perm (Fin n)))
      (fun n => Prod (Prod eb q) (Equiv.Perm (Fin n))) (fun _ => pa) (fun _ => pb) where
  protocol n := ckrSymmetrizedSimulationProtocol N n (S n)
  error_tendsto_zero := by
    have hbound : ∀ᶠ n in Filter.atTop,
        (ckrSymmetrizedSimulationProtocol N n (S n)).diamondError ≤ β n := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      exact ckrSymmetrizedSimulationProtocol_diamondError_le_rawRadius N n (S n) hn hb (hP n hn)
    have hnonneg : ∀ᶠ n in Filter.atTop,
        0 ≤ (ckrSymmetrizedSimulationProtocol N n (S n)).diamondError :=
      Filter.Eventually.of_forall fun n =>
        (ckrSymmetrizedSimulationProtocol N n (S n)).diamondError_nonneg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hβ hnonneg hbound

theorem ckrSymmetrizedSimulationSequence_classicalCommunicationCost
    (hb : 2 ≤ Fintype.card b) {β : ℕ → ℝ}
    (hβ : Filter.Tendsto β Filter.atTop (nhds 0))
    (S : (n : ℕ) → StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (Prod (TensorPower a n) (ckrPurifyingRegister a n))
      q tA tB ea eb pa pb (FiniteBlock.ckrStateSplittingSourceVector N n) 1)
    (hP : ∀ n : ℕ, 1 ≤ n → (S n).purifiedError ≤
      stateSplittingErrorEnvelope b n (rawRadius a b (β n) n) (rawRadius a b (β n) n)
        (rawRadius a b (β n) n / ((n : ℝ) * log2 (Fintype.card b : ℝ)))) (n : ℕ) :
    ((ckrSymmetrizedSimulationSequence N hb hβ S hP).protocol n).classicalCommunicationCost =
      2 * log2 (Fintype.card q : ℝ) :=
  ckrSymmetrizedSimulationProtocol_classicalCommunicationCost N n (S n)

theorem ckrSymmetrizedSimulationSequence_quantumCommunicationCost
    (hb : 2 ≤ Fintype.card b) {β : ℕ → ℝ}
    (hβ : Filter.Tendsto β Filter.atTop (nhds 0))
    (S : (n : ℕ) → StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (Prod (TensorPower a n) (ckrPurifyingRegister a n))
      q tA tB ea eb pa pb (FiniteBlock.ckrStateSplittingSourceVector N n) 1)
    (hP : ∀ n : ℕ, 1 ≤ n → (S n).purifiedError ≤
      stateSplittingErrorEnvelope b n (rawRadius a b (β n) n) (rawRadius a b (β n) n)
        (rawRadius a b (β n) n / ((n : ℝ) * log2 (Fintype.card b : ℝ)))) (n : ℕ) :
    ((ckrSymmetrizedSimulationSequence N hb hβ S hP).protocol n).quantumCommunicationCost = 0 :=
  ckrSymmetrizedSimulationProtocol_quantumCommunicationCost N n (S n)

theorem ckrSymmetrizedSimulationSequence_classicalCommunicationCostAt
    (hb : 2 ≤ Fintype.card b) {β : ℕ → ℝ}
    (hβ : Filter.Tendsto β Filter.atTop (nhds 0))
    (S : (n : ℕ) → StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (Prod (TensorPower a n) (ckrPurifyingRegister a n))
      q tA tB ea eb pa pb (FiniteBlock.ckrStateSplittingSourceVector N n) 1)
    (hP : ∀ n : ℕ, 1 ≤ n → (S n).purifiedError ≤
      stateSplittingErrorEnvelope b n (rawRadius a b (β n) n) (rawRadius a b (β n) n)
        (rawRadius a b (β n) n / ((n : ℝ) * log2 (Fintype.card b : ℝ)))) (n : ℕ) (hn : n ≠ 0) :
    (ckrSymmetrizedSimulationSequence N hb hβ S hP).classicalCommunicationCostAt n =
      2 * log2 (Fintype.card q : ℝ) / (n : ℝ) := by
  unfold ReverseShannonSimulationSequence.classicalCommunicationCostAt
  rw [ite_eq_right hn]
  exact congrArg (fun c : ℝ => c / (n : ℝ)) (teleportationClassicalCost_eq q)

theorem ckrSymmetrizedSimulationSequence_quantumCommunicationCostAt
    (hb : 2 ≤ Fintype.card b) {β : ℕ → ℝ}
    (hβ : Filter.Tendsto β Filter.atTop (nhds 0))
    (S : (n : ℕ) → StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (Prod (TensorPower a n) (ckrPurifyingRegister a n))
      q tA tB ea eb pa pb (FiniteBlock.ckrStateSplittingSourceVector N n) 1)
    (hP : ∀ n : ℕ, 1 ≤ n → (S n).purifiedError ≤
      stateSplittingErrorEnvelope b n (rawRadius a b (β n) n) (rawRadius a b (β n) n)
        (rawRadius a b (β n) n / ((n : ℝ) * log2 (Fintype.card b : ℝ)))) (n : ℕ) (hn : n ≠ 0) :
    (ckrSymmetrizedSimulationSequence N hb hβ S hP).quantumCommunicationCostAt n = 0 := by
  unfold ReverseShannonSimulationSequence.quantumCommunicationCostAt
  rw [ite_eq_right hn]
  change (log2 (Fintype.card PUnit.{w + 1} : ℝ)) / (n : ℝ) = 0
  simp [log2]

end CKRApply

end QIT.ReverseShannonPermutation
