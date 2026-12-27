/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Simulation.Teleportation

/-!
# Reverse Shannon simulation — Dilation
-/

@[expose] public section

open QIT
open scoped ComplexOrder MatrixOrder BigOperators

noncomputable section

universe u v w x y z s t m n o p iu

namespace QIT.ReverseShannonSimulation

open TeleportationSimulation

section Frontend

variable {a : Type u} {b : Type v} {q : Type x} {tA : Type z} {tB : Type s}
variable {ea : Type t} {eb : Type m} {ι : Type iu}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype q] [DecidableEq q] [Nonempty q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype ι] [DecidableEq ι]

/-- Precompose Alice's local operation in a forward circuit with a fixed
channel.  The resource, quantum wire, spectators, and Bob operation are
unchanged. -/
def ForwardQuantumMessageCircuit.precompInput
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb) (D : Channel ι a) :
    ForwardQuantumMessageCircuit ι b q tA tB ea eb where
  resource := C.resource
  alice := C.alice.comp (D.prod (Channel.idChannel ea))
  bob := C.bob

/-- Naturality of appending an arbitrary fixed pure resource. -/
theorem pureResourceAttachChannel_natural_general
    {r : Type w} [Fintype r] [DecidableEq r]
    (D : Channel ι a) (μ : PureVector r) :
    (D.prod (Channel.idChannel r)).comp (pureResourceAttachChannel ι μ) =
      (pureResourceAttachChannel a μ).comp D := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  change (D.prod (Channel.idChannel r)).map
      ((pureResourceAttachChannel ι μ).map X) =
    (pureResourceAttachChannel a μ).map (D.map X)
  rw [pureResourceAttachChannel_map, pureResourceAttachChannel_map]
  change (MatrixMap.kron D.map (Channel.idChannel r).map)
      (Matrix.kronecker X μ.state.matrix) =
    Matrix.kronecker (D.map X) μ.state.matrix
  rw [MatrixMap.kron_apply_kronecker, Channel.idChannel_map_apply]

/-- The association isomorphism used before Alice commutes with acting on the
input register. -/
theorem reverseShannonResourceAttachEquiv_natural
    (D : Channel ι a) :
    ((D.prod (Channel.idChannel ea)).prod (Channel.idChannel eb)).comp
        (Channel.reindex (reverseShannonResourceAttachEquiv ι ea eb)) =
      (Channel.reindex (reverseShannonResourceAttachEquiv a ea eb)).comp
        (D.prod (Channel.idChannel (Prod ea eb))) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  ext ⟨⟨a0, ea0⟩, eb0⟩ ⟨⟨a1, ea1⟩, eb1⟩
  simp only [Channel.comp, LinearMap.comp_apply, Channel.prod,
    Channel.reindex_map_submatrix, MatrixMap.kron_idChannel_apply_slice,
    Matrix.submatrix_apply, reverseShannonResourceAttachEquiv,
    Equiv.coe_fn_symm_mk]
  exact MatrixMap.kron_idChannel_apply_slice (a := ι) (b := a) (r := ea)
    D.map (fun (z : Prod ι ea) (z' : Prod ι ea) =>
      X (z.1, z.2, eb0) (z'.1, z'.2, eb1)) (a0, ea0) (a1, ea1)

omit [Nonempty q] in
/-- The complete fixed resource-attachment frontend is natural in the channel
input. -/
theorem forwardResourceAttach_natural
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb) (D : Channel ι a) :
    ((D.prod (Channel.idChannel ea)).prod (Channel.idChannel eb)).comp
        ((Channel.reindex (reverseShannonResourceAttachEquiv ι ea eb)).comp
          (pureResourceAttachChannel ι C.resource)) =
      ((Channel.reindex (reverseShannonResourceAttachEquiv a ea eb)).comp
        (pureResourceAttachChannel a C.resource)).comp D := by
  rw [← fqswChannel_comp_assoc]
  rw [reverseShannonResourceAttachEquiv_natural]
  rw [fqswChannel_comp_assoc]
  rw [pureResourceAttachChannel_natural_general]
  simp only [fqswChannel_comp_assoc]

omit [Nonempty q] in
/-- Precomposing a forward circuit acts by precomposition on its exact
realization; no approximate identity is involved. -/
theorem ForwardQuantumMessageCircuit.precompInput_realization
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb) (D : Channel ι a) :
    (ForwardQuantumMessageCircuit.precompInput C D).realization =
      C.realization.comp D := by
  have hpre : preGadget (ForwardQuantumMessageCircuit.precompInput C D) =
      (preGadget C).comp D := by
    have hDist : ((C.alice.comp (D.prod (Channel.idChannel ea))).prod
        (Channel.idChannel eb)) =
        (C.alice.prod (Channel.idChannel eb)).comp
          ((D.prod (Channel.idChannel ea)).prod (Channel.idChannel eb)) := by
      have h := (Channel.prod_comp_prod C.alice (Channel.idChannel eb)
        (D.prod (Channel.idChannel ea)) (Channel.idChannel eb)).symm
      simpa only [Channel.idChannel_comp] using h
    unfold preGadget ForwardQuantumMessageCircuit.precompInput
    dsimp only
    rw [hDist]
    simp only [fqswChannel_comp_assoc]
    rw [forwardResourceAttach_natural]
    simp only [fqswChannel_comp_assoc]
  unfold ForwardQuantumMessageCircuit.realization
  rw [hpre]
  rfl

end Frontend

section CKRFrontend

open QIT.FiniteBlock

variable {a : Type u} {b : Type v} {q : Type x} {tA : Type z} {tB : Type s}
variable {ea : Type t} {eb : Type m} {pa : Type o} {pb : Type p}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
  [Nonempty b]
variable [Fintype q] [DecidableEq q] [Nonempty q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable (N : Channel a b) (n : ℕ)
variable (P : StateSplittingProtocol
  (TensorPower (Prod a b) n) (TensorPower b n)
  (Prod (TensorPower a n) (ckrPurifyingRegister a n))
  q tA tB ea eb pa pb (ckrStateSplittingSourceVector N n) 1)

/-- The fixed local-Stinespring frontend followed by the A1 forward circuit.
Neither the unknown channel input nor any input state is an argument. -/
def ckrStateSplittingForwardCircuit :
    ForwardQuantumMessageCircuit (TensorPower a n) (TensorPower b n)
      q (Prod (TensorPower (Prod a b) n) tA) tB ea eb :=
  ForwardQuantumMessageCircuit.precompInput
    (StateSplittingProtocol.toForwardCircuit P)
    (Channel.ofReferenceIsometry (ckrStateSplittingDilation N n))

/-- The channel on the actual `A^n` input: first dilate locally, then run the
resource-attached, Alice-discarded A3 realization. -/
def ckrStateSplittingSimulationChannel :
    Channel (TensorPower a n) (TensorPower b n) :=
  (StateSplittingProtocol.discardedRealization P).comp
    (Channel.ofReferenceIsometry (ckrStateSplittingDilation N n))

/-- A genuine A2 protocol on the actual tensor-power input.  Its target is the
computed simulator, not yet `N.tensorPower n`; the latter requires the CKR
reference error bound and the remaining symmetrization/post-selection inputs. -/
def ckrStateSplittingSimulationProtocol :
    ReverseShannonOneShotProtocol (ckrStateSplittingSimulationChannel N n P)
      (TeleportationTranscript q) PUnit.{x + 1}
      (Prod (TensorPower (Prod a b) n) tA) tB
      (Prod ea q) (Prod eb q) pa pb :=
  let Q := idealTeleportedProtocol P.resource (ckrStateSplittingForwardCircuit N n P) rfl
  { resource := Q.resource
    aliceInstrument := Q.aliceInstrument
    bobChannel := Q.bobChannel
    realization := Q.realization
    realization_map := Q.realization_map }

/-- The physical A4 protocol induces exactly the dilation-precomposed A3
channel. -/
theorem ckrStateSplittingSimulationProtocol_inducedChannel :
    (ckrStateSplittingSimulationProtocol N n P).inducedChannel =
      ckrStateSplittingSimulationChannel N n P := by
  change teleportedChannel (ckrStateSplittingForwardCircuit N n P)
    (idealTeleportationResource (ckrStateSplittingForwardCircuit N n P)) = _
  rw [teleportedChannel_ideal_eq_original]
  unfold ckrStateSplittingForwardCircuit ckrStateSplittingSimulationChannel
  rw [ForwardQuantumMessageCircuit.precompInput_realization]
  rw [StateSplittingProtocol.toForwardCircuit_realization]
  rfl

/-- Zero error against the computed simulator itself.  This is deliberately not
a claim of zero error against `N.tensorPower n`. -/
theorem ckrStateSplittingSimulationProtocol_selfDiamondError :
    (ckrStateSplittingSimulationProtocol N n P).diamondError = 0 := by
  change Channel.diamondNorm
    (teleportedChannel (ckrStateSplittingForwardCircuit N n P)
      (idealTeleportationResource (ckrStateSplittingForwardCircuit N n P)))
    (ckrStateSplittingSimulationChannel N n P) = 0
  rw [teleportedChannel_ideal_eq_original]
  unfold ckrStateSplittingForwardCircuit ckrStateSplittingSimulationChannel
  rw [ForwardQuantumMessageCircuit.precompInput_realization]
  rw [StateSplittingProtocol.toForwardCircuit_realization]
  exact diamondNorm_self _

/-- The auxiliary quantum wire remains trivial after the dilation frontend. -/
theorem ckrStateSplittingSimulationProtocol_quantumCost :
    (ckrStateSplittingSimulationProtocol N n P).quantumCommunicationCost = 0 := by
  change log2 (Fintype.card PUnit.{x + 1} : ℝ) = 0
  simp [log2]

/-- The classical transcript is exactly the A2/A3 Bell transcript. -/
theorem ckrStateSplittingSimulationProtocol_classicalCost :
    (ckrStateSplittingSimulationProtocol N n P).classicalCommunicationCost =
      2 * log2 (Fintype.card q : ℝ) := by
  change log2 (Fintype.card (TeleportationTranscript q) : ℝ) = _
  exact teleportationClassicalCost_eq q

/-- Break instance-search depth on the two deeply nested source layouts.  These
are only decidable-equality witnesses for the existing finite register types. -/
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

omit [Nonempty q] in
/-- Attaching A1's resource to the purified CKR dilation source, with the CKR
reference carried by the identity, is exactly the state-splitting initial
state (the source weight is one). -/
theorem ckrStateSplittingAttachedSourceState :
    (((StateSplittingProtocol.attachResource P).prod
      (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n)))).applyState
        (ckrStateSplittingSourceVector N n).state) =
      (((ckrStateSplittingSourceVector N n).state.prod P.resource.resourceState).reindex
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

omit [Nonempty q] in
/-- Subnormalized form of the attached-source identity. -/
theorem ckrStateSplittingAttachedSourceState_toSubnormalized :
    ((((StateSplittingProtocol.attachResource P).prod
      (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n)))).applyState
        (ckrStateSplittingSourceVector N n).state)).toSubnormalized =
      P.initialState := by
  rw [ckrStateSplittingAttachedSourceState]
  apply SubnormalizedState.ext
  simp [StateSplittingProtocol.initialState, StateSplittingProtocol.sourceState,
    State.toSubnormalized_reindex_eq, SubnormalizedState.reindex_matrix,
    SubnormalizedState.applyTraceNonincreasingCP_matrix,
    Channel.reindex_map_submatrix, SubnormalizedState.prod, State.prod]

omit [Nonempty q] in
/-- Exact fixed-reference output equation.  The channel-level simulator on
`A^n`, tensored with the identity on the CKR reference, produces precisely the
Alice-discarded output of the state-splitting protocol. -/
theorem ckrStateSplittingSimulationChannel_applyReference :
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
  rw [show (ckrStateSplittingDilation N n).applyPureVector
    (ckrPostSelectionPurifiedReferenceVector (a := a) n) =
      ckrStateSplittingSourceVector N n from rfl]
  apply SubnormalizedState.ext
  have hattached := congrArg SubnormalizedState.matrix
    (ckrStateSplittingAttachedSourceState_toSubnormalized N n P)
  rw [SubnormalizedState.applyChannel_matrix]
  change (((StateSplittingProtocol.attachResource P).prod
    (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n)))).map
      (ckrStateSplittingSourceVector N n).state.matrix) = P.initialState.matrix at hattached
  simp only [Channel.applyState, State.toSubnormalized_matrix]
  rw [hattached]
  rfl

/-- The genuine augmented resource accuracy is unchanged. -/
theorem ckrStateSplittingSimulationProtocol_embezzlingAccuracy :
    (ckrStateSplittingSimulationProtocol N n P).embezzlingAccuracy = P.resource.accuracy :=
  rfl

omit [Nonempty q] in
/-- Arbitrary mixed inputs, including inputs entangled with any finite spectator,
are handled by one fixed channel.  Neither the simulator nor the protocol takes
`ω` or its purification as a construction parameter. -/
theorem ckrStateSplittingSimulationChannel_prod_id_applyState
    {r : Type w} [Fintype r] [DecidableEq r]
    (ω : State (Prod (TensorPower a n) r)) :
    ((ckrStateSplittingSimulationChannel N n P).prod (Channel.idChannel r)).applyState ω =
      ((StateSplittingProtocol.discardedRealization P).prod (Channel.idChannel r)).applyState
        (((Channel.ofReferenceIsometry (ckrStateSplittingDilation N n)).prod
          (Channel.idChannel r)).applyState ω) := by
  exact channel_prod_id_applyState_comp
    (StateSplittingProtocol.discardedRealization P)
    (Channel.ofReferenceIsometry (ckrStateSplittingDilation N n)) ω

omit [Nonempty q] in
/-- Purified-distance form of the exact CKR adapter: the simulated reference
output is within the original state-splitting error of the exact ideal marginal. -/
theorem ckrStateSplittingSimulationChannel_referencePurifiedDistance_le :
    (((ckrStateSplittingSimulationChannel N n P).prod
      (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n)))).applyState
        (ckrPostSelectionPurifiedReferenceState (a := a) n)).toSubnormalized.purifiedDistance
      (ckrIdealStateSplittingTargetMarginal N n).toSubnormalized ≤ P.purifiedError := by
  rw [ckrStateSplittingSimulationChannel_applyReference]
  rw [← ckrStateSplittingProtocol_targetMarginalAR N n P]
  exact SubnormalizedState.purifiedDistance_mono_traceNonincreasingCP
    P.outputState P.targetState
    ((Channel.traceOutLeft (TensorPower (Prod a b) n) (TensorPower b n)).prod
      (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n)))).map
    ((Channel.traceOutLeft (TensorPower (Prod a b) n) (TensorPower b n)).prod
      (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n)))).traceNonincreasingCP_map

omit [Nonempty q] in
/-- The precise remaining CKR reference adapter bound.  This is the unhalved
trace norm used by post-selection; the factor two is exactly the
Fuchs--van-de-Graaf conversion from purified distance. -/
theorem ckrStateSplittingSimulationChannel_referenceTraceNorm_le :
    traceNorm ((MatrixMap.channelDifference (N.tensorPower n)
      (ckrStateSplittingSimulationChannel N n P)).kron
        (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n))).map
        (ckrPostSelectionPurifiedReferenceState (a := a) n).matrix) ≤
      2 * P.purifiedError := by
  rw [MatrixMap.channelDifference_kron_id_apply_eq_output_sub]
  have hFuchs := State.fuchs_van_de_graaf_upper
    (ckrIdealStateSplittingTargetMarginal N n)
    (((ckrStateSplittingSimulationChannel N n P).prod
      (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n)))).applyState
        (ckrPostSelectionPurifiedReferenceState (a := a) n))
  have hP := ckrStateSplittingSimulationChannel_referencePurifiedDistance_le N n P
  rw [SubnormalizedState.purifiedDistance_comm,
    State.toSubnormalized_purifiedDistance_eq] at hP
  have hnormalized := hFuchs.trans hP
  simp only [State.normalizedTraceDistance, QIT.normalizedTraceDistance,
    QIT.traceNormDistance] at hnormalized
  change traceNorm ((ckrIdealStateSplittingTargetMarginal N n).matrix - _) ≤ _
  linarith

omit [Nonempty q] in
/-- Conditional form for a state-splitting achievability result.  The error
hypothesis remains explicit; no protocol existence or error bound is asserted
by this frontend. -/
theorem ckrStateSplittingSimulationChannel_referenceTraceNorm_le_of_error_le
    {ε : ℝ} (hε : P.purifiedError ≤ ε) :
    traceNorm ((MatrixMap.channelDifference (N.tensorPower n)
      (ckrStateSplittingSimulationChannel N n P)).kron
        (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n))).map
        (ckrPostSelectionPurifiedReferenceState (a := a) n).matrix) ≤ 2 * ε :=
  (ckrStateSplittingSimulationChannel_referenceTraceNorm_le N n P).trans
    (mul_le_mul_of_nonneg_left hε (by norm_num))

omit [Nonempty q] in
/-- Post-selection applied to the fixed randomly permuted A4 channel.  The CKR
polynomial and the entire imperfect-permutation defect are explicit.  This is a
channel bound only: a physical permutation-mixing protocol and its cost still
have to be supplied by the symmetrization layer. -/
theorem ckrStateSplittingSimulationChannel_randomlyPermuted_diamondNorm_le
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ σ, 0 ≤ r σ) (hrsum : ∑ σ, r σ = 1) :
    (N.tensorPower n).diamondNorm
      (Channel.randomlyPermutedChannel n (ckrStateSplittingSimulationChannel N n P)
        r hr hrsum) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) * (2 * P.purifiedError) +
        ∑ σ, |r σ - Channel.idealPermutationWeights n σ| := by
  have hbase := Channel.diamondNorm_tensorPower_randomlyPermutedChannel_le
    n N (ckrStateSplittingSimulationChannel N n P) r hr hrsum
  have href := ckrStateSplittingSimulationChannel_referenceTraceNorm_le N n P
  have hpoly : (0 : ℝ) ≤ ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) := by
    positivity
  exact hbase.trans
    (add_le_add (mul_le_mul_of_nonneg_left href hpoly) (le_refl _))

omit [Nonempty q] in
/-- Explicit-error version of the randomly permuted channel bound. -/
theorem ckrStateSplittingSimulationChannel_randomlyPermuted_diamondNorm_le_of_error_le
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ σ, 0 ≤ r σ) (hrsum : ∑ σ, r σ = 1)
    {ε : ℝ} (hε : P.purifiedError ≤ ε) :
    (N.tensorPower n).diamondNorm
      (Channel.randomlyPermutedChannel n (ckrStateSplittingSimulationChannel N n P)
        r hr hrsum) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) * (2 * ε) +
        ∑ σ, |r σ - Channel.idealPermutationWeights n σ| := by
  have hbase := Channel.diamondNorm_tensorPower_randomlyPermutedChannel_le
    n N (ckrStateSplittingSimulationChannel N n P) r hr hrsum
  have href := ckrStateSplittingSimulationChannel_referenceTraceNorm_le_of_error_le
    N n P hε
  have hpoly : (0 : ℝ) ≤ ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) := by
    positivity
  exact hbase.trans
    (add_le_add (mul_le_mul_of_nonneg_left href hpoly) (le_refl _))

/-- Any final classical-rate bound can be inserted through the exact computed
Bell-transcript cost; no smooth-`I_max` estimate is assumed here. -/
theorem ckrStateSplittingSimulationProtocol_classicalCost_le
    {C : ℝ} (hC : 2 * log2 (Fintype.card q : ℝ) ≤ C) :
    (ckrStateSplittingSimulationProtocol N n P).classicalCommunicationCost ≤ C := by
  rw [ckrStateSplittingSimulationProtocol_classicalCost]
  exact hC

end CKRFrontend

end QIT.ReverseShannonSimulation
