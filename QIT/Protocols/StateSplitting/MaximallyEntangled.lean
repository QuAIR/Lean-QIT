/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.CoherentStateTransfer
public import QIT.Channels.CoIsometry
public import QIT.Channels.DiamondNorm

/-!
# Quantum state splitting with maximally entangled states

One-shot quantum state splitting of a subnormalized pure source with a shared
maximally entangled state, obtained by running the one-shot coherent merging
protocol backwards [BertaChristandlRenner2009Qrst, QRST_v18.tex:306-337].

Alice holds the source registers `A × A'` and her half of the maximally
entangled state.  Her local operation outputs the qubits `q` that are sent to
Bob together with the register `A` that she keeps.  Bob applies his local
operation to the received qubits and his half of the maximally entangled state
and obtains `A'`.  The output state, the purified-distance error and the costs
are computed from the source, the resource and the two local operations; none
of them is a field.

The protocol is the coherent merging protocol for the same source, with the
transmitted register in the role of the merged register, run backwards.  The
merging isometries are replaced by their co-isometry channels, which are exact
on the range.  The reversed circuit therefore maps the merging output back to
the source, and monotonicity of the purified distance under channels transfers
the merging error to the reversed protocol without loss.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w x y z

noncomputable section

/-! ## Relabeling and scaling helpers -/

section Relabeling

variable {α : Type u} {β : Type v} {γ : Type w}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- Relabeling a pure vector along two equivalences is relabeling along their
composition. -/
theorem PureVector.reindex_trans (ψ : PureVector α) (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (ψ.reindex e₁).reindex e₂ = ψ.reindex (e₁.trans e₂) := by
  apply PureVector.ext_amp
  funext y
  rfl

/-- Relabeling a pure vector along the identity equivalence returns the pure
vector. -/
theorem PureVector.reindex_refl (ψ : PureVector α) :
    ψ.reindex (Equiv.refl α) = ψ := by
  apply PureVector.ext_amp
  funext y
  rfl

/-- Relabeling a state along two equivalences is relabeling along their
composition. -/
theorem State.reindex_trans (ρ : State α) (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (ρ.reindex e₁).reindex e₂ = ρ.reindex (e₁.trans e₂) := by
  apply State.ext
  simp [State.reindex]

/-- Relabeling a state along an equivalence and then along its inverse returns
the state. -/
theorem State.reindex_reindex_symm (ρ : State α) (e : α ≃ β) :
    (ρ.reindex e).reindex e.symm = ρ := by
  rw [State.reindex_trans, Equiv.self_trans_symm, State.reindex_refl]

/-- A relabeling channel is homogeneous for real weights. -/
theorem Channel.reindex_map_smul_real (e : α ≃ β) (t : ℝ) (X : CMatrix α) :
    (Channel.reindex e).map (t • X) = t • (Channel.reindex e).map X := by
  rw [Channel.reindex_map_submatrix, Channel.reindex_map_submatrix]
  rfl

/-- Scaling a state after relabeling it is relabeling the scaled state. -/
theorem SubnormalizedState.ofStateScale_reindex_eq (ρ : State α) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (e : α ≃ β) :
    SubnormalizedState.ofStateScale (ρ.reindex e) t ht0 ht1 =
      (SubnormalizedState.ofStateScale ρ t ht0 ht1).applyTraceNonincreasingCP
        (Channel.reindex e).map (Channel.reindex e).traceNonincreasingCP_map := by
  apply SubnormalizedState.ext
  have h : (Channel.reindex e).map ρ.matrix = (ρ.reindex e).matrix :=
    congrArg State.matrix (Channel.reindex_applyState e ρ)
  rw [SubnormalizedState.ofStateScale_matrix,
    SubnormalizedState.applyTraceNonincreasingCP_matrix,
    SubnormalizedState.ofStateScale_matrix, Channel.reindex_map_smul_real, h]

/-- Scaling the output of a channel is applying the channel to the scaled
input. -/
theorem SubnormalizedState.ofStateScale_applyState (Φ : Channel α β) (ρ : State α)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    SubnormalizedState.ofStateScale (Φ.applyState ρ) t ht0 ht1 =
      (SubnormalizedState.ofStateScale ρ t ht0 ht1).applyTraceNonincreasingCP Φ.map
        Φ.traceNonincreasingCP_map := by
  apply SubnormalizedState.ext
  simp [SubnormalizedState.ofStateScale, SubnormalizedState.applyTraceNonincreasingCP,
    Channel.applyState]

/-- Weight one recovers the normalized purified distance. -/
theorem SubnormalizedState.purifiedDistance_ofStateScale_one (ρ σ : State α)
    (hρ0 : 0 ≤ (1 : ℝ)) (hρ1 : (1 : ℝ) ≤ 1) (hσ0 : 0 ≤ (1 : ℝ)) (hσ1 : (1 : ℝ) ≤ 1) :
    (SubnormalizedState.ofStateScale ρ 1 hρ0 hρ1).purifiedDistance
        (SubnormalizedState.ofStateScale σ 1 hσ0 hσ1) =
      ρ.purifiedDistance σ := by
  have hρ : SubnormalizedState.ofStateScale ρ 1 hρ0 hρ1 = ρ.toSubnormalized := by
    apply SubnormalizedState.ext
    simp [SubnormalizedState.ofStateScale]
  rw [SubnormalizedState.purifiedDistance_eq, hρ,
    SubnormalizedState.generalizedFidelity_toSubnormalized_ofStateScale ρ σ hσ0 hσ1,
    State.purifiedDistance_eq, one_mul]

/-- The purified distance between equally scaled states does not change under
relabeling. -/
theorem SubnormalizedState.purifiedDistance_ofStateScale_reindex (ρ σ : State α)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (e : α ≃ β) :
    (SubnormalizedState.ofStateScale (ρ.reindex e) t ht0 ht1).purifiedDistance
        (SubnormalizedState.ofStateScale (σ.reindex e) t ht0 ht1) =
      (SubnormalizedState.ofStateScale ρ t ht0 ht1).purifiedDistance
        (SubnormalizedState.ofStateScale σ t ht0 ht1) := by
  have hforward :
      (SubnormalizedState.ofStateScale (ρ.reindex e) t ht0 ht1).purifiedDistance
          (SubnormalizedState.ofStateScale (σ.reindex e) t ht0 ht1) ≤
        (SubnormalizedState.ofStateScale ρ t ht0 ht1).purifiedDistance
          (SubnormalizedState.ofStateScale σ t ht0 ht1) := by
    have hmono := SubnormalizedState.purifiedDistance_mono_traceNonincreasingCP
      (SubnormalizedState.ofStateScale ρ t ht0 ht1)
      (SubnormalizedState.ofStateScale σ t ht0 ht1)
      (Channel.reindex e).map (Channel.reindex e).traceNonincreasingCP_map
    rw [← SubnormalizedState.ofStateScale_reindex_eq ρ t ht0 ht1 e,
      ← SubnormalizedState.ofStateScale_reindex_eq σ t ht0 ht1 e] at hmono
    exact hmono
  have hbackward :
      (SubnormalizedState.ofStateScale ρ t ht0 ht1).purifiedDistance
          (SubnormalizedState.ofStateScale σ t ht0 ht1) ≤
        (SubnormalizedState.ofStateScale (ρ.reindex e) t ht0 ht1).purifiedDistance
          (SubnormalizedState.ofStateScale (σ.reindex e) t ht0 ht1) := by
    have hmono := SubnormalizedState.purifiedDistance_mono_traceNonincreasingCP
      (SubnormalizedState.ofStateScale (ρ.reindex e) t ht0 ht1)
      (SubnormalizedState.ofStateScale (σ.reindex e) t ht0 ht1)
      (Channel.reindex e.symm).map (Channel.reindex e.symm).traceNonincreasingCP_map
    rw [← SubnormalizedState.ofStateScale_reindex_eq (ρ.reindex e) t ht0 ht1 e.symm,
      ← SubnormalizedState.ofStateScale_reindex_eq (σ.reindex e) t ht0 ht1 e.symm,
      State.reindex_reindex_symm, State.reindex_reindex_symm] at hmono
    exact hmono
  exact le_antisymm hforward hbackward

end Relabeling

/-! ## Circuit helpers -/

section Circuit

variable {α : Type u} {β : Type v} {δ : Type w} {s : Type x}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype δ] [DecidableEq δ]
variable [Fintype s] [DecidableEq s]

/-- The sequence of two product channels, each with the identity on the
spectator system, is the product channel of the composition. -/
theorem Channel.comp_prod_idChannel (Ψ : Channel β δ) (Φ : Channel α β) :
    (Ψ.prod (Channel.idChannel s)).comp (Φ.prod (Channel.idChannel s)) =
      (Ψ.comp Φ).prod (Channel.idChannel s) := by
  rw [Channel.mk.injEq]
  ext X i j
  have hid : ((Channel.idChannel s).map.comp (Channel.idChannel s).map) =
      (Channel.idChannel s).map := by
    ext Y i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  simp only [Channel.comp, Channel.prod, LinearMap.comp_apply,
    MatrixMap.kron_comp_apply_general, hid]

/-- Acting on a state with the two product channels in sequence is acting with
the product channel of the composition. -/
theorem Channel.applyState_comp_prod_idChannel (Ψ : Channel β δ) (Φ : Channel α β)
    (ρ : State (Prod α s)) :
    (Ψ.prod (Channel.idChannel s)).applyState
        ((Φ.prod (Channel.idChannel s)).applyState ρ) =
      ((Ψ.comp Φ).prod (Channel.idChannel s)).applyState ρ := by
  rw [← Channel.comp_prod_idChannel, Channel.applyState_comp]

variable {r₁ : Type u} {r₂ : Type v} [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]

/-- The co-isometry channel with the identity on a spectator system undoes the
isometry on its range: applied to the state obtained from the isometry, it
returns the original state. -/
theorem Channel.coIsometry_prod_id_applyState (V : ReferenceIsometry r₁ r₂) (j₀ : r₁)
    (Ψ : PureVector (Prod r₁ s)) :
    ((Channel.coIsometry V j₀).prod (Channel.idChannel s)).applyState
        (V.applyPureVector Ψ).state = Ψ.state := by
  apply State.ext
  change MatrixMap.kron (Channel.coIsometry V j₀).map (Channel.idChannel s).map
      (rankOneMatrix (V.applyAmp Ψ.amp)) = rankOneMatrix Ψ.amp
  rw [V.rankOne_applyAmp, Channel.coIsometry_prod_id_applyMatrix]

/-- The isometry channel with the identity on a spectator system acts as the
isometry on the pure vector. -/
theorem Channel.ofReferenceIsometry_prod_id_applyState (V : ReferenceIsometry r₁ r₂)
    (Ψ : PureVector (Prod r₁ s)) :
    ((Channel.ofReferenceIsometry V).prod (Channel.idChannel s)).applyState Ψ.state =
      (V.applyPureVector Ψ).state := by
  apply State.ext
  change MatrixMap.kron (MatrixMap.ofReferenceIsometry V) (Channel.idChannel s).map
      (rankOneMatrix Ψ.amp) = rankOneMatrix (V.applyAmp Ψ.amp)
  rw [MatrixMap.kron_ofReferenceIsometry_idChannel_apply_eq_applyMatrixLeft, V.rankOne_applyAmp]

end Circuit

/-! ## The splitting source in merging layout -/

section Source

variable {a : Type u} {ap : Type v} {r : Type w}
variable [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]

/-- Regroup the splitting source so that the transmitted register `A'` comes
first: the register order of the merging protocol that the splitting protocol
reverses. -/
def stateSplittingMergingEquiv (a : Type u) (ap : Type v) (r : Type w) :
    Prod (Prod a ap) r ≃ Prod (Prod ap a) r where
  toFun x := ((x.1.2, x.1.1), x.2)
  invFun x := ((x.1.2, x.1.1), x.2)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- The final output layout of the circuit: the kept register `A`, the
transmitted register `A'` at Bob's side, and the reference. -/
def stateSplittingOutputEquiv (ap : Type v) (a : Type u) (r : Type w) :
    Prod ap (Prod a r) ≃ Prod (Prod a ap) r where
  toFun x := ((x.2.1, x.1), x.2.2)
  invFun x := (x.1.2, (x.1.1, x.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- The circuit layout of the splitting input: Alice's registers `A' × A`
together with her half `et` of the resource first, then the reference `R` and
Bob's half `e` of the resource. -/
def stateSplittingInputEquiv (a : Type u) (ap : Type v) (r : Type w) (e : Type y)
    (et : Type z) :
    Prod (Prod (Prod a ap) r) (Prod e et) ≃
      Prod (Prod (Prod ap a) et) (Prod r e) where
  toFun x := (((x.1.1.2, x.1.1.1), x.2.2), (x.1.2, x.2.1))
  invFun x := (((x.1.1.2, x.1.1.1), x.2.1), (x.2.2, x.1.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- The splitting source in the layout of the merging protocol.  The
transmitted register `A'` is the register that merging compresses and sends,
and the kept register `A` is the register that stays at Bob in the merging
protocol. -/
@[reducible] def stateSplittingMergingSource (ψ : PureVector (Prod (Prod a ap) r)) :
    PureVector (Prod (Prod ap a) r) :=
  ψ.reindex (stateSplittingMergingEquiv a ap r)

/-- Amplitude form of the source in merging layout. -/
theorem stateSplittingMergingSource_amp (ψ : PureVector (Prod (Prod a ap) r)) (k : a)
    (k' : ap) (s : r) :
    (stateSplittingMergingSource ψ).amp ((k', k), s) = ψ.amp ((k, k'), s) :=
  rfl

/-- The transmitted register, compressed to the positive spectral support of
its reduced state.  Its cardinality is the rank of the reduced state, so the
base-two logarithm of the cardinality is its Rényi zero entropy. -/
@[reducible] def stateSplittingSourceSupport (ψ : PureVector (Prod (Prod a ap) r)) :
    Type v :=
  coherentMergingSourceSupport (stateSplittingMergingSource ψ)

/-- The marginal of the source on the transmitted register and the reference.
Its conditional min-entropy is the conditional min-entropy of the source
formulas. -/
@[reducible] def stateSplittingReferenceMarginal (ψ : PureVector (Prod (Prod a ap) r)) :
    State (Prod ap r) :=
  coherentMergingReferenceMarginal (stateSplittingMergingSource ψ)

/-- Undoing the two relabelings at the end of the merging circuit returns the
splitting source. -/
theorem stateSplittingMergingSource_reindex (ψ : PureVector (Prod (Prod a ap) r)) :
    (stateSplittingMergingSource ψ).reindex
        ((fqswSourceToAliceInputEquiv ap a r).trans (stateSplittingOutputEquiv ap a r)) = ψ := by
  apply PureVector.ext_amp
  funext y
  rfl

end Source

/-! ## The merging protocol in circuit layout -/

section MergingLayout

variable {a : Type u} {ap : Type v} {r : Type w}
variable {q : Type x} {e : Type y} {et : Type z}
variable [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
variable [Fintype q] [DecidableEq q] [Fintype e] [DecidableEq e] [Nonempty e] [Fintype et]
variable [DecidableEq et]

variable {χ : PureVector (Prod (Prod ap a) r)}

/-- The pure vector entering Bob's isometry: the compressed source after
Alice's isometry, regrouped so that Bob's input is the left factor.  Here `ap`
is the register that merging compresses and `a` is the register that stays. -/
def CoherentMergingOneShotProtocol.bobInputPureVector
    (C : CoherentMergingOneShotProtocol χ q e et) : PureVector (Prod (Prod q a) (Prod r e)) :=
  (C.aliceIsometry.applyPureVector (coherentMergingCompressedAliceInput χ)).reindex
    (fqswAliceOutputToBobInputEquiv q e a r)

/-- Bob's output of the merging protocol before the final relabeling. -/
def CoherentMergingOneShotProtocol.bobOutputPureVector
    (C : CoherentMergingOneShotProtocol χ q e et) :
    PureVector (Prod (Prod (Prod ap a) et) (Prod r e)) :=
  C.bobIsometry.applyPureVector C.bobInputPureVector

/-- The computed merging output is Bob's output in the comparison order of the
merging protocol. -/
theorem CoherentMergingOneShotProtocol.outputPureVector_eq
    (C : CoherentMergingOneShotProtocol χ q e et) :
    C.outputPureVector =
      C.bobOutputPureVector.reindex (fqswBobOutputToFinalEquiv ap a et r e) :=
  rfl

end MergingLayout

/-! ## The splitting protocol -/

section Protocol

variable {a : Type u} {ap : Type v} {r : Type w}
variable {q : Type x} {e : Type y} {et : Type z}
variable [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
variable [Fintype q] [DecidableEq q] [Fintype e] [DecidableEq e] [Nonempty e] [Fintype et]
variable [DecidableEq et]

/-- One-shot quantum state splitting protocol data for the pure source `ψ_{AA'R}`.

Alice's local operation acts on the transmitted register `A'`, the kept
register `A` and her half `et` of the maximally entangled state, and outputs
the transmitted register `q` together with the kept register `A`.  Bob's local
operation acts on the received register `q` and his half `e` of the maximally
entangled state, and outputs `A'`.  The maximally entangled state has Schmidt
rank `|e|`; Bob's half is the register `e`, embedded into Alice's half `et`
through `ebitEmbedding`.  The output state and the error are not fields: they
are computed from the source, the resource and the two local operations. -/
structure MaximallyEntangledSplittingProtocol (ψ : PureVector (Prod (Prod a ap) r))
    (q : Type x) (e : Type y) (et : Type z)
    [Fintype q] [DecidableEq q] [Fintype e] [DecidableEq e] [Fintype et] [DecidableEq et] where
  aliceOperation : Channel (Prod (Prod ap a) et) (Prod q a)
  bobOperation : Channel (Prod q e) ap
  ebitEmbedding : e → et
  ebitEmbedding_injective : Function.Injective ebitEmbedding

namespace MaximallyEntangledSplittingProtocol

variable {ψ : PureVector (Prod (Prod a ap) r)}

/-- The maximally entangled resource.  Bob's half is the register `e` and
Alice's half is the register `et`. -/
def resourcePureVector (P : MaximallyEntangledSplittingProtocol ψ q e et) :
    PureVector (Prod e et) :=
  PureVector.maximallyEntangledOfEmbedding P.ebitEmbedding P.ebitEmbedding_injective

/-- The input of the circuit in circuit layout: the source together with the
resource. -/
def inputState (P : MaximallyEntangledSplittingProtocol ψ q e et) :
    State (Prod (Prod (Prod ap a) et) (Prod r e)) :=
  (ψ.prod P.resourcePureVector).state.reindex (stateSplittingInputEquiv a ap r e et)

/-- The realized channel.  Alice's operation acts with the identity on the
reference and on Bob's half of the resource; the relabeling hands the
transmitted qubits to Bob; Bob's operation acts with the identity on the kept
register and on the reference; the final relabeling restores the source order. -/
def realization (P : MaximallyEntangledSplittingProtocol ψ q e et) :
    Channel (Prod (Prod (Prod ap a) et) (Prod r e)) (Prod (Prod a ap) r) :=
  (Channel.reindex (stateSplittingOutputEquiv ap a r)).comp
    ((P.bobOperation.prod (Channel.idChannel (Prod a r))).comp
      ((Channel.reindex (fqswAliceOutputToBobInputEquiv q e a r).symm).comp
        (P.aliceOperation.prod (Channel.idChannel (Prod r e)))))

/-- The realized output state. -/
def outputState (P : MaximallyEntangledSplittingProtocol ψ q e et) :
    State (Prod (Prod a ap) r) :=
  P.realization.applyState P.inputState

/-- The target state: the source itself, with the transferred register `A'`
read as Bob's register. -/
def targetState (_P : MaximallyEntangledSplittingProtocol ψ q e et) :
    State (Prod (Prod a ap) r) :=
  ψ.state

/-- Purified distance between the output state and the target state. -/
def purifiedError (P : MaximallyEntangledSplittingProtocol ψ q e et) : ℝ :=
  P.outputState.purifiedDistance P.targetState

/-- Purified distance between the output and the target when the source
carries the subnormalized weight `w`. -/
def subnormalizedPurifiedError (P : MaximallyEntangledSplittingProtocol ψ q e et)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : ℝ :=
  (SubnormalizedState.ofStateScale P.outputState w hw0 hw1).purifiedDistance
    (SubnormalizedState.ofStateScale P.targetState w hw0 hw1)

/-- The quantum communication cost in qubits: the logarithm of the dimension
of the transmitted register. -/
def quantumCommunicationCost (_P : MaximallyEntangledSplittingProtocol ψ q e et) : ℝ :=
  log2 (Fintype.card q : ℝ)

/-- The entanglement cost in ebits: the logarithm of the Schmidt rank of the
maximally entangled resource. -/
def entanglementCost (_P : MaximallyEntangledSplittingProtocol ψ q e et) : ℝ :=
  log2 (Fintype.card e : ℝ)

/-- The protocol error is nonnegative. -/
theorem purifiedError_nonneg (P : MaximallyEntangledSplittingProtocol ψ q e et) :
    0 ≤ P.purifiedError := by
  unfold MaximallyEntangledSplittingProtocol.purifiedError
  exact Real.sqrt_nonneg _

/-- The error of the subnormalized protocol is nonnegative. -/
theorem subnormalizedPurifiedError_nonneg (P : MaximallyEntangledSplittingProtocol ψ q e et)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ P.subnormalizedPurifiedError w hw0 hw1 := by
  unfold MaximallyEntangledSplittingProtocol.subnormalizedPurifiedError
  exact Real.sqrt_nonneg _

/-- Weight one recovers the error of the normalized protocol. -/
theorem subnormalizedPurifiedError_one (P : MaximallyEntangledSplittingProtocol ψ q e et)
    (h0 : 0 ≤ (1 : ℝ)) (h1 : (1 : ℝ) ≤ 1) :
    P.subnormalizedPurifiedError 1 h0 h1 = P.purifiedError := by
  unfold MaximallyEntangledSplittingProtocol.subnormalizedPurifiedError
    MaximallyEntangledSplittingProtocol.purifiedError
  exact SubnormalizedState.purifiedDistance_ofStateScale_one _ _ h0 h1 h0 h1

omit [Nonempty e] in
/-- Acting with the realized channel is Alice's step, the relabeling to Bob's
input layout, Bob's step, and the final relabeling, in this order. -/
theorem applyState_realization (P : MaximallyEntangledSplittingProtocol ψ q e et)
    (ρ : State (Prod (Prod (Prod ap a) et) (Prod r e))) :
    P.realization.applyState ρ =
      (Channel.reindex (stateSplittingOutputEquiv ap a r)).applyState
        ((P.bobOperation.prod (Channel.idChannel (Prod a r))).applyState
          ((Channel.reindex (fqswAliceOutputToBobInputEquiv q e a r).symm).applyState
            ((P.aliceOperation.prod (Channel.idChannel (Prod r e))).applyState ρ))) := by
  unfold MaximallyEntangledSplittingProtocol.realization
  simp only [Channel.applyState_comp]

/-- The splitting protocol obtained by running the coherent merging protocol
`C` for the source in merging layout backwards.  Alice applies the co-isometry
channel of Bob's merging isometry, with the off-range part routed to `j₀`,
keeps `A` and sends `q`.  Bob applies the co-isometry channel of Alice's
merging isometry, with the off-range part routed to the basis state `j₁` of
the compressed register, and then the support isometry that embeds the
compressed register back into `A'`. -/
def ofMerging (C : CoherentMergingOneShotProtocol (stateSplittingMergingSource ψ) q e et)
    (j₀ : Prod q a) (j₁ : stateSplittingSourceSupport ψ) :
    MaximallyEntangledSplittingProtocol ψ q e et where
  aliceOperation := Channel.coIsometry C.bobIsometry j₀
  bobOperation :=
    (Channel.ofReferenceIsometry (coherentMergingSupportIsometry (stateSplittingMergingSource ψ))).comp
      (Channel.coIsometry C.aliceIsometry j₁)
  ebitEmbedding := C.ebitEmbedding
  ebitEmbedding_injective := C.ebitEmbedding_injective

/-- The input of the reversed merging protocol is the merging target in
circuit layout. -/
theorem inputState_ofMerging
    (C : CoherentMergingOneShotProtocol (stateSplittingMergingSource ψ) q e et)
    (j₀ : Prod q a) (j₁ : stateSplittingSourceSupport ψ) :
    (MaximallyEntangledSplittingProtocol.ofMerging C j₀ j₁).inputState =
      C.targetState.reindex (fqswBobOutputToFinalEquiv ap a et r e).symm := by
  have h : (ψ.prod (MaximallyEntangledSplittingProtocol.ofMerging C j₀ j₁).resourcePureVector).reindex
        (stateSplittingInputEquiv a ap r e et) =
      C.targetPureVector.reindex (fqswBobOutputToFinalEquiv ap a et r e).symm := by
    apply PureVector.ext_amp
    funext y
    rfl
  have h2 := congrArg PureVector.state h
  rw [PureVector.reindex_state, PureVector.reindex_state] at h2
  exact h2

/-- The reversed circuit is exact on the merging output: it maps the merging
output, in circuit layout, back to the source. -/
theorem realization_applyState_ofMerging
    (C : CoherentMergingOneShotProtocol (stateSplittingMergingSource ψ) q e et)
    (j₀ : Prod q a) (j₁ : stateSplittingSourceSupport ψ) :
    (MaximallyEntangledSplittingProtocol.ofMerging C j₀ j₁).realization.applyState
        (C.outputState.reindex (fqswBobOutputToFinalEquiv ap a et r e).symm) = ψ.state := by
  have hO : C.outputState.reindex (fqswBobOutputToFinalEquiv ap a et r e).symm =
      (C.bobIsometry.applyPureVector C.bobInputPureVector).state := by
    have h1 : C.outputState = ((C.bobIsometry.applyPureVector C.bobInputPureVector).state).reindex
        (fqswBobOutputToFinalEquiv ap a et r e) :=
      (congrArg PureVector.state (CoherentMergingOneShotProtocol.outputPureVector_eq C)).trans
        (PureVector.reindex_state _ _)
    rw [h1, State.reindex_reindex_symm]
  have hR₁ : (Channel.reindex (fqswAliceOutputToBobInputEquiv q e a r).symm).applyState
        (C.bobInputPureVector).state =
      (C.aliceIsometry.applyPureVector (coherentMergingCompressedAliceInput (stateSplittingMergingSource ψ))).state := by
    have h1 : (C.bobInputPureVector).state =
        ((C.aliceIsometry.applyPureVector (coherentMergingCompressedAliceInput (stateSplittingMergingSource ψ))).state).reindex
          (fqswAliceOutputToBobInputEquiv q e a r) :=
      PureVector.reindex_state _ _
    rw [Channel.reindex_applyState, h1, State.reindex_reindex_symm]
  have hR₂ : (Channel.reindex (stateSplittingOutputEquiv ap a r)).applyState
      (coherentMergingAliceInput (stateSplittingMergingSource ψ)).state = ψ.state := by
    rw [Channel.reindex_applyState,
      show coherentMergingAliceInput (stateSplittingMergingSource ψ) =
        (stateSplittingMergingSource ψ).reindex (fqswSourceToAliceInputEquiv ap a r) from rfl,
      ← PureVector.reindex_state, PureVector.reindex_trans, stateSplittingMergingSource_reindex]
  rw [MaximallyEntangledSplittingProtocol.applyState_realization]
  show (Channel.reindex (stateSplittingOutputEquiv ap a r)).applyState
      ((((Channel.ofReferenceIsometry (coherentMergingSupportIsometry (stateSplittingMergingSource ψ))).comp
          (Channel.coIsometry C.aliceIsometry j₁)).prod (Channel.idChannel (Prod a r))).applyState
        ((Channel.reindex (fqswAliceOutputToBobInputEquiv q e a r).symm).applyState
          (((Channel.coIsometry C.bobIsometry j₀).prod (Channel.idChannel (Prod r e))).applyState
            (C.outputState.reindex (fqswBobOutputToFinalEquiv ap a et r e).symm)))) = ψ.state
  rw [hO, Channel.coIsometry_prod_id_applyState C.bobIsometry j₀ C.bobInputPureVector, hR₁,
    ← Channel.applyState_comp_prod_idChannel,
    Channel.coIsometry_prod_id_applyState C.aliceIsometry j₁
      (coherentMergingCompressedAliceInput (stateSplittingMergingSource ψ)),
    Channel.ofReferenceIsometry_prod_id_applyState,
    coherentMergingSupportIsometry_applyPureVector, hR₂]

/-- Error transfer.  If the realized circuit sends the merging output back to
the source, and the circuit input is the merging target in circuit layout,
then the splitting error is at most the merging error: the purified distance
is monotone under the realized channel and unchanged by the relabeling. -/
theorem subnormalizedPurifiedError_le_of_reversal
    (P : MaximallyEntangledSplittingProtocol ψ q e et)
    (C : CoherentMergingOneShotProtocol (stateSplittingMergingSource ψ) q e et)
    (hinput : P.inputState =
      C.targetState.reindex (fqswBobOutputToFinalEquiv ap a et r e).symm)
    (hreverse : P.realization.applyState
      (C.outputState.reindex (fqswBobOutputToFinalEquiv ap a et r e).symm) = ψ.state)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    P.subnormalizedPurifiedError w hw0 hw1 ≤
      C.subnormalizedPurifiedError w hw0 hw1 := by
  unfold MaximallyEntangledSplittingProtocol.subnormalizedPurifiedError
    CoherentMergingOneShotProtocol.subnormalizedPurifiedError
  have hscaledOut : SubnormalizedState.ofStateScale P.outputState w hw0 hw1 =
      (SubnormalizedState.ofStateScale
        (C.targetState.reindex (fqswBobOutputToFinalEquiv ap a et r e).symm) w hw0 hw1).applyTraceNonincreasingCP
        P.realization.map P.realization.traceNonincreasingCP_map := by
    unfold MaximallyEntangledSplittingProtocol.outputState
    rw [hinput]
    exact SubnormalizedState.ofStateScale_applyState _ _ w hw0 hw1
  have hscaledTarget : SubnormalizedState.ofStateScale P.targetState w hw0 hw1 =
      (SubnormalizedState.ofStateScale
        (C.outputState.reindex (fqswBobOutputToFinalEquiv ap a et r e).symm) w hw0 hw1).applyTraceNonincreasingCP
        P.realization.map P.realization.traceNonincreasingCP_map := by
    unfold MaximallyEntangledSplittingProtocol.targetState
    rw [← hreverse]
    exact SubnormalizedState.ofStateScale_applyState _ _ w hw0 hw1
  rw [hscaledOut, hscaledTarget]
  refine le_trans (SubnormalizedState.purifiedDistance_mono_traceNonincreasingCP _ _ _ _) ?_
  rw [SubnormalizedState.purifiedDistance_ofStateScale_reindex C.targetState C.outputState
      w hw0 hw1 (fqswBobOutputToFinalEquiv ap a et r e).symm,
    SubnormalizedState.purifiedDistance_comm]

/-- The reversed merging protocol errs at most like the merging protocol. -/
theorem ofMerging_subnormalizedPurifiedError_le
    (C : CoherentMergingOneShotProtocol (stateSplittingMergingSource ψ) q e et)
    (j₀ : Prod q a) (j₁ : stateSplittingSourceSupport ψ) {w : ℝ} (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) :
    (MaximallyEntangledSplittingProtocol.ofMerging C j₀ j₁).subnormalizedPurifiedError w hw0 hw1 ≤
      C.subnormalizedPurifiedError w hw0 hw1 :=
  MaximallyEntangledSplittingProtocol.subnormalizedPurifiedError_le_of_reversal _ C
    (MaximallyEntangledSplittingProtocol.inputState_ofMerging C j₀ j₁)
    (MaximallyEntangledSplittingProtocol.realization_applyState_ofMerging C j₀ j₁) hw0 hw1

/-- The normalized reversed merging protocol errs at most like the normalized
merging protocol. -/
theorem ofMerging_purifiedError_le
    (C : CoherentMergingOneShotProtocol (stateSplittingMergingSource ψ) q e et)
    (j₀ : Prod q a) (j₁ : stateSplittingSourceSupport ψ) :
    (MaximallyEntangledSplittingProtocol.ofMerging C j₀ j₁).purifiedError ≤ C.purifiedError := by
  have h := MaximallyEntangledSplittingProtocol.ofMerging_subnormalizedPurifiedError_le C j₀ j₁
    one_pos.le le_rfl
  rw [← MaximallyEntangledSplittingProtocol.subnormalizedPurifiedError_one _ one_pos.le le_rfl,
    ← CoherentMergingOneShotProtocol.subnormalizedPurifiedError_one]
  exact h

end MaximallyEntangledSplittingProtocol

end Protocol

/-! ## Achievability -/

section Achievability

open MaximallyEntangledSplittingProtocol

variable {a : Type u} {ap : Type v} {r : Type w}
variable [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
variable {ψ : PureVector (Prod (Prod a ap) r)}
variable {q : Type x} {e : Type y} {et : Type z}
variable [Fintype q] [DecidableEq q] [Fintype e] [DecidableEq e] [Nonempty e] [Fintype et]
variable [DecidableEq et]

/-- The kept register of a nonempty source is nonempty. -/
theorem PureVector.nonempty_kept (ψ : PureVector (Prod (Prod a ap) r)) : Nonempty a :=
  ψ.nonempty_index.elim fun x => ⟨x.1.1⟩

omit [DecidableEq q] [DecidableEq e] [Nonempty e] in
/-- The transmitted register is nonempty when its compressed support splits
into a nonempty kept part and the transmitted register. -/
theorem stateSplitting_nonempty_transmitted
    (ψ : PureVector (Prod (Prod a ap) r))
    (hdk : Fintype.card e * Fintype.card q = Fintype.card (stateSplittingSourceSupport ψ)) :
    Nonempty q := by
  have hcard : 0 < Fintype.card e * Fintype.card q := by
    rw [hdk]
    exact Fintype.card_pos_iff.mpr
      (coherentMergingSourceSupport_nonempty (stateSplittingMergingSource ψ))
  by_contra h
  have h0 : Fintype.card q = 0 :=
    Nat.eq_zero_of_not_pos (fun hpos => h (Fintype.card_pos_iff.mp hpos))
  rw [h0, mul_zero] at hcard
  exact absurd hcard (Nat.not_lt_zero _)

/-- One-shot quantum state splitting with maximally entangled states.  For the
subnormalized source of weight `weight`, for registers `e` and `q` whose
dimensions multiply to the rank of the reduced state of the transmitted
register: a splitting protocol exists whenever `log₂ |e|` does not exceed half
the sum of `log₂` of that rank and the conditional min-entropy lower bound
`h`, minus twice `log₂ (1/ε)`.  Alice keeps `A`, sends `q`, and the protocol
error is at most `ε`.  The quantum communication cost is `log₂ |q|` and the
entanglement cost is `log₂ |e|`. -/
theorem PureVector.exists_maximallyEntangledSplittingProtocol_of_log2_card_le
    (ψ : PureVector (Prod (Prod a ap) r))
    {weight : ℝ} (hw0 : 0 < weight) (hw1 : weight ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (h : ℝ)
    (hh : h ≤ (stateSplittingReferenceMarginal ψ).conditionalMinEntropy - log2 weight)
    (hdk : Fintype.card e * Fintype.card q =
      Fintype.card (stateSplittingSourceSupport ψ))
    (hd : log2 (Fintype.card e : ℝ) ≤
      (log2 (Fintype.card (stateSplittingSourceSupport ψ) : ℝ) + h) / 2 - 2 * log2 (1 / ε)) :
    ∃ P : MaximallyEntangledSplittingProtocol ψ q e (Prod e r),
      P.subnormalizedPurifiedError weight hw0.le hw1 ≤ ε ∧
      P.quantumCommunicationCost = log2 (Fintype.card q : ℝ) ∧
      P.entanglementCost = log2 (Fintype.card e : ℝ) := by
  classical
  have hnq : Nonempty q := stateSplitting_nonempty_transmitted ψ hdk
  have hnA : Nonempty a := ψ.nonempty_kept
  have hnS : Nonempty (stateSplittingSourceSupport ψ) :=
    coherentMergingSourceSupport_nonempty (stateSplittingMergingSource ψ)
  obtain ⟨C, hC, -, -⟩ :=
    PureVector.exists_coherentMergingOneShotProtocol_of_log2_card_le
      (stateSplittingMergingSource ψ) hw0 hw1 hε h hh hdk hd
  exact ⟨MaximallyEntangledSplittingProtocol.ofMerging C
      (Classical.arbitrary q, Classical.arbitrary a) (Classical.arbitrary (stateSplittingSourceSupport ψ)),
    le_trans (MaximallyEntangledSplittingProtocol.ofMerging_subnormalizedPurifiedError_le C _ _ hw0.le hw1) hC,
    rfl, rfl⟩

/-- Normalized special case of one-shot quantum state splitting: the purified
distance between the output and the target is at most `ε`. -/
theorem PureVector.exists_maximallyEntangledSplittingProtocol_of_log2_card_le_normalized
    (ψ : PureVector (Prod (Prod a ap) r))
    {ε : ℝ} (hε : 0 < ε) (h : ℝ)
    (hh : h ≤ (stateSplittingReferenceMarginal ψ).conditionalMinEntropy)
    (hdk : Fintype.card e * Fintype.card q =
      Fintype.card (stateSplittingSourceSupport ψ))
    (hd : log2 (Fintype.card e : ℝ) ≤
      (log2 (Fintype.card (stateSplittingSourceSupport ψ) : ℝ) + h) / 2 - 2 * log2 (1 / ε)) :
    ∃ P : MaximallyEntangledSplittingProtocol ψ q e (Prod e r),
      P.purifiedError ≤ ε ∧
      P.quantumCommunicationCost = log2 (Fintype.card q : ℝ) ∧
      P.entanglementCost = log2 (Fintype.card e : ℝ) := by
  obtain ⟨C, hC, -, -⟩ :=
    PureVector.exists_coherentMergingOneShotProtocol_of_log2_card_le_normalized
      (stateSplittingMergingSource ψ) hε h hh hdk hd
  have hnq : Nonempty q := stateSplitting_nonempty_transmitted ψ hdk
  have hnA : Nonempty a := ψ.nonempty_kept
  have hnS : Nonempty (stateSplittingSourceSupport ψ) :=
    coherentMergingSourceSupport_nonempty (stateSplittingMergingSource ψ)
  exact ⟨MaximallyEntangledSplittingProtocol.ofMerging C
      (Classical.arbitrary q, Classical.arbitrary a)
      (Classical.arbitrary (stateSplittingSourceSupport ψ)),
    le_trans (MaximallyEntangledSplittingProtocol.ofMerging_purifiedError_le C _ _) hC,
    rfl, rfl⟩

/-- A transmitted register of rank one splits perfectly, without communication
and without entanglement cost. -/
theorem PureVector.exists_maximallyEntangledSplittingProtocol_of_card_one
    (ψ : PureVector (Prod (Prod a ap) r))
    {weight : ℝ} (hw0 : 0 < weight) (hw1 : weight ≤ 1)
    (hcard : Fintype.card (stateSplittingSourceSupport ψ) = 1) :
    ∃ P : MaximallyEntangledSplittingProtocol ψ (Fin 1) (Fin 1) (Prod (Fin 1) r),
      P.subnormalizedPurifiedError weight hw0.le hw1 = 0 ∧
      P.quantumCommunicationCost = 0 ∧ P.entanglementCost = 0 := by
  classical
  have hnA : Nonempty a := ψ.nonempty_kept
  have hnS : Nonempty (stateSplittingSourceSupport ψ) :=
    coherentMergingSourceSupport_nonempty (stateSplittingMergingSource ψ)
  obtain ⟨C, hC⟩ :=
    PureVector.exists_coherentMergingOneShotProtocol_of_card_one
      (stateSplittingMergingSource ψ) hw0 hw1 hcard
  refine ⟨MaximallyEntangledSplittingProtocol.ofMerging C
      (Classical.arbitrary (Fin 1), Classical.arbitrary a)
      (Classical.arbitrary (stateSplittingSourceSupport ψ)), ?_, ?_, ?_⟩
  · exact le_antisymm
      (le_trans (MaximallyEntangledSplittingProtocol.ofMerging_subnormalizedPurifiedError_le C _ _ hw0.le hw1) hC.le)
      (MaximallyEntangledSplittingProtocol.subnormalizedPurifiedError_nonneg _ weight hw0.le hw1)
  · rw [MaximallyEntangledSplittingProtocol.quantumCommunicationCost, Fintype.card_fin,
      Nat.cast_one, log2_one]
  · rw [MaximallyEntangledSplittingProtocol.entanglementCost, Fintype.card_fin,
      Nat.cast_one, log2_one]

section SourceFormulas

/-- One-shot quantum state splitting when the rank of the reduced state of the
transmitted register is a power of two.  The entanglement cost and the quantum
communication cost are the formulas of the source: the entanglement cost is
`coherentMergingSourceGain`, that is `⌊(m + h) / 2 - 2 log₂ (1/ε)⌋` ebits, and
the quantum communication cost is the least integer that is at least
`(m - h) / 2 + 2 log₂ (1/ε)` qubits. -/
theorem PureVector.exists_maximallyEntangledSplittingProtocol_of_pow_card
    (ψ : PureVector (Prod (Prod a ap) r))
    {weight : ℝ} (hw0 : 0 < weight) (hw1 : weight ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (h : ℝ)
    (hh : h ≤ (stateSplittingReferenceMarginal ψ).conditionalMinEntropy - log2 weight)
    {m : ℕ} (hm : Fintype.card (stateSplittingSourceSupport ψ) = 2 ^ m)
    (hhm : h ≤ (m : ℝ))
    (hfeas : 2 * log2 (1 / ε) ≤ ((m : ℝ) + h) / 2)
    (g : ℕ) (hg : g = coherentMergingSourceGain ((m : ℝ)) h ε) :
    ∃ P : MaximallyEntangledSplittingProtocol ψ (Fin (2 ^ (m - g))) (Fin (2 ^ g))
        (Prod (Fin (2 ^ g)) r),
      P.subnormalizedPurifiedError weight hw0.le hw1 ≤ ε ∧
      P.entanglementCost = (g : ℝ) ∧
      P.quantumCommunicationCost = ((m - g : ℕ) : ℝ) ∧
      coherentMergingSourceCost ((m : ℝ)) h ε = m - g := by
  classical
  obtain ⟨C, hC, -, -, hcost⟩ :=
    PureVector.exists_coherentMergingOneShotProtocol_of_pow_card
      (stateSplittingMergingSource ψ) hw0 hw1 hε0 hε1 h hh hm hhm hfeas g hg
  have hnA : Nonempty a := ψ.nonempty_kept
  have hnS : Nonempty (stateSplittingSourceSupport ψ) :=
    coherentMergingSourceSupport_nonempty (stateSplittingMergingSource ψ)
  have hnq : Nonempty (Fin (2 ^ (m - g))) :=
    Fintype.card_pos_iff.mp (by simp)
  refine ⟨MaximallyEntangledSplittingProtocol.ofMerging C
      (Classical.arbitrary (Fin (2 ^ (m - g))), Classical.arbitrary a)
      (Classical.arbitrary (stateSplittingSourceSupport ψ)),
    le_trans (MaximallyEntangledSplittingProtocol.ofMerging_subnormalizedPurifiedError_le C _ _ hw0.le hw1) hC,
    ?_, ?_, hcost⟩
  · rw [MaximallyEntangledSplittingProtocol.entanglementCost, Fintype.card_fin,
      log2_two_pow_nat]
  · rw [MaximallyEntangledSplittingProtocol.quantumCommunicationCost, Fintype.card_fin,
      log2_two_pow_nat]

/-- One-shot quantum state splitting for a general rank of the reduced state of
the transmitted register.  The source's rounding formulas need the compressed
register to split into a power-of-two number of cells, so the register is
padded to `2 ^ m` with `m = ⌈log₂ k⌉`.  The entanglement cost is the source's
value `coherentMergingSourceGain (log₂ k) h ε`, and the quantum communication
cost exceeds the source's value `coherentMergingSourceCost (log₂ k) h ε` by at
most one qubit. -/
theorem PureVector.exists_maximallyEntangledSplittingProtocol_general
    (ψ : PureVector (Prod (Prod a ap) r))
    {weight : ℝ} (hw0 : 0 < weight) (hw1 : weight ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (h : ℝ)
    (hh : h ≤ (stateSplittingReferenceMarginal ψ).conditionalMinEntropy - log2 weight)
    {m : ℕ}
    (hm : (m : ℝ) = (Nat.ceil (log2 (Fintype.card (stateSplittingSourceSupport ψ) : ℝ)) : ℝ))
    (hhm : h ≤ (m : ℝ))
    (hfeas : 2 * log2 (1 / ε) ≤
      (log2 (Fintype.card (stateSplittingSourceSupport ψ) : ℝ) + h) / 2)
    (g : ℕ)
    (hg : g = coherentMergingSourceGain
      (log2 (Fintype.card (stateSplittingSourceSupport ψ) : ℝ)) h ε) :
    ∃ P : MaximallyEntangledSplittingProtocol ψ (Fin (2 ^ (m - g))) (Fin (2 ^ g))
        ((Fin (2 ^ g) × Fin (2 ^ (m - g))) × r),
      P.subnormalizedPurifiedError weight hw0.le hw1 ≤ ε ∧
      P.entanglementCost = (g : ℝ) ∧
      P.quantumCommunicationCost = ((m - g : ℕ) : ℝ) ∧
      m - g ≤ coherentMergingSourceCost
        (log2 (Fintype.card (stateSplittingSourceSupport ψ) : ℝ)) h ε + 1 := by
  classical
  obtain ⟨C, hC, -, -, hcost⟩ :=
    PureVector.exists_coherentMergingOneShotProtocol_general
      (stateSplittingMergingSource ψ) hw0 hw1 hε0 hε1 h hh hm hhm hfeas g hg
  have hnA : Nonempty a := ψ.nonempty_kept
  have hnS : Nonempty (stateSplittingSourceSupport ψ) :=
    coherentMergingSourceSupport_nonempty (stateSplittingMergingSource ψ)
  have hnq : Nonempty (Fin (2 ^ (m - g))) :=
    Fintype.card_pos_iff.mp (by simp)
  refine ⟨MaximallyEntangledSplittingProtocol.ofMerging C
      (Classical.arbitrary (Fin (2 ^ (m - g))), Classical.arbitrary a)
      (Classical.arbitrary (stateSplittingSourceSupport ψ)),
    le_trans (MaximallyEntangledSplittingProtocol.ofMerging_subnormalizedPurifiedError_le C _ _ hw0.le hw1) hC,
    ?_, ?_, hcost⟩
  · rw [MaximallyEntangledSplittingProtocol.entanglementCost, Fintype.card_fin,
      log2_two_pow_nat]
  · rw [MaximallyEntangledSplittingProtocol.quantumCommunicationCost, Fintype.card_fin,
      log2_two_pow_nat]

end SourceFormulas

end Achievability

end

end QIT
