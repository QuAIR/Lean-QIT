/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.LocalProtocol
public import QIT.Protocols.StateSplitting.ProtocolTransfer
public import QIT.Protocols.StateSplitting.SpectralBinning
public import QIT.Protocols.Embezzling.Basic
public import QIT.Channels.DiamondNorm
public import QIT.States.MaximallyMixed

/-!
# Full transmission, zero weight and one-dimensional state splitting
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT.SplittingBoundary

open QIT

universe u v w x y z m n o p

noncomputable section

open QIT.SplittingLocalProtocol

/-- Entrywise formula for the realized output, with the reference spectator
removed by the tensor-identity slice lemma. -/
theorem outputState_entry
    {a : Type u} {ap : Type v} {r : Type w} {q : Type x}
    {tA : Type y} {tB : Type z} {ea : Type m} {eb : Type n}
    {pa : Type o} {pb : Type p}
    [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype ap] [DecidableEq ap]
    [Fintype r] [DecidableEq r] [Fintype q] [DecidableEq q]
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    {ψ : PureVector (Prod (Prod a ap) r)} {weight : ℝ}
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight)
    (x y : Prod a ap) (i j : r) :
    P.outputState.matrix (x, i) (y, j) =
      P.realization.map (fun u v => P.initialState.matrix (u, i) (v, j)) x y := by
  change MatrixMap.kron P.realization.map (Channel.idChannel r).map
    P.initialState.matrix (x, i) (y, j) = _
  exact MatrixMap.kron_idChannel_apply_slice P.realization.map P.initialState.matrix
    (x, i) (y, j)

@[simp]
theorem kron_idChannel_idChannel
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (X : CMatrix (Prod a b)) :
    MatrixMap.kron (Channel.idChannel a).map (Channel.idChannel b).map X = X := by
  ext xy xy'
  rcases xy with ⟨x, y⟩
  rcases xy' with ⟨x', y'⟩
  rw [MatrixMap.kron_idChannel_apply_slice]
  exact congrFun (congrFun (idChannel_map_apply (fun i i' => X (i, y) (i', y'))) x) x'

/-- A zero-wire protocol with arbitrary local operations, specialized to zero
source weight.  The supplied resource is data, not an existence premise. -/
def zeroWeightProtocol
    {a : Type u} {ap : Type v} {r : Type w}
    {tA : Type y} {tB : Type z} {ea : Type m} {eb : Type n}
    {pa : Type o} {pb : Type p}
    [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype ap] [DecidableEq ap]
    [Fintype r] [DecidableEq r]
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod (Prod a ap) r))
    (A : Channel (Prod (Prod a ap) ea) (Prod (Prod a Unit) tA))
    (B : Channel (Prod Unit eb) (Prod ap tB)) :
    StateSplittingProtocol a ap r Unit tA tB ea eb pa pb ψ 0 :=
  coreProtocol R ψ 0 le_rfl zero_le_one A B

@[simp]
theorem zeroWeightProtocol_quantumCommunicationCost
    {a : Type u} {ap : Type v} {r : Type w}
    {tA : Type y} {tB : Type z} {ea : Type m} {eb : Type n}
    {pa : Type o} {pb : Type p}
    [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype ap] [DecidableEq ap]
    [Fintype r] [DecidableEq r]
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod (Prod a ap) r))
    (A : Channel (Prod (Prod a ap) ea) (Prod (Prod a Unit) tA))
    (B : Channel (Prod Unit eb) (Prod ap tB)) :
    (zeroWeightProtocol R ψ A B).quantumCommunicationCost = 0 := by
  simp [StateSplittingProtocol.quantumCommunicationCost, QIT.log2_one]

@[simp]
theorem zeroWeightProtocol_sourceState
    {a : Type u} {ap : Type v} {r : Type w}
    {tA : Type y} {tB : Type z} {ea : Type m} {eb : Type n}
    {pa : Type o} {pb : Type p}
    [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype ap] [DecidableEq ap]
    [Fintype r] [DecidableEq r]
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod (Prod a ap) r))
    (A : Channel (Prod (Prod a ap) ea) (Prod (Prod a Unit) tA))
    (B : Channel (Prod Unit eb) (Prod ap tB)) :
    (zeroWeightProtocol R ψ A B).sourceState =
      SubnormalizedState.zero (Prod (Prod a ap) r) := by
  apply SubnormalizedState.ext
  simp [StateSplittingProtocol.sourceState,
    SubnormalizedState.zero]

@[simp]
theorem zeroWeightProtocol_outputState
    {a : Type u} {ap : Type v} {r : Type w}
    {tA : Type y} {tB : Type z} {ea : Type m} {eb : Type n}
    {pa : Type o} {pb : Type p}
    [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype ap] [DecidableEq ap]
    [Fintype r] [DecidableEq r]
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod (Prod a ap) r))
    (A : Channel (Prod (Prod a ap) ea) (Prod (Prod a Unit) tA))
    (B : Channel (Prod Unit eb) (Prod ap tB)) :
    (zeroWeightProtocol R ψ A B).outputState =
      SubnormalizedState.zero (Prod (Prod a ap) r) := by
  apply SubnormalizedState.ext
  simp [StateSplittingProtocol.outputState, StateSplittingProtocol.initialState,
    StateSplittingProtocol.sourceState, zeroWeightProtocol,
    coreProtocol, SubnormalizedState.prod,
    SubnormalizedState.reindex, State.toSubnormalized, SubnormalizedState.zero,
    Matrix.kronecker]

@[simp]
theorem zeroWeightProtocol_purifiedError
    {a : Type u} {ap : Type v} {r : Type w}
    {tA : Type y} {tB : Type z} {ea : Type m} {eb : Type n}
    {pa : Type o} {pb : Type p}
    [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype ap] [DecidableEq ap]
    [Fintype r] [DecidableEq r]
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod (Prod a ap) r))
    (A : Channel (Prod (Prod a ap) ea) (Prod (Prod a Unit) tA))
    (B : Channel (Prod Unit eb) (Prod ap tB)) :
    (zeroWeightProtocol R ψ A B).purifiedError = 0 := by
  rw [StateSplittingProtocol.purifiedError, zeroWeightProtocol_outputState]
  change (SubnormalizedState.zero (Prod (Prod a ap) r)).purifiedDistance
    (zeroWeightProtocol R ψ A B).sourceState = 0
  rw [zeroWeightProtocol_sourceState]
  exact SubnormalizedState.purifiedDistance_self _

/-- Send the entire transferred system. The resource is idle and both local
operations are identities. This works for any weight, including zero. -/
def directTransfer
    {a : Type u} {ap : Type v} {r : Type w}
    [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype ap] [DecidableEq ap]
    [Fintype r] [DecidableEq r]
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) :
    StateSplittingProtocol a ap r ap (TensorPower (Fin 2) 0) (TensorPower (Fin 2) 0)
      (TensorPower (Fin 2) 0) (TensorPower (Fin 2) 0) (Fin 2) (Fin 2) ψ weight :=
  coreProtocol (cyclicShiftEmbezzlingResource 0) ψ weight hw0 hw1
    (Channel.idChannel _) (Channel.idChannel _)

/-- The identity local circuit with two empty trash registers is just a
regrouping followed by a singleton partial trace. -/
theorem singletonWireCircuit_apply
    {a : Type u} {ap : Type v} [Fintype a] [DecidableEq a]
    [Fintype ap] [DecidableEq ap]
    (M : CMatrix (Prod (Prod (Prod a ap) (TensorPower (Fin 2) 0))
      (TensorPower (Fin 2) 0)))
    (x y : Prod a ap) :
    partialTraceA (a := Prod (TensorPower (Fin 2) 0) (TensorPower (Fin 2) 0))
        (b := Prod a ap)
      ((Channel.reindex
        (stateSplittingFinalEquiv ap (TensorPower (Fin 2) 0) a
          (TensorPower (Fin 2) 0))).map
        (MatrixMap.kron (Channel.idChannel (Prod ap (TensorPower (Fin 2) 0))).map
          (Channel.idChannel (Prod a (TensorPower (Fin 2) 0))).map
          ((Channel.reindex
            (stateSplittingBobRegroupEquiv a ap (TensorPower (Fin 2) 0)
              (TensorPower (Fin 2) 0))).map
            (MatrixMap.kron
              (Channel.idChannel (Prod (Prod a ap) (TensorPower (Fin 2) 0))).map
              (Channel.idChannel (TensorPower (Fin 2) 0)).map M)))) x y =
      ∑ t : Prod (TensorPower (Fin 2) 0) (TensorPower (Fin 2) 0),
        M ((x, t.2), t.1) ((y, t.2), t.1) := by
  rw [kron_idChannel_idChannel M]
  rw [kron_idChannel_idChannel]
  simp [Channel.reindex_map_submatrix, stateSplittingBobRegroupEquiv,
    stateSplittingFinalEquiv, partialTraceA]

set_option maxHeartbeats 1000000 in
@[simp]
theorem directTransfer_outputState
    {a : Type u} {ap : Type v} {r : Type w}
    [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype ap] [DecidableEq ap]
    [Fintype r] [DecidableEq r]
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) :
    (directTransfer ψ weight hw0 hw1).outputState =
      (directTransfer ψ weight hw0 hw1).targetState := by
  apply SubnormalizedState.ext
  change _ = weight • ψ.state.matrix
  ext x y
  rcases x with ⟨⟨a₀, i⟩, r₀⟩
  rcases y with ⟨⟨b₀, j⟩, s₀⟩
  rw [outputState_entry]
  let M : CMatrix (Prod (Prod (Prod a ap) (TensorPower (Fin 2) 0))
      (TensorPower (Fin 2) 0)) :=
    fun u v => (directTransfer ψ weight hw0 hw1).initialState.matrix
      (u, r₀) (v, s₀)
  change (directTransfer ψ weight hw0 hw1).realization.map M
    (a₀, i) (b₀, j) = _
  rw [(directTransfer ψ weight hw0 hw1).realization_map M]
  have hA : (directTransfer ψ weight hw0 hw1).aliceOperation =
      Channel.idChannel _ := rfl
  have hB : (directTransfer ψ weight hw0 hw1).bobOperation =
      Channel.idChannel _ := rfl
  simp only [hA, hB]
  rw [singletonWireCircuit_apply (a := a) (ap := ap) M (a₀, i) (b₀, j)]
  simp [M, StateSplittingProtocol.initialState, StateSplittingProtocol.sourceState,
    directTransfer, coreProtocol,
    SubnormalizedState.prod, SubnormalizedState.reindex, State.toSubnormalized,
    EmbezzlingResource.resourceState, cyclicShiftEmbezzlingResource, embezzlingMu,
    stateSplittingAttachReferenceEquiv, stateSplittingBobRegroupEquiv,
    stateSplittingFinalEquiv,
    Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, tensorPower_card]

@[simp]
theorem directTransfer_purifiedError
    {a : Type u} {ap : Type v} {r : Type w}
    [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype ap] [DecidableEq ap]
    [Fintype r] [DecidableEq r]
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) :
    (directTransfer ψ weight hw0 hw1).purifiedError = 0 := by
  rw [StateSplittingProtocol.purifiedError, directTransfer_outputState]
  exact SubnormalizedState.purifiedDistance_self _

/-- For zero source weight use two fixed local preparations and a one-element wire. -/
theorem canSplit_zero {a ap r : Type} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype ap] [DecidableEq ap] [Nonempty ap] [Fintype r] [DecidableEq r]
    (ψ : PureVector (Prod (Prod a ap) r)) : CanSplit ψ 0 0 0 := by
  let R := cyclicShiftEmbezzlingResource 0
  let A : Channel (Prod (Prod a ap) (TensorPower (Fin 2) 0)) (Prod (Prod a Unit) Unit) :=
    Channel.replacer (State.maximallyMixed _)
  let B : Channel (Prod Unit (TensorPower (Fin 2) 0)) (Prod ap Unit) :=
    Channel.replacer (State.maximallyMixed _)
  exact ⟨_, .intro (zeroWeightProtocol R ψ A B) (zeroWeightProtocol_purifiedError R ψ A B).le le_top,
    (zeroWeightProtocol_quantumCommunicationCost R ψ A B).le⟩

/-- Full transmission is exact and costs precisely the log-dimension. -/
theorem canSplit_direct {a ap r : Type} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype ap] [DecidableEq ap] [Nonempty ap] [Fintype r] [DecidableEq r]
    (ψ : PureVector (Prod (Prod a ap) r)) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    CanSplit ψ t 0 (log2 (Fintype.card ap : ℝ)) :=
  ⟨_, .intro (directTransfer ψ t ht ht') (directTransfer_purifiedError ψ t ht ht').le le_top, le_rfl⟩

/-- A one-dimensional transmitted system requires no communication at any source weight. -/
theorem canSplit_card_one {a ap r : Type} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
    (ψ : PureVector (Prod (Prod a ap) r)) (h : Fintype.card ap = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : CanSplit ψ t 0 0 := by
  obtain ⟨x, _⟩ := Fintype.card_eq_one_iff.mp h
  have : Nonempty ap := ⟨x⟩
  simpa only [h, Nat.cast_one, log2_one] using canSplit_direct ψ ht ht'

end

end QIT.SplittingBoundary
