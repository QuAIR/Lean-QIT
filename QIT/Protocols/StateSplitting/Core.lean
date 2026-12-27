/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.Embezzling
public import QIT.Channels.Diamond
public import QIT.States.Subnormalized
public import QIT.Information.Entropy.Entropy

/-!
# Quantum state splitting circuits

The circuit shape of quantum state splitting with an embezzling state: local
operations at Alice's and Bob's sides, a quantum transmission wire counted in
qubits, and a shared embezzling resource, applied to a subnormalized pure
source with an explicit reference.  The output error is the computed purified
distance between the realized output and the target; no achievability is
asserted on this surface
[BertaChristandlRenner2009Qrst, QRST_v18.tex:392-411].
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w x y z m n o p

noncomputable section

/-- Regroup Alice's output and Bob's half of the resource so Bob's input wire
`q × eb` is the left factor and Alice's kept system `a × tA` is the right
factor. -/
def stateSplittingBobRegroupEquiv
    (a : Type u) (q : Type x) (tA : Type y) (eb : Type n) :
    Prod (Prod (Prod a q) tA) eb ≃ Prod (Prod q eb) (Prod a tA) where
  toFun x := ((x.1.1.2, x.2), (x.1.1.1, x.1.2))
  invFun x := (((x.2.1, x.1.1), x.2.2), x.1.2)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Regroup Bob's output with Alice's kept system so the two discarded trash
systems are the left factor and the final output `a × ap` is the right
factor. -/
def stateSplittingFinalEquiv
    (ap : Type v) (tB : Type z) (a : Type u) (tA : Type y) :
    Prod (Prod ap tB) (Prod a tA) ≃ Prod (Prod tB tA) (Prod a ap) where
  toFun x := ((x.1.2, x.2.2), (x.2.1, x.1.1))
  invFun x := ((x.2.2, x.1.1), (x.2.1, x.1.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Attach the shared resource to Alice's side of the source, pushing the
reference to the far right. -/
def stateSplittingAttachReferenceEquiv
    (a : Type u) (ap : Type v) (ea : Type m) (eb : Type n) (r : Type w) :
    Prod (Prod (Prod a ap) r) (Prod ea eb) ≃
      Prod (Prod (Prod (Prod a ap) ea) eb) r where
  toFun x := (((x.1.1, x.2.1), x.2.2), x.1.2)
  invFun x := ((x.1.1.1, x.2), (x.1.1.2, x.1.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- A quantum state splitting circuit with an embezzling resource: local
operations at Alice's and Bob's sides, a quantum transmission wire `q`, and a
shared embezzling resource, applied to a subnormalized pure source with
reference `r`.  The realized output, the purified-distance error, and the
communication cost are all computed from the data; none is a field. -/
structure StateSplittingProtocol
    (a : Type u) (ap : Type v) (r : Type w) (q : Type x)
    (tA : Type y) (tB : Type z) (ea : Type m) (eb : Type n)
    (pa : Type o) (pb : Type p)
    [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype ap] [DecidableEq ap]
    [Fintype r] [DecidableEq r]
    [Fintype q] [DecidableEq q]
    [Fintype tA] [DecidableEq tA]
    [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea]
    [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb]
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ) where
  weight_nonneg : 0 ≤ weight
  weight_le_one : weight ≤ 1
  resource : EmbezzlingResource ea eb pa pb
  aliceOperation : Channel (Prod (Prod a ap) ea) (Prod (Prod a q) tA)
  bobOperation : Channel (Prod q eb) (Prod ap tB)
  realization : Channel (Prod (Prod (Prod a ap) ea) eb) (Prod a ap)
  realization_map : ∀ M : CMatrix (Prod (Prod (Prod a ap) ea) eb),
    realization.map M =
      partialTraceA (a := Prod tB tA) (b := Prod a ap)
        ((Channel.reindex (stateSplittingFinalEquiv ap tB a tA)).map
          (MatrixMap.kron bobOperation.map (Channel.idChannel (Prod a tA)).map
            ((Channel.reindex (stateSplittingBobRegroupEquiv a q tA eb)).map
              (MatrixMap.kron aliceOperation.map (Channel.idChannel eb).map M))))

namespace StateSplittingProtocol

variable {a : Type u} {ap : Type v} {r : Type w} {q : Type x}
variable {tA : Type y} {tB : Type z} {ea : Type m} {eb : Type n}
variable {pa : Type o} {pb : Type p}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype ap] [DecidableEq ap]
variable [Fintype r] [DecidableEq r] [Fintype q] [DecidableEq q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable {ψ : PureVector (Prod (Prod a ap) r)} {weight : ℝ}
variable (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight)

/-- The subnormalized pure source `weight • |ψ⟩⟨ψ|` on `AA' × R`; the choice
`weight = 0` covers the zero-trace branch explicitly. -/
def sourceState : SubnormalizedState (Prod (Prod a ap) r) where
  matrix := weight • ψ.state.matrix
  pos := Matrix.PosSemidef.smul ψ.state.pos P.weight_nonneg
  trace_le_one := by
    rw [Matrix.trace_smul, ψ.state.trace_eq_one, Complex.real_smul, mul_one,
      Complex.ofReal_re]
    exact P.weight_le_one

/-- The joint input `(ρ ⊗ μ)` with the reference pushed to the far right. -/
def initialState :
    SubnormalizedState (Prod (Prod (Prod (Prod a ap) ea) eb) r) :=
  (P.sourceState.prod P.resource.resourceState.toSubnormalized).reindex
    (stateSplittingAttachReferenceEquiv a ap ea eb r)

/-- The target state: the source with the transferred register relabeled to
Bob's side, i.e. the identity transfer of `A'` on the same system type. -/
def targetState : SubnormalizedState (Prod (Prod a ap) r) :=
  P.sourceState

/-- The realized output `(realization ⊗ id_R)(ρ ⊗ μ)` at subnormalized
level. -/
def outputState : SubnormalizedState (Prod (Prod a ap) r) :=
  P.initialState.applyTraceNonincreasingCP
    ((P.realization.prod (Channel.idChannel r)).map)
    (Channel.traceNonincreasingCP_map _)

/-- The purified-distance splitting error between the realized output and the
target. -/
def purifiedError : ℝ :=
  P.outputState.purifiedDistance P.targetState

/-- The purified-distance splitting error is nonnegative. -/
theorem purifiedError_nonneg : 0 ≤ P.purifiedError :=
  Real.sqrt_nonneg _

/-- `ε`-error quantum state splitting, in the source convention. -/
def IsErrorAtMost (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight)
    (ε : ℝ) : Prop :=
  P.purifiedError ≤ ε

/-- The quantum communication cost in qubits: the log-cardinality of the
quantum transmission wire. -/
def quantumCommunicationCost
    (_P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) : ℝ :=
  log2 (Fintype.card q : ℝ)

/-- The purified-distance accuracy of the underlying embezzling resource. -/
def embezzlingAccuracy : ℝ :=
  P.resource.accuracy

end StateSplittingProtocol

end

end QIT
