/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.Embezzling
public import QIT.Measurements.Instrument
public import QIT.Channels.Diamond
public import QIT.Channels.DiamondNorm
public import QIT.Information.Entropy.Entropy
public import QIT.Util.TensorPower
public import QIT.Util.Order.EReal

/-!
# Reverse Shannon simulation protocols

Finite one-way simulation circuits for a channel `E`: a shared embezzling
resource, Alice's measurement instrument whose classical outcome indexes an
explicitly classical transcript register, a separately counted quantum
transmission wire, and Bob's outcome-conditioned correction.  The induced
channel is pinned pointwise to the circuit composite; the full diamond-norm
error, the classical bit cost of the transcript, and the quantum cost of the
wire are all computed from the data.  The asymptotic layer records vanishing
error, the limit superior of the normalized classical cost, and the
operational infimum cost; achievability and feasibility are not asserted
[BertaChristandlRenner2009Qrst, QRST_v18.tex:583-605].
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w y z s t m n o

noncomputable section

/-- Attach the shared resource to the channel input, grouping Alice's side
with her half of the resource. -/
def reverseShannonResourceAttachEquiv
    (a : Type u) (ea : Type t) (eb : Type m) :
    Prod a (Prod ea eb) ≃ Prod (Prod a ea) eb where
  toFun x := ((x.1, x.2.1), x.2.2)
  invFun x := (x.1.1, (x.1.2, x.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

/-- Regroup Alice's instrument output and Bob's half of the resource so
Bob's input wire `q × eb` is the left factor and Alice's trash is the right
factor. -/
def reverseShannonBobRegroupEquiv
    (q : Type y) (tA : Type z) (eb : Type m) :
    Prod (Prod q tA) eb ≃ Prod (Prod q eb) tA where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A finite one-way reverse Shannon simulation circuit for a channel `E`:
Alice applies a measurement instrument on her input together with her half of
a shared embezzling resource, the classical outcome indexes the transcript
register, an auxiliary quantum wire is transmitted, and Bob applies the
outcome-conditioned correction using his half of the resource.  The
realization channel is pinned pointwise to this composite; no output, error,
or cost is a field of the structure. -/
structure ReverseShannonOneShotProtocol (E : Channel a b)
    (x : Type w) (q : Type y) (tA : Type z) (tB : Type s)
    (ea : Type t) (eb : Type m) (pa : Type n) (pb : Type o)
    [Fintype x] [Fintype q] [DecidableEq q]
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb] where
  resource : EmbezzlingResource ea eb pa pb
  aliceInstrument : FiniteInstrument (Prod a ea) (Prod q tA) x
  bobChannel : x → Channel (Prod q eb) (Prod b tB)
  realization : Channel a b
  realization_map : ∀ X : CMatrix a,
    realization.map X =
      ∑ result : x,
        partialTraceB (a := b) (b := tB)
          (partialTraceB (a := Prod b tB) (b := tA)
            (MatrixMap.kron (bobChannel result).map (Channel.idChannel tA).map
              ((Channel.reindex (reverseShannonBobRegroupEquiv q tA eb)).map
                (MatrixMap.kron (aliceInstrument.branch result)
                  (Channel.idChannel eb).map
                  ((Channel.reindex (reverseShannonResourceAttachEquiv a ea eb)).map
                    (Matrix.kronecker X resource.state.state.matrix))))))

namespace ReverseShannonOneShotProtocol

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
variable {x : Type w} {q : Type y} {tA : Type z} {tB : Type s}
variable {ea : Type t} {eb : Type m} {pa : Type n} {pb : Type o}
variable [Fintype x] [Fintype q] [DecidableEq q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable {E : Channel a b}

/-- The channel induced by the simulation circuit. -/
def inducedChannel
    (P : ReverseShannonOneShotProtocol E x q tA tB ea eb pa pb) :
    Channel a b :=
  P.realization

omit [Nonempty a] in
/-- The induced channel is the pinned realization. -/
theorem inducedChannel_eq
    (P : ReverseShannonOneShotProtocol E x q tA tB ea eb pa pb) :
    P.inducedChannel = P.realization :=
  rfl

/-- The simulation error in the unhalved full diamond norm of the source
convention. -/
def diamondError
    (P : ReverseShannonOneShotProtocol E x q tA tB ea eb pa pb) : ℝ :=
  Channel.diamondNorm P.realization E

/-- The simulation error is nonnegative. -/
theorem diamondError_nonneg
    (P : ReverseShannonOneShotProtocol E x q tA tB ea eb pa pb) :
    0 ≤ P.diamondError :=
  Channel.diamondNorm_nonneg P.realization E

/-- One-shot reverse Shannon simulation with error `ε`, in the source
convention. -/
def IsErrorAtMost
    (P : ReverseShannonOneShotProtocol E x q tA tB ea eb pa pb) (ε : ℝ) : Prop :=
  P.diamondError ≤ ε

/-- The classical communication cost in bits: the log-cardinality of the
explicitly classical transcript register. -/
def classicalCommunicationCost
    (_P : ReverseShannonOneShotProtocol E x q tA tB ea eb pa pb) : ℝ :=
  log2 (Fintype.card x : ℝ)

/-- The auxiliary quantum communication cost in qubits: the log-cardinality
of the quantum transmission wire, counted separately from the transcript. -/
def quantumCommunicationCost
    (_P : ReverseShannonOneShotProtocol E x q tA tB ea eb pa pb) : ℝ :=
  log2 (Fintype.card q : ℝ)

/-- The purified-distance accuracy of the underlying embezzling resource. -/
def embezzlingAccuracy
    (P : ReverseShannonOneShotProtocol E x q tA tB ea eb pa pb) : ℝ :=
  P.resource.accuracy

end ReverseShannonOneShotProtocol

variable [Nonempty a]

/-- An asymptotic reverse Shannon simulation: a sequence of one-shot
simulation circuits for the tensor powers of `E` whose full diamond-norm
errors tend to zero. -/
structure ReverseShannonSimulationSequence (E : Channel a b)
    (x : ℕ → Type w) (q : ℕ → Type y) (tA : ℕ → Type z) (tB : ℕ → Type s)
    (ea : ℕ → Type t) (eb : ℕ → Type m) (pa : ℕ → Type n) (pb : ℕ → Type o)
    [∀ k, Fintype (x k)] [∀ k, Fintype (q k)] [∀ k, DecidableEq (q k)]
    [∀ k, Fintype (tA k)] [∀ k, DecidableEq (tA k)]
    [∀ k, Fintype (tB k)] [∀ k, DecidableEq (tB k)]
    [∀ k, Fintype (ea k)] [∀ k, DecidableEq (ea k)]
    [∀ k, Fintype (eb k)] [∀ k, DecidableEq (eb k)]
    [∀ k, Fintype (pa k)] [∀ k, DecidableEq (pa k)] [∀ k, Nonempty (pa k)]
    [∀ k, Fintype (pb k)] [∀ k, DecidableEq (pb k)] where
  protocol : (n : ℕ) → ReverseShannonOneShotProtocol (E.tensorPower n)
      (x n) (q n) (tA n) (tB n) (ea n) (eb n) (pa n) (pb n)
  error_tendsto_zero :
    Filter.Tendsto (fun n : ℕ => (protocol n).diamondError) Filter.atTop (nhds 0)

namespace ReverseShannonSimulationSequence

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
variable {x : ℕ → Type w} {q : ℕ → Type y} {tA : ℕ → Type z} {tB : ℕ → Type s}
variable {ea : ℕ → Type t} {eb : ℕ → Type m} {pa : ℕ → Type n} {pb : ℕ → Type o}
variable [∀ k, Fintype (x k)] [∀ k, Fintype (q k)] [∀ k, DecidableEq (q k)]
variable [∀ k, Fintype (tA k)] [∀ k, DecidableEq (tA k)]
variable [∀ k, Fintype (tB k)] [∀ k, DecidableEq (tB k)]
variable [∀ k, Fintype (ea k)] [∀ k, DecidableEq (ea k)]
variable [∀ k, Fintype (eb k)] [∀ k, DecidableEq (eb k)]
variable [∀ k, Fintype (pa k)] [∀ k, DecidableEq (pa k)] [∀ k, Nonempty (pa k)]
variable [∀ k, Fintype (pb k)] [∀ k, DecidableEq (pb k)]
variable {E : Channel a b}

/-- The full diamond-norm error of the `n`-th block simulation. -/
def error
    (S : ReverseShannonSimulationSequence E x q tA tB ea eb pa pb) (n : ℕ) : ℝ :=
  (S.protocol n).diamondError

/-- The normalized classical communication cost of the `n`-th block, with a
zero blocklength guard. -/
def classicalCommunicationCostAt
    (_S : ReverseShannonSimulationSequence E x q tA tB ea eb pa pb) (n : ℕ) : ℝ :=
  if n = 0 then 0 else log2 (Fintype.card (x n) : ℝ) / (n : ℝ)

/-- The normalized auxiliary quantum communication cost of the `n`-th block,
with a zero blocklength guard. -/
def quantumCommunicationCostAt
    (_S : ReverseShannonSimulationSequence E x q tA tB ea eb pa pb) (n : ℕ) : ℝ :=
  if n = 0 then 0 else log2 (Fintype.card (q n) : ℝ) / (n : ℝ)

/-- The classical communication cost of the asymptotic simulation: the limit
superior of the normalized transcript costs. -/
def classicalCommunicationLimsup
    (S : ReverseShannonSimulationSequence E x q tA tB ea eb pa pb) : EReal :=
  Filter.limsup (fun n : ℕ => (S.classicalCommunicationCostAt n : EReal))
    Filter.atTop

/-- The auxiliary quantum communication cost of the asymptotic simulation:
the limit superior of the normalized wire costs. -/
def quantumCommunicationLimsup
    (S : ReverseShannonSimulationSequence E x q tA tB ea eb pa pb) : EReal :=
  Filter.limsup (fun n : ℕ => (S.quantumCommunicationCostAt n : EReal))
    Filter.atTop

end ReverseShannonSimulationSequence

namespace Channel

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
variable (E : Channel a b)

/-- A rate is reverse Shannon achievable for `E` when some asymptotic
simulation sequence of one-way circuits realizes it: the sequence exhibits
vanishing full diamond-norm error, limit-superior normalized classical cost
at most the rate, and vanishing auxiliary quantum transmission.  The source's
asymptotic simulation carries only classical communication, so an achievable
sequence must not smuggle the channel through the quantum wire. -/
def IsReverseShannonAchievableRate (r : EReal) : Prop :=
  ∃ (x : ℕ → Type w), ∃ (_ : ∀ k, Fintype (x k)),
  ∃ (q : ℕ → Type y), ∃ (_ : ∀ k, Fintype (q k)), ∃ (_ : ∀ k, DecidableEq (q k)),
  ∃ (tA : ℕ → Type z), ∃ (_ : ∀ k, Fintype (tA k)), ∃ (_ : ∀ k, DecidableEq (tA k)),
  ∃ (tB : ℕ → Type s), ∃ (_ : ∀ k, Fintype (tB k)), ∃ (_ : ∀ k, DecidableEq (tB k)),
  ∃ (ea : ℕ → Type t), ∃ (_ : ∀ k, Fintype (ea k)), ∃ (_ : ∀ k, DecidableEq (ea k)),
  ∃ (eb : ℕ → Type m), ∃ (_ : ∀ k, Fintype (eb k)), ∃ (_ : ∀ k, DecidableEq (eb k)),
  ∃ (pa : ℕ → Type n), ∃ (_ : ∀ k, Fintype (pa k)), ∃ (_ : ∀ k, DecidableEq (pa k)),
    ∃ (_ : ∀ k, Nonempty (pa k)),
  ∃ (pb : ℕ → Type o), ∃ (_ : ∀ k, Fintype (pb k)), ∃ (_ : ∀ k, DecidableEq (pb k)),
  ∃ S : ReverseShannonSimulationSequence E x q tA tB ea eb pa pb,
    S.classicalCommunicationLimsup ≤ r ∧ S.quantumCommunicationLimsup ≤ 0

/-- The reverse Shannon classical communication cost of a channel: the
infimum of achievable limit-superior rates.  Feasibility of any finite rate
is deliberately not asserted here. -/
def reverseShannonClassicalCost : EReal :=
  sInf {r : EReal | E.IsReverseShannonAchievableRate.{u, v, w, y, z, s, t, m, n, o} r}

end Channel

end

end QIT
