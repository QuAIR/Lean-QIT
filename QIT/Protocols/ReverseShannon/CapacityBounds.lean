/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Converse
public import QIT.Protocols.ReverseShannon.Teleportation
public import QIT.Protocols.Embezzling.Basic
public import QIT.Protocols.StateSplitting.Converse
public import QIT.Coding.EntanglementAssisted.Asymptotic.Final
public import QIT.Information.AlickiFannesWinter
public import QIT.Information.Entropy.Log2Lemmas
public import QIT.Information.Entropy.MaximallyMixed

/-!
# Reverse Shannon simulation — Capacity Bounds
-/

@[expose] public section

open QIT
open scoped ComplexOrder MatrixOrder

universe u v w y z s t m n o

namespace QIT
namespace ReverseShannonCapacity


noncomputable section

/-! ## The constant channel -/

variable {a : Type u} {b : Type v} {c : Type w} {d : Type y}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]
variable [Fintype d] [DecidableEq d]

/-- The constant channel `K σ : a → b`: discard the input and prepare `σ`.
It is the library replacer channel, `(prepare σ) ∘ traceToUnit`. -/
def K (σ : State b) : Channel a b := Channel.replacer σ

/-- Matrix action of the constant channel: every input is replaced by
`tr X • σ`. -/
@[simp] theorem K_map (σ : State b) (X : CMatrix a) :
    (K (a := a) σ).map X = X.trace • σ.matrix :=
  Channel.replacer_map σ X

/-- The constant channel sends every input state to `σ`. -/
@[simp] theorem K_applyState (σ : State b) (ρ : State a) :
    (K (a := a) σ).applyState ρ = σ :=
  Channel.replacer_applyState σ ρ

/-- The constant channel composed with any channel is the constant channel. -/
theorem K_comp (σ : State b) (N : Channel c a) :
    (K (a := a) σ).comp N = K (a := c) σ := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  change (K (a := a) σ).map (N.map X) = (K (a := c) σ).map X
  rw [K_map, K_map, N.tracePreserving]

/-- Tensor products of constant channels are constant channels.  The two
factors may act on input registers of different types. -/
theorem K_prod (τ : State b) (τ' : State c) :
    (K (a := a) τ).prod (K (a := d) τ') = K (τ.prod τ') := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  ext ⟨i, k⟩ ⟨j, l⟩
  show MatrixMap.kron (K τ).map (K τ').map X (i, k) (j, l) =
    (K (τ.prod τ')).map X (i, k) (j, l)
  have hA : ∀ S : CMatrix a, (K (a := a) τ).map S = S.trace • τ.matrix :=
    fun S => K_map τ S
  have hB : ∀ S : CMatrix d, (K (a := d) τ').map S = S.trace • τ'.matrix :=
    fun S => K_map τ' S
  let S0 : CMatrix d := fun j_1 j' => (K (a := a) τ).map (fun i i' => X (i, j_1) (i', j')) i j
  let S1 : CMatrix d := fun j_1 j' =>
    (Matrix.trace (fun i i' : a => X (i, j_1) (i', j')) • τ.matrix) i j
  have hinner : S0 = S1 := by
    funext j_1 j'
    exact congrFun (congrFun (hA _) i) j
  calc MatrixMap.kron (K (a := a) τ).map (K (a := d) τ').map X (i, k) (j, l)
      = (K (a := d) τ').map
          (fun j_1 j' => (K (a := a) τ).map (fun i i' => X (i, j_1) (i', j')) i j) k l :=
        MatrixMap.kron_apply_slice_right _ _ X i j k l
    _ = ((S0.trace • τ'.matrix) k) l :=
        congrFun (congrFun (hB S0) k) l
    _ = ((S1.trace • τ'.matrix) k) l := by rw [hinner]
    _ = (K (τ.prod τ')).map X (i, k) (j, l) := by
        simp only [K_map, S1, Matrix.trace, Matrix.diag, State.prod, Matrix.kronecker,
          Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
        rw [← Finset.sum_mul, Finset.sum_comm, Fintype.sum_prod_type]
        ring

/-- The constant channel preparing the unit state is the unit channel. -/
theorem K_unit : K (a := PUnit.{u + 1}) (State.unit : State PUnit.{v + 1}) = Channel.unit := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [K_map]
  ext ⟨⟩ ⟨⟩
  show X.trace • (1 : CMatrix PUnit.{v + 1}) PUnit.unit PUnit.unit = X PUnit.unit PUnit.unit
  simp [Matrix.trace, Matrix.diag]

/-- The tensor powers of the constant channel are the constant channels of the
tensor powers of the state. -/
theorem K_tensorPower (σ : State b) (n : ℕ) :
    (K (a := a) σ).tensorPower n = K (σ.tensorPower n) := by
  induction n with
  | zero => rw [Channel.tensorPower_zero, State.tensorPower_zero]; exact K_unit.symm
  | succ n ih =>
    rw [Channel.tensorPower_succ, ih]
    show (K σ).prod (K (σ.tensorPower n)) = K (σ.tensorPower (n + 1))
    exact (K_prod (a := a) (d := TensorPower a n) σ (σ.tensorPower n)).trans
      (congrArg K (State.tensorPower_succ σ n).symm)

/-! ## The constant-output circuit -/

section Circuit

variable {q : Type y} {tA : Type z} {tB : Type s} {ea : Type t} {eb : Type m}
variable [Fintype q] [DecidableEq q] [Fintype tA] [DecidableEq tA]
variable [Fintype tB] [DecidableEq tB] [Fintype ea] [DecidableEq ea]
variable [Fintype eb] [DecidableEq eb]

/-- Trace preservation of a relabeling channel: the trace of a doubly relabeled
matrix along an equivalence equals the trace of the matrix. -/
theorem trace_reindex {α : Type*} {β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (M : CMatrix α) (e : α ≃ β) :
    (M.submatrix e.symm e.symm).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun p => M p p)

/-- The trace of the Alice stage is the trace of the attached input: attaching
the pure resource, relabeling, and applying any channel on Alice's systems
with the identity on Bob's resource half preserves the trace. -/
theorem trace_aliceStage (A : Channel (Prod a ea) (Prod q tA)) (μ : PureVector (Prod ea eb))
    (X : CMatrix a) :
    (MatrixMap.kron A.map (Channel.idChannel eb).map
      ((Channel.reindex (reverseShannonResourceAttachEquiv a ea eb)).map
        (Matrix.kronecker X μ.state.matrix))).trace = X.trace := by
  rw [MatrixMap.trace_kron_idChannel_right, A.tracePreserving, partialTraceB_trace,
    Channel.reindex_map_submatrix, trace_reindex, Matrix.kronecker, Matrix.trace_kronecker,
    μ.state.trace_eq_one, mul_one]

/-- Bob's stage collapses to the replacer: with a replacer `K ρB` on Bob's
side, the circuit composite of Alice's arbitrary channel `A`, the relabelings,
and Bob's channel followed by discarding both trash registers produces
exactly `tr X • ρB.marginalA`, the action of the constant channel
`K ρB.marginalA` on `X`. -/
theorem constantOutput_circuit_map (A : Channel (Prod a ea) (Prod q tA))
    (ρB : State (Prod b tB)) (μ : PureVector (Prod ea eb)) (X : CMatrix a) :
    partialTraceB (a := b) (b := tB)
      (partialTraceB (a := Prod b tB) (b := tA)
        (MatrixMap.kron (K (a := Prod q eb) ρB).map (Channel.idChannel tA).map
          ((Channel.reindex (reverseShannonBobRegroupEquiv q tA eb)).map
            (MatrixMap.kron A.map (Channel.idChannel eb).map
              ((Channel.reindex (reverseShannonResourceAttachEquiv a ea eb)).map
                (Matrix.kronecker X μ.state.matrix)))))) =
      X.trace • ρB.marginalA.matrix := by
  rw [MatrixMap.partialTraceB_kron_idChannel_right, K_map, partialTraceB_trace,
    Channel.reindex_map_submatrix, trace_reindex, trace_aliceStage, partialTraceB_smul]
  rfl

end Circuit

/-! ## The constant-output protocol -/

section Protocol

variable {x : Type w} {q : Type y} {tA : Type z} {tB : Type s}
variable {ea : Type t} {eb : Type m} {pa : Type n} {pb : Type o}
variable [Fintype x] [Subsingleton x] [Nonempty x]
variable [Fintype q] [DecidableEq q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]

/-- The cardinality of a nonempty subsingleton finite type is one. -/
theorem card_eq_one_of_subsingleton_nonempty (ι : Type w) [Fintype ι] [Subsingleton ι]
    [Nonempty ι] : Fintype.card ι = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨Classical.choice inferInstance,
    fun y => Subsingleton.elim y (Classical.choice inferInstance)⟩

/-- A sum indexed by a nonempty subsingleton type collapses to the single
term. -/
theorem sum_const_subsingleton {ι : Type w} [Fintype ι] [Subsingleton ι] [Nonempty ι]
    {M : Type u} [AddCommMonoid M] (r₀ : ι) (F : ι → M) :
    ∑ r : ι, F r = F r₀ := by
  have hcard : Fintype.card ι = 1 := card_eq_one_of_subsingleton_nonempty ι
  calc ∑ r : ι, F r = Fintype.card ι • F r₀ := by
        exact (Finset.sum_congr rfl
          (fun r _ => by rw [Subsingleton.elim r r₀])).trans (Finset.sum_const _)
    _ = F r₀ := by rw [hcard, one_nsmul]

/-- The trivial accuracy-one embezzling resource on one-dimensional registers:
a fixed basis vector on `PUnit × PUnit`, extraction isometries attaching a
chosen ebit half, and the universal purified-distance bound `≤ 1`.  It is
operationally unused by the constant-output simulation. -/
def trivialEmbezzlingResource (pairing : pa ≃ pb) (hpa : Fintype.card pa = 2) :
    EmbezzlingResource PUnit.{t + 1} PUnit.{m + 1} pa pb where
  state := PureVector.basisPureVector
  accuracy := 1
  accuracy_pos := zero_lt_one
  aliceExtraction := ReferenceIsometry.ofInjective
    (fun _ => (PUnit.unit, Classical.choice (inferInstance : Nonempty pa)))
    (fun x y _ => Subsingleton.elim x y)
  bobExtraction := ReferenceIsometry.ofInjective
    (fun _ => (PUnit.unit, Classical.choice
      (⟨pairing (Classical.choice (inferInstance : Nonempty pa))⟩ : Nonempty pb)))
    (fun x y _ => Subsingleton.elim x y)
  ebitPairing := pairing
  ebitRankTwo := hpa
  extraction_purifiedDistance_le := by
    rw [show ((PureVector.basisPureVector (a := Prod PUnit.{t + 1} PUnit.{m + 1})).prod
          (PureVector.maximallyEntangled pairing)).state.reindex
          (embezzlingTargetEquiv PUnit.{t + 1} PUnit.{m + 1} pa pb) =
        (((PureVector.basisPureVector (a := Prod PUnit.{t + 1} PUnit.{m + 1})).prod
          (PureVector.maximallyEntangled pairing)).reindex
          (embezzlingTargetEquiv PUnit.{t + 1} PUnit.{m + 1} pa pb)).state
      from (PureVector.reindex_state _ _).symm]
    exact PureVector.toSub_purifiedDistance_le_one _ _

/-- The subsingleton-indexed constant instrument: every branch applies the
same channel `N`, and the single-outcome sum is `N.map`. -/
def constantOutputInstrument {input : Type u} {output : Type v} {outcome : Type w}
    [Fintype input] [DecidableEq input] [Fintype output] [DecidableEq output]
    [Fintype outcome] [Subsingleton outcome] [Nonempty outcome]
    (N : Channel input output) : FiniteInstrument input output outcome where
  branch _ := N.map
  branchTraceNonincreasingCP _ :=
    MatrixMap.traceNonincreasingCP_of_tracePreserving N.completelyPositive N.tracePreserving
  total := N
  sum_branch_eq_total :=
    sum_const_subsingleton (Classical.choice inferInstance) fun _ => N.map

/-- The exact constant-output reverse Shannon simulation of the constant
channel `K σ`: Bob replays the same constant channel on every transcript
outcome, the realization is pinned pointwise to `tr X • σ` by
`constantOutput_circuit_map`, and the transcript sum collapses since `x` is a
subsingleton. -/
def constantOutputProtocol (σ : State b) (E : Channel a b) (hE : E = K (a := a) σ)
    (τB : State tB) (A : Channel (Prod a ea) (Prod q tA))
    (R : EmbezzlingResource ea eb pa pb) :
    ReverseShannonOneShotProtocol E x q tA tB ea eb pa pb where
  resource := R
  aliceInstrument := constantOutputInstrument A
  bobChannel := fun _ => K (a := Prod q eb) (σ.prod τB)
  realization := E
  realization_map := by
    intro X
    show E.map X = ∑ result : x,
      partialTraceB (a := b) (b := tB)
        (partialTraceB (a := Prod b tB) (b := tA)
          (MatrixMap.kron (K (a := Prod q eb) (σ.prod τB)).map
            (Channel.idChannel tA).map
            ((Channel.reindex (reverseShannonBobRegroupEquiv q tA eb)).map
              (MatrixMap.kron A.map (Channel.idChannel eb).map
                ((Channel.reindex (reverseShannonResourceAttachEquiv a ea eb)).map
                  (Matrix.kronecker X R.state.state.matrix))))))
    have h_each : ∀ r : x,
        partialTraceB (a := b) (b := tB)
            (partialTraceB (a := Prod b tB) (b := tA)
              (MatrixMap.kron (K (a := Prod q eb) (σ.prod τB)).map
                (Channel.idChannel tA).map
                ((Channel.reindex (reverseShannonBobRegroupEquiv q tA eb)).map
                  (MatrixMap.kron A.map (Channel.idChannel eb).map
                    ((Channel.reindex (reverseShannonResourceAttachEquiv a ea eb)).map
                      (Matrix.kronecker X R.state.state.matrix)))))) =
          X.trace • σ.matrix := fun r => by
      rw [constantOutput_circuit_map, State.marginalA_matrix, State.partialTraceB_prod]
    rw [Finset.sum_congr rfl (fun r _ => h_each r),
      sum_const_subsingleton (Classical.choice inferInstance) fun _ => X.trace • σ.matrix,
      hE, K_map]

/-- The full diamond-norm self-distance of any channel is zero. -/
theorem diamondNorm_self_zero (E : Channel a b) [Nonempty a] :
    Channel.diamondNorm E E = 0 := by
  apply le_antisymm _ (Channel.diamondNorm_nonneg E E)
  apply Channel.diamondNorm_le_of_inputReferenceBound
  intro ω
  exact (traceNormDistance_self _).le

/-- The constant-output protocol simulates its channel with zero error. -/
theorem constantOutputProtocol_diamondError (σ : State b) (E : Channel a b)
    (hE : E = K (a := a) σ) (τB : State tB) (A : Channel (Prod a ea) (Prod q tA))
    (R : EmbezzlingResource ea eb pa pb) [Nonempty a] :
    ((constantOutputProtocol σ E hE τB A R) :
      ReverseShannonOneShotProtocol E x q tA tB ea eb pa pb).diamondError = 0 := by
  show Channel.diamondNorm E E = 0
  exact diamondNorm_self_zero E

/-- The constant-output protocol uses a one-element transcript and hence zero
classical communication. -/
theorem constantOutputProtocol_classicalCost (σ : State b) (E : Channel a b)
    (hE : E = K (a := a) σ) (τB : State tB) (A : Channel (Prod a ea) (Prod q tA))
    (R : EmbezzlingResource ea eb pa pb) :
    ((constantOutputProtocol σ E hE τB A R) :
      ReverseShannonOneShotProtocol E x q tA tB ea eb pa pb).classicalCommunicationCost = 0 := by
  show log2 (Fintype.card x : ℝ) = 0
  rw [card_eq_one_of_subsingleton_nonempty x, Nat.cast_one, log2_one]

/-- With a one-element wire, the constant-output protocol uses zero quantum
communication. -/
theorem constantOutputProtocol_quantumCost (σ : State b) (E : Channel a b)
    (hE : E = K (a := a) σ) (τB : State tB) (A : Channel (Prod a ea) (Prod q tA))
    (R : EmbezzlingResource ea eb pa pb) [Subsingleton q] [Nonempty q] :
    ((constantOutputProtocol σ E hE τB A R) :
      ReverseShannonOneShotProtocol E x q tA tB ea eb pa pb).quantumCommunicationCost = 0 := by
  show log2 (Fintype.card q : ℝ) = 0
  rw [card_eq_one_of_subsingleton_nonempty q, Nat.cast_one, log2_one]

omit [Fintype a] [DecidableEq a] in
/-- Tensor powers of a nonempty input stay nonempty. -/
theorem nonempty_tensorPower (n : ℕ) [Nonempty a] : Nonempty (TensorPower a n) := by
  induction n with
  | zero => exact ⟨PUnit.unit⟩
  | succ n ih =>
    have := ih
    exact ⟨(Classical.choice inferInstance, Classical.choice inferInstance)⟩

/-- The two-element type at an arbitrary universe, as the sum of two
one-point types. -/
abbrev twoT : Type n := Sum PUnit.{n + 1} PUnit.{n + 1}

/-- The two-element sum type has cardinality two. -/
theorem twoT_card : Fintype.card (twoT.{n}) = 2 := by
  have h1 : Fintype.card PUnit.{n + 1} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨PUnit.unit, fun y => Subsingleton.elim y PUnit.unit⟩
  show Fintype.card (Sum PUnit.{n + 1} PUnit.{n + 1}) = 2
  rw [Fintype.card_sum, h1]

/-- The canonical equivalence between the two-element types at two
universes. -/
def twoEquiv : twoT.{n} ≃ twoT.{o} where
  toFun := fun x => match x with
    | Sum.inl _ => Sum.inl PUnit.unit
    | Sum.inr _ => Sum.inr PUnit.unit
  invFun := fun x => match x with
    | Sum.inl _ => Sum.inl PUnit.unit
    | Sum.inr _ => Sum.inr PUnit.unit
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

/-- The asymptotic constant-output simulation of `K σ` over arbitrary register
families: block `n` simulates `(K σ).tensorPower n = K (σ.tensorPower n)` with
zero error. -/
def constantOutputSequence
    {x : ℕ → Type w} {q : ℕ → Type y} {tA : ℕ → Type z} {tB : ℕ → Type s}
    {ea : ℕ → Type t} {eb : ℕ → Type m} {pa : ℕ → Type n} {pb : ℕ → Type o}
    [∀ k, Fintype (x k)] [∀ k, Subsingleton (x k)] [∀ k, Nonempty (x k)]
    [∀ k, Fintype (q k)] [∀ k, DecidableEq (q k)]
    [∀ k, Fintype (tA k)] [∀ k, DecidableEq (tA k)]
    [∀ k, Fintype (tB k)] [∀ k, DecidableEq (tB k)]
    [∀ k, Fintype (ea k)] [∀ k, DecidableEq (ea k)]
    [∀ k, Fintype (eb k)] [∀ k, DecidableEq (eb k)]
    [∀ k, Fintype (pa k)] [∀ k, DecidableEq (pa k)] [∀ k, Nonempty (pa k)]
    [∀ k, Fintype (pb k)] [∀ k, DecidableEq (pb k)]
    (σ : State b) (τB : ∀ k, State (tB k))
    (A : ∀ k, Channel (Prod (TensorPower a k) (ea k)) (Prod (q k) (tA k)))
    (R : ∀ k, EmbezzlingResource (ea k) (eb k) (pa k) (pb k)) [Nonempty a] :
    ReverseShannonSimulationSequence (K (a := a) σ) x q tA tB ea eb pa pb where
  protocol := fun n =>
    constantOutputProtocol (σ.tensorPower n) ((K σ).tensorPower n) (K_tensorPower σ n) (τB n)
      (A n) (R n)
  error_tendsto_zero := by
    have : ∀ n : ℕ, Nonempty (TensorPower a n) := fun n => nonempty_tensorPower n
    change Filter.Tendsto
      (fun n : ℕ => Channel.diamondNorm ((K (a := a) σ).tensorPower n)
        ((K (a := a) σ).tensorPower n)) Filter.atTop (nhds 0)
    have h0 : ∀ n : ℕ, Channel.diamondNorm ((K (a := a) σ).tensorPower n)
        ((K (a := a) σ).tensorPower n) = 0 :=
      fun n => diamondNorm_self_zero ((K (a := a) σ).tensorPower n)
    rw [funext h0]
    exact tendsto_const_nhds

/-- The normalized classical cost of the constant-output sequence vanishes
whenever every transcript register has cardinality one. -/
theorem constantOutputSequence_classicalLimsup_zero
    (x : ℕ → Type w) (q : ℕ → Type y) (tA : ℕ → Type z) (tB : ℕ → Type s)
    (ea : ℕ → Type t) (eb : ℕ → Type m) (pa : ℕ → Type n) (pb : ℕ → Type o)
    [∀ k, Fintype (x k)] [∀ k, Subsingleton (x k)] [∀ k, Nonempty (x k)]
    [∀ k, Fintype (q k)] [∀ k, DecidableEq (q k)]
    [∀ k, Fintype (tA k)] [∀ k, DecidableEq (tA k)]
    [∀ k, Fintype (tB k)] [∀ k, DecidableEq (tB k)]
    [∀ k, Fintype (ea k)] [∀ k, DecidableEq (ea k)]
    [∀ k, Fintype (eb k)] [∀ k, DecidableEq (eb k)]
    [∀ k, Fintype (pa k)] [∀ k, DecidableEq (pa k)] [∀ k, Nonempty (pa k)]
    [∀ k, Fintype (pb k)] [∀ k, DecidableEq (pb k)]
    (hc : ∀ k, Fintype.card (x k) = 1)
    (σ : State b) (τB : ∀ k, State (tB k))
    (A : ∀ k, Channel (Prod (TensorPower a k) (ea k)) (Prod (q k) (tA k)))
    (R : ∀ k, EmbezzlingResource (ea k) (eb k) (pa k) (pb k)) [Nonempty a] :
    ((constantOutputSequence (x := x) (q := q) (tA := tA) (tB := tB) (ea := ea) (eb := eb)
      (pa := pa) (pb := pb) σ τB A R) :
      ReverseShannonSimulationSequence (K (a := a) σ) x q tA tB ea eb pa pb).classicalCommunicationLimsup = 0 := by
  have hS : ReverseShannonSimulationSequence (K (a := a) σ) x q tA tB ea eb pa pb :=
    constantOutputSequence σ τB A R
  change hS.classicalCommunicationLimsup = 0
  show Filter.limsup (fun n : ℕ => (hS.classicalCommunicationCostAt n : EReal)) Filter.atTop = 0
  have h0 : ∀ n : ℕ, (hS.classicalCommunicationCostAt n : EReal) = ((0 : ℝ) : EReal) :=
    fun n => by
      have hcost : hS.classicalCommunicationCostAt n = 0 := by
        show (if n = 0 then 0 else log2 (Fintype.card (x n) : ℝ) / (n : ℝ)) = 0
        by_cases hn : n = 0
        · simp [hn]
        · simp [hn, hc n, log2_one]
      rw [hcost]
  rw [Filter.limsup_congr (Filter.Eventually.of_forall h0), Filter.limsup_const]
  rfl

/-- The normalized quantum wire cost of the constant-output sequence vanishes
whenever every wire register has cardinality one. -/
theorem constantOutputSequence_quantumLimsup_zero
    (x : ℕ → Type w) (q : ℕ → Type y) (tA : ℕ → Type z) (tB : ℕ → Type s)
    (ea : ℕ → Type t) (eb : ℕ → Type m) (pa : ℕ → Type n) (pb : ℕ → Type o)
    [∀ k, Fintype (x k)] [∀ k, Subsingleton (x k)] [∀ k, Nonempty (x k)]
    [∀ k, Fintype (q k)] [∀ k, DecidableEq (q k)]
    [∀ k, Fintype (tA k)] [∀ k, DecidableEq (tA k)]
    [∀ k, Fintype (tB k)] [∀ k, DecidableEq (tB k)]
    [∀ k, Fintype (ea k)] [∀ k, DecidableEq (ea k)]
    [∀ k, Fintype (eb k)] [∀ k, DecidableEq (eb k)]
    [∀ k, Fintype (pa k)] [∀ k, DecidableEq (pa k)] [∀ k, Nonempty (pa k)]
    [∀ k, Fintype (pb k)] [∀ k, DecidableEq (pb k)]
    (hc : ∀ k, Fintype.card (q k) = 1)
    (σ : State b) (τB : ∀ k, State (tB k))
    (A : ∀ k, Channel (Prod (TensorPower a k) (ea k)) (Prod (q k) (tA k)))
    (R : ∀ k, EmbezzlingResource (ea k) (eb k) (pa k) (pb k)) [Nonempty a] :
    ((constantOutputSequence (x := x) (q := q) (tA := tA) (tB := tB) (ea := ea) (eb := eb)
      (pa := pa) (pb := pb) σ τB A R) :
      ReverseShannonSimulationSequence (K (a := a) σ) x q tA tB ea eb pa pb).quantumCommunicationLimsup = 0 := by
  have hS : ReverseShannonSimulationSequence (K (a := a) σ) x q tA tB ea eb pa pb :=
    constantOutputSequence σ τB A R
  change hS.quantumCommunicationLimsup = 0
  show Filter.limsup (fun n : ℕ => (hS.quantumCommunicationCostAt n : EReal)) Filter.atTop = 0
  have h0 : ∀ n : ℕ, (hS.quantumCommunicationCostAt n : EReal) = ((0 : ℝ) : EReal) :=
    fun n => by
      have hcost : hS.quantumCommunicationCostAt n = 0 := by
        show (if n = 0 then 0 else log2 (Fintype.card (q n) : ℝ) / (n : ℝ)) = 0
        by_cases hn : n = 0
        · simp [hn]
        · simp [hn, hc n, log2_one]
      rw [hcost]
  rw [Filter.limsup_congr (Filter.Eventually.of_forall h0), Filter.limsup_const]
  rfl

/-- Rate `0` is reverse Shannon achievable for every constant channel: the
one-point register families at all universes with the trivial embezzling
resource give an identically zero error and zero cost simulation. -/
theorem K_achievable_zero (σ : State b) [Nonempty a] :
    (K (a := a) σ).IsReverseShannonAchievableRate 0 := by
  refine ⟨fun _ => PUnit, fun _ => inferInstance,
    fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => twoT, fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => twoT, fun _ => inferInstance, fun _ => inferInstance,
    ⟨constantOutputSequence σ
      (fun _ => (PureVector.basisPureVector : PureVector PUnit).state)
      (fun k => K (a := Prod (TensorPower a k) PUnit)
        ((PureVector.basisPureVector : PureVector (Prod PUnit PUnit)).state))
      (fun _ => trivialEmbezzlingResource twoEquiv twoT_card), ?_, ?_⟩⟩
  · apply le_of_eq
    apply constantOutputSequence_classicalLimsup_zero
    intro k
    exact Fintype.card_eq_one_iff.mpr ⟨PUnit.unit, fun y => Subsingleton.elim y PUnit.unit⟩
  · apply le_of_eq
    apply constantOutputSequence_quantumLimsup_zero
    intro k
    exact Fintype.card_eq_one_iff.mpr ⟨PUnit.unit, fun y => Subsingleton.elim y PUnit.unit⟩

/-! ## Degenerate one-dimensional identifications -/

/-- Over a one-dimensional output system every channel collapses to the
constant channel preparing its image of an arbitrary input state: both matrix
actions are `tr X • 1`, since every `1 × 1` matrix is the scalar of its
unique diagonal entry times the identity. -/
theorem eq_K_of_card_b_eq_one (E : Channel a b) (hb : Fintype.card b = 1) [Nonempty a] :
    E = K (a := a) (E.applyState (PureVector.basisPureVector).state) := by
  obtain ⟨p, hp⟩ := Fintype.card_eq_one_iff.mp hb
  have : Nonempty b := ⟨p⟩
  have : Subsingleton b := ⟨fun y z => (hp y).trans (hp z).symm⟩
  apply Channel.ext_map
  apply LinearMap.ext
  intro X
  have hM : ∀ M : CMatrix b, M = M p p • (1 : CMatrix b) := fun M => by
    ext x y
    simp [hp x, hp y, Matrix.smul_apply, mul_one]
  have hpp : (E.applyState (PureVector.basisPureVector).state).matrix p p = 1 := by
    have ht := (E.applyState (PureVector.basisPureVector).state).trace_eq_one
    rw [show (E.applyState (PureVector.basisPureVector).state).matrix.trace =
        ∑ i : b, (E.applyState (PureVector.basisPureVector).state).matrix i i from rfl,
      Fintype.sum_subsingleton _ p] at ht
    exact ht
  have h1 : (1 : CMatrix b) = (E.applyState (PureVector.basisPureVector).state).matrix := by
    have hm := hM (E.applyState (PureVector.basisPureVector).state).matrix
    rw [hm, hpp, one_smul]
  rw [hM (E.map X),
    hM ((K (a := a) (E.applyState (PureVector.basisPureVector).state)).map X), K_map]
  have hsc : E.map X p p =
      (Matrix.trace X • (E.applyState (PureVector.basisPureVector).state).matrix) p p := by
    rw [← E.tracePreserving X,
      show (E.map X).trace = ∑ i : b, (E.map X) i i from rfl,
      Fintype.sum_subsingleton _ p, Matrix.smul_apply, hpp, smul_eq_mul, mul_one]
  rw [hsc]

/-- Over a one-dimensional input system every channel collapses to the
constant channel preparing its image of the unique input state: the input
matrix is `X p p • 1`, linearity gives `X p p • E.map 1`, and `tr X = X p p`. -/
theorem eq_K_of_card_a_eq_one (E : Channel a b) (ha : Fintype.card a = 1) :
    ∃ τ : State b, E = K (a := a) τ := by
  obtain ⟨p, hp⟩ := Fintype.card_eq_one_iff.mp ha
  have : Nonempty a := ⟨p⟩
  have : Subsingleton a := ⟨fun y z => (hp y).trans (hp z).symm⟩
  refine ⟨E.applyState (PureVector.basisPureVector).state, ?_⟩
  apply Channel.ext_map
  apply LinearMap.ext
  intro X
  have hM : ∀ M : CMatrix a, M = M p p • (1 : CMatrix a) := fun M => by
    ext x y
    simp [hp x, hp y, Matrix.smul_apply, mul_one]
  have h1 : (1 : CMatrix a) = (PureVector.basisPureVector).state.matrix := by
    have hm := hM (PureVector.basisPureVector).state.matrix
    have hpp : (PureVector.basisPureVector).state.matrix p p = 1 := by
      have ht := (PureVector.basisPureVector (a := a)).state.trace_eq_one
      rw [show (PureVector.basisPureVector (a := a)).state.matrix.trace =
          ∑ i : a, (PureVector.basisPureVector (a := a)).state.matrix i i from rfl,
        Fintype.sum_subsingleton _ p] at ht
      exact ht
    rw [hm, hpp, one_smul]
  have hsingleX : X.trace = X p p := by
    rw [show X.trace = ∑ i : a, X i i from rfl, Fintype.sum_subsingleton _ p]
  calc E.map X = E.map (X p p • (1 : CMatrix a)) := by rw [← hM X]
    _ = X p p • E.map (1 : CMatrix a) := by rw [map_smul]
    _ = X p p • (E.applyState (PureVector.basisPureVector).state).matrix := by
        have h2 : E.map (1 : CMatrix a) =
            (E.applyState (PureVector.basisPureVector).state).matrix := by
          show E.map (1 : CMatrix a) = E.map (PureVector.basisPureVector).state.matrix
          rw [h1]
        rw [h2]
    _ = (K (a := a) (E.applyState (PureVector.basisPureVector).state)).map X := by
        rw [K_map, hsingleX]

/-- Rate `0` is achievable for every channel with a one-dimensional output. -/
theorem achievable_zero_of_card_b_eq_one (E : Channel a b) (hb : Fintype.card b = 1)
    [Nonempty a] :
    E.IsReverseShannonAchievableRate 0 := by
  rw [eq_K_of_card_b_eq_one E hb]
  exact K_achievable_zero _

/-- Rate `0` is achievable for every channel with a one-dimensional input:
from `Fintype.card a = 1` the caller derives `Nonempty a` (for instance via
`Fintype.card_eq_one_iff`), which the achievability predicate itself requires. -/
theorem achievable_zero_of_card_a_eq_one (E : Channel a b) (ha : Fintype.card a = 1)
    [Nonempty a] :
    E.IsReverseShannonAchievableRate 0 := by
  obtain ⟨τ, hτ⟩ := eq_K_of_card_a_eq_one E ha
  rw [hτ]
  exact K_achievable_zero _

end Protocol

end

end ReverseShannonCapacity
end QIT

namespace QIT
namespace ReverseShannonCapacity

noncomputable section

/-! ## order, nonnegativity, and the constant-channel cost -/

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The identity channel is the identity linear map, entrywise. -/
theorem idChannel_map_apply (X : CMatrix a) (x y : a) :
    (Channel.idChannel a).map X x y = X x y := by
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- The product channel `id ⊗ (K σ)` collapses a bipartite matrix to the
Kronecker product of its second marginal with `σ`: the replacer contributes
the slice trace against `σ`, and the identity on the reference factor leaves
the second-marginal indices untouched.  Entrywise form of the
entanglement-assisted output-state computation for the constant channel. -/
theorem id_prod_K_map (σ : State b) (M : CMatrix (Prod a a)) :
    ((Channel.idChannel a).prod (K (a := a) σ)).map M =
      Matrix.kronecker (partialTraceB M) σ.matrix := by
  have key : ∀ (x₀ y₀ : a) (x₁ y₁ : b),
      (K (a := a) σ).map
          (fun j j' => (Channel.idChannel a).map (fun i i' => M (i, j) (i', j')) x₀ y₀) x₁ y₁
        = partialTraceB M x₀ y₀ * σ.matrix x₁ y₁ := by
    intro x₀ y₀ x₁ y₁
    calc (K (a := a) σ).map
          (fun j j' => (Channel.idChannel a).map (fun i i' => M (i, j) (i', j')) x₀ y₀) x₁ y₁
        = (Matrix.trace
            (fun j j' => (Channel.idChannel a).map (fun i i' => M (i, j) (i', j')) x₀ y₀)
          • σ.matrix) x₁ y₁ :=
        congrArg (fun N : CMatrix b => N x₁ y₁) (K_map σ _)
      _ = Matrix.trace
            (fun j j' => (Channel.idChannel a).map (fun i i' => M (i, j) (i', j')) x₀ y₀)
          * σ.matrix x₁ y₁ := by rw [Matrix.smul_apply, smul_eq_mul]
      _ = (∑ j : a, (Channel.idChannel a).map (fun i i' => M (i, j) (i', j)) x₀ y₀)
          * σ.matrix x₁ y₁ := rfl
      _ = (∑ j : a, M (x₀, j) (y₀, j)) * σ.matrix x₁ y₁ :=
          congrArg (· * σ.matrix x₁ y₁)
            (Finset.sum_congr rfl fun j _ => idChannel_map_apply _ _ _)
      _ = partialTraceB M x₀ y₀ * σ.matrix x₁ y₁ := rfl
  ext ⟨x₀, x₁⟩ ⟨y₀, y₁⟩
  show MatrixMap.kron (Channel.idChannel a).map (K (a := a) σ).map M (x₀, x₁) (y₀, y₁) =
    (Matrix.kronecker (partialTraceB M) σ.matrix) (x₀, x₁) (y₀, y₁)
  rw [MatrixMap.kron_apply_slice_right]
  show (K (a := a) σ).map
      (fun j j' => (Channel.idChannel a).map (fun i i' => M (i, j) (i', j')) x₀ y₀) x₁ y₁ =
    partialTraceB M x₀ y₀ * σ.matrix x₁ y₁
  exact key x₀ y₀ x₁ y₁

/-- The entanglement-assisted output state of the constant channel `K σ` on a
pure input-reference state `ψ` is the product of the reference marginal of
`ψ` with `σ`: the channel prepares `σ` on the output regardless of the
input, and the identity leaves the reference marginal untouched. -/
theorem K_entaOutputState (σ : State b) (ψ : PureVector (Prod a a)) :
    (K (a := a) σ).entanglementAssistedOutputState ψ = ψ.state.marginalA.prod σ := by
  apply State.ext
  show ((Channel.idChannel a).prod (K (a := a) σ)).map ψ.state.matrix =
    (ψ.state.marginalA.prod σ).matrix
  rw [id_prod_K_map]
  show Matrix.kronecker (partialTraceB ψ.state.matrix) σ.matrix =
    Matrix.kronecker (partialTraceB ψ.state.matrix) σ.matrix
  rfl

/-- The entanglement-assisted mutual information of the constant channel
vanishes on every pure input-reference state: the output is a product state,
so `I = S(A) + S(B) - S(AB) = 0`. -/
theorem K_entaMutualInformation_zero (σ : State b) (ψ : PureVector (Prod a a)) :
    (K (a := a) σ).entanglementAssistedMutualInformation ψ = 0 := by
  unfold Channel.entanglementAssistedMutualInformation QIT.mutualInformation
  rw [K_entaOutputState]
  have hA : (ψ.state.marginalA.prod σ).marginalA = ψ.state.marginalA :=
    State.ext (State.partialTraceB_prod ψ.state.marginalA σ)
  have hB : (ψ.state.marginalA.prod σ).marginalB = σ :=
    State.ext (State.partialTraceA_prod ψ.state.marginalA σ)
  rw [hA, hB, State.vonNeumann_prod]
  ring

/-- The entanglement-assisted classical information of the constant channel
is zero: every value of the mutual-information functional vanishes.  The
statement takes `[Nonempty a]` (the library's standing hypothesis for the
entanglement-assisted coding layer); without it the pure-state range could be
empty, in which case the real `sSup` is still zero by definition. -/
theorem K_entaInformation_zero (σ : State b) [Nonempty a] :
    (K (a := a) σ).entanglementAssistedInformation = 0 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨(K (a := a) σ).entanglementAssistedMutualInformation PureVector.basisPureVector,
        Set.mem_range_self PureVector.basisPureVector⟩
    · intro y hy
      obtain ⟨ψ, hψ⟩ := hy
      have hψ' : (K (a := a) σ).entanglementAssistedMutualInformation ψ = y := hψ
      rw [← hψ']
      simp [K_entaMutualInformation_zero]
  · apply le_csSup ⟨0, fun y hy => by
      obtain ⟨ψ, hψ⟩ := hy
      have hψ' : (K (a := a) σ).entanglementAssistedMutualInformation ψ = y := hψ
      rw [← hψ']
      simp [K_entaMutualInformation_zero]⟩
    exact ⟨PureVector.basisPureVector, by
      show (K (a := a) σ).entanglementAssistedMutualInformation
          (PureVector.basisPureVector : PureVector (Prod a a)) = 0
      exact K_entaMutualInformation_zero σ _⟩

/-- Every achievable reverse Shannon rate is nonnegative: the normalized
classical cost is a nonnegative sequence (the transcript contributes `log2`
of a natural number), so its limit superior is nonnegative, and
achievability bounds the rate below by the limit superior. -/
theorem achievable_rate_nonneg (E : Channel a b) [Nonempty a] {r : EReal}
    (h : E.IsReverseShannonAchievableRate r) : 0 ≤ r := by
  obtain ⟨x, hx, q, hq1, hq2, tA, htA1, htA2, tB, htB1, htB2, ea, hea1, hea2, eb, heb1, heb2,
    pa, hpa1, hpa2, hpa3, pb, hpb1, hpb2, S, hcl, -⟩ := h
  have hgeR : ∀ n : ℕ, 0 ≤ S.classicalCommunicationCostAt n := by
    intro n
    show 0 ≤ (if n = 0 then 0 else log2 (Fintype.card (x n) : ℝ) / (n : ℝ))
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]
      exact div_nonneg (log2_nat_cast_nonneg _) (Nat.cast_nonneg n)
  have hge : ∀ n : ℕ, (0 : EReal) ≤ (S.classicalCommunicationCostAt n : EReal) := fun n =>
    EReal.coe_le_coe_iff.mpr (hgeR n)
  have hlim : (0 : EReal) ≤ S.classicalCommunicationLimsup := by
    show (0 : EReal) ≤
      Filter.limsup (fun n : ℕ => (S.classicalCommunicationCostAt n : EReal)) Filter.atTop
    refine Filter.le_limsup_of_le ?_ ?_
    · exact Filter.isBounded_le_of_top
    · intro b hb
      obtain ⟨n, hnb, hn0⟩ := (hb.and (Filter.Eventually.of_forall hge)).exists
      exact hn0.trans hnb
  exact hlim.trans hcl

/-- The reverse Shannon classical cost of a channel is zero as soon as rate
`0` is achievable: the cost is the infimum of achievable rates, `0` is
achievable, and no achievable rate is negative. -/
theorem cost_eq_zero_of_achievable_zero (E : Channel a b) [Nonempty a]
    (h0 : E.IsReverseShannonAchievableRate.{u, v, w, y, z, s, t, m, n, o} 0) :
    E.reverseShannonClassicalCost.{u, v, w, y, z, s, t, m, n, o} = 0 := by
  apply le_antisymm
  · show sInf {r : EReal | E.IsReverseShannonAchievableRate.{u, v, w, y, z, s, t, m, n, o} r} ≤ 0
    exact sInf_le
      (show (0 : EReal) ∈ {r : EReal | E.IsReverseShannonAchievableRate.{u, v, w, y, z, s, t, m, n, o} r}
        from h0)
  · show (0 : EReal) ≤ sInf {r : EReal | E.IsReverseShannonAchievableRate.{u, v, w, y, z, s, t, m, n, o} r}
    exact le_sInf fun r hr => achievable_rate_nonneg E hr

/-- The reverse Shannon classical cost of the constant channel is zero. -/
theorem K_reverseShannonClassicalCost_zero (σ : State b) [Nonempty a] :
    (K (a := a) σ).reverseShannonClassicalCost.{u, v, w, y, z, s, t, m, n, o} = 0 :=
  cost_eq_zero_of_achievable_zero _
    (K_achievable_zero.{u, v, w, y, z, s, t, m, n, o} σ)

/-- The operational cost of the constant channel equals its entanglement-
assisted information (both zero) as extended reals. -/
theorem K_cost_eq_information (σ : State b) [Nonempty a] :
    (K (a := a) σ).reverseShannonClassicalCost.{u, v, w, y, z, s, t, m, n, o} =
      ((K (a := a) σ).entanglementAssistedInformation : EReal) := by
  rw [K_reverseShannonClassicalCost_zero, K_entaInformation_zero]
  exact EReal.coe_zero.symm

/-- Over a one-dimensional output the entanglement-assisted information
vanishes: the channel collapses to a constant channel by
`eq_K_of_card_b_eq_one`. -/
theorem entaInformation_zero_of_card_b_eq_one (E : Channel a b) (hb : Fintype.card b = 1)
    [Nonempty a] : E.entanglementAssistedInformation = 0 := by
  rw [eq_K_of_card_b_eq_one E hb]
  exact K_entaInformation_zero _

/-- Over a one-dimensional input the entanglement-assisted information
vanishes: the channel collapses to a constant channel by
`eq_K_of_card_a_eq_one`. -/
theorem entaInformation_zero_of_card_a_eq_one (E : Channel a b) (ha : Fintype.card a = 1) :
    E.entanglementAssistedInformation = 0 := by
  have hne : Nonempty a := by
    obtain ⟨x, _⟩ := Fintype.card_eq_one_iff.mp ha
    exact ⟨x⟩
  have := hne
  obtain ⟨τ, hτ⟩ := eq_K_of_card_a_eq_one E ha
  rw [hτ]
  exact K_entaInformation_zero _

/-- Over a one-dimensional output the operational cost equals the
entanglement-assisted information (both zero) as extended reals. -/
theorem cost_eq_information_of_card_b_eq_one (E : Channel a b) (hb : Fintype.card b = 1)
    [Nonempty a] :
    E.reverseShannonClassicalCost.{u, v, w, y, z, s, t, m, n, o} =
      (E.entanglementAssistedInformation : EReal) := by
  rw [entaInformation_zero_of_card_b_eq_one E hb,
    cost_eq_zero_of_achievable_zero E
      (achievable_zero_of_card_b_eq_one.{u, v, w, y, z, s, t, m, n, o} E hb)]
  exact EReal.coe_zero.symm

/-- Over a one-dimensional input the operational cost equals the
entanglement-assisted information (both zero) as extended reals. -/
theorem cost_eq_information_of_card_a_eq_one (E : Channel a b) (ha : Fintype.card a = 1)
    [Nonempty a] :
    E.reverseShannonClassicalCost.{u, v, w, y, z, s, t, m, n, o} =
      (E.entanglementAssistedInformation : EReal) := by
  rw [entaInformation_zero_of_card_a_eq_one E ha,
    cost_eq_zero_of_achievable_zero E
      (achievable_zero_of_card_a_eq_one.{u, v, w, y, z, s, t, m, n, o} E ha)]
  exact EReal.coe_zero.symm

end

end ReverseShannonCapacity
end QIT

namespace QIT
namespace ReverseShannonCapacity

noncomputable section

/-! ## From an achievable information rate to the cost formula

The lemmas in this section use the direct bound as a hypothesis.
`QIT.Protocols.ReverseShannon.Direct` supplies a sequence achieving the
information rate and combines it with the converse.
-/

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Upward closure of reverse Shannon achievability: a simulation sequence
witnessing rate `r` also witnesses every larger extended-real rate `r'`. -/
theorem achievable_of_achievable_of_le (E : Channel a b) [Nonempty a] {r r' : EReal}
    (hr : E.IsReverseShannonAchievableRate.{u, v, w, y, z, s, t, m, n, o} r)
    (hle : r ≤ r') : E.IsReverseShannonAchievableRate.{u, v, w, y, z, s, t, m, n, o} r' := by
  obtain ⟨x, hx, q, hq1, hq2, tA, htA1, htA2, tB, htB1, htB2, ea, hea1, hea2, eb, heb1, heb2,
    pa, hpa1, hpa2, hpa3, pb, hpb1, hpb2, S, hcl, hql⟩ := hr
  exact ⟨x, hx, q, hq1, hq2, tA, htA1, htA2, tB, htB1, htB2, ea, hea1, hea2, eb, heb1, heb2,
    pa, hpa1, hpa2, hpa3, pb, hpb1, hpb2, S, hcl.trans hle, hql⟩

/-- Converse half of the capacity equality, rate-wise (unconditional): every
achievable reverse Shannon rate dominates the entanglement-assisted classical
capacity, via the library converse
`Channel.entanglementAssistedClassicalCapacity_le_reverseShannonClassicalCost`
and `sInf_le` for the cost. -/
theorem entaCapacity_le_of_achievable (E : Channel a b) [Nonempty a] [Nonempty b] {r : EReal}
    (hr : E.IsReverseShannonAchievableRate.{u, v, w, y, z, s, t, m, n, o} r) :
    (E.entanglementAssistedClassicalCapacity : EReal) ≤ r :=
  (E.entanglementAssistedClassicalCapacity_le_reverseShannonClassicalCost).trans
    (sInf_le (show r ∈ {r' : EReal |
      E.IsReverseShannonAchievableRate.{u, v, w, y, z, s, t, m, n, o} r'} from hr))

/-- Conditional attainment: under the direct achievability witness the reverse
Shannon cost equals the single-letter entanglement-assisted information (the
cost is at most the information because the information rate is achievable,
and at least it because the information equals the capacity, which the
converse bounds by the cost). -/
theorem cost_eq_information_of_achievable (E : Channel a b) [Nonempty a] [Nonempty b]
    (hach : E.IsReverseShannonAchievableRate.{u, v, w, y, z, s, t, m, n, o}
      (E.entanglementAssistedInformation : EReal)) :
    E.reverseShannonClassicalCost.{u, v, w, y, z, s, t, m, n, o} =
      (E.entanglementAssistedInformation : EReal) := by
  apply le_antisymm
  · show sInf {r : EReal |
        E.IsReverseShannonAchievableRate.{u, v, w, y, z, s, t, m, n, o} r} ≤
      (E.entanglementAssistedInformation : EReal)
    exact sInf_le (show (E.entanglementAssistedInformation : EReal) ∈
      {r : EReal | E.IsReverseShannonAchievableRate.{u, v, w, y, z, s, t, m, n, o} r} from hach)
  · have hcap := E.entanglementAssistedClassicalCapacity_le_reverseShannonClassicalCost
    have h1 := E.entanglementAssisted_capacity_and_strongConverseCapacity_eq_information_of_sandwichedLimit.1
    rw [← h1]
    exact hcap

/-- Conditional attainment, membership form: under the direct witness the
cost itself is an achievable rate, so the infimum defining the cost is a
minimum. -/
theorem cost_achievable_of_achievable (E : Channel a b) [Nonempty a] [Nonempty b]
    (hach : E.IsReverseShannonAchievableRate.{u, v, w, y, z, s, t, m, n, o}
      (E.entanglementAssistedInformation : EReal)) :
    E.IsReverseShannonAchievableRate.{u, v, w, y, z, s, t, m, n, o}
      E.reverseShannonClassicalCost.{u, v, w, y, z, s, t, m, n, o} := by
  rw [cost_eq_information_of_achievable E hach]
  exact hach

/-- Under the direct witness every extended-real rate strictly above the
capacity is achievable: above `capacity = entanglementAssistedInformation`
the witness applies, and upward closure lifts it.  The top element is
covered by the same argument since `le_of_lt` of `coe_lt_top` gives
`info ≤ ⊤`. -/
theorem achievable_of_capacity_lt (E : Channel a b) [Nonempty a] [Nonempty b]
    (hach : E.IsReverseShannonAchievableRate.{u, v, w, y, z, s, t, m, n, o}
      (E.entanglementAssistedInformation : EReal)) {r : EReal}
    (hlt : (E.entanglementAssistedClassicalCapacity : EReal) < r) :
    E.IsReverseShannonAchievableRate.{u, v, w, y, z, s, t, m, n, o} r := by
  apply achievable_of_achievable_of_le E hach
  have h1 := E.entanglementAssisted_capacity_and_strongConverseCapacity_eq_information_of_sandwichedLimit.1
  rw [← h1]
  exact le_of_lt hlt

/-- The capacity is the optimized channel mutual information: it equals the
entanglement-assisted mutual information at a maximizing pure
input-reference state. -/
theorem entaCapacity_eq_mutualInformation_of_maximizer (E : Channel a b)
    [Nonempty a] [Nonempty b] :
    ∃ ψ : PureVector (Prod a a),
      E.entanglementAssistedClassicalCapacity = E.entanglementAssistedMutualInformation ψ := by
  obtain ⟨ψ, hψ⟩ := E.exists_entanglementAssistedInformation_maximizer
  have h1 := E.entanglementAssisted_capacity_and_strongConverseCapacity_eq_information_of_sandwichedLimit.1
  exact ⟨ψ, by rw [h1, hψ]⟩

/-- The operational capacity equality, assembled from the direct achievability
witness, the library converse, and the library BSST identity: the reverse
Shannon classical cost equals the entanglement-assisted classical capacity
(as extended reals), and both equal the single-letter information. -/
theorem cost_eq_capacity_of_achievable (E : Channel a b) [Nonempty a] [Nonempty b]
    (hach : E.IsReverseShannonAchievableRate.{u, v, w, y, z, s, t, m, n, o}
      (E.entanglementAssistedInformation : EReal)) :
    E.reverseShannonClassicalCost.{u, v, w, y, z, s, t, m, n, o} =
      (E.entanglementAssistedClassicalCapacity : EReal) := by
  have h1 := E.entanglementAssisted_capacity_and_strongConverseCapacity_eq_information_of_sandwichedLimit.1
  rw [cost_eq_information_of_achievable E hach, ← h1]

end

end ReverseShannonCapacity
end QIT

namespace QIT
namespace ReverseShannonCapacity

noncomputable section

/-! ## the identity channel -/

variable {d : Type u}
variable [Fintype d] [DecidableEq d]

/-- The entanglement-assisted output state of the identity channel is the
input state itself: `id ⊗ id` is the identity channel on the product
system. -/
theorem idChannel_entaOutputState (ψ : PureVector (Prod d d)) :
    (Channel.idChannel d).entanglementAssistedOutputState ψ = ψ.state := by
  unfold Channel.entanglementAssistedOutputState
  rw [idChannel_prod_idChannel, State.idChannel_applyState]

/-- Pointwise upper bound: the identity channel's entanglement-assisted
mutual information at any pure input is at most twice the log of the
dimension. -/
theorem idChannel_entaMutualInformation_le (ψ : PureVector (Prod d d)) :
    (Channel.idChannel d).entanglementAssistedMutualInformation ψ ≤
      2 * log2 (Fintype.card d) := by
  unfold Channel.entanglementAssistedMutualInformation
  rw [idChannel_entaOutputState]
  exact State.mutualInformation_le_two_log_card_left ψ.state

/-- At the maximally entangled input the identity channel's
entanglement-assisted mutual information attains the dimension bound: both
marginals are maximally mixed of entropy `log2 (card d)` and the joint state
is pure of entropy zero. -/
theorem idChannel_entaMutualInformation_maximallyEntangled [Nonempty d] :
    (Channel.idChannel d).entanglementAssistedMutualInformation
        (PureVector.maximallyEntangled (Equiv.refl d)) =
      2 * log2 (Fintype.card d) := by
  unfold Channel.entanglementAssistedMutualInformation QIT.mutualInformation
  rw [idChannel_entaOutputState]
  have hA : (PureVector.maximallyEntangled (Equiv.refl d)).state.marginalA =
      State.maximallyMixed d := PureVector.maximallyEntangled_marginalA _
  have hB : (PureVector.maximallyEntangled (Equiv.refl d)).state.marginalB =
      State.maximallyMixed d := PureVector.maximallyEntangled_marginalB _
  have hAB : (PureVector.maximallyEntangled (Equiv.refl d)).state.vonNeumann = 0 :=
    State.pureVector_vonNeumann_eq_zero _
  rw [hA, hB, State.vonNeumann_maximallyMixed, hAB]
  ring

/-- The entanglement-assisted classical information of the identity channel
is `2 * log2 (card d)`: the dimension bound holds at every pure input, and
the maximally entangled input attains it. -/
theorem idChannel_entaInformation [Nonempty d] :
    (Channel.idChannel d).entanglementAssistedInformation = 2 * log2 (Fintype.card d) := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨(Channel.idChannel d).entanglementAssistedMutualInformation
          (PureVector.maximallyEntangled (Equiv.refl d)),
        Set.mem_range_self (PureVector.maximallyEntangled (Equiv.refl d))⟩
    · intro y hy
      obtain ⟨ψ, hψ⟩ := hy
      have hψ' : (Channel.idChannel d).entanglementAssistedMutualInformation ψ = y := hψ
      rw [← hψ']
      exact idChannel_entaMutualInformation_le ψ
  · apply le_csSup ⟨2 * log2 (Fintype.card d), fun y hy => by
      obtain ⟨ψ, hψ⟩ := hy
      have hψ' : (Channel.idChannel d).entanglementAssistedMutualInformation ψ = y := hψ
      rw [← hψ']
      exact idChannel_entaMutualInformation_le ψ⟩
    exact ⟨PureVector.maximallyEntangled (Equiv.refl d), by
      show (Channel.idChannel d).entanglementAssistedMutualInformation
          (PureVector.maximallyEntangled (Equiv.refl d)) = 2 * log2 (Fintype.card d)
      exact idChannel_entaMutualInformation_maximallyEntangled⟩

/-- Converse half for the identity channel: twice the log of the dimension
is at most its reverse Shannon classical cost.  This is unconditional: it
chains the library converse `capacity ≤ cost`, the library BSST identity
`capacity = information`, and the information computation above. -/
theorem two_log_card_le_idChannel_cost [Nonempty d] :
    ((2 * log2 (Fintype.card d) : ℝ) : EReal) ≤
      (Channel.idChannel d).reverseShannonClassicalCost.{u, u, w, y, z, s, t, m, n, o} := by
  have h1 := (Channel.idChannel d).entanglementAssistedClassicalCapacity_le_reverseShannonClassicalCost
  have h2 := (Channel.idChannel d).entanglementAssisted_capacity_and_strongConverseCapacity_eq_information_of_sandwichedLimit.1
  rw [← idChannel_entaInformation, ← h2]
  exact h1

end

end ReverseShannonCapacity
end QIT
