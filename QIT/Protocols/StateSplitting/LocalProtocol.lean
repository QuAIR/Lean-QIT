/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.Core
public import QIT.Channels.CoIsometry
public import QIT.Channels.DiamondNorm
public import QIT.States.Purification.Conditioning

/-!
# Alice-local realization and precomposition of a state-splitting protocol
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT.SplittingLocalProtocol

open QIT QIT.SubnormalizedState

universe u v w x y z m n o p u' v'

noncomputable section

/-! ## Small channel identities -/

/-- The identity channel acts as the identity on matrices. -/
@[simp] theorem idChannel_map_apply {α : Type u} [Fintype α] [DecidableEq α]
    (X : CMatrix α) : (Channel.idChannel α).map X = X := by
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- `α × PUnit ≃ α`. -/
def prodPunitEquiv (α : Type u) : Prod α PUnit.{u + 1} ≃ α where
  toFun x := x.1
  invFun x := (x, PUnit.unit)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Relabeling into `α × PUnit` is tensoring with the scalar unit. -/
theorem submatrix_prodPunitEquiv {α : Type u} (X : CMatrix α) :
    X.submatrix (prodPunitEquiv α) (prodPunitEquiv α) =
      Matrix.kronecker X (1 : CMatrix PUnit.{u + 1}) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  have huv : u = v := Subsingleton.elim u v
  subst huv
  simp [Matrix.submatrix_apply, prodPunitEquiv, Matrix.kronecker, Matrix.kroneckerMap_apply]

/-! ## Attaching the resource to Alice's system -/

section Attach

variable {a : Type u} {ap : Type v} {ea : Type m} {eb : Type n}
variable [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]

/-- Attach the resource registers `ea × eb` to Alice's system `a × A'`. -/
def attachPurifiedResource (μ : State (Prod ea eb)) :
    Channel (Prod a ap) (Prod (Prod (Prod a ap) ea) eb) :=
  (Channel.reindex (Equiv.prodAssoc (Prod a ap) ea eb).symm).comp
    (((Channel.idChannel (Prod a ap)).prod (Channel.prepare (fun _ : PUnit.{max u v + 1} => μ))).comp
      (Channel.reindex (prodPunitEquiv (Prod a ap)).symm))

/-- The attach channel is the Kronecker product with the resource state,
followed by the regrouping relabeling. -/
theorem attachPurifiedResource_map (μ : State (Prod ea eb)) (X : CMatrix (Prod a ap)) :
    (attachPurifiedResource μ).map X =
      (Matrix.kronecker X μ.matrix).submatrix
        (⇑(Equiv.prodAssoc (Prod a ap) ea eb)) ⇑(Equiv.prodAssoc (Prod a ap) ea eb) := by
  show (Channel.reindex _).map
      (((Channel.idChannel (Prod a ap)).prod (Channel.prepare _)).map
        ((Channel.reindex (prodPunitEquiv (Prod a ap)).symm).map X)) = _
  simp only [Channel.reindex_map_submatrix, Equiv.symm_symm, submatrix_prodPunitEquiv,
    Channel.prod_map_kronecker, idChannel_map_apply, Channel.prepare_map]
  simp

/-- Entrywise form of the attach channel. -/
theorem attachPurifiedResource_apply (μ : State (Prod ea eb)) (X : CMatrix (Prod a ap))
    (s t : Prod (Prod (Prod a ap) ea) eb) :
    (attachPurifiedResource μ).map X s t =
      X s.1.1 t.1.1 * μ.matrix (s.1.2, s.2) (t.1.2, t.2) := by
  rw [attachPurifiedResource_map]
  simp [Matrix.submatrix_apply, Equiv.prodAssoc, Matrix.kronecker, Matrix.kroneckerMap_apply]

/-- **Attach naturality.**  Attaching the resource and then acting with any
map `Φ` on Alice's system alone (identity on the resource registers) is the
same as acting with `Φ` first and attaching the resource afterwards. -/
theorem attachPurifiedResource_comp_prod_prod
    {a' : Type u'} {ap' : Type v'}
    [Fintype a'] [DecidableEq a'] [Fintype ap'] [DecidableEq ap']
    (Φ : MatrixMap (Prod a ap) (Prod a' ap')) (μ : State (Prod ea eb))
    (X : CMatrix (Prod a ap)) :
    MatrixMap.kron (MatrixMap.kron Φ (Channel.idChannel ea).map) (Channel.idChannel eb).map
        ((attachPurifiedResource (a := a) (ap := ap) μ).map X) =
      (attachPurifiedResource (a := a') (ap := ap') μ).map (Φ X) := by
  ext s t
  have h1 :
      MatrixMap.kron (MatrixMap.kron Φ (Channel.idChannel ea).map) (Channel.idChannel eb).map
          ((attachPurifiedResource (a := a) (ap := ap) μ).map X) s t =
      MatrixMap.kron Φ (Channel.idChannel ea).map
        (fun i i' => (attachPurifiedResource (a := a) (ap := ap) μ).map X (i, s.2) (i', t.2))
        s.1 t.1 :=
    MatrixMap.kron_idChannel_apply_slice _ _ s t
  have h2 :
      MatrixMap.kron Φ (Channel.idChannel ea).map
          (fun i i' => (attachPurifiedResource (a := a) (ap := ap) μ).map X (i, s.2) (i', t.2))
          s.1 t.1 =
      Φ (fun k k' => (attachPurifiedResource (a := a) (ap := ap) μ).map X
          ((k, s.1.2), s.2) ((k', t.1.2), t.2)) s.1.1 t.1.1 :=
    MatrixMap.kron_idChannel_apply_slice _ _ s.1 t.1
  rw [h1, h2]
  have h3 : ∀ k k', (attachPurifiedResource (a := a) (ap := ap) μ).map X
      ((k, s.1.2), s.2) ((k', t.1.2), t.2) =
      X k k' * μ.matrix (s.1.2, s.2) (t.1.2, t.2) := fun k k' =>
    attachPurifiedResource_apply μ X _ _
  simp only [h3]
  have hslice : (fun k k' => X k k' * μ.matrix (s.1.2, s.2) (t.1.2, t.2)) =
      μ.matrix (s.1.2, s.2) (t.1.2, t.2) • X := by
    ext k k'
    simp [mul_comm]
  rw [hslice, map_smul, attachPurifiedResource_apply]
  simp [smul_eq_mul, mul_comm]

/-- Map form of attach naturality, for a channel on Alice's system. -/
theorem attachPurifiedResource_comp_prod_prod_map
    {a' : Type u'} {ap' : Type v'}
    [Fintype a'] [DecidableEq a'] [Fintype ap'] [DecidableEq ap']
    (Φ : Channel (Prod a ap) (Prod a' ap')) (μ : State (Prod ea eb)) :
    ((Φ.prod (Channel.idChannel ea)).prod (Channel.idChannel eb)).map.comp
        (attachPurifiedResource (a := a) (ap := ap) μ).map =
      (attachPurifiedResource (a := a') (ap := ap') μ).map.comp Φ.map := by
  refine LinearMap.ext fun X => ?_
  exact attachPurifiedResource_comp_prod_prod Φ.map μ X

end Attach

/-! ## The Core circuit assembled from local operations -/

section Circuit

variable {a : Type u} {ap : Type v} {r : Type w} {q : Type x} {tA : Type y} {tB : Type z}
  {ea : Type m} {eb : Type n} {pa : Type o} {pb : Type p}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype ap] [DecidableEq ap]
variable [Fintype r] [DecidableEq r] [Fintype q] [DecidableEq q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable {φ ψ : PureVector (Prod (Prod a ap) r)} {weight : ℝ}

/-- The Bob side of the Core circuit: Bob's operation with the kept register
as spectator, the final relabeling, and the trash partial trace. -/
def bobRealizationCore (a : Type u) [Fintype a] [DecidableEq a]
    (B : Channel (Prod q eb) (Prod ap tB)) :
    Channel (Prod (Prod q eb) (Prod a tA)) (Prod a ap) :=
  (Channel.traceOutLeft (Prod tB tA) (Prod a ap)).comp
    ((Channel.reindex (stateSplittingFinalEquiv ap tB a tA)).comp
      (B.prod (Channel.idChannel (Prod a tA))))

/-- The Core circuit with the exact realization required by
`StateSplittingProtocol`, assembled from a resource and two local operations. -/
def coreProtocol (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ) (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1)
    (A : Channel (Prod (Prod a ap) ea) (Prod (Prod a q) tA))
    (B : Channel (Prod q eb) (Prod ap tB)) :
    StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight where
  weight_nonneg := hw0
  weight_le_one := hw1
  resource := R
  aliceOperation := A
  bobOperation := B
  realization :=
    (Channel.traceOutLeft (Prod tB tA) (Prod a ap)).comp
      ((Channel.reindex (stateSplittingFinalEquiv ap tB a tA)).comp
        ((B.prod (Channel.idChannel (Prod a tA))).comp
          ((Channel.reindex (stateSplittingBobRegroupEquiv a q tA eb)).comp
            (A.prod (Channel.idChannel eb)))))
  realization_map := by
    intro M
    rfl

/-- Alice's field of the assembled circuit. -/
@[simp] theorem coreProtocol_aliceOperation (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ) (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1)
    (A : Channel (Prod (Prod a ap) ea) (Prod (Prod a q) tA))
    (B : Channel (Prod q eb) (Prod ap tB)) :
    (coreProtocol R ψ weight hw0 hw1 A B).aliceOperation = A := rfl

/-- Bob's field of the assembled circuit. -/
@[simp] theorem coreProtocol_bobOperation (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ) (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1)
    (A : Channel (Prod (Prod a ap) ea) (Prod (Prod a q) tA))
    (B : Channel (Prod q eb) (Prod ap tB)) :
    (coreProtocol R ψ weight hw0 hw1 A B).bobOperation = B := rfl

/-- The resource field of the assembled circuit. -/
@[simp] theorem coreProtocol_resource (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ) (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1)
    (A : Channel (Prod (Prod a ap) ea) (Prod (Prod a q) tA))
    (B : Channel (Prod q eb) (Prod ap tB)) :
    (coreProtocol R ψ weight hw0 hw1 A B).resource = R := rfl

/-- The assembled realization is Bob's core applied after Alice's operation
and the wire regrouping. -/
theorem coreProtocol_realization (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ) (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1)
    (A : Channel (Prod (Prod a ap) ea) (Prod (Prod a q) tA))
    (B : Channel (Prod q eb) (Prod ap tB)) :
    (coreProtocol R ψ weight hw0 hw1 A B).realization =
      (bobRealizationCore (a := a) B).comp
        ((Channel.reindex (stateSplittingBobRegroupEquiv a q tA eb)).comp
          (A.prod (Channel.idChannel eb))) := rfl

/-! ## The Alice-local induced map -/

/-- The source state of a Core protocol is the scaled pure source. -/
theorem sourceState_eq (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb φ weight) :
    P.sourceState = SubnormalizedState.ofStateScale φ.state weight P.weight_nonneg P.weight_le_one :=
  rfl

/-- The target state of a Core protocol is the scaled pure source. -/
theorem targetState_eq (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb φ weight) :
    P.targetState = SubnormalizedState.ofStateScale φ.state weight P.weight_nonneg P.weight_le_one :=
  rfl

/-- The Alice-local map induced by a Core protocol on Alice's system `a × A'`:
attach the resource, then run the realization. -/
def aliceInducedMap (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb φ weight) :
    MatrixMap (Prod a ap) (Prod a ap) :=
  P.realization.map.comp (attachPurifiedResource P.resource.resourceState).map

/-- The induced map is trace-nonincreasing completely positive. -/
theorem aliceInducedMap_traceNonincreasingCP
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb φ weight) :
    MatrixMap.TraceNonincreasingCP (aliceInducedMap P) :=
  P.realization.traceNonincreasingCP_map.comp
    (attachPurifiedResource P.resource.resourceState).traceNonincreasingCP_map

/-- The reference slice of the initial state is the attached reference slice
of the source. -/
theorem initialState_apply_slice (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb φ weight)
    (i j : r) (u v : Prod (Prod (Prod a ap) ea) eb) :
    P.initialState.matrix (u, i) (v, j) =
      (attachPurifiedResource P.resource.resourceState).map
        (fun x y => P.sourceState.matrix (x, i) (y, j)) u v := by
  have h2 : (attachPurifiedResource P.resource.resourceState).map
      (fun x y => P.sourceState.matrix (x, i) (y, j)) u v =
      (fun x y => P.sourceState.matrix (x, i) (y, j)) u.1.1 v.1.1 *
        P.resource.resourceState.matrix (u.1.2, u.2) (v.1.2, v.2) :=
    attachPurifiedResource_apply _ _ _ _
  rw [h2]
  rfl

/-- **Induced-map identity.**  The realized output of ANY Core protocol is the
source with the Alice-local induced map applied, the reference being a
spectator. -/
theorem outputState_eq_apply_aliceInducedMap
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb φ weight) :
    P.outputState = P.sourceState.applyTraceNonincreasingCP
      (MatrixMap.kron (aliceInducedMap P) (Channel.idChannel r).map)
      (MatrixMap.traceNonincreasingCP_kron_id (a := r) (aliceInducedMap_traceNonincreasingCP P)) := by
  apply SubnormalizedState.ext
  ext x y
  rcases x with ⟨x, i⟩
  rcases y with ⟨y, j⟩
  have hslice : (fun u u' => P.initialState.matrix (u, i) (u', j)) =
      (attachPurifiedResource P.resource.resourceState).map
        (fun x y => P.sourceState.matrix (x, i) (y, j)) :=
    funext fun u => funext fun v => initialState_apply_slice P i j u v
  show MatrixMap.kron P.realization.map (Channel.idChannel r).map P.initialState.matrix (x, i) (y, j) =
    MatrixMap.kron (aliceInducedMap P) (Channel.idChannel r).map P.sourceState.matrix (x, i) (y, j)
  rw [MatrixMap.kron_idChannel_apply_slice, hslice, MatrixMap.kron_idChannel_apply_slice]
  rfl

/-! ## Precomposition of Alice's operation with an Alice-local isometry -/

/-- Composition of Kronecker-structured maps, map form. -/
theorem kron_comp_apply_general' {α β γ δ η θ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    [Fintype η] [DecidableEq η] [Fintype θ] [DecidableEq θ]
    (Φ₁ : MatrixMap α β) (Ψ₁ : MatrixMap γ δ)
    (Φ₂ : MatrixMap η α) (Ψ₂ : MatrixMap θ γ) :
    (MatrixMap.kron Φ₁ Ψ₁).comp (MatrixMap.kron Φ₂ Ψ₂) =
      MatrixMap.kron (Φ₁.comp Φ₂) (Ψ₁.comp Ψ₂) := by
  refine LinearMap.ext fun X => ?_
  exact MatrixMap.kron_comp_apply_general Φ₁ Ψ₁ Φ₂ Ψ₂ X

/-- The identity channel map composes with itself to itself. -/
theorem idChannel_map_comp_self {α : Type u} [Fintype α] [DecidableEq α] :
    (Channel.idChannel α).map.comp (Channel.idChannel α).map = (Channel.idChannel α).map := by
  refine LinearMap.ext fun X => ?_
  ext i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- The protocol rebuilt from `P` with Alice's operation precomposed with the
Alice-local isometry `V` (same resource, same Bob, same wire). -/
def precomposedProtocol (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb φ weight)
    (ψ : PureVector (Prod (Prod a ap) r))
    (V : ReferenceIsometry (Prod a ap) (Prod a ap)) :
    StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight :=
  coreProtocol P.resource ψ weight P.weight_nonneg P.weight_le_one
    (P.aliceOperation.comp ((Channel.ofReferenceIsometry V).prod (Channel.idChannel ea)))
    P.bobOperation

/-- The precomposed protocol has the same wire as the original. -/
theorem precomposedProtocol_quantumCommunicationCost
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb φ weight)
    (ψ : PureVector (Prod (Prod a ap) r))
    (V : ReferenceIsometry (Prod a ap) (Prod a ap)) :
    (precomposedProtocol P ψ V).quantumCommunicationCost = P.quantumCommunicationCost := rfl

/-- The precomposed protocol has the resource of the original. -/
theorem precomposedProtocol_resource
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb φ weight)
    (ψ : PureVector (Prod (Prod a ap) r))
    (V : ReferenceIsometry (Prod a ap) (Prod a ap)) :
    (precomposedProtocol P ψ V).resource = P.resource := rfl

/-- The induced map of any Core protocol, in circuit form: the realization
map of an arbitrary Core protocol is definitionally the canonical circuit of
its own local operations. -/
theorem aliceInducedMap_eq_circuit
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb φ weight) :
    aliceInducedMap P =
      (bobRealizationCore (a := a) P.bobOperation).map.comp
        (((Channel.reindex (stateSplittingBobRegroupEquiv a q tA eb)).map.comp
            (P.aliceOperation.prod (Channel.idChannel eb)).map).comp
          (attachPurifiedResource P.resource.resourceState).map) := by
  rw [aliceInducedMap]
  have h : P.realization.map =
      (bobRealizationCore (a := a) P.bobOperation).map.comp
        ((Channel.reindex (stateSplittingBobRegroupEquiv a q tA eb)).map.comp
          (P.aliceOperation.prod (Channel.idChannel eb)).map) :=
    LinearMap.ext fun M => P.realization_map M
  rw [h]
  rfl

/-- **Precomposition identity.**  Rebuilding a Core protocol with Alice's
operation precomposed by `V` changes the induced map to `E ∘ V`. -/
theorem aliceInducedMap_precomposedProtocol
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb φ weight)
    (ψ : PureVector (Prod (Prod a ap) r))
    (V : ReferenceIsometry (Prod a ap) (Prod a ap)) :
    aliceInducedMap (precomposedProtocol P ψ V) =
      (aliceInducedMap P).comp (Channel.ofReferenceIsometry V).map := by
  rw [aliceInducedMap_eq_circuit, aliceInducedMap_eq_circuit]
  show (bobRealizationCore (a := a) P.bobOperation).map.comp
      (((Channel.reindex (stateSplittingBobRegroupEquiv a q tA eb)).map.comp
          ((P.aliceOperation.comp ((Channel.ofReferenceIsometry V).prod (Channel.idChannel ea))).prod
            (Channel.idChannel eb)).map).comp
        (attachPurifiedResource P.resource.resourceState).map) =
      (bobRealizationCore (a := a) P.bobOperation).map.comp
        ((((Channel.reindex (stateSplittingBobRegroupEquiv a q tA eb)).map.comp
            (P.aliceOperation.prod (Channel.idChannel eb)).map).comp
          (attachPurifiedResource P.resource.resourceState).map).comp
        (Channel.ofReferenceIsometry V).map)
  refine congrArg ((bobRealizationCore (a := a) P.bobOperation).map.comp ·) ?_
  have hcomp : ((P.aliceOperation.comp ((Channel.ofReferenceIsometry V).prod (Channel.idChannel ea))).prod
      (Channel.idChannel eb)).map =
      (P.aliceOperation.prod (Channel.idChannel eb)).map.comp
        (((Channel.ofReferenceIsometry V).prod (Channel.idChannel ea)).prod (Channel.idChannel eb)).map := by
    have hgen := kron_comp_apply_general' P.aliceOperation.map (Channel.idChannel eb).map
      ((Channel.ofReferenceIsometry V).prod (Channel.idChannel ea)).map (Channel.idChannel eb).map
    rw [idChannel_map_comp_self] at hgen
    exact hgen.symm
  rw [hcomp]
  show (Channel.reindex (stateSplittingBobRegroupEquiv a q tA eb)).map.comp
      ((P.aliceOperation.prod (Channel.idChannel eb)).map.comp
        ((((Channel.ofReferenceIsometry V).prod (Channel.idChannel ea)).prod (Channel.idChannel eb)).map.comp
          (attachPurifiedResource P.resource.resourceState).map)) = _
  rw [attachPurifiedResource_comp_prod_prod_map (Channel.ofReferenceIsometry V)
    P.resource.resourceState]
  rfl

end Circuit

end

end QIT.SplittingLocalProtocol
