/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Basic
public import QIT.Protocols.ReverseShannon.DiamondAncilla
public import QIT.Protocols.ReverseShannon.ConverseGadget
public import QIT.Protocols.ReverseShannon.Symmetrization
public import QIT.Protocols.TeleportationLOCC
public import QIT.Protocols.Embezzling.Basic
public import QIT.Channels.CoIsometry
public import QIT.States.Geometry.FuchsVdG
public import QIT.Channels.DiamondNorm
public import QIT.Protocols.FQSW.Core
public import QIT.Protocols.FQSW.IIDRates
public import QIT.States.TraceNorm.Variational
public import QIT.Core.Measurement

/-!
# Replacing quantum messages by classical teleportation

This module turns a finite one-way forward quantum-message circuit into a
classical-message teleportation simulation with an explicit Bell transcript,
the doubled classical cost, uniform finite-precision embezzling bounds, and
the shared-randomness resource used by symmetrization
[BertaChristandlRenner2009Qrst, QRST_v18.tex:577-581].
The classical cost and block-level reference-register accounting are recorded
for [BertaChristandlRenner2009Qrst, QRST_v18.tex:683-696], and the
finite-precision perturbation estimate for
[BertaChristandlRenner2009Qrst, QRST_v18.tex:717-719].
-/

@[expose] public section

open QIT
open scoped ComplexOrder MatrixOrder BigOperators

namespace QIT
namespace TeleportationSimulation

universe u v w x y z t m n o s

noncomputable section

/-! ## Attaching a pure shared resource to an input register -/

/-- The isometry that copies an input basis vector and appends a fixed pure
resource vector. -/
def pureResourceAttachIsometry (a : Type u) [Fintype a] [DecidableEq a]
    {R : Type v} [Fintype R] [DecidableEq R] (μ : PureVector R) :
    ReferenceIsometry a (Prod a R) where
  matrix := (fun ar x => if ar.1 = x then μ.amp ar.2 else (0 : ℂ) :
    Matrix (Prod a R) a ℂ)
  isometry := by
    classical
    ext x x'
    change (∑ y : Prod a R,
        star (if y.1 = x then μ.amp y.2 else (0 : ℂ)) *
          (if y.1 = x' then μ.amp y.2 else (0 : ℂ))) =
      (if x = x' then (1 : ℂ) else 0)
    rw [Fintype.sum_prod_type]
    by_cases h : x = x'
    · subst h
      rw [ite_eq_left rfl]
      rw [Finset.sum_eq_single x]
      · simp only [ite_true]
        have htr : ∑ y2 : R, μ.amp y2 * star (μ.amp y2) = 1 := by
          simpa [Matrix.trace, rankOneMatrix_apply] using μ.trace_rankOne_eq_one
        rw [← htr]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_comm]
      · intro x'' _ hx''
        refine Finset.sum_eq_zero fun y _ => ?_
        have hneq : x'' ≠ x := hx''
        simp [hneq]
      · simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun x'' _ => ?_
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases h1 : x'' = x
      · have h2 : ¬ x'' = x' := fun h2 => h (h1.symm.trans h2)
        rw [ite_eq_left h1, ite_eq_right h2]
        simp
      · rw [ite_eq_right h1]
        simp

/-- The channel `a → a × R` that preserves the input and appends the fixed pure
resource vector `μ` on `R`. -/
def pureResourceAttachChannel (a : Type u) [Fintype a] [DecidableEq a]
    {R : Type v} [Fintype R] [DecidableEq R] (μ : PureVector R) :
    Channel a (Prod a R) :=
  Channel.ofReferenceIsometry (pureResourceAttachIsometry a μ)

theorem pureResourceAttachChannel_map (a : Type u) [Fintype a] [DecidableEq a]
    {R : Type v} [Fintype R] [DecidableEq R] (μ : PureVector R)
    (X : CMatrix a) :
    (pureResourceAttachChannel a μ).map X =
      Matrix.kronecker X μ.state.matrix := by
  classical
  rw [pureResourceAttachChannel, Channel.ofReferenceIsometry_map,
    MatrixMap.ofReferenceIsometry_apply]
  ext ⟨i, r⟩ ⟨j, s⟩
  change (∑ y : a,
      (∑ x : a,
        (if i = x then μ.amp r else (0 : ℂ)) * X x y) *
      star (if j = y then μ.amp s else (0 : ℂ))) = _
  have hleft : ∀ y : a,
      (∑ x : a, (if i = x then μ.amp r else (0 : ℂ)) * X x y) =
        μ.amp r * X i y := by
    intro y
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hx
      have hne : i ≠ x := fun h => hx h.symm
      simp [hne]
    · intro hnot
      simp at hnot
  simp_rw [hleft]
  rw [Finset.sum_eq_single j]
  · simp [Matrix.kronecker, Matrix.kroneckerMap_apply, mul_assoc, mul_comm]
  · intro y _ hy
    have hne : j ≠ y := fun h => hy h.symm
    simp [hne]
  · intro hnot
    simp at hnot

theorem pureResourceAttachChannel_applyState (a : Type u) [Fintype a] [DecidableEq a]
    {R : Type v} [Fintype R] [DecidableEq R] (μ : PureVector R) (ρ : State a) :
    (pureResourceAttachChannel a μ).applyState ρ = ρ.prod μ.state := by
  apply State.ext
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [Channel.applyState, pureResourceAttachChannel_map, State.prod,
    Matrix.kronecker, Matrix.kroneckerMap_apply]

theorem pureResourceAttachChannel_applyPureState (a : Type u) [Fintype a] [DecidableEq a]
    {R : Type v} [Fintype R] [DecidableEq R] (μ : PureVector R) (ψ : PureVector a) :
    (pureResourceAttachChannel a μ).applyState ψ.state = (ψ.prod μ).state := by
  rw [pureResourceAttachChannel_applyState, PureVector.prod_state]

/-! ## Channel algebra helpers -/

theorem qr_reindex_refl {α : Type u} [Fintype α] [DecidableEq α] :
    Channel.reindex (Equiv.refl α) = Channel.idChannel α := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [Channel.reindex_map_submatrix, Channel.idChannel_map_apply]
  rfl

theorem qr_reindex_trans {α : Type u} {β : Type v} {γ : Type w}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    Channel.reindex (e₁.trans e₂) =
      (Channel.reindex e₂).comp (Channel.reindex e₁) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [Channel.reindex_map_trans e₁ e₂ X]
  rfl

theorem qr_reindex_prodCongr {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (e₁ : α ≃ β) (e₂ : γ ≃ δ) :
    Channel.reindex (e₁.prodCongr e₂) =
      (Channel.reindex e₁).prod (Channel.reindex e₂) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [Channel.reindex_map_prodCongr e₁ e₂ X]
  rfl

theorem qr_prod_id_reindex_right {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (s : Type w) [Fintype s] [DecidableEq s] (e : α ≃ β) :
    (Channel.idChannel s).prod (Channel.reindex e) =
      Channel.reindex ((Equiv.refl s).prodCongr e) := by
  rw [qr_reindex_prodCongr, qr_reindex_refl]

theorem qr_prod_reindex_id_left {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (s : Type w) [Fintype s] [DecidableEq s] :
    (Channel.reindex e).prod (Channel.idChannel s) =
      Channel.reindex (e.prodCongr (Equiv.refl s)) := by
  rw [qr_reindex_prodCongr, qr_reindex_refl]

theorem qr_prod_id_comp_right
    {α : Type u} {β : Type v} {γ : Type w}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (s : Type x) [Fintype s] [DecidableEq s]
    (G₁ : Channel α β) (G₂ : Channel β γ) :
    (Channel.idChannel s).prod (G₂.comp G₁) =
      ((Channel.idChannel s).prod G₂).comp ((Channel.idChannel s).prod G₁) := by
  rw [Channel.prod_comp_prod]
  rw [Channel.idChannel_comp (Channel.idChannel s)]

theorem qr_prod_comp_id_right
    {α : Type u} {β : Type v} {γ : Type w}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (s : Type x) [Fintype s] [DecidableEq s]
    (G₁ : Channel α β) (G₂ : Channel β γ) :
    (G₂.comp G₁).prod (Channel.idChannel s) =
      ((G₂.prod (Channel.idChannel s)).comp (G₁.prod (Channel.idChannel s))) := by
  rw [Channel.prod_comp_prod]
  rw [Channel.idChannel_comp (Channel.idChannel s)]

theorem pureResourceAttachChannel_prod_eq
    {α : Type u} {R₁ : Type t} {R₂ : Type m} {Q : Type y}
    [Fintype α] [DecidableEq α] [Fintype R₁] [DecidableEq R₁]
    [Fintype R₂] [DecidableEq R₂] [Fintype Q] [DecidableEq Q]
    (R : PureVector (Prod R₁ R₂)) (Φ : PureVector (Prod Q Q)) :
    pureResourceAttachChannel α (R.prod Φ) =
      (Channel.reindex (Equiv.prodAssoc α (Prod R₁ R₂) (Prod Q Q))).comp
        ((pureResourceAttachChannel (Prod α (Prod R₁ R₂)) Φ).comp
          (pureResourceAttachChannel α R)) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  change (pureResourceAttachChannel α (R.prod Φ)).map X =
    (Channel.reindex (Equiv.prodAssoc α (Prod R₁ R₂) (Prod Q Q))).map
      ((pureResourceAttachChannel (Prod α (Prod R₁ R₂)) Φ).map
        ((pureResourceAttachChannel α R).map X))
  rw [pureResourceAttachChannel_map, pureResourceAttachChannel_map,
    pureResourceAttachChannel_map, Channel.reindex_map_submatrix]
  ext ⟨i, ⟨⟨r1, r2⟩, ⟨qa, qb⟩⟩⟩ ⟨j, ⟨⟨s1, s2⟩, ⟨pa, pb⟩⟩⟩
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, State.prod,
    PureVector.prod_state, Equiv.prodAssoc, mul_assoc]

theorem pureResourceAttachChannel_natural
    {α : Type u} {β : Type v} {Q : Type y}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype Q] [DecidableEq Q]
    (A : Channel α β) (Φ : PureVector (Prod Q Q)) :
    (A.prod (Channel.idChannel (Prod Q Q))).comp
        (pureResourceAttachChannel α Φ) =
      (pureResourceAttachChannel β Φ).comp A := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  change (A.prod (Channel.idChannel (Prod Q Q))).map
      ((pureResourceAttachChannel α Φ).map X) =
    (pureResourceAttachChannel β Φ).map (A.map X)
  rw [pureResourceAttachChannel_map, pureResourceAttachChannel_map]
  change (MatrixMap.kron A.map (Channel.idChannel (Prod Q Q)).map)
      (Matrix.kronecker X Φ.state.matrix) =
    Matrix.kronecker (A.map X) Φ.state.matrix
  rw [MatrixMap.kron_apply_kronecker, Channel.idChannel_map_apply]

theorem pureResourceAttachChannel_comp_reindex
    {α : Type u} {β : Type v} {Q : Type y}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype Q] [DecidableEq Q]
    (e : α ≃ β) (Φ : PureVector (Prod Q Q)) :
    (pureResourceAttachChannel β Φ).comp (Channel.reindex e) =
      (Channel.reindex (e.prodCongr (Equiv.refl (Prod Q Q)))).comp
        (pureResourceAttachChannel α Φ) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  change (pureResourceAttachChannel β Φ).map ((Channel.reindex e).map X) =
    (Channel.reindex (e.prodCongr (Equiv.refl (Prod Q Q)))).map
      ((pureResourceAttachChannel α Φ).map X)
  rw [pureResourceAttachChannel_map, pureResourceAttachChannel_map,
    qr_reindex_prodCongr]
  change Matrix.kronecker ((Channel.reindex e).map X) Φ.state.matrix =
    (MatrixMap.kron (Channel.reindex e).map
      (Channel.reindex (Equiv.refl (Prod Q Q))).map)
      (Matrix.kronecker X Φ.state.matrix)
  rw [MatrixMap.kron_apply_kronecker]
  have hrefl : (Channel.reindex (Equiv.refl (Prod Q Q))).map Φ.state.matrix =
      Φ.state.matrix := by
    rw [qr_reindex_refl, Channel.idChannel_map_apply]
  rw [hrefl]

theorem prod_id_pureResourceAttach
    {s : Type w} {Q : Type y}
    [Fintype s] [DecidableEq s] [Fintype Q] [DecidableEq Q]
    (Φ : PureVector (Prod Q Q)) :
    (Channel.idChannel s).prod (pureResourceAttachChannel Q Φ) =
      (Channel.reindex (Equiv.prodAssoc s Q (Prod Q Q))).comp
        (pureResourceAttachChannel (Prod s Q) Φ) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro W
  change MatrixMap.kron (Channel.idChannel s).map
      (pureResourceAttachChannel Q Φ).map W =
    (Channel.reindex (Equiv.prodAssoc s Q (Prod Q Q))).map
      ((pureResourceAttachChannel (Prod s Q) Φ).map W)
  rw [pureResourceAttachChannel_map, Channel.reindex_map_submatrix]
  ext ⟨x, ⟨m, ⟨qa, qb⟩⟩⟩ ⟨y, ⟨n, ⟨pa, pb⟩⟩⟩
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  dsimp only
  let S : CMatrix Q := fun j j' => W (x, j) (y, j')
  change (pureResourceAttachChannel Q Φ).map S (m, qa, qb) (n, pa, pb) =
    (Matrix.kronecker W Φ.state.matrix).submatrix
      (Equiv.prodAssoc s Q (Prod Q Q)).symm (Equiv.prodAssoc s Q (Prod Q Q)).symm
      (x, m, qa, qb) (y, n, pa, pb)
  rw [pureResourceAttachChannel_map Q Φ S]
  change Matrix.kroneckerMap (fun x y : ℂ => x * y) S Φ.state.matrix
      (m, qa, qb) (n, pa, pb) =
    W (x, m) (y, n) * (Φ.amp (qa, qb) * star (Φ.amp (pa, pb)))
  rw [Matrix.kroneckerMap_apply]
  simp [S, PureVector.state_matrix_apply]

theorem pureResourceAttachChannel_reindex_resource
    {α : Type u} {R₁ : Type t} {R₂ : Type v}
    [Fintype α] [DecidableEq α] [Fintype R₁] [DecidableEq R₁]
    [Fintype R₂] [DecidableEq R₂]
    (e : R₁ ≃ R₂) (ν : PureVector R₁) :
    pureResourceAttachChannel α (ν.reindex e) =
      (Channel.reindex ((Equiv.refl α).prodCongr e)).comp
        (pureResourceAttachChannel α ν) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  change (pureResourceAttachChannel α (ν.reindex e)).map X =
    (Channel.reindex ((Equiv.refl α).prodCongr e)).map
      ((pureResourceAttachChannel α ν).map X)
  rw [pureResourceAttachChannel_map, pureResourceAttachChannel_map,
    Channel.reindex_map_prodCongr]
  change Matrix.kronecker X (ν.reindex e).state.matrix =
    (MatrixMap.kron (Channel.reindex (Equiv.refl α)).map
      (Channel.reindex e).map) (Matrix.kronecker X ν.state.matrix)
  rw [MatrixMap.kron_apply_kronecker]
  have hrefl : (Channel.reindex (Equiv.refl α)).map X = X := by
    rw [qr_reindex_refl, Channel.idChannel_map_apply]
  have he : (Channel.reindex e).map ν.state.matrix =
      (ν.reindex e).state.matrix := by
    rw [Channel.reindex_map_submatrix, PureVector.reindex_state, State.reindex_matrix]
  rw [hrefl, he]

/-! ## Reindexing invariance of the normalized trace distance -/

theorem state_reindex_normalizedTraceDistance_eq {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ σ : State α) (e : α ≃ β) :
    (ρ.reindex e).normalizedTraceDistance (σ.reindex e) =
      ρ.normalizedTraceDistance σ := by
  simp only [State.normalizedTraceDistance_eq_matrix,
    State.reindex_matrix]
  unfold QIT.normalizedTraceDistance QIT.traceNormDistance
  change (1 / 2 : ℝ) *
      traceNorm ((ρ.matrix - σ.matrix).submatrix e.symm e.symm) =
    (1 / 2 : ℝ) * traceNorm (ρ.matrix - σ.matrix)
  rw [traceNorm_submatrix_equiv]

/-- Relabeling both states along the register swap `Prod.comm`. -/
theorem state_reindex_prodComm_normalizedTraceDistance_eq {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ σ : State (Prod α β)) :
    (ρ.reindex (Equiv.prodComm α β)).normalizedTraceDistance
      (σ.reindex (Equiv.prodComm α β)) =
    ρ.normalizedTraceDistance σ :=
  state_reindex_normalizedTraceDistance_eq ρ σ (Equiv.prodComm α β)

/-- Appending a pure state on the right while keeping a fixed left state does
not increase normalized trace distance. -/
theorem state_prod_right_pure_normalizedTraceDistance_le
    {α : Type u} {β : Type v} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (ω : State α) (μ ν : PureVector β) :
    (ω.prod μ.state).normalizedTraceDistance (ω.prod ν.state) ≤
      Real.sqrt (1 - μ.overlapSq ν) := by
  rw [← state_reindex_prodComm_normalizedTraceDistance_eq
    (ω.prod μ.state) (ω.prod ν.state)]
  have hcomm : ∀ φ : PureVector β,
      (ω.prod φ.state).reindex (Equiv.prodComm α β) = φ.state.prod ω := by
    intro φ
    apply State.ext
    ext ⟨r, y⟩ ⟨s, y'⟩
    simp [State.reindex, State.prod, Matrix.kronecker, Matrix.kroneckerMap_apply,
      mul_comm]
  rw [hcomm μ, hcomm ν]
  refine le_trans (fqswProdRight_normalizedTraceDistance_le μ.state ν.state ω) ?_
  exact PureVector.normalizedTraceDistance_le_sqrt_one_sub_overlapSq μ ν

/-! ## Appending a pure resource to the first factor of a bipartite state -/

/-- Reordering `(input × reference) × resource` into
`(input × resource) × reference`. -/
def attachProdSwapEquiv (a : Type u) (b : Type v) (R : Type w) :
    Prod (Prod a b) R ≃ Prod (Prod a R) b where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem pureResourceAttach_prod_id_applyState
    {a : Type u} {b : Type v} {R : Type w}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype R] [DecidableEq R]
    (μ : PureVector R) (ω : State (Prod a b)) :
    ((pureResourceAttachChannel a μ).prod (Channel.idChannel b)).applyState ω =
      (ω.prod μ.state).reindex (attachProdSwapEquiv a b R) := by
  apply State.ext
  funext z z'
  rcases z with ⟨⟨i, r⟩, k⟩
  rcases z' with ⟨⟨j, s⟩, l⟩
  change (MatrixMap.kron (pureResourceAttachChannel a μ).map
      (Channel.idChannel b).map ω.matrix) ((i, r), k) ((j, s), l) =
    (ω.prod μ.state).matrix
      ((attachProdSwapEquiv a b R).symm ((i, r), k))
      ((attachProdSwapEquiv a b R).symm ((j, s), l))
  rw [MatrixMap.kron_idChannel_apply_slice]
  let S : CMatrix a := fun x x' => ω.matrix (x, k) (x', l)
  change (pureResourceAttachChannel a μ).map S (i, r) (j, s) = _
  rw [pureResourceAttachChannel_map a μ S]
  change Matrix.kroneckerMap (fun x y : ℂ => x * y) S μ.state.matrix
      (i, r) (j, s) = _
  rw [Matrix.kroneckerMap_apply]
  simp [State.prod, attachProdSwapEquiv, S, PureVector.state_matrix]

/-! ## Uniform channel perturbation from finite-precision shared resources -/

theorem channel_prod_id_applyState_comp
    {a : Type u} {b : Type v} {c : Type w} {d : Type x}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : Channel b c) (Ψ : Channel a b) (X : State (Prod a d)) :
    ((Φ.comp Ψ).prod (Channel.idChannel d)).applyState X =
      (Φ.prod (Channel.idChannel d)).applyState
        ((Ψ.prod (Channel.idChannel d)).applyState X) := by
  apply State.ext
  change (MatrixMap.kron ((Φ.comp Ψ).map) (Channel.idChannel d).map X.matrix) =
    MatrixMap.kron Φ.map (Channel.idChannel d).map
      (MatrixMap.kron Ψ.map (Channel.idChannel d).map X.matrix)
  rw [MatrixMap.kron_comp_apply_general Φ.map (Channel.idChannel d).map
    Ψ.map (Channel.idChannel d).map X.matrix]
  simp [Channel.comp, Channel.idChannel_map_eq_id]

/-- Replacing a pure shared resource by another pure shared resource changes
the induced channel by at most twice the purified distance of the resources,
uniformly over all input-reference states (full unhalved diamond norm). -/
theorem pureResource_induced_diamondNorm_le
    {a : Type u} {b : Type v} {R : Type w}
    [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] [Fintype R] [DecidableEq R]
    (T : Channel (Prod a R) b) (μ ν : PureVector R) :
    (T.comp (pureResourceAttachChannel a μ)).diamondNorm
        (T.comp (pureResourceAttachChannel a ν)) ≤
      2 * Real.sqrt (1 - μ.overlapSq ν) := by
  let η : ℝ := Real.sqrt (1 - μ.overlapSq ν)
  have hpoint : ∀ ω : State (Prod a a),
      (((T.comp (pureResourceAttachChannel a μ)).prod (Channel.idChannel a)).applyState ω).normalizedTraceDistance
        (((T.comp (pureResourceAttachChannel a ν)).prod (Channel.idChannel a)).applyState ω) ≤ η := by
    intro ω
    rw [channel_prod_id_applyState_comp, channel_prod_id_applyState_comp]
    let U : Channel (Prod (Prod a R) a) (Prod b a) :=
      T.prod (Channel.idChannel a)
    have hU := Channel.normalizedTraceDistance_applyState_le U
      (((pureResourceAttachChannel a μ).prod (Channel.idChannel a)).applyState ω)
      (((pureResourceAttachChannel a ν).prod (Channel.idChannel a)).applyState ω)
    change (((T.prod (Channel.idChannel a)).applyState
        (((pureResourceAttachChannel a μ).prod (Channel.idChannel a)).applyState ω)).normalizedTraceDistance
      ((T.prod (Channel.idChannel a)).applyState
        (((pureResourceAttachChannel a ν).prod (Channel.idChannel a)).applyState ω))) ≤ η
    refine le_trans hU ?_
    rw [pureResourceAttach_prod_id_applyState, pureResourceAttach_prod_id_applyState,
      state_reindex_normalizedTraceDistance_eq]
    exact state_prod_right_pure_normalizedTraceDistance_le ω μ ν
  have hdiam := Channel.diamondTraceDistance_le_of_inputReferenceBound
    (a := a) (b := b) hpoint
  rw [Channel.diamondNorm_eq_two_mul_diamondTraceDistance]
  have hnonneg : 0 ≤ Real.sqrt (1 - μ.overlapSq ν) := Real.sqrt_nonneg _
  nlinarith

/-! ## Forward quantum-message circuits -/

/-- A finite one-way forward circuit whose intermediate message is a quantum
system `q`, with an input-independent pure shared resource and local channels
at Alice and Bob. -/
structure ForwardQuantumMessageCircuit
    (a : Type u) (b : Type v) (q : Type y) (tA : Type z) (tB : Type s)
    (ea : Type t) (eb : Type m)
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype q] [DecidableEq q] [Fintype tA] [DecidableEq tA]
    [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb] where
  resource : PureVector (Prod ea eb)
  alice : Channel (Prod a ea) (Prod q tA)
  bob : Channel (Prod q eb) (Prod b tB)



variable {a : Type u} {b : Type v} {q : Type y} {tA : Type z} {tB : Type s}
variable {ea : Type t} {eb : Type m}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype q] [DecidableEq q] [Nonempty q]
variable [Fintype tA] [DecidableEq tA]
variable [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]

/-! ## Teleportation replacement of the quantum wire -/

/-- Regroup the input together with the augmented shared resource as
`((input × Alice resource) × Bob resource) × (Alice half × Bob half)`. -/
def teleportationResourceRegroupEquiv
    (a : Type u) (ea : Type t) (q : Type y) (eb : Type m) :
    Prod a (Prod (Prod ea q) (Prod eb q)) ≃
      Prod (Prod (Prod a ea) eb) (Prod q q) where
  toFun x := (((x.1, x.2.1.1), x.2.2.1), (x.2.1.2, x.2.2.2))
  invFun x := (x.1.1.1, ((x.1.1.2, x.2.1), (x.1.2, x.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Regroup the post-Alice output with the two teleportation halves into the
spectator-plus-gadget arrangement `(tA × eb)`, `((message × Alice half) × Bob half)`. -/
def teleportationGadgetInputEquiv (q : Type y) (tA : Type z) (eb : Type m) :
    Prod (Prod (Prod q tA) eb) (Prod q q) ≃
      Prod (Prod tA eb) (Prod (Prod q q) q) where
  toFun x := ((x.1.1.2, x.1.2), ((x.1.1.1, x.2.1), x.2.2))
  invFun x := (((x.2.1.1, x.1.1), x.1.2), (x.2.1.2, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Regroup the teleportation gadget output `(unit × reconstructed) × (tA × eb)`
into `(reconstructed × eb) × tA`, discarding the unit measurement output. -/
def teleportationGadgetOutputEquiv (q : Type y) (tA : Type z) (eb : Type m) :
    Prod (Prod tA eb) (Prod PUnit.{y + 1} q) ≃ Prod (Prod q eb) tA where
  toFun x := ((x.2.2, x.1.2), x.1.1)
  invFun x := ((x.2, x.1.2), (PUnit.unit, x.1.1))
  left_inv x := by
    rcases x with ⟨⟨t, e⟩, ⟨u, qr⟩⟩
    cases u
    rfl
  right_inv _ := rfl

/-- The fixed local wiring of the teleported simulation, mapping the input
together with the augmented shared resource registers into the output. -/
def teleportedWiring
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb) :
    Channel (Prod a (Prod (Prod ea q) (Prod eb q))) b :=
  (Channel.traceOutRight b tB).comp <|
    (Channel.traceOutRight (Prod b tB) tA).comp <|
      ((C.bob.prod (Channel.idChannel tA))).comp <|
        (Channel.reindex (teleportationGadgetOutputEquiv q tA eb)).comp <|
          (((Channel.idChannel (Prod tA eb)).prod
              (teleportationLOCC q).toChannel)).comp <|
            (Channel.reindex (teleportationGadgetInputEquiv q tA eb)).comp <|
              ((((C.alice.prod (Channel.idChannel eb)).prod
                  (Channel.idChannel (Prod q q))))).comp <|
                (Channel.reindex
                    (teleportationResourceRegroupEquiv a ea q eb))

/-- The teleported circuit with an arbitrary pure shared resource `μ` on the
augmented registers `(ea × q) × (eb × q)`.  Its classical transcript is the
Bell outcome of `teleportationLOCC q`, with alphabet `TeleportationOutcome q`. -/
def teleportedChannel
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (μ : PureVector (Prod (Prod ea q) (Prod eb q))) : Channel a b :=
  (teleportedWiring C).comp (pureResourceAttachChannel a μ)

theorem teleportedChannel_eq_wiring_comp
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (μ : PureVector (Prod (Prod ea q) (Prod eb q))) :
    teleportedChannel C μ =
      (teleportedWiring C).comp (pureResourceAttachChannel a μ) :=
  rfl

/-- The exact shared resource for the ideal teleportation replacement: the
circuit resource tensored with a maximally entangled pair on `q`. -/
def idealTeleportationResource
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb) :
    PureVector (Prod (Prod ea q) (Prod eb q)) :=
  (C.resource.prod (PureVector.maximallyEntangled (Equiv.refl q))).reindex
    (embezzlingTargetEquiv ea eb q q)

/-- One nonnegative quantum message of rank `|q|` is replaced by one classical
Bell outcome from `TeleportationOutcome q = q × q`, costing `2 log₂ |q|`
classical bits. -/
def teleportationClassicalCost (q : Type y) [Fintype q] : ℝ :=
  log2 (Fintype.card (TeleportationOutcome q) : ℝ)

theorem teleportationClassicalCost_eq (q : Type y) [Fintype q] :
    teleportationClassicalCost q = 2 * log2 (Fintype.card q : ℝ) := by
  rw [teleportationClassicalCost, teleportationOutcome_card, Nat.cast_pow]
  unfold log2
  rw [Real.log_pow]
  ring

theorem teleportationClassicalCost_eq_two_of_card_pow_two
    (q : Type y) [Fintype q] {k : ℕ} (hq : Fintype.card q = 2 ^ k) :
    teleportationClassicalCost q = 2 * (k : ℝ) := by
  rw [teleportationClassicalCost_eq, hq]
  unfold log2
  rw [Nat.cast_pow, Real.log_pow]
  have hlog : Real.log (2 : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  field_simp [hlog]
  norm_num
/-- For `k` transmitted qubits (`q = Fin (2 ^ k)`), teleportation sends the
`2k`-bit Bell outcome. -/
theorem teleportationClassicalCost_qubits (k : ℕ) :
    teleportationClassicalCost (Fin (2 ^ k)) = 2 * (k : ℝ) :=
  teleportationClassicalCost_eq_two_of_card_pow_two (Fin (2 ^ k)) (Fintype.card_fin _)

theorem teleportationClassicalCost_le_two_qubits (k : ℕ) :
    teleportationClassicalCost (Fin (2 ^ k)) ≤ 2 * (k : ℝ) :=
  le_of_eq (teleportationClassicalCost_qubits k)

/-- Negative control: charging only the quantum wire's `log₂ |q|` bits instead
of the `2 log₂ |q|` Bell outcomes undercounts every nontrivial wire. -/
theorem log2_card_lt_teleportationClassicalCost
    (q : Type y) [Fintype q] (h : 1 < Fintype.card q) :
    log2 (Fintype.card q : ℝ) < teleportationClassicalCost q := by
  rw [teleportationClassicalCost_eq]
  have hcard : (1 : ℝ) < (Fintype.card q : ℝ) := by exact_mod_cast h
  have hlog : 0 < log2 (Fintype.card q : ℝ) := by
    unfold log2
    exact div_pos (Real.log_pos hcard) (Real.log_pos (by norm_num))
  linarith

/-- Negative control: a nontrivial quantum message cannot be transmitted with
zero classical communication by this simulation. -/
theorem teleportationClassicalCost_pos_of_card_gt_one
    (q : Type y) [Fintype q] (h : 1 < Fintype.card q) :
    0 < teleportationClassicalCost q := by
  have hlog : 0 < log2 (Fintype.card q : ℝ) := by
    unfold log2
    have hcard : (1 : ℝ) < (Fintype.card q : ℝ) := by exact_mod_cast h
    exact div_pos (Real.log_pos hcard) (Real.log_pos (by norm_num))
  have hlt := log2_card_lt_teleportationClassicalCost q h
  linarith

/-! ## Circuit split around the teleportation wire -/

/-- Regroup the post-Alice output `((q × tA) × eb)` as `((tA × eb) × q)`. -/
def preGadgetEquiv (q : Type y) (tA : Type z) (eb : Type m) :
    Prod (Prod q tA) eb ≃ Prod (Prod tA eb) q where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun x := ((x.2, x.1.1), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Regroup `((tA × eb) × q)` into `((q × eb) × tA)` before Bob's operation. -/
def postGadgetEquiv (q : Type y) (tA : Type z) (eb : Type m) :
    Prod (Prod tA eb) q ≃ Prod (Prod q eb) tA where
  toFun x := ((x.2, x.1.2), x.1.1)
  invFun x := ((x.2, x.1.2), x.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Everything up to (and including) Alice's local operation, producing the
spectator system `tA × eb` and the quantum wire `q`. -/
def preGadget (C : ForwardQuantumMessageCircuit a b q tA tB ea eb) :
    Channel a (Prod (Prod tA eb) q) :=
  (Channel.reindex (preGadgetEquiv q tA eb)).comp <|
    ((C.alice.prod (Channel.idChannel eb))).comp <|
      (Channel.reindex (reverseShannonResourceAttachEquiv a ea eb)).comp <|
        (pureResourceAttachChannel a C.resource)

/-- Everything after the quantum wire: Bob's local operation and discarding
the trash registers. -/
def postGadget (C : ForwardQuantumMessageCircuit a b q tA tB ea eb) :
    Channel (Prod (Prod tA eb) q) b :=
  (Channel.traceOutRight b tB).comp <|
    (Channel.traceOutRight (Prod b tB) tA).comp <|
      ((C.bob.prod (Channel.idChannel tA))).comp <|
        (Channel.reindex (postGadgetEquiv q tA eb))

/-- Pad (or conjugate) the quantum wire of a forward circuit through an
encoder/decoder pair. -/
def ForwardQuantumMessageCircuit.padWire
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    {qPad : Type y} [Fintype qPad] [DecidableEq qPad]
    (enc : Channel q qPad) (dec : Channel qPad q) :
    ForwardQuantumMessageCircuit a b qPad tA tB ea eb where
  resource := C.resource
  alice := (enc.prod (Channel.idChannel tA)).comp C.alice
  bob := C.bob.comp (dec.prod (Channel.idChannel eb))

omit [Nonempty q] in
theorem enc_prod_reindex_preEquiv
    {qPad : Type y} [Fintype qPad] [DecidableEq qPad]
    (enc : Channel q qPad) :
    (Channel.reindex (preGadgetEquiv qPad tA eb)).comp
      (((enc.prod (Channel.idChannel tA)).prod (Channel.idChannel eb))) =
    ((Channel.idChannel (Prod tA eb)).prod enc).comp
      (Channel.reindex (preGadgetEquiv q tA eb)) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  change (Channel.reindex (preGadgetEquiv qPad tA eb)).map
      (MatrixMap.kron (MatrixMap.kron enc.map (Channel.idChannel tA).map)
        (Channel.idChannel eb).map X) =
    (MatrixMap.kron (Channel.idChannel (Prod tA eb)).map enc.map)
      ((Channel.reindex (preGadgetEquiv q tA eb)).map X)
  rw [Channel.reindex_map_submatrix, Channel.reindex_map_submatrix]
  ext ⟨⟨t, e⟩, qp⟩ ⟨⟨t', e'⟩, qp'⟩
  change (MatrixMap.kron (MatrixMap.kron enc.map (Channel.idChannel tA).map)
      (Channel.idChannel eb).map X)
        ((preGadgetEquiv qPad tA eb).symm ((t, e), qp))
        ((preGadgetEquiv qPad tA eb).symm ((t', e'), qp')) =
    (MatrixMap.kron (Channel.idChannel (Prod tA eb)).map enc.map)
      (X.submatrix (preGadgetEquiv q tA eb).symm (preGadgetEquiv q tA eb).symm)
        ((t, e), qp) ((t', e'), qp')
  let S : CMatrix (Prod q tA) := fun y y' => X (y, e) (y', e')
  have hL : (MatrixMap.kron (MatrixMap.kron enc.map (Channel.idChannel tA).map)
      (Channel.idChannel eb).map X)
        ((preGadgetEquiv qPad tA eb).symm ((t, e), qp))
        ((preGadgetEquiv qPad tA eb).symm ((t', e'), qp')) =
      (MatrixMap.kron enc.map (Channel.idChannel tA).map) S (qp, t) (qp', t') := by
    change (MatrixMap.kron (MatrixMap.kron enc.map (Channel.idChannel tA).map)
        (Channel.idChannel eb).map X) ((qp, t), e) ((qp', t'), e') = _
    rw [MatrixMap.kron_idChannel_apply_slice]
  have hL2 : (MatrixMap.kron enc.map (Channel.idChannel tA).map)
      S (qp, t) (qp', t') =
      enc.map (fun j j' => X ((j, t), e) ((j', t'), e')) qp qp' := by
    rw [MatrixMap.kron_idChannel_apply_slice]
  have hR : (MatrixMap.kron (Channel.idChannel (Prod tA eb)).map enc.map)
      (X.submatrix (preGadgetEquiv q tA eb).symm (preGadgetEquiv q tA eb).symm)
        ((t, e), qp) ((t', e'), qp') =
      enc.map (fun j j' => X ((j, t), e) ((j', t'), e')) qp qp' := by
    rw [MatrixMap.kron_idChannel_left_apply_slice]
    rfl
  rw [hL, hL2, hR]

omit [Nonempty q] in
theorem dec_prod_reindex_postEquiv
    {qPad : Type y} [Fintype qPad] [DecidableEq qPad]
    (dec : Channel qPad q) :
    ((dec.prod (Channel.idChannel eb)).prod (Channel.idChannel tA)).comp
        (Channel.reindex (postGadgetEquiv qPad tA eb)) =
      (Channel.reindex (postGadgetEquiv q tA eb)).comp
        ((Channel.idChannel (Prod tA eb)).prod dec) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  change ((dec.prod (Channel.idChannel eb)).prod (Channel.idChannel tA)).map
      ((Channel.reindex (postGadgetEquiv qPad tA eb)).map X) =
    (Channel.reindex (postGadgetEquiv q tA eb)).map
      ((MatrixMap.kron (Channel.idChannel (Prod tA eb)).map dec.map) X)
  rw [Channel.reindex_map_submatrix, Channel.reindex_map_submatrix]
  ext ⟨⟨q0, e⟩, t⟩ ⟨⟨q0', e'⟩, t'⟩
  change (MatrixMap.kron (MatrixMap.kron dec.map (Channel.idChannel eb).map)
      (Channel.idChannel tA).map
      (X.submatrix (postGadgetEquiv qPad tA eb).symm
        (postGadgetEquiv qPad tA eb).symm))
        ((q0, e), t) ((q0', e'), t') =
    (MatrixMap.kron (Channel.idChannel (Prod tA eb)).map dec.map X)
      ((postGadgetEquiv q tA eb).symm ((q0, e), t))
      ((postGadgetEquiv q tA eb).symm ((q0', e'), t'))
  let S2 : CMatrix (Prod qPad eb) := fun j j' =>
    X.submatrix (postGadgetEquiv qPad tA eb).symm
      (postGadgetEquiv qPad tA eb).symm (j, t) (j', t')
  let S3 : CMatrix qPad := fun j j' => X ((t, e), j) ((t', e'), j')
  have hL : (MatrixMap.kron (MatrixMap.kron dec.map (Channel.idChannel eb).map)
      (Channel.idChannel tA).map
      (X.submatrix (postGadgetEquiv qPad tA eb).symm
        (postGadgetEquiv qPad tA eb).symm))
        ((q0, e), t) ((q0', e'), t') =
      (MatrixMap.kron dec.map (Channel.idChannel eb).map) S2 (q0, e) (q0', e') := by
    rw [MatrixMap.kron_idChannel_apply_slice]
  have hL2 : (MatrixMap.kron dec.map (Channel.idChannel eb).map)
      S2 (q0, e) (q0', e') = dec.map S3 q0 q0' := by
    rw [MatrixMap.kron_idChannel_apply_slice]
    rfl
  have hR : (MatrixMap.kron (Channel.idChannel (Prod tA eb)).map dec.map X)
      ((postGadgetEquiv q tA eb).symm ((q0, e), t))
      ((postGadgetEquiv q tA eb).symm ((q0', e'), t')) =
      dec.map S3 q0 q0' := by
    change (MatrixMap.kron (Channel.idChannel (Prod tA eb)).map dec.map X)
      ((t, e), q0) ((t', e'), q0') = _
    rw [MatrixMap.kron_idChannel_left_apply_slice]
  rw [hL, hL2, hR]

omit [Nonempty q] in
theorem preGadget_padWire
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    {qPad : Type y} [Fintype qPad] [DecidableEq qPad]
    (enc : Channel q qPad) (dec : Channel qPad q) :
    preGadget (C.padWire enc dec) =
      ((Channel.idChannel (Prod tA eb)).prod enc).comp (preGadget C) := by
  unfold preGadget ForwardQuantumMessageCircuit.padWire
  dsimp only [ForwardQuantumMessageCircuit.padWire]
  have hDist : (((enc.prod (Channel.idChannel tA)).comp C.alice).prod
      (Channel.idChannel eb)) =
      (((enc.prod (Channel.idChannel tA)).prod (Channel.idChannel eb)).comp
        (C.alice.prod (Channel.idChannel eb))) := by
    have hId : (Channel.idChannel eb).comp (Channel.idChannel eb) =
        Channel.idChannel eb := Channel.idChannel_comp (Channel.idChannel eb)
    have h := (Channel.prod_comp_prod (enc.prod (Channel.idChannel tA))
      (Channel.idChannel eb) C.alice (Channel.idChannel eb)).symm
    simpa [hId] using h
  rw [hDist]
  let Rest : Channel a (Prod (Prod q tA) eb) :=
    ((C.alice.prod (Channel.idChannel eb)).comp
      ((Channel.reindex (reverseShannonResourceAttachEquiv a ea eb)).comp
        (pureResourceAttachChannel a C.resource)))
  change (Channel.reindex (preGadgetEquiv qPad tA eb)).comp
      ((((enc.prod (Channel.idChannel tA)).prod (Channel.idChannel eb)).comp
        (C.alice.prod (Channel.idChannel eb))).comp
          ((Channel.reindex (reverseShannonResourceAttachEquiv a ea eb)).comp
            (pureResourceAttachChannel a C.resource))) =
    ((Channel.idChannel (Prod tA eb)).prod enc).comp
      ((Channel.reindex (preGadgetEquiv q tA eb)).comp Rest)
  rw [fqswChannel_comp_assoc
    (((enc.prod (Channel.idChannel tA)).prod (Channel.idChannel eb)))
    (C.alice.prod (Channel.idChannel eb))
    ((Channel.reindex (reverseShannonResourceAttachEquiv a ea eb)).comp
      (pureResourceAttachChannel a C.resource))]
  rw [← fqswChannel_comp_assoc (Channel.reindex (preGadgetEquiv qPad tA eb))
    (((enc.prod (Channel.idChannel tA)).prod (Channel.idChannel eb))) Rest]
  rw [enc_prod_reindex_preEquiv enc]
  rw [fqswChannel_comp_assoc ((Channel.idChannel (Prod tA eb)).prod enc)
    (Channel.reindex (preGadgetEquiv q tA eb))
    ((C.alice.prod (Channel.idChannel eb)).comp
      ((Channel.reindex (reverseShannonResourceAttachEquiv a ea eb)).comp
        (pureResourceAttachChannel a C.resource)))]

omit [Nonempty q] in
theorem postGadget_padWire
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    {qPad : Type y} [Fintype qPad] [DecidableEq qPad]
    (enc : Channel q qPad) (dec : Channel qPad q) :
    postGadget (C.padWire enc dec) =
      (postGadget C).comp ((Channel.idChannel (Prod tA eb)).prod dec) := by
  unfold postGadget ForwardQuantumMessageCircuit.padWire
  dsimp only [ForwardQuantumMessageCircuit.padWire]
  rw [qr_prod_comp_id_right tA (dec.prod (Channel.idChannel eb)) C.bob]
  simp only [fqswChannel_comp_assoc]
  rw [dec_prod_reindex_postEquiv dec]

/-- Induced channel of the forward quantum-message circuit, split at the wire. -/
def ForwardQuantumMessageCircuit.realization
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb) : Channel a b :=
  (postGadget C).comp (preGadget C)

omit [Nonempty q] in
theorem realization_padWire
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    {qPad : Type y} [Fintype qPad] [DecidableEq qPad]
    (enc : Channel q qPad) (dec : Channel qPad q)
    (hdec_enc : dec.comp enc = Channel.idChannel q) :
    (C.padWire enc dec).realization = C.realization := by
  unfold ForwardQuantumMessageCircuit.realization
  rw [preGadget_padWire, postGadget_padWire]
  rw [fqswChannel_comp_assoc (postGadget C)
    ((Channel.idChannel (Prod tA eb)).prod dec)
    (((Channel.idChannel (Prod tA eb)).prod enc).comp (preGadget C))]
  rw [← fqswChannel_comp_assoc
    ((Channel.idChannel (Prod tA eb)).prod dec)
    ((Channel.idChannel (Prod tA eb)).prod enc) (preGadget C)]
  rw [← qr_prod_id_comp_right (Prod tA eb) enc dec]
  rw [hdec_enc, idChannel_prod_idChannel (Prod tA eb) q]
  rw [Channel.idChannel_comp]

/-- The common pre-teleportation state production: attach the original resource,
run Alice, append the pure teleportation resource `Φ` to the joint output, and
regroup into the spectator `(tA × eb)` and the teleportation LOCC input. -/
def commonTeleportedPre
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (Φ : PureVector (Prod q q)) :
    Channel a (Prod (Prod tA eb) (Prod (Prod q q) q)) :=
  (Channel.reindex (teleportationGadgetInputEquiv q tA eb)).comp <|
    ((pureResourceAttachChannel (Prod (Prod q tA) eb) Φ).comp <|
      ((C.alice.prod (Channel.idChannel eb)).comp <|
        ((Channel.reindex (reverseShannonResourceAttachEquiv a ea eb)).comp <|
          (pureResourceAttachChannel a C.resource))))

/-- The fixed local wiring of a teleportation wire with an arbitrary pure
`q`-rank shared resource `Φ`. -/
def teleportedWireWithResource
    (q : Type y) [Fintype q] [DecidableEq q] [Nonempty q]
    (Φ : PureVector (Prod q q)) : Channel q q :=
  (Channel.reindex (teleportationLOCCOutputEquiv q)).comp <|
    (((teleportationLOCC q).toChannel).comp <|
      ((Channel.reindex (teleportationLOCCInputEquiv q)).comp <|
        (pureResourceAttachChannel q Φ)))

/-- The identity wire with an explicit teleportation gadget. -/
def teleportationWireGadget (q : Type y) [Fintype q] [DecidableEq q] [Nonempty q] : Channel q q :=
  teleportedWireWithResource q (PureVector.maximallyEntangled (Equiv.refl q))

theorem pureResourceAttachChannel_maximallyEntangled
    (q : Type y) [Fintype q] [DecidableEq q] [Nonempty q] :
    pureResourceAttachChannel q (PureVector.maximallyEntangled (Equiv.refl q)) =
      teleportationAppendResourceChannel q := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [pureResourceAttachChannel_map, teleportationAppendResourceChannel_map]
  congr 1

/-- With the maximally entangled resource, the teleportation wire with
resource is the standard teleportation LOCC resource channel. -/
theorem teleportedWireWithResource_maximallyEntangled
    (q : Type y) [Fintype q] [DecidableEq q] [Nonempty q] :
    teleportedWireWithResource q (PureVector.maximallyEntangled (Equiv.refl q)) =
      teleportationLOCCResourceChannel q := by
  unfold teleportedWireWithResource teleportationLOCCResourceChannel
  rw [pureResourceAttachChannel_maximallyEntangled q]

theorem teleportedWireWithResource_maximallyEntangled_eq_id
    (q : Type y) [Fintype q] [DecidableEq q] [Nonempty q] :
    teleportedWireWithResource q (PureVector.maximallyEntangled (Equiv.refl q)) =
      Channel.idChannel q := by
  rw [teleportedWireWithResource_maximallyEntangled,
    teleportationLOCCResourceChannel_eq_idChannel]

/-! ## Ideal channel equality -/

omit [Nonempty q] in
theorem teleportedLHS_pre_eq_commonPre
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (Φ : PureVector (Prod q q)) :
    (Channel.reindex (teleportationGadgetInputEquiv q tA eb)).comp
      ((((C.alice.prod (Channel.idChannel eb)).prod
          (Channel.idChannel (Prod q q)))).comp
        ((Channel.reindex (teleportationResourceRegroupEquiv a ea q eb)).comp
          (pureResourceAttachChannel a
            ((C.resource.prod Φ).reindex (embezzlingTargetEquiv ea eb q q))))) =
      commonTeleportedPre C Φ := by
  unfold commonTeleportedPre
  rw [pureResourceAttachChannel_reindex_resource
    (embezzlingTargetEquiv ea eb q q) (C.resource.prod Φ)]
  rw [pureResourceAttachChannel_prod_eq C.resource Φ]
  let EattachR := reverseShannonResourceAttachEquiv a ea eb
  let Eprod := (Equiv.refl a).prodCongr (embezzlingTargetEquiv ea eb q q)
  let EassocR := Equiv.prodAssoc a (Prod ea eb) (Prod q q)
  let Eres := teleportationResourceRegroupEquiv a ea q eb
  let Ecomb := (EassocR.trans Eprod).trans Eres
  have hcomb : ∀ (rest : Channel a (Prod (Prod a (Prod ea eb)) (Prod q q))),
      (Channel.reindex Eres).comp ((Channel.reindex Eprod).comp
        ((Channel.reindex EassocR).comp rest)) =
      (Channel.reindex Ecomb).comp rest := by
    intro rest
    rw [← fqswChannel_comp_assoc (Channel.reindex Eprod) (Channel.reindex EassocR) rest]
    rw [← qr_reindex_trans EassocR Eprod]
    rw [← fqswChannel_comp_assoc (Channel.reindex Eres)
      (Channel.reindex (EassocR.trans Eprod)) rest]
    rw [← qr_reindex_trans (EassocR.trans Eprod) Eres]
  have hEcomb : Ecomb = EattachR.prodCongr (Equiv.refl (Prod q q)) := by
    apply Equiv.ext
    rintro ⟨⟨a0, ⟨ea0, eb0⟩⟩, ⟨qa0, qb0⟩⟩
    rfl
  rw [hcomb]
  have hRe : Channel.reindex Ecomb =
      (Channel.reindex EattachR).prod (Channel.idChannel (Prod q q)) := by
    rw [hEcomb, qr_reindex_prodCongr, qr_reindex_refl]
  change (Channel.reindex (teleportationGadgetInputEquiv q tA eb)).comp
    (((C.alice.prod (Channel.idChannel eb)).prod (Channel.idChannel (Prod q q))).comp
      ((Channel.reindex Ecomb).comp
        ((pureResourceAttachChannel (Prod a (Prod ea eb)) Φ).comp
          (pureResourceAttachChannel a C.resource)))) =
    (Channel.reindex (teleportationGadgetInputEquiv q tA eb)).comp
      ((pureResourceAttachChannel (Prod (Prod q tA) eb) Φ).comp
        ((C.alice.prod (Channel.idChannel eb)).comp
          ((Channel.reindex EattachR).comp
            (pureResourceAttachChannel a C.resource))))
  have hInner :
      ((C.alice.prod (Channel.idChannel eb)).prod (Channel.idChannel (Prod q q))).comp
        ((Channel.reindex Ecomb).comp
          ((pureResourceAttachChannel (Prod a (Prod ea eb)) Φ).comp
            (pureResourceAttachChannel a C.resource))) =
      (pureResourceAttachChannel (Prod (Prod q tA) eb) Φ).comp
        ((C.alice.prod (Channel.idChannel eb)).comp
          ((Channel.reindex EattachR).comp
            (pureResourceAttachChannel a C.resource))) := by
    let Al := C.alice.prod (Channel.idChannel eb)
    let idΦ := Channel.idChannel (Prod q q)
    let attA := pureResourceAttachChannel (Prod a (Prod ea eb)) Φ
    let attM := pureResourceAttachChannel (Prod (Prod a ea) eb) Φ
    let attQ := pureResourceAttachChannel (Prod (Prod q tA) eb) Φ
    let attR := pureResourceAttachChannel a C.resource
    have hnat1 : (Al.prod idΦ).comp attM = attQ.comp Al :=
      pureResourceAttachChannel_natural Al Φ
    have hnat2 : ((Channel.reindex EattachR).prod idΦ).comp attA =
        attM.comp (Channel.reindex EattachR) :=
      pureResourceAttachChannel_natural (Channel.reindex EattachR) Φ
    calc
      (Al.prod idΦ).comp ((Channel.reindex Ecomb).comp (attA.comp attR))
          = (Al.prod idΦ).comp ((((Channel.reindex EattachR).prod idΦ).comp
              attA).comp attR) := by
            rw [hRe]
            congr 1
      _ = (Al.prod idΦ).comp ((attM.comp (Channel.reindex EattachR)).comp attR) := by
            rw [hnat2]
      _ = ((Al.prod idΦ).comp attM).comp
            ((Channel.reindex EattachR).comp attR) := by
            rw [fqswChannel_comp_assoc (Al.prod idΦ) attM
              ((Channel.reindex EattachR).comp attR)]
            rw [← fqswChannel_comp_assoc attM (Channel.reindex EattachR) attR]
      _ = (attQ.comp Al).comp ((Channel.reindex EattachR).comp attR) := by
            rw [hnat1]
      _ = attQ.comp (Al.comp ((Channel.reindex EattachR).comp attR)) := by
            rw [fqswChannel_comp_assoc attQ Al
              ((Channel.reindex EattachR).comp attR)]
  rw [hInner]

omit [Nonempty q] in
theorem teleportedRHS_pre_eq_commonPre
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (Φ : PureVector (Prod q q)) :
    ((Channel.idChannel (Prod tA eb)).prod
        (Channel.reindex (teleportationLOCCInputEquiv q))).comp
      (((Channel.idChannel (Prod tA eb)).prod
          (pureResourceAttachChannel q Φ)).comp (preGadget C)) =
      commonTeleportedPre C Φ := by
  unfold preGadget commonTeleportedPre
  let s := Prod tA eb
  let inQ := teleportationLOCCInputEquiv q
  let preE := preGadgetEquiv q tA eb
  let EattachR := reverseShannonResourceAttachEquiv a ea eb
  let Al := C.alice.prod (Channel.idChannel eb)
  let attR := pureResourceAttachChannel a C.resource
  let Rest : Channel a (Prod (Prod q tA) eb) :=
    Al.comp ((Channel.reindex EattachR).comp attR)
  let AttSq := pureResourceAttachChannel (Prod s q) Φ
  let AttMid := pureResourceAttachChannel (Prod (Prod q tA) eb) Φ
  let Ein := (Equiv.refl s).prodCongr inQ
  let Epre := preE.prodCongr (Equiv.refl (Prod q q))
  let EassocSq := Equiv.prodAssoc s q (Prod q q)
  let Etot := (Epre.trans EassocSq).trans Ein
  have hIn : (Channel.idChannel s).prod (Channel.reindex inQ) =
      Channel.reindex Ein := by
    dsimp [Ein]
    exact qr_prod_id_reindex_right s inQ
  have hAtt : (Channel.idChannel s).prod (pureResourceAttachChannel q Φ) =
      (Channel.reindex EassocSq).comp AttSq := by
    dsimp [EassocSq, AttSq]
    exact prod_id_pureResourceAttach Φ
  have hMove : AttSq.comp (Channel.reindex preE) =
      (Channel.reindex Epre).comp AttMid := by
    dsimp [Epre, AttMid, AttSq]
    exact pureResourceAttachChannel_comp_reindex preE Φ
  have hEtot : Etot = teleportationGadgetInputEquiv q tA eb := by
    apply Equiv.ext
    rintro ⟨⟨⟨m0, t0⟩, e0⟩, ⟨qa0, qb0⟩⟩
    rfl
  have hInner :
      ((Channel.idChannel s).prod (Channel.reindex inQ)).comp
        (((Channel.idChannel s).prod (pureResourceAttachChannel q Φ)).comp
          ((Channel.reindex preE).comp Rest)) =
      (Channel.reindex (teleportationGadgetInputEquiv q tA eb)).comp
        (AttMid.comp Rest) := by
    rw [hIn, hAtt]
    calc
      (Channel.reindex Ein).comp
          (((Channel.reindex EassocSq).comp AttSq).comp
            ((Channel.reindex preE).comp Rest))
          = (Channel.reindex Ein).comp
              ((Channel.reindex EassocSq).comp
                (AttSq.comp ((Channel.reindex preE).comp Rest))) := by
            congr 1
      _ = (Channel.reindex Ein).comp
              ((Channel.reindex EassocSq).comp
                ((AttSq.comp (Channel.reindex preE)).comp Rest)) := by
            congr 1
      _ = (Channel.reindex Ein).comp
              ((Channel.reindex EassocSq).comp
                (((Channel.reindex Epre).comp AttMid).comp Rest)) := by
            rw [hMove]
      _ = (Channel.reindex Ein).comp
              (((Channel.reindex EassocSq).comp (Channel.reindex Epre)).comp
                (AttMid.comp Rest)) := by
            congr 1
      _ = ((Channel.reindex Ein).comp
              ((Channel.reindex EassocSq).comp (Channel.reindex Epre))).comp
              (AttMid.comp Rest) := by
            rw [fqswChannel_comp_assoc (Channel.reindex Ein)
              ((Channel.reindex EassocSq).comp (Channel.reindex Epre))
              (AttMid.comp Rest)]
      _ = (Channel.reindex Etot).comp (AttMid.comp Rest) := by
            congr 1
            rw [← qr_reindex_trans Epre EassocSq]
            rw [← qr_reindex_trans (Epre.trans EassocSq) Ein]
      _ = (Channel.reindex (teleportationGadgetInputEquiv q tA eb)).comp
              (AttMid.comp Rest) := by
            rw [hEtot]
  exact hInner

theorem reindex_postGadget_comp_prod_out
    (q : Type y) (tA : Type z) (eb : Type m)
    [Fintype tA] [DecidableEq tA] [Fintype eb] [DecidableEq eb]
    [Fintype q] [DecidableEq q] [Nonempty q] :
    (Channel.reindex (postGadgetEquiv q tA eb)).comp
      ((Channel.idChannel (Prod tA eb)).prod
        (Channel.reindex (teleportationLOCCOutputEquiv q))) =
      Channel.reindex (teleportationGadgetOutputEquiv q tA eb) := by
  rw [qr_prod_id_reindex_right (Prod tA eb) (teleportationLOCCOutputEquiv q)]
  rw [← qr_reindex_trans
    ((Equiv.refl (Prod tA eb)).prodCongr (teleportationLOCCOutputEquiv q))
    (postGadgetEquiv q tA eb)]
  have he : ((Equiv.refl (Prod tA eb)).prodCongr
      (teleportationLOCCOutputEquiv q)).trans (postGadgetEquiv q tA eb) =
      teleportationGadgetOutputEquiv q tA eb := by
    apply Equiv.ext
    rintro ⟨⟨t, e⟩, ⟨u, qr⟩⟩
    cases u
    rfl
  rw [he]

theorem teleportedChannel_productResource_eq
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (Φ : PureVector (Prod q q)) :
    teleportedChannel C
        ((C.resource.prod Φ).reindex (embezzlingTargetEquiv ea eb q q)) =
      (postGadget C).comp
        ((((Channel.idChannel (Prod tA eb)).prod
            (teleportedWireWithResource q Φ))).comp (preGadget C)) := by
  unfold teleportedChannel teleportedWiring
  simp only [fqswChannel_comp_assoc]
  rw [teleportedLHS_pre_eq_commonPre C Φ]
  unfold postGadget
  have hidwire : (Channel.idChannel (Prod tA eb)).prod
      (teleportedWireWithResource q Φ) =
      ((Channel.idChannel (Prod tA eb)).prod
        (Channel.reindex (teleportationLOCCOutputEquiv q))).comp
        (((Channel.idChannel (Prod tA eb)).prod
            (teleportationLOCC q).toChannel).comp
          (((Channel.idChannel (Prod tA eb)).prod
              (Channel.reindex (teleportationLOCCInputEquiv q))).comp
            ((Channel.idChannel (Prod tA eb)).prod
              (pureResourceAttachChannel q Φ)))) := by
    unfold teleportedWireWithResource
    rw [qr_prod_id_comp_right, qr_prod_id_comp_right, qr_prod_id_comp_right]
  rw [hidwire]
  simp only [fqswChannel_comp_assoc]
  rw [teleportedRHS_pre_eq_commonPre C Φ]
  rw [← fqswChannel_comp_assoc (Channel.reindex (postGadgetEquiv q tA eb))
    ((Channel.idChannel (Prod tA eb)).prod
      (Channel.reindex (teleportationLOCCOutputEquiv q)))
    (((Channel.idChannel (Prod tA eb)).prod (teleportationLOCC q).toChannel).comp
      (commonTeleportedPre C Φ))]
  rw [reindex_postGadget_comp_prod_out]

theorem teleportedChannel_ideal_eq_original
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb) :
    teleportedChannel C (idealTeleportationResource C) = C.realization := by
  unfold idealTeleportationResource
  rw [teleportedChannel_productResource_eq C
    (PureVector.maximallyEntangled (Equiv.refl q))]
  rw [teleportedWireWithResource_maximallyEntangled_eq_id]
  rw [idChannel_prod_idChannel (Prod tA eb) q]
  rw [Channel.idChannel_comp]
  rfl

/-! ## Formal teleportation simulation protocol object -/

/-- The classical transcript alphabet of teleportation: the two `q`-valued Bell
outcomes, i.e. `TeleportationOutcome q = q × q`. -/
abbrev TeleportationTranscript (q : Type y) : Type y := TeleportationOutcome q

/-- Explicit teleportation simulation object for a forward quantum-message
circuit.  Only the transcript renaming is a parameter: every physical field
(shared augmented resource, Alice's and Bob's local channels, the Bell
instrument, the outcome-conditioned correction, Bob's post-correction channel,
and the induced channel) is a definitional projection of `C` and `μ`.  Hence no
physical field can be chosen independently of the circuit. -/
structure ExplicitTeleportationSimulation
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (μ : PureVector (Prod (Prod ea q) (Prod eb q)))
    (transcript : Type y) [Fintype transcript] [DecidableEq transcript] where
  transcriptEquiv : transcript ≃ TeleportationTranscript q

namespace ExplicitTeleportationSimulation

variable {a : Type u} {b : Type v} {q : Type y} {tA : Type z} {tB : Type s}
variable {ea : Type t} {eb : Type m}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype q] [DecidableEq q] [Nonempty q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable {C : ForwardQuantumMessageCircuit a b q tA tB ea eb}
variable {μ : PureVector (Prod (Prod ea q) (Prod eb q))}
variable {transcript : Type y} [Fintype transcript] [DecidableEq transcript]

/-- The shared augmented resource is exactly the supplied resource `μ`. -/
def resource (_S : ExplicitTeleportationSimulation C μ transcript) :
    PureVector (Prod (Prod ea q) (Prod eb q)) :=
  μ

/-- Alice's local channel is exactly `C.alice`. -/
def aliceLocal (_S : ExplicitTeleportationSimulation C μ transcript) :
    Channel (Prod a ea) (Prod q tA) :=
  C.alice

/-- Bob's local channel is exactly `C.bob`. -/
def bobLocal (_S : ExplicitTeleportationSimulation C μ transcript) :
    Channel (Prod q eb) (Prod b tB) :=
  C.bob

/-- The Bell instrument is the canonical teleportation instrument, renamed along
the classical transcript equivalence. -/
def bellInstrument (S : ExplicitTeleportationSimulation C μ transcript) :
    FiniteInstrument (Prod q q) PUnit.{y + 1} transcript where
  branch t := (teleportationBellInstrument q).branch (S.transcriptEquiv t)
  branchTraceNonincreasingCP t :=
    (teleportationBellInstrument q).branchTraceNonincreasingCP (S.transcriptEquiv t)
  total := (teleportationBellInstrument q).total
  sum_branch_eq_total := by
    rw [← (teleportationBellInstrument q).sum_branch_eq_total]
    exact Equiv.sum_comp S.transcriptEquiv
      (fun t => (teleportationBellInstrument q).branch t)

/-- The outcome-conditioned correction is the canonical Weyl teleportation
correction, transported along the transcript equivalence. -/
def correction (S : ExplicitTeleportationSimulation C μ transcript)
    (t : transcript) : Channel q q :=
  teleportationCorrection q (S.transcriptEquiv t)

/-- Bob's channel after the outcome-conditioned correction and his local
operation. -/
def bobAfterCorrection (S : ExplicitTeleportationSimulation C μ transcript)
    (t : transcript) : Channel (Prod eb q) (Prod b tB) :=
  C.bob.comp (((S.correction t).prod (Channel.idChannel eb)).comp
    (Channel.reindex (Equiv.prodComm eb q)))

/-- The induced simulation channel is pinned to the concrete teleported
circuit. -/
def circuit (_S : ExplicitTeleportationSimulation C μ transcript) :
    Channel a b :=
  teleportedChannel C μ

omit [Nonempty q] in
@[simp] theorem resource_eq (S : ExplicitTeleportationSimulation C μ transcript) :
    S.resource = μ :=
  rfl

omit [Nonempty q] in
@[simp] theorem aliceLocal_eq (S : ExplicitTeleportationSimulation C μ transcript) :
    S.aliceLocal = C.alice :=
  rfl

omit [Nonempty q] in
@[simp] theorem bobLocal_eq (S : ExplicitTeleportationSimulation C μ transcript) :
    S.bobLocal = C.bob :=
  rfl

@[simp] theorem bellInstrument_branch (S : ExplicitTeleportationSimulation C μ transcript)
    (t : transcript) :
    S.bellInstrument.branch t =
      (teleportationBellInstrument q).branch (S.transcriptEquiv t) :=
  rfl

@[simp] theorem correction_eq (S : ExplicitTeleportationSimulation C μ transcript)
    (t : transcript) :
    S.correction t = teleportationCorrection q (S.transcriptEquiv t) :=
  rfl

@[simp] theorem bobAfterCorrection_spec
    (S : ExplicitTeleportationSimulation C μ transcript) (t : transcript) :
    S.bobAfterCorrection t =
      C.bob.comp (((teleportationCorrection q (S.transcriptEquiv t)).prod
        (Channel.idChannel eb)).comp (Channel.reindex (Equiv.prodComm eb q))) :=
  rfl

@[simp] theorem circuit_eq (S : ExplicitTeleportationSimulation C μ transcript) :
    S.circuit = teleportedChannel C μ :=
  rfl

omit [Nonempty q] in
theorem transcript_card_eq (S : ExplicitTeleportationSimulation C μ transcript) :
    Fintype.card transcript = Fintype.card q ^ 2 := by
  rw [Fintype.card_congr S.transcriptEquiv]
  exact teleportationOutcome_card q

end ExplicitTeleportationSimulation

/-- The explicit teleportation simulation of `C` with augmented shared resource
`μ`: the canonical transcript `TeleportationTranscript q = TeleportationOutcome
q`, physical Bell instrument `teleportationBellInstrument q`,
outcome-conditioned Weyl correction `teleportationCorrection q`, and Bob's
channel after correction and local operation `C.bob`. -/
def explicitTeleportationSimulation
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (μ : PureVector (Prod (Prod ea q) (Prod eb q))) :
    ExplicitTeleportationSimulation C μ (TeleportationTranscript q) where
  transcriptEquiv := Equiv.refl _

theorem explicitTeleportationSimulation_circuit_eq
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (μ : PureVector (Prod (Prod ea q) (Prod eb q))) :
    (explicitTeleportationSimulation C μ).circuit = teleportedChannel C μ :=
  rfl

theorem explicitTeleportationSimulation_resource_independent
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb) :
    (explicitTeleportationSimulation C (idealTeleportationResource C)).resource =
      idealTeleportationResource C :=
  rfl

omit [Nonempty q] in
theorem explicitTeleportationSimulation_transcript_card
    (_C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (_μ : PureVector (Prod (Prod ea q) (Prod eb q))) :
    Fintype.card (TeleportationTranscript q) = Fintype.card q ^ 2 :=
  teleportationOutcome_card q

omit [Nonempty q] in
theorem explicitTeleportationSimulation_cost
    (_C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (_μ : PureVector (Prod (Prod ea q) (Prod eb q))) :
    log2 (Fintype.card (TeleportationTranscript q) : ℝ) = 2 * log2 (Fintype.card q : ℝ) :=
  teleportationClassicalCost_eq q

theorem explicitTeleportationSimulation_ideal_eq_original
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb) :
    (explicitTeleportationSimulation C (idealTeleportationResource C)).circuit =
      C.realization := by
  change teleportedChannel C (idealTeleportationResource C) = C.realization
  exact teleportedChannel_ideal_eq_original C

/-- All physical components of any explicit teleportation simulation are tied
to the circuit `C` and the supplied resource `μ`. -/
theorem explicitTeleportationSimulation_fields
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (μ : PureVector (Prod (Prod ea q) (Prod eb q)))
    {transcript : Type y} [Fintype transcript] [DecidableEq transcript]
    (S : ExplicitTeleportationSimulation C μ transcript) :
    S.resource = μ ∧ S.aliceLocal = C.alice ∧ S.bobLocal = C.bob ∧
      S.circuit = teleportedChannel C μ ∧
      (∀ t : transcript,
        S.bellInstrument.branch t =
          (teleportationBellInstrument q).branch (S.transcriptEquiv t)) ∧
      (∀ t : transcript,
        S.correction t = teleportationCorrection q (S.transcriptEquiv t)) ∧
      (∀ t : transcript,
        S.bobAfterCorrection t =
          C.bob.comp (((teleportationCorrection q (S.transcriptEquiv t)).prod
            (Channel.idChannel eb)).comp (Channel.reindex (Equiv.prodComm eb q)))) := by
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## Uniform finite-precision channel error -/

/-- Replacing the augmented pure shared resource by another pure shared
resource changes the teleported simulation channel by at most twice the
resource purified distance, uniformly over all input-reference states. -/
theorem teleportedChannel_diamondNorm_le_of_resource
    [Nonempty a]
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (μ ν : PureVector (Prod (Prod ea q) (Prod eb q))) :
    (teleportedChannel C μ).diamondNorm (teleportedChannel C ν) ≤
      2 * Real.sqrt (1 - μ.overlapSq ν) := by
  unfold teleportedChannel
  exact pureResource_induced_diamondNorm_le (teleportedWiring C) μ ν

/-- Overlap form of the uniform finite-precision bound. -/
theorem teleportedChannel_diamondNorm_le_of_overlapSq
    [Nonempty a]
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (μ ν : PureVector (Prod (Prod ea q) (Prod eb q))) {η : ℝ}
    (hη : 0 ≤ η) (hoverlap : 1 - μ.overlapSq ν ≤ η ^ 2) :
    (teleportedChannel C μ).diamondNorm (teleportedChannel C ν) ≤ 2 * η := by
  refine (teleportedChannel_diamondNorm_le_of_resource C μ ν).trans ?_
  have hs := Real.sqrt_le_sqrt hoverlap
  rw [Real.sqrt_sq hη] at hs
  exact mul_le_mul_of_nonneg_left hs (by norm_num)


/-! ## Finite-precision embezzled teleportation resources -/

/-- Reindexing the second half of a maximally entangled vector along the
inverse of its pairing yields the canonical maximally entangled vector. -/
theorem maximallyEntangled_reindex_pairing_symm
    {α β : Type y} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) :
    (PureVector.maximallyEntangled e).reindex
        (Equiv.prodCongr (Equiv.refl α) e.symm) =
      PureVector.maximallyEntangled (Equiv.refl α) := by
  apply PureVector.ext_amp
  funext x
  rcases x with ⟨x₁, x₂⟩
  rw [PureVector.reindex_amp, PureVector.maximallyEntangled_amp,
    PureVector.maximallyEntangled_amp]
  simp only [Equiv.refl_apply]
  by_cases h : x₁ = x₂
  · subst h
    simp
  · have hne : e x₁ ≠ e x₂ := fun h' => h (e.injective h')
    simp [h, hne]

/-- Transport the Bob-side extracted `pb`-power register to the Alice-side
`pa`-power wire type along the iterated ebit pairing. -/
def embezzledAugmentedResourceEquiv
    {ea : Type t} {eb : Type m} {pa : Type y} {pb : Type y}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (e : ℕ) :
    Prod (Prod ea (TensorPower pa e)) (Prod eb (TensorPower pb e)) ≃
      Prod (Prod ea (TensorPower pa e)) (Prod eb (TensorPower pa e)) :=
  Equiv.prodCongr (Equiv.refl (Prod ea (TensorPower pa e)))
    (Equiv.prodCongr (Equiv.refl eb) (R.tensorPowerPairing e).symm)

/-- The actual repeated-extraction output with the Bob half transported to
the wire type `TensorPower pa e`. -/
def embezzledResourceActual
    {ea : Type t} {eb : Type m} {pa : Type y} {pb : Type y}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (e : ℕ) :
    PureVector (Prod (Prod ea (TensorPower pa e)) (Prod eb (TensorPower pa e))) :=
  (R.tensorPowerExtractionOutput e).reindex (embezzledAugmentedResourceEquiv R e)

/-- The exact target resource with the Bob half transported to the wire type
`TensorPower pa e`. -/
def embezzledResourceTarget
    {ea : Type t} {eb : Type m} {pa : Type y} {pb : Type y}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (e : ℕ) :
    PureVector (Prod (Prod ea (TensorPower pa e)) (Prod eb (TensorPower pa e))) :=
  (R.tensorPowerTargetVector e).reindex (embezzledAugmentedResourceEquiv R e)

/-- The target vector, after transporting the Bob half along the iterated
pairing, is the canonical ideal resource: the original embezzling state
tensored with a maximally entangled pair on the wire type. -/
theorem tensorPowerTargetVector_reindex_eq
    {ea : Type t} {eb : Type m} {pa : Type y} {pb : Type y}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (e : ℕ) :
    (R.tensorPowerTargetVector e).reindex (embezzledAugmentedResourceEquiv R e) =
      (R.state.prod
          (PureVector.maximallyEntangled (Equiv.refl (TensorPower pa e)))).reindex
        (embezzlingTargetEquiv ea eb (TensorPower pa e) (TensorPower pa e)) := by
  apply PureVector.ext_amp
  funext x
  rcases x with ⟨⟨ea0, qa0⟩, ⟨eb0, qb0⟩⟩
  rw [PureVector.reindex_amp, PureVector.reindex_amp]
  simp only [EmbezzlingResource.tensorPowerTargetVector, PureVector.reindex_amp,
    PureVector.prod_amp, PureVector.maximallyEntangled_amp,
    embezzledAugmentedResourceEquiv, embezzlingTargetEquiv, Equiv.prodCongr_apply,
    Equiv.prodCongr_symm, Prod.map_apply, Equiv.symm_symm, Equiv.refl_symm,
    Equiv.refl_apply, Equiv.coe_refl, id_eq]
  by_cases h : qa0 = qb0
  · subst h
    simp
  · have hne : (R.tensorPowerPairing e) qa0 ≠ (R.tensorPowerPairing e) qb0 :=
      fun h' => h ((R.tensorPowerPairing e).injective h')
    simp [h, hne]

/-- Uniform finite-precision channel error for repeated embezzling extraction:
if the forward circuit's wire type is the `2 ^ e`-dimensional repeated
extraction register, the teleported simulation with the actual extracted
resource is within `2 e δ` in full diamond norm of the ideal circuit. -/
theorem embezzled_teleportedChannel_diamondNorm_le
    {ea : Type t} {eb : Type m} {pa : Type y} {pb : Type y}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (e : ℕ)
    [Nonempty (TensorPower pa e)] [Nonempty a]
    (C : ForwardQuantumMessageCircuit a b (TensorPower pa e) tA tB ea eb)
    (hR : C.resource = R.state) :
    (teleportedChannel C (embezzledResourceActual R e)).diamondNorm C.realization ≤
      2 * ((e : ℝ) * R.accuracy) := by
  have htarget : embezzledResourceTarget R e = idealTeleportationResource C := by
    unfold embezzledResourceTarget idealTeleportationResource
    rw [hR]
    exact tensorPowerTargetVector_reindex_eq R e
  have hdist : Real.sqrt (1 - (embezzledResourceActual R e).overlapSq
      (idealTeleportationResource C)) ≤ (e : ℝ) * R.accuracy := by
    have hle := R.extraction_purifiedDistance_le_mul e
    have hre := PureVector.toSub_purifiedDistance_reindex
      (embezzledAugmentedResourceEquiv R e)
      (R.tensorPowerExtractionOutput e) (R.tensorPowerTargetVector e)
    have hEq := PureVector.toSub_purifiedDistance_eq
      (embezzledResourceActual R e) (idealTeleportationResource C)
    rw [← hEq]
    rw [embezzledResourceActual, ← htarget]
    unfold embezzledResourceTarget
    rw [hre]
    exact hle
  calc
    (teleportedChannel C (embezzledResourceActual R e)).diamondNorm C.realization
        = (teleportedChannel C (embezzledResourceActual R e)).diamondNorm
            (teleportedChannel C (idealTeleportationResource C)) := by
          rw [teleportedChannel_ideal_eq_original C]
    _ ≤ 2 * Real.sqrt (1 - (embezzledResourceActual R e).overlapSq
            (idealTeleportationResource C)) :=
          teleportedChannel_diamondNorm_le_of_resource C _ _
    _ ≤ 2 * ((e : ℝ) * R.accuracy) := by
          exact mul_le_mul_of_nonneg_left hdist (by norm_num)

omit [Nonempty q] in
/-- The co-isometry channel of a reference isometry inverts the isometry
channel exactly on its range. -/
theorem coIsometry_comp_ofReferenceIsometry_eq_id
    {qPad : Type y} [Fintype qPad] [DecidableEq qPad]
    (V : ReferenceIsometry q qPad) (j0 : q) :
    (Channel.coIsometry V j0).comp (Channel.ofReferenceIsometry V) =
      Channel.idChannel q := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  change (Channel.coIsometry V j0).map
      ((Channel.ofReferenceIsometry V).map X) = (Channel.idChannel q).map X
  rw [Channel.ofReferenceIsometry_map, MatrixMap.ofReferenceIsometry_apply,
    Channel.coIsometry_apply_range, Channel.idChannel_map_apply]

/-- Number of ebits used by the canonical power-of-two padding of an arbitrary
finite wire type `q`. -/
def wirePaddingEbits (q : Type y) [Fintype q] : ℕ :=
  Nat.ceil (log2 (Fintype.card q : ℝ))

theorem wirePadding_card_le (q : Type y) [Fintype q] [Nonempty q] :
    Fintype.card q ≤ 2 ^ wirePaddingEbits q := by
  have hpos : 0 < Fintype.card q := Fintype.card_pos_iff.mpr inferInstance
  simpa [wirePaddingEbits] using le_two_pow_ceil_log2 _ hpos

/-- For arbitrary finite wire dimension `|q| ≤ 2 ^ e`, pad the wire with an
isometric embedding into the `2 ^ e`-dimensional repeated-extraction register
and a co-isometric decoder.  The padded circuit has the same realization and
the same extracted embezzling precision bound as the original circuit. -/
theorem embezzled_arbitraryWire_diamondNorm_le
    {ea : Type t} {eb : Type m} {pa : Type y} {pb : Type y}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (e : ℕ)
    [Nonempty (TensorPower pa e)] [Nonempty a]
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (hR : C.resource = R.state)
    (hcard : Fintype.card q ≤ 2 ^ e) :
    ∃ Cpad : ForwardQuantumMessageCircuit a b (TensorPower pa e) tA tB ea eb,
      Cpad.realization = C.realization ∧ Cpad.resource = R.state ∧
      (teleportedChannel Cpad (embezzledResourceActual R e)).diamondNorm C.realization ≤
        2 * ((e : ℝ) * R.accuracy) := by
  classical
  have hcard' : Fintype.card q ≤ Fintype.card (TensorPower pa e) := by
    rw [R.tensorPowerRegister_card e]
    exact hcard
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard'
  let V : ReferenceIsometry q (TensorPower pa e) :=
    ReferenceIsometry.ofInjective f f.injective
  let j0 : q := Classical.choice inferInstance
  let enc : Channel q (TensorPower pa e) := Channel.ofReferenceIsometry V
  let dec : Channel (TensorPower pa e) q := Channel.coIsometry V j0
  have hcomp : dec.comp enc = Channel.idChannel q :=
    coIsometry_comp_ofReferenceIsometry_eq_id V j0
  let Cpad : ForwardQuantumMessageCircuit a b (TensorPower pa e) tA tB ea eb :=
    C.padWire enc dec
  have hreal : Cpad.realization = C.realization :=
    realization_padWire C enc dec hcomp
  have hres : Cpad.resource = R.state := hR
  refine ⟨Cpad, hreal, hres, ?_⟩
  have hbound := embezzled_teleportedChannel_diamondNorm_le R e Cpad hres
  simpa [hreal] using hbound

/-- The padding ebits chosen by `wirePaddingEbits q` are always sufficient. -/
theorem embezzled_arbitraryWire_ceil_diamondNorm_le
    {ea : Type t} {eb : Type m} {pa : Type y} {pb : Type y}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb)
    [Nonempty (TensorPower pa (wirePaddingEbits q))] [Nonempty a]
    (C : ForwardQuantumMessageCircuit a b q tA tB ea eb)
    (hR : C.resource = R.state) :
    ∃ Cpad : ForwardQuantumMessageCircuit a b
        (TensorPower pa (wirePaddingEbits q)) tA tB ea eb,
      Cpad.realization = C.realization ∧ Cpad.resource = R.state ∧
      (teleportedChannel Cpad
          (embezzledResourceActual R (wirePaddingEbits q))).diamondNorm C.realization ≤
        2 * ((wirePaddingEbits q : ℝ) * R.accuracy) := by
  exact embezzled_arbitraryWire_diamondNorm_le R (wirePaddingEbits q) C hR
    (wirePadding_card_le q)

/-- Classical cost of teleporting the padded `2 ^ e`-dimensional wire. -/
theorem teleportationClassicalCost_paddedWire
    {ea : Type t} {eb : Type m} {pa : Type y} {pb : Type y}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (e : ℕ) :
    teleportationClassicalCost (TensorPower pa e) = 2 * (e : ℝ) :=
  teleportationClassicalCost_eq_two_of_card_pow_two _ (R.tensorPowerRegister_card e)

/-! ## Shared-randomness budget and arbitrary-small precision allocation -/

/-- Ebit budget sufficient to index a uniformly random permutation of `n`
tensor factors (the shared randomness used by symmetrization). -/
def sharedRandomnessEbitBudget (n : ℕ) : ℕ :=
  Nat.ceil (log2 (Fintype.card (Equiv.Perm (Fin n)) : ℝ))

/-- Finite-precision extraction error of the `sharedRandomnessEbitBudget n`
ebits used by symmetrization, charged through the same embezzling resource. -/
theorem sharedRandomness_embezzling_error_le
    {ea : Type t} {eb : Type m} {pa : Type y} {pb : Type y}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (n : ℕ) :
    (R.tensorPowerExtractionOutput (sharedRandomnessEbitBudget n)).state.toSubnormalized.purifiedDistance
        (R.tensorPowerTargetVector (sharedRandomnessEbitBudget n)).state.toSubnormalized ≤
      (sharedRandomnessEbitBudget n : ℝ) * R.accuracy :=
  R.extraction_purifiedDistance_le_mul (sharedRandomnessEbitBudget n)

/-- The shared-randomness index fits into the corresponding number of ebits. -/
theorem perm_card_le_two_pow_sharedRandomnessEbitBudget (n : ℕ) :
    Fintype.card (Equiv.Perm (Fin n)) ≤ 2 ^ sharedRandomnessEbitBudget n := by
  have hpos : 0 < Fintype.card (Equiv.Perm (Fin n)) :=
    Fintype.card_pos_iff.mpr ⟨1⟩
  simpa [sharedRandomnessEbitBudget] using le_two_pow_ceil_log2 _ hpos

/-- Explicit bit-string code of a permutation of `n` tensor factors; it
witnesses that `sharedRandomnessEbitBudget n` shared random bits are enough to
select any permutation used by the symmetrization step. -/
def permutationCode (n : ℕ) :
    Equiv.Perm (Fin n) → Fin (2 ^ sharedRandomnessEbitBudget n) :=
  fun σ => Fin.castLE (perm_card_le_two_pow_sharedRandomnessEbitBudget n)
    (Fintype.equivFin (Equiv.Perm (Fin n)) σ)

theorem permutationCode_injective (n : ℕ) :
    Function.Injective (permutationCode n) := by
  intro σ τ h
  have hval := congrArg Fin.val h
  apply (Fintype.equivFin (Equiv.Perm (Fin n))).injective
  apply Fin.ext
  exact hval

/-- For any number `L` of repeated extractions and any target precision `ε > 0`,
there is a finite cyclic-shift embezzling resource whose total extraction
perturbation `L * accuracy` is at most `ε`. -/
theorem exists_embezzlingResource_precision_budget (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (R : EmbezzlingResource (TensorPower (Fin 2) m)
        (TensorPower (Fin 2) m) (Fin 2) (Fin 2)),
      (L : ℝ) * R.accuracy ≤ ε := by
  have hδ : 0 < ε / ((L : ℝ) + 1) := by positivity
  obtain ⟨m, R, hR⟩ := exists_cyclicShiftEmbezzlingResource _ hδ
  refine ⟨m, R, ?_⟩
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hden : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  calc
    (L : ℝ) * R.accuracy ≤ (L : ℝ) * (ε / ((L : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hR hL0
    _ = ε * ((L : ℝ) / ((L : ℝ) + 1)) := by ring
    _ ≤ ε * 1 := by
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      rw [div_le_one hden]
      linarith
    _ = ε := mul_one _

/-- Block precision budget combining the teleportation ebits (`e` for a
`2 ^ e`-dimensional wire) and the shared-randomness ebits used by
symmetrization: for every cut-off block and every target precision there is a
single finite embezzling resource charging all extractions, with no extra
quantum or classical channel. -/
theorem exists_block_precision_budget_with_shared_randomness
    (e n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (R : EmbezzlingResource (TensorPower (Fin 2) m)
        (TensorPower (Fin 2) m) (Fin 2) (Fin 2)),
      (((e + sharedRandomnessEbitBudget n : ℕ) : ℝ) * R.accuracy) ≤ ε :=
  exists_embezzlingResource_precision_budget (e + sharedRandomnessEbitBudget n) hε

/-- Block precision budget for an arbitrary finite wire `q` of dimensional
cut-off `wirePaddingEbits q`, combined with the symmetrization shared-randomness
ebit budget. -/
theorem exists_block_precision_budget_arbitraryWire
    (q : Type y) [Fintype q] [Nonempty q] (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (R : EmbezzlingResource (TensorPower (Fin 2) m)
        (TensorPower (Fin 2) m) (Fin 2) (Fin 2)),
      (((wirePaddingEbits q + sharedRandomnessEbitBudget n : ℕ) : ℝ) * R.accuracy) ≤ ε :=
  exists_embezzlingResource_precision_budget
    (wirePaddingEbits q + sharedRandomnessEbitBudget n) hε

/-- With the block budget `L * accuracy ≤ ε`, the embezzled teleportation
error is at most `2 ε`, uniformly in the unknown channel input. -/
theorem embezzled_teleportedChannel_diamondNorm_le_budget
    {ea : Type t} {eb : Type m} {pa : Type y} {pb : Type y}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (e n : ℕ)
    [Nonempty (TensorPower pa e)] [Nonempty a]
    (C : ForwardQuantumMessageCircuit a b (TensorPower pa e) tA tB ea eb)
    (hR : C.resource = R.state) {ε : ℝ} (_hε : 0 ≤ ε)
    (hbudget : (((e + sharedRandomnessEbitBudget n : ℕ) : ℝ) * R.accuracy) ≤ ε) :
    (teleportedChannel C (embezzledResourceActual R e)).diamondNorm C.realization ≤
      2 * ε := by
  refine (embezzled_teleportedChannel_diamondNorm_le R e C hR).trans ?_
  have hacc : 0 ≤ R.accuracy := le_of_lt R.accuracy_pos
  have he_le : ((e : ℕ) : ℝ) ≤ ((e + sharedRandomnessEbitBudget n : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right e (sharedRandomnessEbitBudget n)
  have hmono : ((e : ℕ) : ℝ) * R.accuracy ≤
      ((e + sharedRandomnessEbitBudget n : ℕ) : ℝ) * R.accuracy :=
    mul_le_mul_of_nonneg_right he_le hacc
  nlinarith

/-- For every finite block cut-off `(e, n)` and every target channel error
`η > 0`, one finite cyclic-shift embezzling resource makes every forward
circuit with resource `R.state` and wire rank `2^e` simulate within full
diamond error `η`, charging both the teleportation and shared-randomness
extractions, with no additional communication channel. -/
theorem exists_embezzling_teleportedChannel_error_le
    (e n : ℕ) [Nonempty (TensorPower (Fin 2) e)] [Nonempty a]
    {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (R : EmbezzlingResource (TensorPower (Fin 2) m)
        (TensorPower (Fin 2) m) (Fin 2) (Fin 2)),
      ∀ C : ForwardQuantumMessageCircuit a b (TensorPower (Fin 2) e) tA tB
          (TensorPower (Fin 2) m) (TensorPower (Fin 2) m),
        C.resource = R.state →
        (teleportedChannel C (embezzledResourceActual R e)).diamondNorm
          C.realization ≤ η := by
  have hhalf : 0 < η / 2 := half_pos hη
  obtain ⟨m, R, hbudget⟩ :=
    exists_block_precision_budget_with_shared_randomness e n hhalf
  refine ⟨m, R, ?_⟩
  intro C hR
  have hbound := embezzled_teleportedChannel_diamondNorm_le_budget
    (a := a) (b := b) (tA := tA) (tB := tB) R e n C hR hhalf.le hbudget
  simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hbound

end

noncomputable section

/-! ## Computational-basis measurement law of a pure state -/

variable {ea : Type u} {eb : Type v} {X : Type w}
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype X] [DecidableEq X]

/-- Joint computational-basis measurement law on the extracted registers
`X × X` of a pure vector on `(ea × X) × (eb × X)`, tracing out the spectators
`ea × eb`. -/
def measurementLaw (ψ : PureVector (Prod (Prod ea X) (Prod eb X))) (x y : X) : ℝ :=
  ∑ a : ea, ∑ b : eb, Complex.normSq (ψ.amp ((a, x), (b, y)))

theorem measurementLaw_nonneg (ψ : PureVector (Prod (Prod ea X) (Prod eb X)))
    (x y : X) : 0 ≤ measurementLaw ψ x y := by
  unfold measurementLaw
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Complex.normSq_nonneg _

/-- Sum of squared amplitudes of a normalized pure vector is one. -/
theorem PureVector.sum_normSq_amp_eq_one {α : Type u} [Fintype α] [DecidableEq α]
    (ψ : PureVector α) : ∑ x : α, Complex.normSq (ψ.amp x) = 1 := by
  have htrace := ψ.trace_rankOne_eq_one
  rw [rankOneMatrix_trace] at htrace
  have hre := congrArg Complex.re htrace
  simp only [Complex.one_re, Complex.re_sum, dotProduct] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := congrArg Complex.re (Complex.mul_conj (z := ψ.amp x))
  simpa using hx.symm

theorem measurementLaw_sum (ψ : PureVector (Prod (Prod ea X) (Prod eb X))) :
    ∑ x : X, ∑ y : X, measurementLaw ψ x y = 1 := by
  unfold measurementLaw
  rw [← PureVector.sum_normSq_amp_eq_one ψ]
  let g : ea → X → eb → X → ℝ := fun a x b y =>
    Complex.normSq (ψ.amp ((a, x), (b, y)))
  have hL : (∑ x : X, ∑ y : X, ∑ a : ea, ∑ b : eb,
      Complex.normSq (ψ.amp ((a, x), (b, y)))) =
      ∑ a : ea, ∑ x : X, ∑ b : eb, ∑ y : X, g a x b y := by
    calc
      (∑ x : X, ∑ y : X, ∑ a : ea, ∑ b : eb, g a x b y)
          = ∑ x : X, ∑ a : ea, ∑ y : X, ∑ b : eb, g a x b y := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ a : ea, ∑ x : X, ∑ y : X, ∑ b : eb, g a x b y := by
            rw [Finset.sum_comm]
      _ = ∑ a : ea, ∑ x : X, ∑ b : eb, ∑ y : X, g a x b y := by
            refine Finset.sum_congr rfl fun a _ => ?_
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
  have hR : (∑ z : Prod (Prod ea X) (Prod eb X), Complex.normSq (ψ.amp z)) =
      ∑ a : ea, ∑ x : X, ∑ b : eb, ∑ y : X, g a x b y := by
    simp only [g, Fintype.sum_prod_type]
  rw [hL, ← hR]


/-! ## A diagonal-entry lower bound for the trace norm -/

/-- For a matrix whose diagonal entries are real numbers `d i`, the sum of
absolute diagonal entries is at most the trace norm. -/
theorem sum_abs_real_diag_le_traceNorm {α : Type u} [Fintype α] [DecidableEq α]
    (M : CMatrix α) (d : α → ℝ)
    (hdiag : ∀ i, M i i = ((d i : ℝ) : ℂ)) :
    ∑ i, |d i| ≤ traceNorm M := by
  classical
  let u : α → ℂ := fun i => if 0 ≤ d i then (1 : ℂ) else -1
  have hu_norm : ∀ i, u i * star (u i) = 1 := by
    intro i
    by_cases h : 0 ≤ d i <;> simp [u, h]
  have hUconj : Matrix.conjTranspose (Matrix.diagonal u) =
      Matrix.diagonal (fun i => star (u i)) := by
    ext i j
    by_cases hji : j = i
    · subst hji
      simp [Matrix.conjTranspose_apply]
    · have hij : i ≠ j := fun h => hji h.symm
      simp [Matrix.conjTranspose_apply, hji, hij]
  have hU : Matrix.diagonal u * Matrix.conjTranspose (Matrix.diagonal u) = 1 := by
    rw [hUconj, Matrix.diagonal_mul_diagonal]
    have hfun : (fun i => u i * star (u i)) = fun _ : α => (1 : ℂ) := funext hu_norm
    rw [hfun]
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  let U : Matrix.unitaryGroup α ℂ :=
    ⟨Matrix.diagonal u, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      exact hU⟩
  have hUmat : (U : CMatrix α) = Matrix.diagonal u := rfl
  have htrace : (M * (U : CMatrix α)).trace = ∑ i, ((d i : ℝ) : ℂ) * u i := by
    rw [hUmat]
    simp [Matrix.trace, Matrix.mul_diagonal, hdiag]
  have hval : (∑ i, ((d i : ℝ) : ℂ) * u i) =
      (((∑ i, |d i| : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 ≤ d i
    · have hd : |d i| = d i := abs_of_nonneg h
      rw [hd]
      simp [u, h]
    · have hd : |d i| = -d i := abs_of_neg (lt_of_not_ge h)
      rw [hd]
      simp [u, h]
  have habs : Complex.abs ((M * (U : CMatrix α)).trace) = ∑ i, |d i| := by
    rw [htrace, hval]
    have hsum : 0 ≤ ∑ i, |d i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    change ‖(((∑ i, |d i| : ℝ) : ℂ))‖ = ∑ i, |d i|
    rw [Complex.norm_def, Complex.normSq_ofReal, Real.sqrt_mul_self hsum]
  rw [← habs]
  exact traceNorm_variational_unitary_abs_trace_le M U

/-- The diagonal entries of the difference of two pure states are the real
differences of squared amplitudes. -/
theorem PureVector.state_sub_diag_eq_normSq_sub
    {α : Type u} [Fintype α] [DecidableEq α]
    (ψ φ : PureVector α) (z : α) :
    (ψ.state.matrix - φ.state.matrix) z z =
      (((Complex.normSq (ψ.amp z) - Complex.normSq (φ.amp z) : ℝ)) : ℂ) := by
  rw [Matrix.sub_apply, PureVector.state_matrix_apply, PureVector.state_matrix_apply]
  have hψ : ψ.amp z * star (ψ.amp z) = ((Complex.normSq (ψ.amp z) : ℝ) : ℂ) := by
    have h := Complex.mul_conj (z := ψ.amp z)
    simpa using h
  have hφ : φ.amp z * star (φ.amp z) = ((Complex.normSq (φ.amp z) : ℝ) : ℂ) := by
    have h := Complex.mul_conj (z := φ.amp z)
    simpa using h
  rw [hψ, hφ, ← Complex.ofReal_sub]

/-- The computational-basis outcome law of a pure state differs in `ℓ¹` from
that of a reference pure state by at most `2` times root-overlap (twice its
purified distance as pure states). -/
theorem measurementLaw_l1_le {ea : Type u} {eb : Type v} {X : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype X] [DecidableEq X]
    (ψ φ : PureVector (Prod (Prod ea X) (Prod eb X))) :
    ∑ x : X, ∑ y : X, |measurementLaw ψ x y - measurementLaw φ x y| ≤
      2 * Real.sqrt (1 - ψ.overlapSq φ) := by
  let d : Prod (Prod ea X) (Prod eb X) → ℝ := fun z =>
    Complex.normSq (ψ.amp z) - Complex.normSq (φ.amp z)
  have hpoint : ∀ x y, |measurementLaw ψ x y - measurementLaw φ x y| ≤
      ∑ a : ea, ∑ b : eb, |d ((a, x), (b, y))| := by
    intro x y
    have hdiff : measurementLaw ψ x y - measurementLaw φ x y =
        ∑ a : ea, ∑ b : eb, d ((a, x), (b, y)) := by
      unfold measurementLaw d
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
    rw [hdiff]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
  have hsum : (∑ x : X, ∑ y : X, |measurementLaw ψ x y - measurementLaw φ x y|) ≤
      ∑ z : Prod (Prod ea X) (Prod eb X), |d z| := by
    refine le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpoint x y) ?_
    let g : ea → X → eb → X → ℝ := fun a x b y => |d ((a, x), (b, y))|
    have hL : (∑ x : X, ∑ y : X, ∑ a : ea, ∑ b : eb, g a x b y) =
        ∑ a : ea, ∑ x : X, ∑ b : eb, ∑ y : X, g a x b y := by
      calc
        (∑ x : X, ∑ y : X, ∑ a : ea, ∑ b : eb, g a x b y)
            = ∑ x : X, ∑ a : ea, ∑ y : X, ∑ b : eb, g a x b y := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
        _ = ∑ a : ea, ∑ x : X, ∑ y : X, ∑ b : eb, g a x b y := by
              rw [Finset.sum_comm]
        _ = ∑ a : ea, ∑ x : X, ∑ b : eb, ∑ y : X, g a x b y := by
              refine Finset.sum_congr rfl fun a _ => ?_
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
    have hR : (∑ z : Prod (Prod ea X) (Prod eb X), |d z|) =
        ∑ a : ea, ∑ x : X, ∑ b : eb, ∑ y : X, g a x b y := by
      simp only [g, Fintype.sum_prod_type]
    rw [hL, ← hR]
  have htrace : (∑ z : Prod (Prod ea X) (Prod eb X), |d z|) ≤
      traceNorm (ψ.state.matrix - φ.state.matrix) := by
    refine sum_abs_real_diag_le_traceNorm (ψ.state.matrix - φ.state.matrix) d ?_
    intro z
    exact PureVector.state_sub_diag_eq_normSq_sub ψ φ z
  have hn := PureVector.normalizedTraceDistance_le_sqrt_one_sub_overlapSq ψ φ
  have htrace_eq : traceNorm (ψ.state.matrix - φ.state.matrix) =
      2 * ψ.state.normalizedTraceDistance φ.state := by
    rw [State.normalizedTraceDistance_eq_matrix, QIT.normalizedTraceDistance_eq]
    change traceNorm (ψ.state.matrix - φ.state.matrix) =
      2 * ((1 / 2 : ℝ) * traceNorm (ψ.state.matrix - φ.state.matrix))
    ring
  calc
    (∑ x : X, ∑ y : X, |measurementLaw ψ x y - measurementLaw φ x y|)
        ≤ ∑ z : Prod (Prod ea X) (Prod eb X), |d z| := hsum
    _ ≤ traceNorm (ψ.state.matrix - φ.state.matrix) := htrace
    _ = 2 * ψ.state.normalizedTraceDistance φ.state := htrace_eq
    _ ≤ 2 * Real.sqrt (1 - ψ.overlapSq φ) := by
          exact mul_le_mul_of_nonneg_left hn (by norm_num)

/-- The computational-basis measurement law of a product of an arbitrary pure
spectator state and a canonical maximally entangled pair is the uniform
diagonal law on `X × X`. -/
theorem measurementLaw_idealProduct {ea : Type u} {eb : Type v} {X : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype X] [DecidableEq X] [Nonempty X]
    (ρ : PureVector (Prod ea eb)) (x y : X) :
    measurementLaw ((ρ.prod (PureVector.maximallyEntangled (Equiv.refl X))).reindex
      (embezzlingTargetEquiv ea eb X X)) x y =
      if x = y then (1 : ℝ) / (Fintype.card X : ℝ) else 0 := by
  have hcard_pos : 0 < (Fintype.card X : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty X))
  have hnormME : ∀ u v : X,
      Complex.normSq ((PureVector.maximallyEntangled (Equiv.refl X)).amp (u, v)) =
        if u = v then (1 : ℝ) / (Fintype.card X : ℝ) else 0 := by
    intro u v
    rw [PureVector.maximallyEntangled_amp]
    by_cases huv : u = v
    · subst huv
      simp only [Equiv.refl_apply, ite_true]
      rw [show ((Real.sqrt (Fintype.card X : ℝ) : ℂ)⁻¹) =
          (((Real.sqrt (Fintype.card X : ℝ))⁻¹ : ℝ) : ℂ) by simp]
      rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt hcard_pos.le, one_div]
    · have huv' : ¬ (Equiv.refl X) u = v := by simpa using huv
      rw [ite_eq_right huv', ite_eq_right huv]
      simp
  have hamp : ∀ a b,
      ((ρ.prod (PureVector.maximallyEntangled (Equiv.refl X))).reindex
        (embezzlingTargetEquiv ea eb X X)).amp ((a, x), (b, y)) =
        ρ.amp (a, b) * (PureVector.maximallyEntangled (Equiv.refl X)).amp (x, y) := by
    intro a b
    simp [PureVector.reindex_amp, PureVector.prod_amp, embezzlingTargetEquiv]
  unfold measurementLaw
  simp_rw [hamp, Complex.normSq_mul, hnormME x y]
  have hsum : (∑ a : ea, ∑ b : eb,
      Complex.normSq (ρ.amp (a, b))) = 1 := by
    rw [← PureVector.sum_normSq_amp_eq_one ρ]
    simp [Fintype.sum_prod_type]
  calc
    (∑ a : ea, ∑ b : eb, Complex.normSq (ρ.amp (a, b)) *
        (if x = y then (1 : ℝ) / (Fintype.card X : ℝ) else 0))
        = (∑ a : ea, ∑ b : eb, Complex.normSq (ρ.amp (a, b))) *
            (if x = y then (1 : ℝ) / (Fintype.card X : ℝ) else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
    _ = if x = y then (1 : ℝ) / (Fintype.card X : ℝ) else 0 := by
          rw [hsum, one_mul]

/-! ## Decoding measured outcomes into shared permutations -/

/-- The uniform diagonal law on `X × X`. -/
def idealDiagonalLaw (X : Type w) [Fintype X] [DecidableEq X] (x y : X) : ℝ :=
  if x = y then (1 : ℝ) / (Fintype.card X : ℝ) else 0

theorem idealDiagonalLaw_nonneg (X : Type w) [Fintype X] [DecidableEq X] (x y : X) :
    0 ≤ idealDiagonalLaw X x y := by
  unfold idealDiagonalLaw
  split_ifs
  · positivity
  · exact le_rfl

theorem idealDiagonalLaw_sum (X : Type w) [Fintype X] [DecidableEq X] [Nonempty X] :
    ∑ x : X, ∑ y : X, idealDiagonalLaw X x y = 1 := by
  have hcard_pos : 0 < (Fintype.card X : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty X))
  have hinner : ∀ x : X, (∑ y : X, idealDiagonalLaw X x y) =
      (1 : ℝ) / (Fintype.card X : ℝ) := by
    intro x
    unfold idealDiagonalLaw
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl fun x _ => hinner x]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Push a classical joint law on `X × X` forward through a decoder to the
joint law on pairs of permutations used by `randomlyPermutedChannel`. -/
def decodedWeights {n : ℕ} (p : X → X → ℝ) (f : X → Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ :=
  fun q => ∑ x : X, ∑ y : X, if (f x, f y) = q then p x y else 0

omit [DecidableEq X] in
theorem decodedWeights_nonneg {n : ℕ} {p : X → X → ℝ}
    (hp : ∀ x y, 0 ≤ p x y) (f : X → Equiv.Perm (Fin n)) :
    ∀ q, 0 ≤ decodedWeights p f q := by
  intro q
  unfold decodedWeights
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact hp x y
    · exact le_rfl

omit [DecidableEq X] in
theorem decodedWeights_sum {n : ℕ} {p : X → X → ℝ}
    (hp : ∑ x : X, ∑ y : X, p x y = 1) (f : X → Equiv.Perm (Fin n)) :
    ∑ q, decodedWeights p f q = 1 := by
  unfold decodedWeights
  calc
    (∑ q, ∑ x : X, ∑ y : X, if (f x, f y) = q then p x y else 0)
        = ∑ x : X, ∑ q, ∑ y : X, if (f x, f y) = q then p x y else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ x : X, ∑ y : X, ∑ q, if (f x, f y) = q then p x y else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ x : X, ∑ y : X, p x y := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_ite_eq]
          simp
    _ = 1 := hp

-- Pushing a classical joint law forward through a decoder is an l1 contraction.
omit [DecidableEq X] in
theorem decodedWeights_l1_le {n : ℕ} (p r : X → X → ℝ)
    (f : X → Equiv.Perm (Fin n)) :
    ∑ q, |decodedWeights p f q - decodedWeights r f q| ≤
      ∑ x : X, ∑ y : X, |p x y - r x y| := by
  have hdiff : ∀ q, decodedWeights p f q - decodedWeights r f q =
      ∑ x : X, ∑ y : X, if (f x, f y) = q then (p x y - r x y) else 0 := by
    intro q
    unfold decodedWeights
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  let g : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → X → X → ℝ := fun q x y =>
    |if (f x, f y) = q then (p x y - r x y) else 0|
  have hstep : (∑ q, |decodedWeights p f q - decodedWeights r f q|) ≤
      ∑ q, ∑ x : X, ∑ y : X, g q x y := by
    refine Finset.sum_le_sum fun q _ => ?_
    rw [hdiff q]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) <|
      Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
  have hswap : (∑ q, ∑ x : X, ∑ y : X, g q x y) =
      ∑ x : X, ∑ y : X, ∑ q, g q x y := by
    calc
      (∑ q, ∑ x : X, ∑ y : X, g q x y)
          = ∑ x : X, ∑ q, ∑ y : X, g q x y := by rw [Finset.sum_comm]
      _ = ∑ x : X, ∑ y : X, ∑ q, g q x y := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
  have hfin : (∑ x : X, ∑ y : X, ∑ q, g q x y) =
      ∑ x : X, ∑ y : X, |p x y - r x y| := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [g]
    rw [Finset.sum_eq_single (f x, f y)]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [← hfin, ← hswap]
  exact hstep

/-- Decoded weights of the ideal diagonal uniform law on `X × X`. -/
def decodedDiagonalWeights (n : ℕ) (X : Type w) [Fintype X] [DecidableEq X]
    (f : X → Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ :=
  decodedWeights (idealDiagonalLaw X) f

theorem decodedDiagonalWeights_nonneg (n : ℕ) (X : Type w) [Fintype X] [DecidableEq X]
    (f : X → Equiv.Perm (Fin n)) :
    ∀ q, 0 ≤ decodedDiagonalWeights n X f q :=
  decodedWeights_nonneg (idealDiagonalLaw_nonneg X) f

theorem decodedDiagonalWeights_sum (n : ℕ) (X : Type w) [Fintype X] [DecidableEq X] [Nonempty X]
    (f : X → Equiv.Perm (Fin n)) :
    ∑ q, decodedDiagonalWeights n X f q = 1 :=
  decodedWeights_sum (idealDiagonalLaw_sum X) f

/-- For any fixed bit-length outcome type and decoder, the decoded ideal
diagonal law has `ℓ¹` defect at most `2` from the uniform diagonal permutation
law. -/
theorem decodedDiagonalWeights_defect_le_two (n : ℕ) (X : Type w) [Fintype X] [DecidableEq X]
    [Nonempty X] (f : X → Equiv.Perm (Fin n)) :
    ∑ q, |decodedDiagonalWeights n X f q - Channel.idealPermutationWeights n q| ≤ 2 := by
  have hterm : ∀ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      |decodedDiagonalWeights n X f q - Channel.idealPermutationWeights n q| ≤
        decodedDiagonalWeights n X f q + Channel.idealPermutationWeights n q := by
    intro q
    have hr : 0 ≤ decodedDiagonalWeights n X f q := decodedDiagonalWeights_nonneg n X f q
    have hi : 0 ≤ Channel.idealPermutationWeights n q :=
      Channel.idealPermutationWeights_nonneg n q
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩ <;> linarith
  refine (Finset.sum_le_sum fun q _ => hterm q).trans ?_
  rw [Finset.sum_add_distrib, decodedDiagonalWeights_sum n X f,
    Channel.idealPermutationWeights_sum n]
  norm_num

/-- Decoding the measurement law of an actual pure resource state and comparing
with the ideal uniform diagonal permutation law.  The defect is bounded by
twice the root-overlap (i.e. twice the purified distance) of the actual state
from the ideal product state, plus the sampling defect of the decoder's ideal
pushforward. -/
theorem decodedMeasurementWeights_defect_le
    {n : ℕ} [Nonempty X]
    (ψ : PureVector (Prod (Prod ea X) (Prod eb X)))
    (ρ : PureVector (Prod ea eb))
    (f : X → Equiv.Perm (Fin n)) :
    ∑ q, |decodedWeights (measurementLaw ψ) f q -
        Channel.idealPermutationWeights n q| ≤
      2 * Real.sqrt (1 - ψ.overlapSq
        ((ρ.prod (PureVector.maximallyEntangled (Equiv.refl X))).reindex
          (embezzlingTargetEquiv ea eb X X))) + 2 := by
  let φ : PureVector (Prod (Prod ea X) (Prod eb X)) :=
    (ρ.prod (PureVector.maximallyEntangled (Equiv.refl X))).reindex
      (embezzlingTargetEquiv ea eb X X)
  have hφlaw : measurementLaw φ = idealDiagonalLaw X := by
    funext x y
    rw [show φ = (ρ.prod (PureVector.maximallyEntangled (Equiv.refl X))).reindex
      (embezzlingTargetEquiv ea eb X X) from rfl]
    exact (measurementLaw_idealProduct ρ x y).trans (by rfl)
  let A := decodedWeights (measurementLaw ψ) f
  let B := decodedWeights (measurementLaw φ) f
  let I := Channel.idealPermutationWeights n
  have hB : B = decodedDiagonalWeights n X f := by
    unfold B decodedDiagonalWeights
    rw [hφlaw]
  have htri : ∀ q, |A q - I q| ≤ |A q - B q| + |B q - I q| := by
    intro q
    have h := abs_add_le (A q - B q) (B q - I q)
    have heq : (A q - B q) + (B q - I q) = A q - I q := by ring
    rwa [heq] at h
  calc
    (∑ q, |A q - I q|)
        ≤ ∑ q, (|A q - B q| + |B q - I q|) := Finset.sum_le_sum fun q _ => htri q
    _ = (∑ q, |A q - B q|) + ∑ q, |B q - I q| := Finset.sum_add_distrib
    _ ≤ (∑ x : X, ∑ y : X, |measurementLaw ψ x y - measurementLaw φ x y|) +
          ∑ q, |decodedDiagonalWeights n X f q - I q| := by
          refine add_le_add ?_ ?_
          · exact decodedWeights_l1_le (measurementLaw ψ) (measurementLaw φ) f
          · rw [hB]
    _ ≤ 2 * Real.sqrt (1 - ψ.overlapSq φ) + 2 := by
          refine add_le_add ?_ (decodedDiagonalWeights_defect_le_two n X f)
          exact measurementLaw_l1_le ψ φ

/-- Decoder-defect form: if the decoder's ideal pushforward is within `δ` of
the uniform diagonal permutation law, then the measurement-generated law is
within `2` times the resource purified distance plus `δ`. -/
theorem decodedMeasurementWeights_defect_le_of_decoder_defect
    {n : ℕ} [Nonempty X]
    (ψ : PureVector (Prod (Prod ea X) (Prod eb X)))
    (ρ : PureVector (Prod ea eb))
    (f : X → Equiv.Perm (Fin n)) {δ : ℝ}
    (hδ : ∑ q, |decodedDiagonalWeights n X f q -
        Channel.idealPermutationWeights n q| ≤ δ) :
    ∑ q, |decodedWeights (measurementLaw ψ) f q -
        Channel.idealPermutationWeights n q| ≤
      2 * Real.sqrt (1 - ψ.overlapSq
        ((ρ.prod (PureVector.maximallyEntangled (Equiv.refl X))).reindex
          (embezzlingTargetEquiv ea eb X X))) + δ := by
  let φ : PureVector (Prod (Prod ea X) (Prod eb X)) :=
    (ρ.prod (PureVector.maximallyEntangled (Equiv.refl X))).reindex
      (embezzlingTargetEquiv ea eb X X)
  have hφlaw : measurementLaw φ = idealDiagonalLaw X := by
    funext x y
    rw [show φ = (ρ.prod (PureVector.maximallyEntangled (Equiv.refl X))).reindex
      (embezzlingTargetEquiv ea eb X X) from rfl]
    exact (measurementLaw_idealProduct ρ x y).trans (by rfl)
  let A := decodedWeights (measurementLaw ψ) f
  let B := decodedWeights (measurementLaw φ) f
  let I := Channel.idealPermutationWeights n
  have hB : B = decodedDiagonalWeights n X f := by
    unfold B decodedDiagonalWeights
    rw [hφlaw]
  have htri : ∀ q, |A q - I q| ≤ |A q - B q| + |B q - I q| := by
    intro q
    have h := abs_add_le (A q - B q) (B q - I q)
    have heq : (A q - B q) + (B q - I q) = A q - I q := by ring
    rwa [heq] at h
  calc
    (∑ q, |A q - I q|)
        ≤ ∑ q, (|A q - B q| + |B q - I q|) := Finset.sum_le_sum fun q _ => htri q
    _ = (∑ q, |A q - B q|) + ∑ q, |B q - I q| := Finset.sum_add_distrib
    _ ≤ (∑ x : X, ∑ y : X, |measurementLaw ψ x y - measurementLaw φ x y|) + δ := by
          refine add_le_add ?_ ?_
          · exact decodedWeights_l1_le (measurementLaw ψ) (measurementLaw φ) f
          · rw [hB]; exact hδ
    _ ≤ 2 * Real.sqrt (1 - ψ.overlapSq φ) + δ := by
          refine add_le_add ?_ (le_refl δ)
          exact measurementLaw_l1_le ψ φ

/-- Composing the measurement-generated shared-randomness law with the
symmetrized simulator interface of `Symmetrization.lean`: the full diamond
error is the post-selection polynomial times the original reference error,
plus the shared-randomness defect `2 * purifiedDistance + 2`. -/
theorem diamondNorm_tensorPower_decodedMeasurement_le
    {a : Type x} {b : Type y} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] {n : ℕ}
    (E : Channel a b) (P : Channel (TensorPower a n) (TensorPower b n))
    [Nonempty X]
    (ψ : PureVector (Prod (Prod ea X) (Prod eb X)))
    (ρ : PureVector (Prod ea eb))
    (f : X → Equiv.Perm (Fin n)) :
    (E.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P
          (decodedWeights (measurementLaw ψ) f)
          (decodedWeights_nonneg (measurementLaw_nonneg ψ) f)
          (decodedWeights_sum (measurementLaw_sum ψ) f)) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference (E.tensorPower n) P).kron
          (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) +
        (2 * Real.sqrt (1 - ψ.overlapSq
          ((ρ.prod (PureVector.maximallyEntangled (Equiv.refl X))).reindex
            (embezzlingTargetEquiv ea eb X X))) + 2) := by
  refine (Channel.diamondNorm_tensorPower_randomlyPermutedChannel_le n E P
    (decodedWeights (measurementLaw ψ) f)
    (decodedWeights_nonneg (measurementLaw_nonneg ψ) f)
    (decodedWeights_sum (measurementLaw_sum ψ) f)).trans ?_
  exact add_le_add (le_refl _) (decodedMeasurementWeights_defect_le ψ ρ f)

/-- Same composition with an isolated decoder sampling defect `δ`. -/
theorem diamondNorm_tensorPower_decodedMeasurement_le_of_decoder_defect
    {a : Type x} {b : Type y} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] {n : ℕ}
    (E : Channel a b) (P : Channel (TensorPower a n) (TensorPower b n))
    [Nonempty X]
    (ψ : PureVector (Prod (Prod ea X) (Prod eb X)))
    (ρ : PureVector (Prod ea eb))
    (f : X → Equiv.Perm (Fin n)) {δ : ℝ}
    (hδ : ∑ q, |decodedDiagonalWeights n X f q -
        Channel.idealPermutationWeights n q| ≤ δ) :
    (E.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P
          (decodedWeights (measurementLaw ψ) f)
          (decodedWeights_nonneg (measurementLaw_nonneg ψ) f)
          (decodedWeights_sum (measurementLaw_sum ψ) f)) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference (E.tensorPower n) P).kron
          (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) +
        (2 * Real.sqrt (1 - ψ.overlapSq
          ((ρ.prod (PureVector.maximallyEntangled (Equiv.refl X))).reindex
            (embezzlingTargetEquiv ea eb X X))) + δ) := by
  refine (Channel.diamondNorm_tensorPower_randomlyPermutedChannel_le n E P
    (decodedWeights (measurementLaw ψ) f)
    (decodedWeights_nonneg (measurementLaw_nonneg ψ) f)
    (decodedWeights_sum (measurementLaw_sum ψ) f)).trans ?_
  exact add_le_add (le_refl _)
    (decodedMeasurementWeights_defect_le_of_decoder_defect ψ ρ f hδ)

/-- Explicit `ℓ¹` deviation of the measured computational-basis law from the
ideal diagonal uniform law, in terms of the purified distance between the
actual pure state and the ideal product-plus-maximally-entangled state. -/
theorem measurementLaw_idealDiagonal_l1_le [Nonempty X]
    (ψ : PureVector (Prod (Prod ea X) (Prod eb X)))
    (ρ : PureVector (Prod ea eb)) :
    ∑ x : X, ∑ y : X, |measurementLaw ψ x y - idealDiagonalLaw X x y| ≤
      2 * Real.sqrt (1 - ψ.overlapSq
        ((ρ.prod (PureVector.maximallyEntangled (Equiv.refl X))).reindex
          (embezzlingTargetEquiv ea eb X X))) := by
  let φ : PureVector (Prod (Prod ea X) (Prod eb X)) :=
    (ρ.prod (PureVector.maximallyEntangled (Equiv.refl X))).reindex
      (embezzlingTargetEquiv ea eb X X)
  have hid : measurementLaw φ = idealDiagonalLaw X := by
    funext x y
    exact (measurementLaw_idealProduct ρ x y).trans (by rfl)
  calc
    (∑ x : X, ∑ y : X, |measurementLaw ψ x y - idealDiagonalLaw X x y|)
        = ∑ x : X, ∑ y : X, |measurementLaw ψ x y - measurementLaw φ x y| := by
          rw [hid]
    _ ≤ 2 * Real.sqrt (1 - ψ.overlapSq φ) := measurementLaw_l1_le ψ φ
end

noncomputable section


/-- The purified-distance error between the repeated-extraction state and the
ideal product-plus-maximally-entangled state on the augmented resource
registers is at most `B times accuracy`. -/
theorem embezzledResourceActual_purifiedDistance_idealProduct_le
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (B : ℕ)
    [Nonempty (TensorPower pa B)] :
    Real.sqrt (1 - (embezzledResourceActual R B).overlapSq
      ((R.state.prod
        (PureVector.maximallyEntangled (Equiv.refl (TensorPower pa B)))).reindex
          (embezzlingTargetEquiv ea eb (TensorPower pa B) (TensorPower pa B)))) ≤
      (B : ℝ) * R.accuracy := by
  have hid : ((R.state.prod
        (PureVector.maximallyEntangled (Equiv.refl (TensorPower pa B)))).reindex
          (embezzlingTargetEquiv ea eb (TensorPower pa B) (TensorPower pa B))) =
      embezzledResourceTarget R B := by
    unfold embezzledResourceTarget
    exact (tensorPowerTargetVector_reindex_eq R B).symm
  rw [hid]
  have hpure : Real.sqrt (1 - (embezzledResourceActual R B).overlapSq
      (embezzledResourceTarget R B)) =
      (embezzledResourceActual R B).state.toSubnormalized.purifiedDistance
        (embezzledResourceTarget R B).state.toSubnormalized :=
    (PureVector.toSub_purifiedDistance_eq _ _).symm
  rw [hpure]
  unfold embezzledResourceActual embezzledResourceTarget
  rw [PureVector.toSub_purifiedDistance_reindex]
  exact R.extraction_purifiedDistance_le_mul B

/-- The measurement-generated shared-randomness law from `B` embezzled ebits,
after decoding by `f`, is within `2 B accuracy + 2` in `ℓ¹` defect of the ideal
uniform diagonal permutation law. -/
theorem embezzled_sharedRandomness_defect_le
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (B : ℕ)
    [Nonempty (TensorPower pa B)]
    (n : ℕ) (f : TensorPower pa B → Equiv.Perm (Fin n)) :
    ∑ q, |decodedWeights (measurementLaw (embezzledResourceActual R B)) f q -
        Channel.idealPermutationWeights n q| ≤
      2 * ((B : ℝ) * R.accuracy) + 2 := by
  have hmain := decodedMeasurementWeights_defect_le (n := n)
    (ψ := embezzledResourceActual R B) (ρ := R.state) (f := f)
  have hdist := embezzledResourceActual_purifiedDistance_idealProduct_le R B
  have hmul : 2 * Real.sqrt (1 - (embezzledResourceActual R B).overlapSq
      ((R.state.prod
        (PureVector.maximallyEntangled (Equiv.refl (TensorPower pa B)))).reindex
          (embezzlingTargetEquiv ea eb (TensorPower pa B) (TensorPower pa B)))) ≤
      2 * ((B : ℝ) * R.accuracy) :=
    mul_le_mul_of_nonneg_left hdist (by norm_num)
  linarith

/-- With an isolated decoder sampling defect `δ`, the measurement-generated
shared-randomness law from `B` embezzled ebits has `ℓ¹` defect at most
`2 B accuracy + δ`. -/
theorem embezzled_sharedRandomness_defect_le_of_decoder_defect
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (B : ℕ)
    [Nonempty (TensorPower pa B)]
    (n : ℕ) (f : TensorPower pa B → Equiv.Perm (Fin n)) {δ : ℝ}
    (hδ : ∑ q, |decodedDiagonalWeights n (TensorPower pa B) f q -
        Channel.idealPermutationWeights n q| ≤ δ) :
    ∑ q, |decodedWeights (measurementLaw (embezzledResourceActual R B)) f q -
        Channel.idealPermutationWeights n q| ≤
      2 * ((B : ℝ) * R.accuracy) + δ := by
  have hmain := decodedMeasurementWeights_defect_le_of_decoder_defect (n := n)
    (ψ := embezzledResourceActual R B) (ρ := R.state) (f := f) hδ
  have hdist := embezzledResourceActual_purifiedDistance_idealProduct_le R B
  have hmul : 2 * Real.sqrt (1 - (embezzledResourceActual R B).overlapSq
      ((R.state.prod
        (PureVector.maximallyEntangled (Equiv.refl (TensorPower pa B)))).reindex
          (embezzlingTargetEquiv ea eb (TensorPower pa B) (TensorPower pa B)))) ≤
      2 * ((B : ℝ) * R.accuracy) :=
    mul_le_mul_of_nonneg_left hdist (by norm_num)
  linarith

/-- Composing the embezzling-generated shared-randomness law with the
Symmetrization interface: the full diamond error of the tensor-power target is
controlled by the post-selection polynomial times the original reference error
plus the shared-randomness defect `2 B accuracy + 2`. -/
theorem embezzled_sharedRandomness_diamondNorm_le
    {a : Type y} {b : Type z} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b]
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (B n : ℕ)
    [Nonempty (TensorPower pa B)]
    (E : Channel a b) (P : Channel (TensorPower a n) (TensorPower b n))
    (f : TensorPower pa B → Equiv.Perm (Fin n)) :
    (E.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P
          (decodedWeights (measurementLaw (embezzledResourceActual R B)) f)
          (decodedWeights_nonneg (measurementLaw_nonneg _) f)
          (decodedWeights_sum (measurementLaw_sum _) f)) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference (E.tensorPower n) P).kron
          (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) +
        (2 * ((B : ℝ) * R.accuracy) + 2) := by
  have hbound := diamondNorm_tensorPower_decodedMeasurement_le
    (ea := ea) (eb := eb) (X := TensorPower pa B)
    (a := a) (b := b) (n := n) E P
    (embezzledResourceActual R B) R.state f
  have hdist := embezzledResourceActual_purifiedDistance_idealProduct_le R B
  have hmul : 2 * Real.sqrt (1 - (embezzledResourceActual R B).overlapSq
      ((R.state.prod
        (PureVector.maximallyEntangled (Equiv.refl (TensorPower pa B)))).reindex
          (embezzlingTargetEquiv ea eb (TensorPower pa B) (TensorPower pa B)))) ≤
      2 * ((B : ℝ) * R.accuracy) :=
    mul_le_mul_of_nonneg_left hdist (by norm_num)
  linarith


/-- The operational measurement-generated shared-randomness law produced from
`B` embezzled ebits and decoded by `f`. -/
def embezzledSharedRandomnessWeights
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (B n : ℕ)
    [Nonempty (TensorPower pa B)]
    (f : TensorPower pa B → Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ :=
  decodedWeights (measurementLaw (embezzledResourceActual R B)) f

theorem embezzledSharedRandomnessWeights_nonneg
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (B n : ℕ)
    [Nonempty (TensorPower pa B)]
    (f : TensorPower pa B → Equiv.Perm (Fin n)) :
    ∀ q, 0 ≤ embezzledSharedRandomnessWeights R B n f q :=
  decodedWeights_nonneg (measurementLaw_nonneg (embezzledResourceActual R B)) f

theorem embezzledSharedRandomnessWeights_sum
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (B n : ℕ)
    [Nonempty (TensorPower pa B)]
    (f : TensorPower pa B → Equiv.Perm (Fin n)) :
    ∑ q, embezzledSharedRandomnessWeights R B n f q = 1 :=
  decodedWeights_sum (measurementLaw_sum (embezzledResourceActual R B)) f

theorem embezzled_sharedRandomness_diamondNorm_le_of_decoder_defect
    {a : Type y} {b : Type z} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b]
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (B n : ℕ)
    [Nonempty (TensorPower pa B)]
    (E : Channel a b) (P : Channel (TensorPower a n) (TensorPower b n))
    (f : TensorPower pa B → Equiv.Perm (Fin n)) {δ : ℝ}
    (hδ : ∑ q, |decodedDiagonalWeights n (TensorPower pa B) f q -
        Channel.idealPermutationWeights n q| ≤ δ) :
    (E.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P
          (embezzledSharedRandomnessWeights R B n f)
          (embezzledSharedRandomnessWeights_nonneg R B n f)
          (embezzledSharedRandomnessWeights_sum R B n f)) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference (E.tensorPower n) P).kron
          (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) +
        (2 * ((B : ℝ) * R.accuracy) + δ) := by
  have hbound := diamondNorm_tensorPower_decodedMeasurement_le_of_decoder_defect
    (ea := ea) (eb := eb) (X := TensorPower pa B)
    (a := a) (b := b) (n := n) E P
    (embezzledResourceActual R B) R.state f hδ
  have hdist := embezzledResourceActual_purifiedDistance_idealProduct_le R B
  have hmul : 2 * Real.sqrt (1 - (embezzledResourceActual R B).overlapSq
      ((R.state.prod
        (PureVector.maximallyEntangled (Equiv.refl (TensorPower pa B)))).reindex
          (embezzlingTargetEquiv ea eb (TensorPower pa B) (TensorPower pa B)))) ≤
      2 * ((B : ℝ) * R.accuracy) :=
    mul_le_mul_of_nonneg_left hdist (by norm_num)
  dsimp only [embezzledSharedRandomnessWeights]
  linarith

/-- The repeated-extraction register has `2^B` elements, so shared outcomes
can be regarded directly as `B`-bit strings. -/
def embezzledBitStringEquiv
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (B : ℕ) :
    TensorPower pa B ≃ Fin (2 ^ B) :=
  (Fintype.equivFin (TensorPower pa B)).trans
    (Equiv.cast (congrArg Fin (R.tensorPowerRegister_card B)))

/-- Decoder on explicit `B`-bit strings composed with the measurement-generated
embezzled shared-randomness law. -/
theorem embezzled_sharedRandomness_bitString_diamondNorm_le
    {a : Type y} {b : Type z} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b]
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (B n : ℕ)
    [Nonempty (TensorPower pa B)]
    (E : Channel a b) (P : Channel (TensorPower a n) (TensorPower b n))
    (f : Fin (2 ^ B) → Equiv.Perm (Fin n)) :
    (E.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P
          (decodedWeights (measurementLaw (embezzledResourceActual R B))
            (fun x => f (embezzledBitStringEquiv R B x)))
          (decodedWeights_nonneg (measurementLaw_nonneg _) _)
          (decodedWeights_sum (measurementLaw_sum _) _)) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference (E.tensorPower n) P).kron
          (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) +
        (2 * ((B : ℝ) * R.accuracy) + 2) := by
  exact embezzled_sharedRandomness_diamondNorm_le (a := a) (b := b)
    (ea := ea) (eb := eb) (pa := pa) (pb := pb)
    R B n E P (fun x => f (embezzledBitStringEquiv R B x))
end

noncomputable section

/-- Joint shared-randomness law generated by `B` shared uniform random bits
observed identically by both parties and decoded by `f` to permutations.
The resulting pair of permutations is `(f x, f x)`. -/
def sharedBitsWeights {n : ℕ} (B : ℕ) (f : Fin (2 ^ B) → Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ :=
  fun q => ∑ x : Fin (2 ^ B),
    if (f x, f x) = q then (1 : ℝ) / (2 ^ B : ℝ) else 0

theorem sharedBitsWeights_nonneg {n : ℕ} (B : ℕ)
    (f : Fin (2 ^ B) → Equiv.Perm (Fin n)) :
    ∀ q, 0 ≤ sharedBitsWeights B f q := by
  intro q
  unfold sharedBitsWeights
  exact Finset.sum_nonneg fun x _ => by
    split_ifs
    · positivity
    · exact le_refl 0

theorem sharedBitsWeights_sum {n : ℕ} (B : ℕ)
    (f : Fin (2 ^ B) → Equiv.Perm (Fin n)) :
    ∑ q, sharedBitsWeights B f q = 1 := by
  unfold sharedBitsWeights
  rw [Finset.sum_comm]
  have hx : ∀ x : Fin (2 ^ B),
      (∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        if (f x, f x) = q then (1 : ℝ) / (2 ^ B : ℝ) else 0) =
        1 / (2 ^ B : ℝ) := by
    intro x
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl fun x _ => hx x]
  simp [Fintype.card_fin]

theorem sharedBitsWeights_offDiagonal {n : ℕ} (B : ℕ)
    (f : Fin (2 ^ B) → Equiv.Perm (Fin n))
    {σ τ : Equiv.Perm (Fin n)} (h : σ ≠ τ) :
    sharedBitsWeights B f (σ, τ) = 0 := by
  unfold sharedBitsWeights
  refine Finset.sum_eq_zero fun x _ => ?_
  have hne : (f x, f x) ≠ (σ, τ) := by
    intro heq
    exact h ((congrArg Prod.fst heq).symm.trans (congrArg Prod.snd heq))
  simp [hne]

/-- The `ℓ¹` defect of the bit-generated shared-randomness law from the ideal
uniform diagonal law is at most `2` for any decoder and any bit budget. -/
theorem sharedBitsWeights_defect_le_two {n : ℕ} (B : ℕ)
    (f : Fin (2 ^ B) → Equiv.Perm (Fin n)) :
    ∑ q, |sharedBitsWeights B f q - Channel.idealPermutationWeights n q| ≤ 2 := by
  have hterm : ∀ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      |sharedBitsWeights B f q - Channel.idealPermutationWeights n q| ≤
        sharedBitsWeights B f q + Channel.idealPermutationWeights n q := by
    intro q
    have hr : 0 ≤ sharedBitsWeights B f q := sharedBitsWeights_nonneg B f q
    have hi : 0 ≤ Channel.idealPermutationWeights n q :=
      Channel.idealPermutationWeights_nonneg n q
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩ <;> linarith
  refine (Finset.sum_le_sum fun q _ => hterm q).trans ?_
  rw [Finset.sum_add_distrib, sharedBitsWeights_sum B f,
    Channel.idealPermutationWeights_sum n]
  norm_num

/-- Passing a bit-generated shared-randomness law into the symmetrized-simulator
interface of `Symmetrization.lean`: the full diamond error of the tensor-power
target is controlled by the polynomial post-selection factor, the original
reference error, and a defect of at most `2`. -/
theorem diamondNorm_tensorPower_sharedBits_le {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    (n B : ℕ) (E : Channel a b)
    (P : Channel (TensorPower a n) (TensorPower b n))
    (f : Fin (2 ^ B) → Equiv.Perm (Fin n)) :
    (E.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P (sharedBitsWeights B f)
          (sharedBitsWeights_nonneg B f) (sharedBitsWeights_sum B f)) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference (E.tensorPower n) P).kron
          (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) + 2 := by
  calc
    (E.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P (sharedBitsWeights B f)
          (sharedBitsWeights_nonneg B f) (sharedBitsWeights_sum B f)) ≤
        ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
          traceNorm ((MatrixMap.channelDifference (E.tensorPower n) P).kron
            (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
            (ckrPostSelectionPurifiedReferenceState n).matrix) +
          ∑ q, |sharedBitsWeights B f q - Channel.idealPermutationWeights n q| :=
      Channel.diamondNorm_tensorPower_randomlyPermutedChannel_le n E P
        (sharedBitsWeights B f) (sharedBitsWeights_nonneg B f)
        (sharedBitsWeights_sum B f)
    _ ≤ ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
          traceNorm ((MatrixMap.channelDifference (E.tensorPower n) P).kron
            (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
            (ckrPostSelectionPurifiedReferenceState n).matrix) + 2 :=
      add_le_add (le_refl _) (sharedBitsWeights_defect_le_two B f)


/-- With a fixed finite number of shared uniform bits, no decoder can make the
joint shared-randomness law exactly the ideal uniform diagonal law for three
tensor factors: `6 = |S_3|` is not a power of two.  This is the sampling gap
left by `sharedRandomnessEbitBudget n = ceil(log2 n!)`: the code is only an
encoding of permutations into bit strings, not a uniform sampler. -/
theorem no_exact_uniform_sharedBits_n3 (B : ℕ)
    (f : Fin (2 ^ B) → Equiv.Perm (Fin 3)) :
    sharedBitsWeights B f ≠ Channel.idealPermutationWeights 3 := by
  intro h
  let σ0 : Equiv.Perm (Fin 3) := 1
  have hqq := congrFun h (σ0, σ0)
  have hL : sharedBitsWeights B f (σ0, σ0) =
      ((Finset.univ.filter (fun x : Fin (2 ^ B) => f x = σ0)).card : ℝ) /
        (2 ^ B : ℝ) := by
    unfold sharedBitsWeights
    simp only [Prod.mk.injEq, and_self]
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hR : Channel.idealPermutationWeights 3 (σ0, σ0) = 1 / 6 := by
    unfold Channel.idealPermutationWeights Channel.uniformPermutationWeights
    simp only [ite_true, mul_one]
    have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Fintype.card_perm]
      norm_num
    rw [hcard]
    norm_num
  rw [hL, hR] at hqq
  let k : ℕ := (Finset.univ.filter (fun x : Fin (2 ^ B) => f x = σ0)).card
  have hkk : (k : ℝ) / (2 ^ B : ℝ) = 1 / 6 := hqq
  have hS : ((2 ^ B : ℕ) : ℝ) ≠ 0 := by positivity
  have hkreal : (k : ℝ) * 6 = ((2 ^ B : ℕ) : ℝ) := by
    field_simp [hS] at hkk
    simpa using hkk
  have hknat : k * 6 = 2 ^ B := by
    exact_mod_cast hkreal
  have h3 : (3 : ℕ) ∣ 2 ^ B := by
    refine ⟨2 * k, ?_⟩
    rw [← hknat]
    ring
  have h32 : (3 : ℕ) ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3
  norm_num at h32

end


/-! ## Closing the shared-randomness sampling defect with extra bits -/

noncomputable section

/-- For every `n ≥ 3` and every fixed number `B` of shared uniform bits, no
decoder `Fin (2 ^ B) → Equiv.Perm (Fin n)` produces the ideal uniform diagonal
permutation law.  The obstruction is that `3 ∣ n!` for `n ≥ 3`, while
`3 ∤ 2 ^ B`.  This is the sampling gap left by any power-of-two bit budget such
as `sharedRandomnessEbitBudget n = ceil(log₂ n!)`. -/
theorem no_exact_uniform_sharedBits_of_three_le (n B : ℕ) (hn : 3 ≤ n)
    (f : Fin (2 ^ B) → Equiv.Perm (Fin n)) :
    sharedBitsWeights B f ≠ Channel.idealPermutationWeights n := by
  intro h
  let σ0 : Equiv.Perm (Fin n) := 1
  have hqq := congrFun h (σ0, σ0)
  let k : ℕ := (Finset.univ.filter (fun x : Fin (2 ^ B) => f x = σ0)).card
  have hL : sharedBitsWeights B f (σ0, σ0) = (k : ℝ) / ((2 : ℕ) ^ B : ℝ) := by
    unfold sharedBitsWeights
    simp only [Prod.mk.injEq, and_self]
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hR : Channel.idealPermutationWeights n (σ0, σ0) =
      1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    unfold Channel.idealPermutationWeights Channel.uniformPermutationWeights
    simp
  rw [hL, hR] at hqq
  have hN : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(1 : Equiv.Perm (Fin n))⟩)
  have hX : (0 : ℝ) < ((2 : ℕ) ^ B : ℝ) := by positivity
  have hkreal : (k : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      ((2 : ℕ) ^ B : ℝ) := by
    rw [div_eq_div_iff hX.ne' hN.ne'] at hqq
    simpa using hqq
  have hknat : k * Fintype.card (Equiv.Perm (Fin n)) = 2 ^ B := by
    exact_mod_cast hkreal
  have h3N : (3 : ℕ) ∣ Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.dvd_factorial (by norm_num) hn
  have h3 : (3 : ℕ) ∣ 2 ^ B := by
    have hdiv : (3 : ℕ) ∣ k * Fintype.card (Equiv.Perm (Fin n)) :=
      dvd_mul_of_dvd_right h3N k
    rwa [hknat] at hdiv
  have h32 : (3 : ℕ) ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3
  norm_num at h32

/-- Specific corollary for the permutation-indexing bit budget
`sharedRandomnessEbitBudget n = ceil(log₂ n!)`. -/
theorem no_exact_uniform_sharedRandomnessEbitBudget (n : ℕ) (hn : 3 ≤ n)
    (f : Fin (2 ^ sharedRandomnessEbitBudget n) → Equiv.Perm (Fin n)) :
    sharedBitsWeights (sharedRandomnessEbitBudget n) f ≠
      Channel.idealPermutationWeights n :=
  no_exact_uniform_sharedBits_of_three_le n _ hn f

/-- Every real number is below some natural power of two. -/
theorem exists_lt_two_pow (y : ℝ) : ∃ k : ℕ, y < (2 : ℝ) ^ k := by
  let n := Nat.ceil y + 1
  have hyceil : y ≤ (Nat.ceil y : ℝ) := Nat.le_ceil y
  have hyn : y < (n : ℝ) := by
    dsimp [n]
    push_cast
    linarith
  have hnpos : 0 < n := by dsimp [n]; positivity
  have hle := le_two_pow_ceil_log2 n hnpos
  refine ⟨Nat.ceil (log2 (n : ℝ)), ?_⟩
  have hcast : ((2 : ℕ) ^ Nat.ceil (log2 (n : ℝ)) : ℝ) =
      (2 : ℝ) ^ Nat.ceil (log2 (n : ℝ)) := by
    simp
  have hleR : (n : ℝ) ≤ ((2 : ℕ) ^ Nat.ceil (log2 (n : ℝ)) : ℝ) := by
    exact_mod_cast hle
  rw [hcast] at hleR
  linarith

/-- Reduction modulo `N` from `Fin (2 ^ M)` to `Fin N`. -/
def balancedIndexMap (N M : ℕ) (hN : 0 < N) : Fin (2 ^ M) → Fin N :=
  fun x => ⟨x.val % N, Nat.mod_lt _ hN⟩

/-- The fiber count formula for reduction modulo `N`: residue `j` occurs
`2^M / N` times, plus one when `j < 2^M % N`.  Hence all fiber sizes differ by
at most one. -/
theorem balancedIndexMap_fiber_card (N M j : ℕ) (hN : 0 < N) (hj : j < N) :
    ((Finset.univ : Finset (Fin (2 ^ M))).filter
        (fun x : Fin (2 ^ M) => x.val % N = j)).card =
      2 ^ M / N + if j < 2 ^ M % N then 1 else 0 := by
  classical
  let X := 2 ^ M
  let Q := X / N
  let R := X % N
  let c := if j < R then 1 else 0
  have hXeq : N * Q + R = X := Nat.div_add_mod X N
  let ψ : Fin (Q + c) → Fin X := fun q =>
    ⟨N * q.val + j, by
      have hq : q.val < Q + c := q.isLt
      by_cases hc : j < R
      · have hc1 : c = 1 := ite_eq_left hc
        have hqle : q.val ≤ Q := by omega
        have hstep : N * q.val ≤ N * Q := Nat.mul_le_mul_left N hqle
        calc N * q.val + j ≤ N * Q + j := Nat.add_le_add_right hstep j
          _ < N * Q + R := Nat.add_lt_add_left hc (N * Q)
          _ = X := hXeq
      · have hc0 : c = 0 := ite_eq_right hc
        have hqlt : q.val < Q := by omega
        have hqle : q.val + 1 ≤ Q := hqlt
        have hle : (q.val + 1) * N ≤ Q * N := Nat.mul_le_mul_right N hqle
        have h1 : N * q.val + j < N * q.val + N := Nat.add_lt_add_left hj (N * q.val)
        calc N * q.val + j < N * q.val + N := h1
          _ = (q.val + 1) * N := by rw [Nat.succ_mul]; ring
          _ ≤ Q * N := hle
          _ = N * Q := Nat.mul_comm Q N
          _ ≤ N * Q + R := Nat.le_add_right _ _
          _ = X := hXeq⟩
  have hS : (Finset.univ : Finset (Fin X)).filter (fun x : Fin X => x.val % N = j) =
      Finset.univ.image ψ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      let q := x.val / N
      have hqx : x.val = N * q + j := by
        have hdm := Nat.div_add_mod x.val N
        rw [hx] at hdm
        exact hdm.symm
      have hqlt : q < Q + c := by
        have hRlt : R < N := Nat.mod_lt _ hN
        have hxlt : x.val < X := x.isLt
        have hxltN : x.val < N * (Q + 1) := by
          calc x.val < X := hxlt
            _ = N * Q + R := hXeq.symm
            _ < N * Q + N := Nat.add_lt_add_left hRlt (N * Q)
            _ = N * (Q + 1) := by ring
        have hqsucc : q < Q + 1 := Nat.div_lt_of_lt_mul hxltN
        by_cases hc : j < R
        · have hc1 : c = 1 := ite_eq_left hc
          omega
        · have hqle : q ≤ Q := Nat.lt_succ_iff.mp hqsucc
          by_cases hqeq : q = Q
          · rw [hqeq] at hqx
            have hlt : N * Q + j < N * Q + R := by
              calc N * Q + j = x.val := hqx.symm
                _ < X := hxlt
                _ = N * Q + R := hXeq.symm
            exact absurd (Nat.lt_of_add_lt_add_left hlt) hc
          · have hc0 : c = 0 := ite_eq_right hc
            have hqltQ : q < Q := Nat.lt_of_le_of_ne hqle hqeq
            omega
      refine ⟨⟨q, hqlt⟩, ?_⟩
      apply Fin.ext
      simp only [ψ]
      exact hqx.symm
    · rintro ⟨q, rfl⟩
      simp only [ψ]
      rw [Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt hj
  have hψinj : Function.Injective ψ := by
    intro q1 q2 h
    apply Fin.ext
    have hval := congrArg Fin.val h
    simp only [ψ] at hval
    have hcancel : N * q1.val = N * q2.val := Nat.add_right_cancel hval
    exact Nat.eq_of_mul_eq_mul_left hN hcancel
  rw [hS, Finset.card_image_of_injective _ hψinj]
  simp [X, Q, R, c]

/-- Balanced shared-randomness decoder from `M` shared uniform bits to a
permutation of `n` tensor factors: reduce the `M`-bit string modulo the number
`n!` of permutations and enumerate.  It is defined for every `M`; when `M =
sharedRandomnessEbitBudget n + extra`, the extra bits drive the sampling defect
to zero. -/
def balancedPermutationDecoder (n M : ℕ) : Fin (2 ^ M) → Equiv.Perm (Fin n) :=
  fun x => (Fintype.equivFin (Equiv.Perm (Fin n))).symm
    (balancedIndexMap (Fintype.card (Equiv.Perm (Fin n))) M
      (Fintype.card_pos_iff.mpr ⟨(1 : Equiv.Perm (Fin n))⟩) x)

/-- Exact fiber count of the balanced permutation decoder. -/
theorem balancedPermutationDecoder_preimage_card (n M : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((Finset.univ : Finset (Fin (2 ^ M))).filter
        (fun x => balancedPermutationDecoder n M x = σ)).card =
      2 ^ M / Fintype.card (Equiv.Perm (Fin n)) +
        if ((Fintype.equivFin (Equiv.Perm (Fin n))) σ).val <
            2 ^ M % Fintype.card (Equiv.Perm (Fin n)) then 1 else 0 := by
  classical
  let N := Fintype.card (Equiv.Perm (Fin n))
  let e := Fintype.equivFin (Equiv.Perm (Fin n))
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨(1 : Equiv.Perm (Fin n))⟩
  have hfilter : (Finset.univ : Finset (Fin (2 ^ M))).filter
      (fun x => balancedPermutationDecoder n M x = σ) =
      (Finset.univ : Finset (Fin (2 ^ M))).filter
        (fun x => x.val % N = (e σ).val) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have h := congrArg e hx
      simp only [e, balancedPermutationDecoder, Equiv.apply_symm_apply] at h
      exact congrArg Fin.val h
    · intro hx
      change e.symm (balancedIndexMap N M hN x) = σ
      rw [← Equiv.symm_apply_apply e σ]
      apply congrArg e.symm
      apply Fin.ext
      simpa [balancedIndexMap] using hx
  rw [hfilter]
  exact balancedIndexMap_fiber_card N M (e σ).val hN (e σ).isLt

/-- The balanced decoder's preimage sizes differ by at most one. -/
theorem balancedPermutationDecoder_preimage_card_le_add_one (n M : ℕ)
    (σ τ : Equiv.Perm (Fin n)) :
    ((Finset.univ : Finset (Fin (2 ^ M))).filter
        (fun x => balancedPermutationDecoder n M x = σ)).card ≤
      ((Finset.univ : Finset (Fin (2 ^ M))).filter
        (fun x => balancedPermutationDecoder n M x = τ)).card + 1 := by
  rw [balancedPermutationDecoder_preimage_card n M σ,
    balancedPermutationDecoder_preimage_card n M τ]
  split_ifs <;> omega

/-- The shared-bits law at `(σ, τ)` in terms of fiber cardinalities. -/
theorem sharedBitsWeights_apply_eq_card (n M : ℕ)
    (f : Fin (2 ^ M) → Equiv.Perm (Fin n)) (σ τ : Equiv.Perm (Fin n)) :
    sharedBitsWeights M f (σ, τ) =
      if σ = τ then
        ((Finset.univ.filter (fun x : Fin (2 ^ M) => f x = σ)).card : ℝ) /
          ((2 : ℕ) ^ M : ℝ)
      else 0 := by
  classical
  unfold sharedBitsWeights
  by_cases h : σ = τ
  · subst h
    rw [ite_eq_left rfl]
    simp only [Prod.mk.injEq, and_self]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp [div_eq_mul_inv, mul_comm]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hx : (f x, f x) ≠ (σ, τ) := by
      intro hq
      have h1 : f x = σ := congrArg Prod.fst hq
      have h2 : f x = τ := congrArg Prod.snd hq
      exact h (h1.symm.trans h2)
    simp [hx]

/-- Explicit `ℓ¹` defect bound for the balanced decoder: at most `n! / 2^M`. -/
theorem balancedPermutationDecoder_l1_defect_le (n M : ℕ) :
    ∑ q, |sharedBitsWeights M (balancedPermutationDecoder n M) q -
        Channel.idealPermutationWeights n q| ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / ((2 : ℕ) ^ M : ℝ) := by
  classical
  let f := balancedPermutationDecoder n M
  let N := Fintype.card (Equiv.Perm (Fin n))
  let X := 2 ^ M
  let Q := X / N
  let R := X % N
  let b : Equiv.Perm (Fin n) → ℕ := fun σ =>
    if ((Fintype.equivFin (Equiv.Perm (Fin n))) σ).val < R then 1 else 0
  have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨(1 : Equiv.Perm (Fin n))⟩
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hb : ∀ σ : Equiv.Perm (Fin n), b σ = 0 ∨ b σ = 1 := by
    intro σ; unfold b; split_ifs <;> simp
  have hcard : ∀ σ : Equiv.Perm (Fin n),
      ((Finset.univ.filter (fun x : Fin X => f x = σ)).card : ℕ) = Q + b σ := by
    intro σ
    have h := balancedPermutationDecoder_preimage_card n M σ
    simpa [f, N, X, Q, R, b] using h
  have hdiag : ∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      |sharedBitsWeights M f q - Channel.idealPermutationWeights n q| =
    ∑ σ : Equiv.Perm (Fin n),
      |((Q + b σ : ℕ) : ℝ) / (X : ℝ) - 1 / (N : ℝ)| := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single σ]
    · have h1 := sharedBitsWeights_apply_eq_card n M f σ σ
      rw [ite_eq_left rfl] at h1
      have hideal : Channel.idealPermutationWeights n (σ, σ) = 1 / (N : ℝ) := by
        unfold Channel.idealPermutationWeights Channel.uniformPermutationWeights
        simp [N, one_div]
      rw [h1, hideal]
      have hc : ((Finset.univ.filter (fun x : Fin X => f x = σ)).card : ℝ) =
          ((Q + b σ : ℕ) : ℝ) := by
        exact_mod_cast hcard σ
      rw [hc]
      simp [X, one_div]
    · intro τ _ hτ
      have hne : σ ≠ τ := Ne.symm hτ
      rw [sharedBitsWeights_apply_eq_card, ite_eq_right hne]
      have hid : Channel.idealPermutationWeights n (σ, τ) = 0 := by
        unfold Channel.idealPermutationWeights
        rw [ite_eq_right hne, mul_zero]
      rw [hid, sub_zero, abs_zero]
    · intro hnot
      exact absurd (Finset.mem_univ σ) hnot
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      |((Q + b σ : ℕ) : ℝ) / (X : ℝ) - 1 / (N : ℝ)| ≤ 1 / (X : ℝ) := by
    intro σ
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hXpos
    have hXeqNat : N * Q + R = X := Nat.div_add_mod X N
    have hXeq : (X : ℝ) = (N : ℝ) * (Q : ℝ) + (R : ℝ) := by
      exact_mod_cast hXeqNat.symm
    have hRlt : (R : ℝ) < (N : ℝ) := by
      have := Nat.mod_lt X hNpos
      exact_mod_cast this
    have hRnonneg : (0 : ℝ) ≤ (R : ℝ) := by positivity
    have hcb : ((b σ : ℕ) : ℝ) = 0 ∨ ((b σ : ℕ) : ℝ) = 1 := by
      rcases hb σ with h0 | h1
      · left; rw [h0]; norm_num
      · right; rw [h1]; norm_num
    have hQb : ((Q + b σ : ℕ) : ℝ) = (Q : ℝ) + ((b σ : ℕ) : ℝ) := by
      push_cast
      ring
    have hnum : |(N : ℝ) * ((Q + b σ : ℕ) : ℝ) - (X : ℝ)| ≤ (N : ℝ) := by
      rw [hQb, hXeq]
      rcases hcb with h0 | h1
      · rw [h0, abs_le]
        constructor <;> nlinarith
      · rw [h1, abs_le]
        constructor <;> nlinarith
    have heq : ((Q + b σ : ℕ) : ℝ) / (X : ℝ) - 1 / (N : ℝ) =
        ((N : ℝ) * ((Q + b σ : ℕ) : ℝ) - (X : ℝ)) / ((N : ℝ) * (X : ℝ)) := by
      field_simp [hNposR.ne', hXposR.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hNposR hXposR)]
    rw [div_le_div_iff₀ (mul_pos hNposR hXposR) hXposR]
    calc |(N : ℝ) * ((Q + b σ : ℕ) : ℝ) - (X : ℝ)| * (X : ℝ)
        ≤ (N : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right hnum hXposR.le
      _ = 1 * ((N : ℝ) * (X : ℝ)) := by ring
  rw [hdiag]
  calc ∑ σ : Equiv.Perm (Fin n),
        |((Q + b σ : ℕ) : ℝ) / (X : ℝ) - 1 / (N : ℝ)|
      ≤ ∑ _σ : Equiv.Perm (Fin n), 1 / (X : ℝ) :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = (N : ℝ) * (1 / (X : ℝ)) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / ((2 : ℕ) ^ M : ℝ) := by
        rw [mul_one_div]
        simp [N, X]

/-- Total-variation form of the balanced-decoder sampling defect. -/
theorem balancedPermutationDecoder_tv_defect_le (n M : ℕ) :
    (∑ q, |sharedBitsWeights M (balancedPermutationDecoder n M) q -
        Channel.idealPermutationWeights n q|) / 2 ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / (2 * ((2 : ℕ) ^ M : ℝ)) := by
  have h := balancedPermutationDecoder_l1_defect_le n M
  have hXpos : (0 : ℝ) < ((2 : ℕ) ^ M : ℝ) := by positivity
  calc
    (∑ q, |sharedBitsWeights M (balancedPermutationDecoder n M) q -
        Channel.idealPermutationWeights n q|) / 2 ≤
        ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) / ((2 : ℕ) ^ M : ℝ)) / 2 :=
      div_le_div_of_nonneg_right h (by norm_num)
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / (2 * ((2 : ℕ) ^ M : ℝ)) := by
      rw [div_div]
      ring_nf

/-- Number of shared-randomness ebits: `ceil(log₂ n!)` bits to index a
permutation plus `extra` explicit additional bits. -/
def extraSharedRandomnessBitBudget (n extra : ℕ) : ℕ :=
  sharedRandomnessEbitBudget n + extra

/-- The sampling defect per extra bit is at most `2 ^ (-extra)`. -/
theorem card_div_two_pow_extraSharedRandomnessBitBudget_le (n extra : ℕ) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) /
        ((2 : ℕ) ^ extraSharedRandomnessBitBudget n extra : ℝ) ≤
      1 / ((2 : ℝ) ^ extra) := by
  have hNle_nat := perm_card_le_two_pow_sharedRandomnessEbitBudget n
  have hNle : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      ((2 : ℕ) ^ sharedRandomnessEbitBudget n : ℝ) := by exact_mod_cast hNle_nat
  have hXpos : (0 : ℝ) < ((2 : ℕ) ^ sharedRandomnessEbitBudget n : ℝ) := by positivity
  have hYpos : (0 : ℝ) < (2 : ℝ) ^ extra := by positivity
  have hcast : ((2 : ℕ) ^ extraSharedRandomnessBitBudget n extra : ℝ) =
      ((2 : ℕ) ^ sharedRandomnessEbitBudget n : ℝ) * (2 : ℝ) ^ extra := by
    unfold extraSharedRandomnessBitBudget
    rw [pow_add]
    simp
  rw [hcast, div_le_div_iff₀ (mul_pos hXpos hYpos) hYpos]
  calc (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (2 : ℝ) ^ extra
      ≤ ((2 : ℕ) ^ sharedRandomnessEbitBudget n : ℝ) * (2 : ℝ) ^ extra :=
        mul_le_mul_of_nonneg_right hNle hYpos.le
    _ = 1 * (((2 : ℕ) ^ sharedRandomnessEbitBudget n : ℝ) * (2 : ℝ) ^ extra) := by ring

/-- With `extra` explicit extra shared-randomness bits, the balanced decoder's
`ℓ¹` sampling defect is at most `2 ^ (-extra)`. -/
theorem balancedPermutationDecoder_l1_defect_le_extra (n extra : ℕ) :
    ∑ q, |sharedBitsWeights (extraSharedRandomnessBitBudget n extra)
          (balancedPermutationDecoder n (extraSharedRandomnessBitBudget n extra)) q -
        Channel.idealPermutationWeights n q| ≤
      1 / ((2 : ℝ) ^ extra) := by
  refine (balancedPermutationDecoder_l1_defect_le n
    (extraSharedRandomnessBitBudget n extra)).trans ?_
  exact card_div_two_pow_extraSharedRandomnessBitBudget_le n extra

/-- For every target sampling tolerance `δ > 0`, finitely many extra shared
randomness bits make the balanced decoder's `ℓ¹` defect at most `δ`. -/
theorem balancedPermutationDecoder_l1_defect_eventually_le (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Mbase : ℕ, ∀ M ≥ Mbase,
      ∑ q, |sharedBitsWeights M (balancedPermutationDecoder n M) q -
          Channel.idealPermutationWeights n q| ≤ δ := by
  let N := Fintype.card (Equiv.Perm (Fin n))
  have hN : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(1 : Equiv.Perm (Fin n))⟩)
  obtain ⟨Mbase, hMbase⟩ := exists_lt_two_pow ((N : ℝ) / δ)
  refine ⟨Mbase, fun M hM => ?_⟩
  refine (balancedPermutationDecoder_l1_defect_le n M).trans ?_
  have hpowle : (2 : ℝ) ^ Mbase ≤ (2 : ℝ) ^ M :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hM
  have hNlt : (N : ℝ) < δ * (2 : ℝ) ^ M := by
    have h1 : (N : ℝ) / δ < (2 : ℝ) ^ M := lt_of_lt_of_le hMbase hpowle
    rw [div_lt_iff₀ hδ] at h1
    linarith
  have hcast : ((2 : ℕ) ^ M : ℝ) = (2 : ℝ) ^ M := by
    simp
  rw [hcast]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  rw [div_le_iff₀ hpos]
  linarith

/-- The diagonal pushforward of the uniform diagonal law on `X × X` through a
decoder `X → Equiv.Perm (Fin n)` equals the shared-bits law of a uniform
`X`-valued shared random variable. -/
theorem decodedDiagonalWeights_apply_eq (n : ℕ) {X : Type w} [Fintype X] [DecidableEq X]
    (f : X → Equiv.Perm (Fin n)) (σ τ : Equiv.Perm (Fin n)) :
    decodedDiagonalWeights n X f (σ, τ) =
      if σ = τ then
        ((Finset.univ.filter (fun x : X => f x = σ)).card : ℝ) / (Fintype.card X : ℝ)
      else 0 := by
  classical
  unfold decodedDiagonalWeights decodedWeights idealDiagonalLaw
  by_cases h : σ = τ
  · subst h
    rw [ite_eq_left rfl]
    have hinner : ∀ x : X,
        (∑ y : X, if (f x, f y) = (σ, σ) then
            (if x = y then (1 : ℝ) / (Fintype.card X : ℝ) else 0) else 0) =
          if f x = σ then (1 : ℝ) / (Fintype.card X : ℝ) else 0 := by
      intro x
      by_cases hx : f x = σ
      · rw [ite_eq_left hx]
        rw [Finset.sum_eq_single x]
        · simp [hx]
        · intro y _ hy
          have hxy : x ≠ y := fun hxy => hy hxy.symm
          simp [hxy]
        · intro hnot
          exact absurd (Finset.mem_univ x) hnot
      · rw [ite_eq_right hx]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hneq : (f x, f y) ≠ (σ, σ) := by
          intro hq
          exact hx (congrArg Prod.fst hq)
        simp [hneq]
    rw [show (∑ x : X, ∑ y : X, if (f x, f y) = (σ, σ) then
          (if x = y then (1 : ℝ) / (Fintype.card X : ℝ) else 0) else 0) =
        ∑ x : X, if f x = σ then (1 : ℝ) / (Fintype.card X : ℝ) else 0 from
      Finset.sum_congr rfl fun x _ => hinner x]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp [div_eq_mul_inv, mul_comm]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun x _ => ?_
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hq : (f x, f y) = (σ, τ)
    · have hxy : x ≠ y := by
        intro hxy
        subst hxy
        have h1 : f x = σ := congrArg Prod.fst hq
        have h2 : f x = τ := congrArg Prod.snd hq
        exact h (h1.symm.trans h2)
      simp [hq, hxy]
    · simp [hq]

/-- Reindexing the outcome space along an equivalence leaves the diagonal
pushforward weights unchanged. -/
theorem decodedDiagonalWeights_comp_equiv (n : ℕ) {X : Type w} {Y : Type x}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (f : Y → Equiv.Perm (Fin n)) :
    decodedDiagonalWeights n X (fun x => f (e x)) = decodedDiagonalWeights n Y f := by
  funext q
  unfold decodedDiagonalWeights decodedWeights idealDiagonalLaw
  have hcard : (Fintype.card X : ℝ) = (Fintype.card Y : ℝ) := by
    exact_mod_cast Fintype.card_congr e
  rw [← Equiv.sum_comp e.symm (fun x : X =>
        ∑ y : X, if (f (e x), f (e y)) = q then
          (if x = y then (1 : ℝ) / (Fintype.card X : ℝ) else 0) else 0)]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [← Equiv.sum_comp e.symm (fun y : X =>
        if (f (e (e.symm x')), f (e y)) = q then
          (if e.symm x' = y then (1 : ℝ) / (Fintype.card X : ℝ) else 0) else 0)]
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp only [Equiv.apply_symm_apply]
  have hiff : (e.symm x' = e.symm y') ↔ x' = y' := e.symm.injective.eq_iff
  simp [hiff, hcard]

/-- On `Fin (2 ^ M)`, the diagonal pushforward law of the uniform diagonal law
is exactly the shared-bits law. -/
theorem decodedDiagonalWeights_fin_eq_sharedBitsWeights (n M : ℕ)
    (f : Fin (2 ^ M) → Equiv.Perm (Fin n)) :
    decodedDiagonalWeights n (Fin (2 ^ M)) f = sharedBitsWeights M f := by
  funext q
  rcases q with ⟨σ, τ⟩
  rw [decodedDiagonalWeights_apply_eq, sharedBitsWeights_apply_eq_card]
  by_cases h : σ = τ
  · subst h
    simp [Fintype.card_fin]
  · simp [h]

/-! ## Balanced embezzled shared randomness -/

/-- Balanced shared-randomness weights produced by measuring `M` embezzled
ebits in the computational basis and decoding the bit string by the balanced
permutation decoder. -/
def balancedEmbezzledSharedRandomnessWeights
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (M n : ℕ)
    [Nonempty (TensorPower pa M)] :
    Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ :=
  embezzledSharedRandomnessWeights R M n
    (fun x => balancedPermutationDecoder n M (embezzledBitStringEquiv R M x))

theorem balancedEmbezzledSharedRandomnessWeights_nonneg
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (M n : ℕ)
    [Nonempty (TensorPower pa M)] :
    ∀ q, 0 ≤ balancedEmbezzledSharedRandomnessWeights R M n q :=
  embezzledSharedRandomnessWeights_nonneg R M n _

theorem balancedEmbezzledSharedRandomnessWeights_sum
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (M n : ℕ)
    [Nonempty (TensorPower pa M)] :
    ∑ q, balancedEmbezzledSharedRandomnessWeights R M n q = 1 :=
  embezzledSharedRandomnessWeights_sum R M n _

/-- `ℓ¹` defect of the balanced embezzled shared-randomness law from the ideal
uniform diagonal permutation law: at most `2 M accuracy + n! / 2^M`. -/
theorem balancedEmbezzledSharedRandomness_defect_le
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (M n : ℕ)
    [Nonempty (TensorPower pa M)] :
    ∑ q, |balancedEmbezzledSharedRandomnessWeights R M n q -
        Channel.idealPermutationWeights n q| ≤
      2 * ((M : ℝ) * R.accuracy) +
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / ((2 : ℕ) ^ M : ℝ) := by
  unfold balancedEmbezzledSharedRandomnessWeights
  refine embezzled_sharedRandomness_defect_le_of_decoder_defect R M n _ ?_
  have hcomp := decodedDiagonalWeights_comp_equiv (n := n)
    (e := embezzledBitStringEquiv R M)
    (f := balancedPermutationDecoder n M)
  rw [hcomp, decodedDiagonalWeights_fin_eq_sharedBitsWeights]
  exact balancedPermutationDecoder_l1_defect_le n M

/-- With `extra` extra shared-randomness bits, the embezzled law's `ℓ¹` defect
is at most `2 M accuracy + 2 ^ (-extra)`, where
`M = sharedRandomnessEbitBudget n + extra`. -/
theorem balancedEmbezzledSharedRandomness_defect_le_extra
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (n extra : ℕ)
    [Nonempty (TensorPower pa (extraSharedRandomnessBitBudget n extra))] :
    ∑ q, |balancedEmbezzledSharedRandomnessWeights R
          (extraSharedRandomnessBitBudget n extra) n q -
        Channel.idealPermutationWeights n q| ≤
      2 * ((extraSharedRandomnessBitBudget n extra : ℝ) * R.accuracy) +
        1 / ((2 : ℝ) ^ extra) := by
  refine (balancedEmbezzledSharedRandomness_defect_le R
    (extraSharedRandomnessBitBudget n extra) n).trans ?_
  have hle := card_div_two_pow_extraSharedRandomnessBitBudget_le n extra
  linarith

/-- Composition of the balanced embezzled shared-randomness law with the
symmetrized-simulator interface of `Symmetrization.lean`: the full diamond
error of the tensor-power target is at most the post-selection polynomial times
the original reference trace norm, plus the shared-randomness defect. -/
theorem balancedEmbezzled_sharedRandomness_diamondNorm_le
    {a : Type y} {b : Type z} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b]
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (M n : ℕ)
    [Nonempty (TensorPower pa M)]
    (E : Channel a b) (P : Channel (TensorPower a n) (TensorPower b n)) :
    (E.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P
          (balancedEmbezzledSharedRandomnessWeights R M n)
          (balancedEmbezzledSharedRandomnessWeights_nonneg R M n)
          (balancedEmbezzledSharedRandomnessWeights_sum R M n)) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference (E.tensorPower n) P).kron
          (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) +
        (2 * ((M : ℝ) * R.accuracy) +
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / ((2 : ℕ) ^ M : ℝ)) := by
  exact (Channel.diamondNorm_tensorPower_randomlyPermutedChannel_le n E P
      (balancedEmbezzledSharedRandomnessWeights R M n)
      (balancedEmbezzledSharedRandomnessWeights_nonneg R M n)
      (balancedEmbezzledSharedRandomnessWeights_sum R M n)).trans
    (add_le_add (le_refl _) (balancedEmbezzledSharedRandomness_defect_le R M n))

/-- Version with `extra` extra shared-randomness bits, where the sampling
defect is `2 ^ (-extra)`. -/
theorem balancedEmbezzled_sharedRandomness_diamondNorm_le_extra
    {a : Type y} {b : Type z} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b]
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (n extra : ℕ)
    [Nonempty (TensorPower pa (extraSharedRandomnessBitBudget n extra))]
    (E : Channel a b) (P : Channel (TensorPower a n) (TensorPower b n)) :
    (E.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P
          (balancedEmbezzledSharedRandomnessWeights R
            (extraSharedRandomnessBitBudget n extra) n)
          (balancedEmbezzledSharedRandomnessWeights_nonneg R
            (extraSharedRandomnessBitBudget n extra) n)
          (balancedEmbezzledSharedRandomnessWeights_sum R
            (extraSharedRandomnessBitBudget n extra) n)) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference (E.tensorPower n) P).kron
          (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) +
        (2 * ((extraSharedRandomnessBitBudget n extra : ℝ) * R.accuracy) +
          1 / ((2 : ℝ) ^ extra)) := by
  have hdef := balancedEmbezzledSharedRandomness_defect_le R
    (extraSharedRandomnessBitBudget n extra) n
  have hle := card_div_two_pow_extraSharedRandomnessBitBudget_le n extra
  refine (balancedEmbezzled_sharedRandomness_diamondNorm_le R
      (extraSharedRandomnessBitBudget n extra) n E P).trans ?_
  exact add_le_add (le_refl _) (by linarith)

/-! ## One precision budget for teleportation and extra shared randomness -/

/-- Total embezzling extraction charge for one block: `e` teleportation ebits
plus the shared-randomness bits `extraSharedRandomnessBitBudget n extra`. -/
def combinedExtractionBudget (e n extra : ℕ) : ℕ :=
  e + extraSharedRandomnessBitBudget n extra

/-- For every block `(e, n, extra)` and every target total extraction error
`ε > 0`, one finite cyclic-shift embezzling resource charges both the
teleportation and shared-randomness extractions with budget `ε`. -/
theorem exists_block_precision_budget_with_extra_shared_randomness
    (e n extra : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (R : EmbezzlingResource (TensorPower (Fin 2) m)
        (TensorPower (Fin 2) m) (Fin 2) (Fin 2)),
      ((combinedExtractionBudget e n extra : ℕ) : ℝ) * R.accuracy ≤ ε :=
  exists_embezzlingResource_precision_budget (combinedExtractionBudget e n extra) hε

/-- Arbitrary finite wire dimension form: pad the wire to `2 ^ wirePaddingEbits
q` and charge both the padded teleportation ebits and the extra
shared-randomness bits to one resource. -/
theorem exists_block_precision_budget_arbitraryWire_with_extra
    (q : Type y) [Fintype q] [Nonempty q] (n extra : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (R : EmbezzlingResource (TensorPower (Fin 2) m)
        (TensorPower (Fin 2) m) (Fin 2) (Fin 2)),
      (((wirePaddingEbits q + extraSharedRandomnessBitBudget n extra : ℕ) : ℝ) *
        R.accuracy) ≤ ε :=
  exists_embezzlingResource_precision_budget
    (wirePaddingEbits q + extraSharedRandomnessBitBudget n extra) hε

/-- Single-budget combined error theorem: if one embezzling resource charges
`e + extraSharedRandomnessBitBudget n extra` extractions within `ε`, and the
balanced sampling defect is at most `δ`, then (i) the single-block teleported
channel is within `2 ε` in diamond norm of the ideal circuit, and (ii) the
shared-randomness law produced by the same resource drives the Symmetrization
endpoint within `P * referenceTrace + 2 ε + δ`. -/
theorem balanced_embezzled_symmetrization_error_le_budget
    {a : Type y} {b : Type z} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b]
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type w}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    {tA : Type z} {tB : Type s} [Fintype tA] [DecidableEq tA]
    [Fintype tB] [DecidableEq tB]
    (R : EmbezzlingResource ea eb pa pb) (e n extra : ℕ)
    [Nonempty (TensorPower pa e)]
    [Nonempty (TensorPower pa (extraSharedRandomnessBitBudget n extra))]
    (C : ForwardQuantumMessageCircuit a b (TensorPower pa e)
      tA tB ea eb)
    (hR : C.resource = R.state)
    (E : Channel a b) (P : Channel (TensorPower a n) (TensorPower b n))
    {ε δ : ℝ} (_hε : 0 ≤ ε) (_hδ : 0 ≤ δ)
    (hbudget : ((combinedExtractionBudget e n extra : ℕ) : ℝ) * R.accuracy ≤ ε)
    (hsampling : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) /
        ((2 : ℕ) ^ extraSharedRandomnessBitBudget n extra : ℝ) ≤ δ) :
    (teleportedChannel C (embezzledResourceActual R e)).diamondNorm C.realization ≤ 2 * ε ∧
    (E.tensorPower n).diamondNorm
      (Channel.randomlyPermutedChannel n P
        (balancedEmbezzledSharedRandomnessWeights R
          (extraSharedRandomnessBitBudget n extra) n)
        (balancedEmbezzledSharedRandomnessWeights_nonneg R
          (extraSharedRandomnessBitBudget n extra) n)
        (balancedEmbezzledSharedRandomnessWeights_sum R
          (extraSharedRandomnessBitBudget n extra) n)) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference (E.tensorPower n) P).kron
          (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) + (2 * ε + δ) := by
  have hacc : 0 ≤ R.accuracy := le_of_lt R.accuracy_pos
  constructor
  · have htele := embezzled_teleportedChannel_diamondNorm_le R e C hR
    refine htele.trans ?_
    have he_le : (e : ℝ) ≤ (combinedExtractionBudget e n extra : ℝ) := by
      unfold combinedExtractionBudget
      exact_mod_cast Nat.le_add_right e (extraSharedRandomnessBitBudget n extra)
    have heacc : (e : ℝ) * R.accuracy ≤ ε :=
      (mul_le_mul_of_nonneg_right he_le hacc).trans hbudget
    nlinarith
  · have hsym := balancedEmbezzled_sharedRandomness_diamondNorm_le R
      (extraSharedRandomnessBitBudget n extra) n E P
    refine hsym.trans ?_
    have hbound : 2 * ((extraSharedRandomnessBitBudget n extra : ℝ) * R.accuracy) +
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) /
          ((2 : ℕ) ^ extraSharedRandomnessBitBudget n extra : ℝ) ≤ 2 * ε + δ := by
      have hM_le : (extraSharedRandomnessBitBudget n extra : ℕ) ≤
          combinedExtractionBudget e n extra := by
        unfold combinedExtractionBudget
        exact Nat.le_add_left _ e
      have hM_leR : (extraSharedRandomnessBitBudget n extra : ℝ) ≤
          (combinedExtractionBudget e n extra : ℝ) := by
        exact_mod_cast hM_le
      have hMacc : (extraSharedRandomnessBitBudget n extra : ℝ) * R.accuracy ≤ ε :=
        (mul_le_mul_of_nonneg_right hM_leR hacc).trans hbudget
      linarith
    exact add_le_add (le_refl _) hbound

/-- For every target sampling tolerance `δ > 0`, there are finitely many extra
shared-randomness bits whose balanced sampling defect is at most `δ`. -/
theorem exists_extraBits_balancedDecoder_defect_le (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ extra : ℕ,
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) /
        ((2 : ℕ) ^ extraSharedRandomnessBitBudget n extra : ℝ) ≤ δ := by
  obtain ⟨k, hk⟩ := exists_lt_two_pow (1 / δ)
  refine ⟨k, ?_⟩
  refine (card_div_two_pow_extraSharedRandomnessBitBudget_le n k).trans ?_
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_le_iff₀ hpos]
  rw [div_lt_iff₀ hδ] at hk
  linarith

/-- Combined existence endpoint: for every block `(e, n)`, every target error
halves `(ε, δ)`, there is one finite embezzling resource and one finite number
of extra shared-randomness bits such that the same resource charges both
extractions within `ε`, the balanced sampling defect is at most `δ`, and every
forward circuit with that resource satisfies both the single-block
teleportation bound `2 ε` and the symmetrized shared-randomness bound
`P * referenceTrace + 2 ε + δ`. -/
theorem exists_embezzling_balanced_sharedRandomness_error_le
    {a : Type y} {b : Type z} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b]
    {tA : Type z} {tB : Type s} [Fintype tA] [DecidableEq tA]
    [Fintype tB] [DecidableEq tB]
    (e n : ℕ)
    (E : Channel a b) (P : Channel (TensorPower a n) (TensorPower b n))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (extra m : ℕ) (R : EmbezzlingResource (TensorPower (Fin 2) m)
        (TensorPower (Fin 2) m) (Fin 2) (Fin 2)),
      ((combinedExtractionBudget e n extra : ℕ) : ℝ) * R.accuracy ≤ ε ∧
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) /
          ((2 : ℕ) ^ extraSharedRandomnessBitBudget n extra : ℝ) ≤ δ ∧
      ∀ (C : ForwardQuantumMessageCircuit a b (TensorPower (Fin 2) e) tA tB
            (TensorPower (Fin 2) m) (TensorPower (Fin 2) m)),
        C.resource = R.state →
        (teleportedChannel C (embezzledResourceActual R e)).diamondNorm
            C.realization ≤ 2 * ε ∧
        (E.tensorPower n).diamondNorm
          (Channel.randomlyPermutedChannel n P
            (balancedEmbezzledSharedRandomnessWeights R
              (extraSharedRandomnessBitBudget n extra) n)
            (balancedEmbezzledSharedRandomnessWeights_nonneg R
              (extraSharedRandomnessBitBudget n extra) n)
            (balancedEmbezzledSharedRandomnessWeights_sum R
              (extraSharedRandomnessBitBudget n extra) n)) ≤
          ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
            traceNorm ((MatrixMap.channelDifference (E.tensorPower n) P).kron
              (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
              (ckrPostSelectionPurifiedReferenceState n).matrix) + (2 * ε + δ) := by
  obtain ⟨extra, hextra⟩ := exists_extraBits_balancedDecoder_defect_le n hδ
  obtain ⟨m, R, hbudget⟩ :=
    exists_block_precision_budget_with_extra_shared_randomness e n extra hε
  refine ⟨extra, m, R, hbudget, hextra, ?_⟩
  intro C hR
  exact balanced_embezzled_symmetrization_error_le_budget (a := a) (b := b)
    (tA := tA) (tB := tB) R e n extra C hR E P hε.le hδ.le hbudget hextra

/-- Arbitrary-small total error version with a single finite budget: for every
target channel error `η > 0`, one embezzling resource and finitely many extra
shared-randomness bits make both the teleportation error and the
shared-randomness contribution at most `η` (with the remaining Symmetrization
reference term displayed explicitly). -/
theorem exists_embezzling_balanced_sharedRandomness_error_le_eta
    {a : Type y} {b : Type z} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b]
    {tA : Type z} {tB : Type s} [Fintype tA] [DecidableEq tA]
    [Fintype tB] [DecidableEq tB]
    (e n : ℕ)
    (E : Channel a b) (P : Channel (TensorPower a n) (TensorPower b n))
    {η : ℝ} (hη : 0 < η) :
    ∃ (extra m : ℕ) (R : EmbezzlingResource (TensorPower (Fin 2) m)
        (TensorPower (Fin 2) m) (Fin 2) (Fin 2)),
      ((combinedExtractionBudget e n extra : ℕ) : ℝ) * R.accuracy ≤ η / 4 ∧
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) /
          ((2 : ℕ) ^ extraSharedRandomnessBitBudget n extra : ℝ) ≤ η / 2 ∧
      ∀ (C : ForwardQuantumMessageCircuit a b (TensorPower (Fin 2) e) tA tB
            (TensorPower (Fin 2) m) (TensorPower (Fin 2) m)),
        C.resource = R.state →
        (teleportedChannel C (embezzledResourceActual R e)).diamondNorm
            C.realization ≤ η / 2 ∧
        (E.tensorPower n).diamondNorm
          (Channel.randomlyPermutedChannel n P
            (balancedEmbezzledSharedRandomnessWeights R
              (extraSharedRandomnessBitBudget n extra) n)
            (balancedEmbezzledSharedRandomnessWeights_nonneg R
              (extraSharedRandomnessBitBudget n extra) n)
            (balancedEmbezzledSharedRandomnessWeights_sum R
              (extraSharedRandomnessBitBudget n extra) n)) ≤
          ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
            traceNorm ((MatrixMap.channelDifference (E.tensorPower n) P).kron
              (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
              (ckrPostSelectionPurifiedReferenceState n).matrix) + η := by
  have hη2 : 0 < η / 2 := half_pos hη
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨extra, m, R, hbudget, hsampling, hmain⟩ :=
    exists_embezzling_balanced_sharedRandomness_error_le (a := a) (b := b)
      (tA := tA) (tB := tB) e n E P hη4 hη2
  refine ⟨extra, m, R, hbudget, hsampling, ?_⟩
  intro C hR
  have hC := hmain C hR
  constructor
  · refine hC.1.trans ?_
    nlinarith
  · refine hC.2.trans ?_
    nlinarith

end

end TeleportationSimulation
end QIT
