/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Channels.Diamond
public import QIT.Channels.DiamondNorm
public import QIT.Protocols.TeleportationLOCC
public import QIT.Protocols.ReverseShannon.Pullback

/-!
# Register-plumbing toolkit for the reverse Shannon converse

Matrix-map and channel lemmas for moving reindex equivalences, finite sums,
partial traces, and the teleportation gadget across tensor factors.  These are
the register-bookkeeping tools consumed by the reverse Shannon converse
construction; they are deliberately statement-general so that other protocol
modules can reuse them.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w z

noncomputable section

namespace MatrixMap

/-- The trace of a right-identity tensor action factors through the partial
trace: `(Φ ⊗ id)(X)` has the trace of `Φ` applied to the right partial trace
of `X`. -/
theorem trace_kron_idChannel_right {c : Type u} {d : Type v} {r : Type w}
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype r] [DecidableEq r]
    (Φ : MatrixMap c d) (X : CMatrix (Prod c r)) :
    (MatrixMap.kron Φ (Channel.idChannel r).map X).trace =
      (Φ (QIT.partialTraceB (a := c) (b := r) X)).trace := by
  classical
  rw [trace_map_eq_sum_single (MatrixMap.kron Φ (Channel.idChannel r).map) X]
  rw [trace_map_eq_sum_single Φ (QIT.partialTraceB (a := c) (b := r) X)]
  calc
    (∑ ca : Prod c r, ∑ ca' : Prod c r,
        X ca ca' *
          (MatrixMap.kron Φ (Channel.idChannel r).map
            (Matrix.single ca ca' (1 : Complex))).trace) =
        ∑ ca : Prod c r, ∑ ca' : Prod c r,
          X ca ca' *
            ((Φ (Matrix.single ca.1 ca'.1 (1 : Complex))).trace *
              (if ca.2 = ca'.2 then (1 : Complex) else 0)) := by
          refine Finset.sum_congr rfl fun ca _ => ?_
          refine Finset.sum_congr rfl fun ca' _ => ?_
          rw [MatrixMap.trace_kron_single]
          rw [(Channel.idChannel r).tracePreserving]
          rw [trace_single_one]
    _ =
        ∑ i : c, ∑ i' : c,
          (QIT.partialTraceB (a := c) (b := r) X) i i' *
            (Φ (Matrix.single i i' (1 : Complex))).trace := by
          calc
            (∑ ca : Prod c r, ∑ ca' : Prod c r,
              X ca ca' *
                ((Φ (Matrix.single ca.1 ca'.1 (1 : Complex))).trace *
                  (if ca.2 = ca'.2 then (1 : Complex) else 0))) =
              ∑ i : c, ∑ j : r, ∑ i' : c,
                X (i, j) (i', j) *
                  (Φ (Matrix.single i i' (1 : Complex))).trace := by
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun i _ => ?_
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun i' _ => ?_
                rw [Finset.sum_eq_single j]
                · simp
                · intro j' _ hj'
                  have hne : j ≠ j' := hj'.symm
                  simp [hne]
                · intro hnot
                  simp at hnot
            _ = ∑ i : c, ∑ i' : c, ∑ j : r,
                X (i, j) (i', j) *
                  (Φ (Matrix.single i i' (1 : Complex))).trace := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
            _ = ∑ i : c, ∑ i' : c,
                (∑ j : r, X (i, j) (i', j)) *
                  (Φ (Matrix.single i i' (1 : Complex))).trace := by
                refine Finset.sum_congr rfl fun i _ => ?_
                refine Finset.sum_congr rfl fun i' _ => ?_
                rw [Finset.sum_mul]
            _ = ∑ i : c, ∑ i' : c,
                (QIT.partialTraceB (a := c) (b := r) X) i i' *
                  (Φ (Matrix.single i i' (1 : Complex))).trace := by
                simp [QIT.partialTraceB]

end MatrixMap

namespace Channel

/-- Reindexing along a composite equivalence is the sequential action of the
two factor reindex channels. -/
theorem reindex_map_trans {a : Type u} {b : Type v} {c : Type w} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    (e : a ≃ b) (e' : b ≃ c) (X : CMatrix a) :
    (Channel.reindex (e.trans e')).map X =
      (Channel.reindex e').map ((Channel.reindex e).map X) := by
  rw [reindex_map_submatrix (e.trans e') X,
    reindex_map_submatrix e' ((Channel.reindex e).map X), reindex_map_submatrix e X,
    Matrix.submatrix_submatrix, Equiv.symm_trans, Equiv.coe_trans]

/-- Reindexing along a product equivalence is the tensor product of the two
factor reindex channels. -/
theorem reindex_map_prodCongr {a₁ : Type u} {b₁ : Type v} {a₂ : Type w} {b₂ : Type z}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (e₁ : a₁ ≃ b₁) (e₂ : a₂ ≃ b₂) (X : CMatrix (Prod a₁ a₂)) :
    (Channel.reindex (Equiv.prodCongr e₁ e₂)).map X =
      MatrixMap.kron (Channel.reindex e₁).map (Channel.reindex e₂).map X := by
  have hmat : (ReferenceIsometry.ofEquiv (Equiv.prodCongr e₁ e₂)).matrix =
      Matrix.kronecker (ReferenceIsometry.ofEquiv e₁).matrix
        (ReferenceIsometry.ofEquiv e₂).matrix := by
    ext ⟨i₁, i₂⟩ ⟨x₁, x₂⟩
    simp only [ReferenceIsometry.ofEquiv_matrix_apply, Equiv.prodCongr_apply, Prod.map,
      Matrix.kronecker, Matrix.kroneckerMap_apply]
    by_cases h₁ : i₁ = e₁ x₁ <;> by_cases h₂ : i₂ = e₂ x₂ <;>
      simp [h₁, h₂, Prod.mk.injEq]
  have hLHS : (Channel.reindex (Equiv.prodCongr e₁ e₂)).map X =
      (ReferenceIsometry.ofEquiv (Equiv.prodCongr e₁ e₂)).matrix * X *
        Matrix.conjTranspose (ReferenceIsometry.ofEquiv (Equiv.prodCongr e₁ e₂)).matrix :=
    MatrixMap.ofReferenceIsometry_apply _ X
  have hRHS : MatrixMap.kron (Channel.reindex e₁).map (Channel.reindex e₂).map X =
      Matrix.kronecker (ReferenceIsometry.ofEquiv e₁).matrix
          (ReferenceIsometry.ofEquiv e₂).matrix * X *
        Matrix.conjTranspose (Matrix.kronecker (ReferenceIsometry.ofEquiv e₁).matrix
          (ReferenceIsometry.ofEquiv e₂).matrix) := by
    show MatrixMap.kron (MatrixMap.ofKraus (fun _ : Unit =>
            (ReferenceIsometry.ofEquiv e₁).matrix))
        (MatrixMap.ofKraus (fun _ : Unit => (ReferenceIsometry.ofEquiv e₂).matrix)) X = _
    rw [← MatrixMap.ofKraus_kron_ofKraus]
    show (∑ _p : Unit × Unit, Matrix.kronecker (ReferenceIsometry.ofEquiv e₁).matrix
            (ReferenceIsometry.ofEquiv e₂).matrix * X *
          Matrix.conjTranspose (Matrix.kronecker (ReferenceIsometry.ofEquiv e₁).matrix
            (ReferenceIsometry.ofEquiv e₂).matrix)) = _
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul]
  rw [hLHS, hRHS, hmat]

end Channel

namespace MatrixMap

/-- Move the innermost of five nested finite sums to the outside. -/
private theorem sum_five_swap_innermost_out {ι : Type*} [Fintype ι] {p q s t : Type*}
    [Fintype p] [Fintype q] [Fintype s] [Fintype t]
    (f : p → q → s → t → ι → ℂ) :
    (∑ a : p, ∑ b : q, ∑ i : s, ∑ i' : t, ∑ k : ι, f a b i i' k) =
      ∑ k : ι, ∑ a : p, ∑ b : q, ∑ i : s, ∑ i' : t, f a b i i' k := by
  calc (∑ a : p, ∑ b : q, ∑ i : s, ∑ i' : t, ∑ k : ι, f a b i i' k)
      = ∑ a : p, ∑ b : q, ∑ i : s, ∑ k : ι, ∑ i' : t, f a b i i' k := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a : p, ∑ b : q, ∑ k : ι, ∑ i : s, ∑ i' : t, f a b i i' k := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_comm
    _ = ∑ a : p, ∑ k : ι, ∑ b : q, ∑ i : s, ∑ i' : t, f a b i i' k := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ k : ι, ∑ a : p, ∑ b : q, ∑ i : s, ∑ i' : t, f a b i i' k :=
        Finset.sum_comm

/-- The Kronecker product of matrix maps commutes with finite sums in the left
factor. -/
theorem kron_sum_left_apply {ι : Type*} [Fintype ι] {a : Type u} {b : Type v}
    {c : Type w} {d : Type z} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : ι → MatrixMap a b) (Ψ : MatrixMap c d) (X : CMatrix (Prod a c)) :
    MatrixMap.kron (∑ i, Φ i) Ψ X = ∑ i, MatrixMap.kron (Φ i) Ψ X := by
  ext bd bd'
  simp only [Matrix.sum_apply]
  show (∑ j : c, ∑ j' : c, ∑ i : a, ∑ i' : a,
      X (i, j) (i', j') * (∑ k, Φ k) (Matrix.single i i' (1 : ℂ)) bd.1 bd'.1 *
        Ψ (Matrix.single j j' (1 : ℂ)) bd.2 bd'.2) =
    ∑ k : ι, ∑ j : c, ∑ j' : c, ∑ i : a, ∑ i' : a,
      X (i, j) (i', j') * (Φ k) (Matrix.single i i' (1 : ℂ)) bd.1 bd'.1 *
        Ψ (Matrix.single j j' (1 : ℂ)) bd.2 bd'.2
  simp only [LinearMap.sum_apply, Matrix.sum_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  exact sum_five_swap_innermost_out (fun j j' i i' k =>
    X (i, j) (i', j') * Φ k (Matrix.single i i' (1 : ℂ)) bd.1 bd'.1 *
      Ψ (Matrix.single j j' (1 : ℂ)) bd.2 bd'.2)

/-- The Kronecker product of matrix maps commutes with finite sums in the right
factor. -/
theorem kron_sum_right_apply {ι : Type*} [Fintype ι] {a : Type u} {b : Type v}
    {c : Type w} {d : Type z} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : MatrixMap a b) (Ψ : ι → MatrixMap c d) (X : CMatrix (Prod a c)) :
    MatrixMap.kron Φ (∑ i, Ψ i) X = ∑ i, MatrixMap.kron Φ (Ψ i) X := by
  ext bd bd'
  simp only [Matrix.sum_apply]
  show (∑ j : c, ∑ j' : c, ∑ i : a, ∑ i' : a,
      X (i, j) (i', j') * Φ (Matrix.single i i' (1 : ℂ)) bd.1 bd'.1 *
        (∑ k, Ψ k) (Matrix.single j j' (1 : ℂ)) bd.2 bd'.2) =
    ∑ k : ι, ∑ j : c, ∑ j' : c, ∑ i : a, ∑ i' : a,
      X (i, j) (i', j') * Φ (Matrix.single i i' (1 : ℂ)) bd.1 bd'.1 *
        (Ψ k) (Matrix.single j j' (1 : ℂ)) bd.2 bd'.2
  simp only [LinearMap.sum_apply, Matrix.sum_apply]
  simp_rw [Finset.mul_sum]
  exact sum_five_swap_innermost_out (fun j j' i i' k =>
    X (i, j) (i', j') * Φ (Matrix.single i i' (1 : ℂ)) bd.1 bd'.1 *
      Ψ k (Matrix.single j j' (1 : ℂ)) bd.2 bd'.2)

/-- Slice formula for a matrix-map tensored with a right identity channel.  The
`(d,r),(d',r')` entry of `(Φ ⊗ id)(X)` is obtained by applying `Φ` to the
`r,r'` reference slice of `X`. -/
theorem kron_idChannel_right_apply_slice {c : Type u} {d : Type v} {a : Type w}
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype a]
    [DecidableEq a] (Φ : MatrixMap c d) (X : CMatrix (Prod c a))
    (ad ad' : Prod d a) :
    MatrixMap.kron Φ (Channel.idChannel a).map X ad ad' =
      Φ (fun j j' => X (j, ad.2) (j', ad'.2)) ad.1 ad'.1 :=
  kron_idChannel_apply_slice Φ X ad ad'

/-- A map on the left tensor factor commutes with tracing out the right
factor. -/
theorem partialTraceB_kron_idChannel_right {c : Type u} {d : Type v} {r : Type w}
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype r]
    [DecidableEq r] (Φ : MatrixMap c d) (X : CMatrix (Prod c r)) :
    QIT.partialTraceB (a := d) (b := r)
        (MatrixMap.kron Φ (Channel.idChannel r).map X) =
      Φ (QIT.partialTraceB (a := c) (b := r) X) := by
  ext i i'
  simp only [QIT.partialTraceB]
  have hpt :
      QIT.partialTraceB (a := c) (b := r) X =
        ∑ j : r, (fun x y => X (x, j) (y, j)) := by
    ext x y
    simp [QIT.partialTraceB]
  rw [hpt]
  have hmap :
      Φ (∑ j : r, (fun x y => X (x, j) (y, j))) =
        ∑ j : r, Φ (fun x y => X (x, j) (y, j)) :=
    map_sum Φ (fun j : r => (fun x y => X (x, j) (y, j))) Finset.univ
  have hmap_entry := congrFun (congrFun hmap i) i'
  calc
    (∑ j : r,
        MatrixMap.kron Φ (Channel.idChannel r).map X (i, j) (i', j)) =
        ∑ j : r, Φ (fun x y => X (x, j) (y, j)) i i' := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [MatrixMap.kron_idChannel_right_apply_slice]
    _ = (∑ j : r, Φ (fun x y => X (x, j) (y, j))) i i' := by
          simp only [Matrix.sum_apply]
    _ = Φ (∑ j : r, fun x y => X (x, j) (y, j)) i i' :=
          hmap_entry.symm

end MatrixMap

namespace Channel

/-- Contracting a trivial left tensor unit against a Kronecker factor under the
trace: the trace of `Y * (1 ⊗ F)` equals the trace of the `PUnit`-collapsed
reindex of `Y` against `F`. -/
theorem trace_mul_kronecker_one_punit {c : Type u} [Fintype c] [DecidableEq c]
    (Y : CMatrix (Prod PUnit.{u + 1} c)) (F : CMatrix c) :
    (Y * Matrix.kronecker (1 : CMatrix PUnit.{u + 1}) F).trace =
      (((Channel.reindex (Equiv.punitProd c)).map Y) * F).trace := by
  rw [Channel.reindex_map_submatrix]
  have hK : ∀ (u u' : PUnit.{u + 1}) (i j : c),
      Matrix.kronecker (1 : CMatrix PUnit.{u + 1}) F (u', i) (u, j) = F i j := by
    intro u u' i j
    cases u
    cases u'
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply,
    Fintype.sum_prod_type]
  simp_rw [hK]
  have hswap : (∑ u : PUnit.{u + 1}, ∑ j : c, ∑ u' : PUnit.{u + 1}, ∑ i : c,
        Y (u, j) (u', i) * F i j) =
      ∑ u : PUnit.{u + 1}, ∑ u' : PUnit.{u + 1}, ∑ j : c, ∑ i : c,
        Y (u, j) (u', i) * F i j :=
    Finset.sum_congr rfl fun u _ => Finset.sum_comm
  rw [hswap]
  refine (Finset.sum_eq_single (PUnit.unit : PUnit.{u + 1}) ?_ ?_).trans ?_
  · intro x _ hx
    exact absurd (Subsingleton.elim x PUnit.unit) hx
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot
  · refine (Finset.sum_eq_single (PUnit.unit : PUnit.{u + 1}) ?_ ?_).trans ?_
    · intro x _ hx
      exact absurd (Subsingleton.elim x PUnit.unit) hx
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rfl

end Channel

/-- Shuffle a spectator wire past the two halves of a freshly adjoined
teleportation resource pair. -/
def teleportationSpectatorAppendEquiv (s : Type w) (q : Type u) :
    Prod (Prod s q) (Prod q q) ≃ Prod s (Prod q (Prod q q)) where
  toFun := fun ⟨⟨s0, w0⟩, ⟨t0, b0⟩⟩ => ⟨s0, ⟨w0, ⟨t0, b0⟩⟩⟩
  invFun := fun ⟨s0, ⟨w0, ⟨t0, b0⟩⟩⟩ => ⟨⟨s0, w0⟩, ⟨t0, b0⟩⟩
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

namespace Channel

/-- Tensoring the resource-append channel with a spectator identity reshapes
the input tensored with the shared entangled resource. -/
theorem kron_idChannel_teleportationAppendResource_apply
    {s : Type w} {q : Type u} [Fintype s] [DecidableEq s]
    [Fintype q] [DecidableEq q] [Nonempty q] (W : CMatrix (Prod s q)) :
    MatrixMap.kron (Channel.idChannel s).map
        (teleportationAppendResourceChannel q).map W =
      (Channel.reindex (teleportationSpectatorAppendEquiv s q)).map
        (Matrix.kronecker W ((teleportationEntanglementResource q).state.matrix)) := by
  ext ad ad'
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  rw [teleportationAppendResourceChannel_map q (fun j j' => W (ad.1, j) (ad'.1, j')),
    Channel.reindex_map_submatrix, Matrix.submatrix_apply]
  rcases ad with ⟨s0, w0, t0, b0⟩
  rcases ad' with ⟨s0', w0', t0', b0'⟩
  rfl

/-- The identity channel acts trivially on matrices. -/
theorem idChannel_map_apply {a : Type u} [Fintype a] [DecidableEq a] (X : CMatrix a) :
    (Channel.idChannel a).map X = X := by
  ext i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- The identity channel's matrix map is the identity linear map. -/
theorem idChannel_map_eq_id {a : Type u} [Fintype a] [DecidableEq a] :
    (Channel.idChannel a).map = LinearMap.id :=
  LinearMap.ext idChannel_map_apply

/-- Channel composition is associative. -/
private theorem channel_comp_assoc {a : Type u} {b : Type v} {c : Type w} {d : Type z}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : Channel a b) (Ψ : Channel b c) (Ξ : Channel c d) :
    (Ξ.comp Ψ).comp Φ = Ξ.comp (Ψ.comp Φ) := by
  rw [Channel.mk.injEq]
  exact LinearMap.comp_assoc _ _ _

/-- The teleportation gadget collapses across a spectator wire: appending the
shared resource, running the LOCC correction, and reindexing the trivial
measurement output away returns the spectator-input matrix unchanged. -/
theorem kron_idChannel_teleportationGadget_collapse_apply
    {s : Type w} {q : Type u} [Fintype s] [DecidableEq s]
    [Fintype q] [DecidableEq q] [Nonempty q] (W : CMatrix (Prod s q)) :
    MatrixMap.kron (Channel.idChannel s).map
        ((Channel.reindex (teleportationLOCCOutputEquiv q)).comp
          ((teleportationLOCC q).toChannel.comp
            (Channel.reindex (teleportationLOCCInputEquiv q)))).map
        (MatrixMap.kron (Channel.idChannel s).map
          (teleportationAppendResourceChannel q).map W) = W := by
  have hcomp : ((Channel.reindex (teleportationLOCCOutputEquiv q)).comp
        ((teleportationLOCC q).toChannel.comp
          (Channel.reindex (teleportationLOCCInputEquiv q)))).comp
        (teleportationAppendResourceChannel q) =
      teleportationLOCCResourceChannel q := by
    rw [channel_comp_assoc, channel_comp_assoc]
    rfl
  have hid : (Channel.idChannel s).map.comp (Channel.idChannel s).map =
      (Channel.idChannel s).map :=
    LinearMap.ext fun X => by
      rw [LinearMap.comp_apply, Channel.idChannel_map_apply,
        Channel.idChannel_map_apply]
  rw [MatrixMap.kron_comp_apply_general, hid]
  have hmap : ((Channel.reindex (teleportationLOCCOutputEquiv q)).comp
          ((teleportationLOCC q).toChannel.comp
            (Channel.reindex (teleportationLOCCInputEquiv q)))).map.comp
        (teleportationAppendResourceChannel q).map =
      (teleportationLOCCResourceChannel q).map :=
    congrArg Channel.map hcomp
  rw [hmap]
  show ((Channel.idChannel s).prod (teleportationLOCCResourceChannel q)).map W = W
  rw [idChannel_prod_teleportationLOCCResourceChannel]
  exact Channel.idChannel_map_apply W

end Channel

end

end QIT
