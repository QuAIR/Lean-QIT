/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Channels.Diamond

/-!
# Co-isometry channels

Running an isometry backwards is not a channel: the adjoint map `X ↦ V† X V` of
an isometry `V` is completely positive, but it is only trace nonincreasing,
because it discards the part of its input off the range of `V`.  The co-isometry
channel of a reference isometry is the completely positive trace-preserving
repair.  It acts as the adjoint on the range of the isometry and routes the
off-range part of the input to a fixed basis state, so it is exact on the range.

The channel is realized by a Kraus family with one operator equal to the adjoint
of the isometry and one completion operator per basis vector of the codomain.  A
completion operator maps the corresponding row of the range complement onto the
fixed basis state, and the completion operators sum to the range complement,
which is what makes the family trace preserving.  Exactness on the range also
holds with a spectator system, which is the form used to reverse a protocol
whose isometries act on one register of a larger system.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section

section CoIsometry

variable {r₁ : Type u} {r₂ : Type v} [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]

/-- The projector onto the complement of the range of a reference isometry. -/
def ReferenceIsometry.rangeComplement (V : ReferenceIsometry r₁ r₂) : CMatrix r₂ :=
  1 - V.matrix * Matrix.conjTranspose V.matrix

/-- The range complement is Hermitian. -/
theorem ReferenceIsometry.rangeComplement_conjTranspose (V : ReferenceIsometry r₁ r₂) :
    Matrix.conjTranspose V.rangeComplement = V.rangeComplement := by
  simp [ReferenceIsometry.rangeComplement]

/-- The range projector of the isometry fixes the isometry. -/
theorem ReferenceIsometry.mul_conjTranspose_mul_self (V : ReferenceIsometry r₁ r₂) :
    V.matrix * Matrix.conjTranspose V.matrix * V.matrix = V.matrix := by
  rw [Matrix.mul_assoc, V.isometry, Matrix.mul_one]

/-- The range complement is Hermitian, entrywise. -/
theorem ReferenceIsometry.rangeComplement_star (V : ReferenceIsometry r₁ r₂) (x y : r₂) :
    star (V.rangeComplement x y) = V.rangeComplement y x :=
  (Matrix.conjTranspose_apply V.rangeComplement x y).symm.trans
    (congrFun (congrFun V.rangeComplement_conjTranspose y) x)

/-- The range complement annihilates the range of the isometry. -/
theorem ReferenceIsometry.rangeComplement_mul (V : ReferenceIsometry r₁ r₂) :
    V.rangeComplement * V.matrix = 0 := by
  -- The product is rectangular, so it uses the heterogeneous matrix multiplication
  -- instance; only the namespaced Mathlib lemmas apply to it.
  simp only [ReferenceIsometry.rangeComplement, Matrix.sub_mul, Matrix.one_mul,
    V.mul_conjTranspose_mul_self, sub_self]

/-- The range complement is a projector. -/
theorem ReferenceIsometry.rangeComplement_mul_self (V : ReferenceIsometry r₁ r₂) :
    V.rangeComplement * V.rangeComplement = V.rangeComplement := by
  have h : V.matrix * Matrix.conjTranspose V.matrix *
      (V.matrix * Matrix.conjTranspose V.matrix) =
      V.matrix * Matrix.conjTranspose V.matrix := by
    calc V.matrix * Matrix.conjTranspose V.matrix * (V.matrix * Matrix.conjTranspose V.matrix)
        = V.matrix * Matrix.conjTranspose V.matrix * V.matrix *
            Matrix.conjTranspose V.matrix := by simp only [Matrix.mul_assoc]
      _ = V.matrix * Matrix.conjTranspose V.matrix := by rw [V.mul_conjTranspose_mul_self]
  unfold ReferenceIsometry.rangeComplement
  simp only [sub_mul, mul_sub, one_mul, mul_one, h, sub_self, sub_zero]

/-- The range and its complement sum to the identity. -/
theorem ReferenceIsometry.mul_conjTranspose_add_rangeComplement (V : ReferenceIsometry r₁ r₂) :
    V.matrix * Matrix.conjTranspose V.matrix + V.rangeComplement = 1 := by
  rw [ReferenceIsometry.rangeComplement]
  abel

/-- Kraus family of the co-isometry channel of a reference isometry.  The first
operator is the adjoint of the isometry; the others route the part of the input
off the range of the isometry to the basis state `j₀`. -/
def Channel.coIsometryKraus (V : ReferenceIsometry r₁ r₂) (j₀ : r₁) :
    Option r₂ → Matrix r₁ r₂ ℂ
  | none => Matrix.conjTranspose V.matrix
  | some j => fun z y => if z = j₀ then star (V.rangeComplement y j) else 0

/-- The adjoint operator of the Kraus family composes with itself to the range
projector. -/
theorem Channel.coIsometryKraus_none_conjTranspose_mul_self (V : ReferenceIsometry r₁ r₂)
    (j₀ : r₁) :
    Matrix.conjTranspose (Channel.coIsometryKraus V j₀ none) *
      Channel.coIsometryKraus V j₀ none =
      V.matrix * Matrix.conjTranspose V.matrix := by
  simp [Channel.coIsometryKraus]

/-- The completion operators annihilate the range of the isometry. -/
theorem Channel.coIsometryKraus_some_mul_isometry (V : ReferenceIsometry r₁ r₂) (j₀ : r₁)
    (j : r₂) :
    Channel.coIsometryKraus V j₀ (some j) * V.matrix = 0 := by
  have hmul : Matrix.conjTranspose V.rangeComplement * V.matrix = 0 := by
    rw [V.rangeComplement_conjTranspose, V.rangeComplement_mul]
  ext z y
  change (∑ t : r₂, (if z = j₀ then star (V.rangeComplement t j) else 0) * V.matrix t y) =
    (0 : ℂ)
  by_cases hz : z = j₀
  · -- The conditional does not reduce by defeq (the decidability instance is a
    -- variable), so the guard is removed entry by entry with `simp`.
    have hentry : (∑ t : r₂,
        (if z = j₀ then star (V.rangeComplement t j) else 0) * V.matrix t y) =
        ∑ t : r₂, star (V.rangeComplement t j) * V.matrix t y := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [hz]
    have hrow : (∑ t : r₂, star (V.rangeComplement t j) * V.matrix t y) =
        (Matrix.conjTranspose V.rangeComplement * V.matrix) j y := by
      refine Eq.trans ?_ (Matrix.mul_apply ..).symm
      refine Finset.sum_congr rfl fun t _ => ?_
      rfl
    rw [hentry, hrow, hmul, Matrix.zero_apply]
  · simp [hz]

/-- Each completion operator composes with itself to a rank-one piece of the
range complement. -/
theorem Channel.coIsometryKraus_some_conjTranspose_mul_self (V : ReferenceIsometry r₁ r₂)
    (j₀ : r₁) (j : r₂) :
    Matrix.conjTranspose (Channel.coIsometryKraus V j₀ (some j)) *
      Channel.coIsometryKraus V j₀ (some j) =
      fun x y => V.rangeComplement x j * star (V.rangeComplement y j) := by
  ext x y
  change (∑ t : r₁,
      star ((if t = j₀ then star (V.rangeComplement x j) else 0)) *
        (if t = j₀ then star (V.rangeComplement y j) else 0)) =
    V.rangeComplement x j * star (V.rangeComplement y j)
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro t _ ht
    simp [ht]
  · intro hnot
    exact absurd (Finset.mem_univ j₀) hnot

/-- Entry form of the product of a completion operator with its adjoint. -/
theorem Channel.coIsometryKraus_some_conjTranspose_mul_self_apply (V : ReferenceIsometry r₁ r₂)
    (j₀ : r₁) (j : r₂) (x y : r₂) :
    (Matrix.conjTranspose (Channel.coIsometryKraus V j₀ (some j)) *
      Channel.coIsometryKraus V j₀ (some j)) x y =
      V.rangeComplement x j * star (V.rangeComplement y j) := by
  rw [Channel.coIsometryKraus_some_conjTranspose_mul_self]

/-- The completion operators sum to the range complement. -/
theorem Channel.sum_coIsometryKraus_some_conjTranspose_mul_self (V : ReferenceIsometry r₁ r₂)
    (j₀ : r₁) :
    (∑ j : r₂, Matrix.conjTranspose (Channel.coIsometryKraus V j₀ (some j)) *
      Channel.coIsometryKraus V j₀ (some j)) = V.rangeComplement := by
  apply Matrix.ext
  intro x y
  -- Entrywise bridge: the sum is pushed inside by a ground instance of
  -- `Matrix.sum_apply`, so no rewrite has to match a matrix-valued metavariable.
  calc ((∑ j : r₂, Matrix.conjTranspose (Channel.coIsometryKraus V j₀ (some j)) *
        Channel.coIsometryKraus V j₀ (some j)) : CMatrix r₂) x y
      = ∑ j : r₂, (Matrix.conjTranspose (Channel.coIsometryKraus V j₀ (some j)) *
        Channel.coIsometryKraus V j₀ (some j)) x y :=
        Matrix.sum_apply x y Finset.univ _
    _ = ∑ j : r₂, V.rangeComplement x j * star (V.rangeComplement y j) :=
        Finset.sum_congr rfl fun j _ =>
          Channel.coIsometryKraus_some_conjTranspose_mul_self_apply V j₀ j x y
    _ = ∑ j : r₂, V.rangeComplement x j * V.rangeComplement j y := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [V.rangeComplement_star]
    _ = (V.rangeComplement * V.rangeComplement) x y := (Matrix.mul_apply ..).symm
    _ = V.rangeComplement x y := by rw [V.rangeComplement_mul_self]

/-- The Kraus family of the co-isometry channel is trace preserving. -/
theorem Channel.coIsometryKrausAdjoint_one (V : ReferenceIsometry r₁ r₂) (j₀ : r₁) :
    MatrixMap.krausAdjoint (Channel.coIsometryKraus V j₀) 1 = 1 := by
  simp only [MatrixMap.krausAdjoint, Matrix.mul_one]
  rw [Fintype.sum_option, Channel.coIsometryKraus_none_conjTranspose_mul_self,
    Channel.sum_coIsometryKraus_some_conjTranspose_mul_self]
  exact V.mul_conjTranspose_add_rangeComplement

/-- The co-isometry channel of a reference isometry: the adjoint of the isometry
on its range, with the off-range part of the input routed to the basis state
`j₀`. -/
def Channel.coIsometry (V : ReferenceIsometry r₁ r₂) (j₀ : r₁) : Channel r₂ r₁ where
  map := MatrixMap.ofKraus (Channel.coIsometryKraus V j₀)
  completelyPositive := MatrixMap.ofKraus_completelyPositive _
  tracePreserving :=
    MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one _ (Channel.coIsometryKrausAdjoint_one V j₀)
  mapsPositive :=
    MatrixMap.isCompletelyPositive_mapsPositive _ (MatrixMap.ofKraus_completelyPositive _)

/-- The underlying matrix map of the co-isometry channel. -/
theorem Channel.coIsometry_map (V : ReferenceIsometry r₁ r₂) (j₀ : r₁) :
    (Channel.coIsometry V j₀).map = MatrixMap.ofKraus (Channel.coIsometryKraus V j₀) :=
  rfl

/-- The co-isometry channel is exact on the range of the isometry. -/
theorem Channel.coIsometry_apply_range (V : ReferenceIsometry r₁ r₂) (j₀ : r₁)
    (X : CMatrix r₁) :
    (Channel.coIsometry V j₀).map (V.matrix * X * Matrix.conjTranspose V.matrix) = X := by
  rw [Channel.coIsometry_map]
  change (∑ k : Option r₂, Channel.coIsometryKraus V j₀ k *
      (V.matrix * X * Matrix.conjTranspose V.matrix) *
      Matrix.conjTranspose (Channel.coIsometryKraus V j₀ k)) = X
  rw [Fintype.sum_option]
  have hnone : Channel.coIsometryKraus V j₀ none *
      (V.matrix * X * Matrix.conjTranspose V.matrix) *
      Matrix.conjTranspose (Channel.coIsometryKraus V j₀ none) = X := by
    simp only [Channel.coIsometryKraus, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [V.isometry, Matrix.mul_one, ← Matrix.mul_assoc, V.isometry, Matrix.one_mul]
  have hsum : (∑ j : r₂, Channel.coIsometryKraus V j₀ (some j) *
      (V.matrix * X * Matrix.conjTranspose V.matrix) *
      Matrix.conjTranspose (Channel.coIsometryKraus V j₀ (some j))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hzero : Channel.coIsometryKraus V j₀ (some j) * V.matrix = 0 :=
      Channel.coIsometryKraus_some_mul_isometry V j₀ j
    have hexp : Channel.coIsometryKraus V j₀ (some j) *
        (V.matrix * X * Matrix.conjTranspose V.matrix) *
        Matrix.conjTranspose (Channel.coIsometryKraus V j₀ (some j)) =
        (Channel.coIsometryKraus V j₀ (some j) * V.matrix) *
          (X * Matrix.conjTranspose V.matrix *
            Matrix.conjTranspose (Channel.coIsometryKraus V j₀ (some j))) := by
      simp only [Matrix.mul_assoc]
    rw [hexp, hzero, Matrix.zero_mul]
  rw [hnone, hsum, add_zero]

/-- The co-isometry channel is exact on the range of the isometry also when the
isometry acts on the reference factor of a bipartite system. -/
theorem Channel.coIsometry_prod_id_applyMatrix (V : ReferenceIsometry r₁ r₂) (j₀ : r₁)
    {s : Type w} [Fintype s] [DecidableEq s] (X : CMatrix (Prod r₁ s)) :
    MatrixMap.kron (Channel.coIsometry V j₀).map (Channel.idChannel s).map
        (V.applyMatrix X) = X := by
  ext br br'
  rw [MatrixMap.kron_idChannel_apply_slice]
  have hslice : (fun i i' => V.applyMatrix X (i, br.2) (i', br'.2)) =
      V.matrix * ReferenceIsometry.targetBlock X br.2 br'.2 *
        Matrix.conjTranspose V.matrix :=
    rfl
  rw [hslice, Channel.coIsometry_apply_range]
  rfl

end CoIsometry

end

end QIT
