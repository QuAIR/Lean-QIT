/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Basic
public import QIT.Protocols.ReverseShannon.Symmetrization
public import QIT.Protocols.Embezzling.Basic
public import QIT.Protocols.Embezzling.Controlled
public import QIT.Measurements.Instrument
public import QIT.Measurements.Projective
public import QIT.Protocols.LOCC.Construction

/-!
# Reverse Shannon simulation — Permutation Control
-/

@[expose] public section

open QIT
open scoped ComplexOrder MatrixOrder BigOperators

noncomputable section

namespace QIT.ReverseShannonPermutation

universe u v w l

/-! ### Pure bipartite seed vectors -/

section Seed

variable {L : Type l} [Fintype L] [DecidableEq L]

/-- Amplitude of the pure bipartite seed `∑_l √(w l) |l,l⟩`. -/
def seedAmp (w : L → ℝ) : Prod L L → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt (w p.1) : ℝ) : ℂ) else 0

omit [Fintype L] in
theorem seedAmp_star (w : L → ℝ) (p : Prod L L) :
    star (seedAmp w p) = seedAmp w p := by
  unfold seedAmp
  split_ifs <;> simp

omit [Fintype L] in
theorem seedAmp_mul_star (w : L → ℝ) (hw : ∀ l, 0 ≤ w l) (p : Prod L L) :
    seedAmp w p * star (seedAmp w p) = if p.1 = p.2 then (w p.1 : ℂ) else 0 := by
  unfold seedAmp
  by_cases h : p.1 = p.2
  · rw [ite_eq_left h, ite_eq_left h]
    rw [show star (((Real.sqrt (w p.1) : ℝ) : ℂ)) =
        ((Real.sqrt (w p.1) : ℝ) : ℂ) by simp]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw p.1)]
  · simp [h]

/-- The pure bipartite seed vector `∑_l √(w l) |l,l⟩` on `L × L`. -/
def seedVector (w : L → ℝ) (hw : ∀ l, 0 ≤ w l) (hsum : ∑ l, w l = 1) :
    PureVector (Prod L L) where
  amp := seedAmp w
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    change (∑ p : Prod L L, seedAmp w p * star (seedAmp w p)) = 1
    simp_rw [seedAmp_mul_star w hw]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ l : L,
        (∑ l' : L, (if l = l' then (w l : ℂ) else 0)) = (w l : ℂ) := by
      intro l
      rw [Finset.sum_eq_single l]
      · simp
      · intro b _ hb
        have hne : l ≠ b := fun h => hb h.symm
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ l) hnot
    simp_rw [hinner]
    exact_mod_cast hsum

/-- Entry formula for the seed state matrix. -/
theorem seedVector_state_matrix_apply (w : L → ℝ) (hw : ∀ l, 0 ≤ w l)
    (hsum : ∑ l, w l = 1) (p q : Prod L L) :
    (seedVector w hw hsum).state.matrix p q = seedAmp w p * seedAmp w q := by
  rw [PureVector.state_matrix_apply]
  change seedAmp w p * star (seedAmp w q) = seedAmp w p * seedAmp w q
  rw [seedAmp_star]

/-- Entry formula when Alice's seed index is fixed to the same label on both
sides of the matrix. -/
theorem seedVector_state_matrix_fixed_left (w : L → ℝ) (hw : ∀ l, 0 ≤ w l)
    (hsum : ∑ l, w l = 1) (l lB lB' : L) :
    (seedVector w hw hsum).state.matrix (l, lB) (l, lB') =
      (if l = lB then ((Real.sqrt (w l) : ℝ) : ℂ) else 0) *
        (if l = lB' then ((Real.sqrt (w l) : ℝ) : ℂ) else 0) := by
  rw [seedVector_state_matrix_apply]
  unfold seedAmp
  by_cases h : l = lB <;> by_cases h' : l = lB' <;> simp [h, h']

/-- When both Bob-side labels equal Alice's label, the seed matrix entry is the
weight `w l`. -/
theorem seedVector_state_matrix_agreement (w : L → ℝ) (hw : ∀ l, 0 ≤ w l)
    (hsum : ∑ l, w l = 1) (l : L) :
    (seedVector w hw hsum).state.matrix (l, l) (l, l) = (w l : ℂ) := by
  rw [seedVector_state_matrix_fixed_left]
  have h1 : (if l = l then ((Real.sqrt (w l) : ℝ) : ℂ) else 0) =
      ((Real.sqrt (w l) : ℝ) : ℂ) := by simp
  rw [h1]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw l)]

/-- The uniform seed on a permutation group is the canonical maximally
entangled vector with the identity pairing. -/
theorem seedVector_uniform_eq_maximallyEntangled {n : ℕ} :
    seedVector (Channel.uniformPermutationWeights n)
        (Channel.uniformPermutationWeights_nonneg n)
        (Channel.uniformPermutationWeights_sum n) =
      PureVector.maximallyEntangled (Equiv.refl (Equiv.Perm (Fin n))) := by
  apply PureVector.amp_ext
  intro p
  change seedAmp (Channel.uniformPermutationWeights n) p =
    (PureVector.maximallyEntangled (Equiv.refl (Equiv.Perm (Fin n)))).amp p
  unfold seedAmp Channel.uniformPermutationWeights
  rw [PureVector.maximallyEntangled_amp]
  by_cases h : p.1 = p.2
  · rw [ite_eq_left h]
    have hR : (Equiv.refl (Equiv.Perm (Fin n))) p.1 = p.2 := by simpa using h
    rw [ite_eq_left hR]
    have hsq : Real.sqrt ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) =
        (Real.sqrt (Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ :=
      Real.sqrt_inv _
    rw [hsq, Complex.ofReal_inv]
  · rw [ite_eq_right h]
    have hR : ¬ (Equiv.refl (Equiv.Perm (Fin n))) p.1 = p.2 := by simpa using h
    rw [ite_eq_right hR]

end Seed

/-! ### Basis dephasing -/

section Dephasing

variable {L : Type l} [Fintype L] [DecidableEq L]

/-- The computational-basis projector onto a single label. -/
def basisProjector (l : L) : CMatrix L := Matrix.single l l (1 : ℂ)

/-- Complete dephasing in the computational basis, keeping the label register. -/
def basisDephasingMap : MatrixMap L L :=
  MatrixMap.ofKraus (fun l : L => basisProjector l)

private theorem basisProjector_mul_conj (l : L) (Y : CMatrix L) (i j : L) :
    (basisProjector l * Y * Matrix.conjTranspose (basisProjector l)) i j =
      if i = l ∧ j = l then Y l l else 0 := by
  unfold basisProjector
  have hconj : Matrix.conjTranspose (Matrix.single l l (1 : ℂ)) =
      Matrix.single l l (1 : ℂ) := by
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases ha : l = a <;> by_cases hb : l = b <;> simp [ha, hb, and_comm]
  rw [hconj]
  have hleft : ∀ k : L,
      (Matrix.single l l (1 : ℂ) * Y) i k = if i = l then Y l k else 0 := by
    intro k
    rw [Matrix.mul_apply]
    by_cases hi : i = l
    · rw [ite_eq_left hi]
      have hsingle : ∀ x : L, Matrix.single l l (1 : ℂ) i x =
          if x = l then 1 else 0 := by
        intro x
        rw [Matrix.single_apply]
        by_cases hx : x = l
        · rw [ite_eq_left ⟨hi.symm, hx.symm⟩, ite_eq_left hx]
        · rw [ite_eq_right (by intro h; exact hx h.2.symm), ite_eq_right hx]
      simp_rw [hsingle]
      rw [Finset.sum_eq_single l]
      · simp
      · intro x _ hx
        simp [hx]
      · intro hnot
        exact absurd (Finset.mem_univ l) hnot
    · rw [ite_eq_right hi]
      have hil : l ≠ i := fun h => hi h.symm
      have hsingle : ∀ x : L, Matrix.single l l (1 : ℂ) i x = 0 := by
        intro x
        rw [Matrix.single_apply]
        have hnot : ¬ (l = i ∧ l = x) := by
          intro h; exact hil h.1
        rw [ite_eq_right hnot]
      simp [hsingle]
  rw [Matrix.mul_apply]
  simp_rw [hleft, Matrix.single_apply]
  by_cases hi : i = l <;> by_cases hj : j = l
  · rw [ite_eq_left ⟨hi, hj⟩]
    rw [Finset.sum_eq_single l]
    · simp [hi, hj]
    · intro k _ hk
      have hlk : l ≠ k := fun h => hk h.symm
      simp [hi, hj, hlk]
    · intro hnot; exact absurd (Finset.mem_univ l) hnot
  · have hlj : l ≠ j := fun h => hj h.symm
    rw [ite_eq_right (by intro h; exact hj h.2)]
    apply Finset.sum_eq_zero
    intro k _
    simp [hi, hlj]
  · rw [ite_eq_right (by intro h; exact hi h.1)]
    apply Finset.sum_eq_zero
    intro k _
    simp [hi, hj]
  · rw [ite_eq_right (by intro h; exact hi h.1)]
    apply Finset.sum_eq_zero
    intro k _
    simp [hi]

theorem basisDephasingMap_apply (Y : CMatrix L) (i j : L) :
    basisDephasingMap Y i j = if i = j then Y i i else 0 := by
  unfold basisDephasingMap
  rw [MatrixMap.ofKraus]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply]
  have hterm : ∀ l : L,
      (basisProjector l * Y * Matrix.conjTranspose (basisProjector l)) i j =
        if i = l ∧ j = l then Y l l else 0 := fun l =>
    basisProjector_mul_conj l Y i j
  simp_rw [hterm]
  by_cases h : i = j
  · subst h
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      have hil : i ≠ l := fun hh => hl hh.symm
      simp [hil]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro l _
    have h1 : ¬ (i = l ∧ j = l) := by
      intro hh; exact h (hh.1.trans hh.2.symm)
    simp [h1]

theorem basisDephasingMap_apply_self (Y : CMatrix L) (i : L) :
    basisDephasingMap Y i i = Y i i := by
  rw [basisDephasingMap_apply]; simp

theorem basisDephasingMap_completelyPositive :
    MatrixMap.IsCompletelyPositive (a := L) (b := L) basisDephasingMap :=
  MatrixMap.ofKraus_completelyPositive (fun l : L => basisProjector l)

theorem basisDephasingMap_tracePreserving :
    MatrixMap.IsTracePreserving (a := L) (b := L) basisDephasingMap := by
  intro Y
  change (∑ i : L, basisDephasingMap Y i i) = ∑ i : L, Y i i
  exact Finset.sum_congr rfl fun i _ => basisDephasingMap_apply_self Y i

theorem basisDephasingMap_mapsPositive :
    ∀ X : CMatrix L, X.PosSemidef → (basisDephasingMap X).PosSemidef :=
  MatrixMap.ofKraus_mapsPositive (fun l : L => basisProjector l)

/-- The computational-basis dephasing channel. -/
def basisDephasingChannel : Channel L L where
  map := basisDephasingMap
  completelyPositive := basisDephasingMap_completelyPositive
  tracePreserving := basisDephasingMap_tracePreserving
  mapsPositive := basisDephasingMap_mapsPositive

@[simp]
theorem basisDephasingChannel_map (Y : CMatrix L) :
    basisDephasingChannel.map Y = basisDephasingMap Y := rfl

/-- Dephasing a matrix on `X × L` in the `L` factor keeps only its diagonal
`L`-blocks. -/
theorem id_prod_basisDephasing_apply_apply
    {X : Type u} [Fintype X] [DecidableEq X] (Y : CMatrix (Prod X L))
    (x : X) (l : L) (x' : X) (l' : L) :
    ((Channel.idChannel X).prod basisDephasingChannel).map Y ((x, l)) ((x', l')) =
      if l = l' then Y ((x, l)) ((x', l')) else 0 := by
  change (MatrixMap.kron (Channel.idChannel X).map basisDephasingMap) Y
    ((x, l)) ((x', l')) = _
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  have hdeph := basisDephasingMap_apply
    (fun j j' : L => Y ((x, l).1, j) ((x', l').1, j')) (x, l).2 (x', l').2
  rw [hdeph]
  by_cases h : l = l'
  · simp [h]
  · simp [h]

end Dephasing

/-! ### Controlled permutation channel -/

section ControlledPermutation

variable {a : Type u} [Fintype a] [DecidableEq a]
variable {S : Type v} [Fintype S] [DecidableEq S]
variable {L : Type l} [Fintype L] [DecidableEq L]

omit [Fintype a] in
/-- Entry formula for the tensor-power permutation matrix. -/
theorem permutationMatrix_apply_eq (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x y : TensorPower a n) :
    permutationMatrix (a := a) n σ x y =
      if y = permEquiv (a := a) n σ x then 1 else 0 := by
  unfold permutationMatrix Equiv.Perm.permMatrix
  rw [PEquiv.toMatrix_toPEquiv_apply]
  simp only [Pi.single_apply]

/-- Kraus operator for the `l`-th branch of the controlled permutation: it
projects the label register onto `l` and applies the permutation `act l` on the
active tensor-power factor, leaving the spectator `S` untouched. -/
def permControlledKraus (n : ℕ) (act : L → Equiv.Perm (Fin n)) (l : L) :
    Matrix (Prod (TensorPower a n) S)
      (Prod (Prod (TensorPower a n) S) L) ℂ :=
  fun out inp =>
    if inp.2 = l ∧ out.2 = inp.1.2 then
      permutationMatrix (a := a) n (act l) out.1 inp.1.1
    else 0

/-- The controlled permutation matrix map: measure/dephase the label `L` and
apply the label-dependent permutation on the active factor. -/
def permControlledMap (n : ℕ) (act : L → Equiv.Perm (Fin n)) :
    MatrixMap (Prod (Prod (TensorPower a n) S) L) (Prod (TensorPower a n) S) :=
  MatrixMap.ofKraus (fun l => permControlledKraus (a := a) n (S := S) act l)

omit [Fintype a] [Fintype S] [Fintype L] in
/-- Entry formula for a controlled-permutation Kraus operator. -/
theorem permControlledKraus_apply (n : ℕ) (act : L → Equiv.Perm (Fin n))
    (l : L) (out : Prod (TensorPower a n) S)
    (inp : Prod (Prod (TensorPower a n) S) L) :
    permControlledKraus (a := a) n (S := S) act l out inp =
      if inp = ((permEquiv (a := a) n (act l) out.1, out.2), l) then 1 else 0 := by
  unfold permControlledKraus
  rw [permutationMatrix_apply_eq]
  by_cases h : inp.2 = l ∧ out.2 = inp.1.2
  · rw [ite_eq_left h]
    by_cases hy : inp.1.1 = permEquiv (a := a) n (act l) out.1
    · rw [ite_eq_left hy, ite_eq_left]
      rcases inp with ⟨⟨b, s⟩, l0⟩
      simp only [Prod.mk.injEq] at h hy ⊢
      exact ⟨⟨hy, h.2.symm⟩, h.1⟩
    · rw [ite_eq_right hy, ite_eq_right]
      intro hEq
      rcases inp with ⟨⟨b, s⟩, l0⟩
      simp only [Prod.mk.injEq] at hEq
      exact hy hEq.1.1
  · rw [ite_eq_right h]
    rw [ite_eq_right]
    intro hEq
    rcases inp with ⟨⟨b, s⟩, l0⟩
    simp only [Prod.mk.injEq] at hEq
    exact h ⟨hEq.2, hEq.1.2.symm⟩

private theorem permControlledKraus_conj_entry
    (n : ℕ) (act : L → Equiv.Perm (Fin n)) (l : L)
    (Y : CMatrix (Prod (Prod (TensorPower a n) S) L))
    (out out' : Prod (TensorPower a n) S) :
    (permControlledKraus (a := a) n (S := S) act l * Y *
        Matrix.conjTranspose (permControlledKraus (a := a) n (S := S) act l))
        out out' =
      Y ((permEquiv (a := a) n (act l) out.1, out.2), l)
        ((permEquiv (a := a) n (act l) out'.1, out'.2), l) := by
  rw [Matrix.mul_apply]
  have hKY : ∀ p : Prod (Prod (TensorPower a n) S) L,
      (permControlledKraus (a := a) n (S := S) act l * Y) out p =
        Y ((permEquiv (a := a) n (act l) out.1, out.2), l) p := by
    intro p
    rw [Matrix.mul_apply, Finset.sum_eq_single
      ((permEquiv (a := a) n (act l) out.1, out.2), l)]
    · simp [permControlledKraus_apply]
    · intro inp _ hinp
      simp [permControlledKraus_apply, hinp]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  simp_rw [hKY]
  have hKcol : ∀ p : Prod (Prod (TensorPower a n) S) L,
      (Matrix.conjTranspose (permControlledKraus (a := a) n (S := S) act l)) p out' =
        if p = ((permEquiv (a := a) n (act l) out'.1, out'.2), l)
          then (1 : ℂ) else 0 := by
    intro p
    rw [Matrix.conjTranspose_apply, permControlledKraus_apply]
    split_ifs <;> simp
  simp_rw [hKcol]
  rw [Finset.sum_eq_single ((permEquiv (a := a) n (act l) out'.1, out'.2), l)]
  · simp
  · intro p _ hp
    simp [hp]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- Entry formula for the controlled permutation map. -/
theorem permControlledMap_apply_entry
    (n : ℕ) (act : L → Equiv.Perm (Fin n))
    (Y : CMatrix (Prod (Prod (TensorPower a n) S) L))
    (out out' : Prod (TensorPower a n) S) :
    permControlledMap (a := a) n (S := S) act Y out out' =
      ∑ l : L, Y ((permEquiv (a := a) n (act l) out.1, out.2), l)
        ((permEquiv (a := a) n (act l) out'.1, out'.2), l) := by
  unfold permControlledMap
  rw [MatrixMap.ofKraus]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact permControlledKraus_conj_entry n act l Y out out'

theorem permControlledMap_completelyPositive (n : ℕ)
    (act : L → Equiv.Perm (Fin n)) :
    MatrixMap.IsCompletelyPositive (permControlledMap (a := a) n (S := S) act) :=
  MatrixMap.ofKraus_completelyPositive
    (fun l => permControlledKraus (a := a) n (S := S) act l)

theorem permControlledMap_tracePreserving (n : ℕ)
    (act : L → Equiv.Perm (Fin n)) :
    MatrixMap.IsTracePreserving (permControlledMap (a := a) n (S := S) act) := by
  intro Y
  change (permControlledMap (a := a) n (S := S) act Y).trace = Y.trace
  simp only [Matrix.trace, Matrix.diag, permControlledMap_apply_entry]
  rw [Fintype.sum_prod_type]
  calc
    (∑ x : TensorPower a n, ∑ s : S, ∑ l : L,
        Y ((permEquiv (a := a) n (act l) x, s), l)
          ((permEquiv (a := a) n (act l) x, s), l)) =
      ∑ x : TensorPower a n, ∑ l : L, ∑ s : S,
        Y ((permEquiv (a := a) n (act l) x, s), l)
          ((permEquiv (a := a) n (act l) x, s), l) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ l : L, ∑ x : TensorPower a n, ∑ s : S,
        Y ((permEquiv (a := a) n (act l) x, s), l)
          ((permEquiv (a := a) n (act l) x, s), l) := Finset.sum_comm
    _ = ∑ l : L, ∑ x' : TensorPower a n, ∑ s : S,
        Y ((x', s), l) ((x', s), l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        exact Equiv.sum_comp (permEquiv (a := a) n (act l))
          (fun x' => ∑ s : S, Y ((x', s), l) ((x', s), l))
    _ = ∑ l : L, ∑ xs : Prod (TensorPower a n) S,
        Y (xs, l) (xs, l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        exact (Fintype.sum_prod_type
          (fun xs : Prod (TensorPower a n) S => Y (xs, l) (xs, l))).symm
    _ = ∑ xs : Prod (TensorPower a n) S, ∑ l : L,
        Y (xs, l) (xs, l) := Finset.sum_comm
    _ = ∑ t : Prod (Prod (TensorPower a n) S) L, Y t t :=
        (Fintype.sum_prod_type
          (fun t : Prod (Prod (TensorPower a n) S) L => Y t t)).symm

/-- The controlled permutation channel. -/
def permControlledChannel (n : ℕ) (act : L → Equiv.Perm (Fin n)) :
    Channel (Prod (Prod (TensorPower a n) S) L) (Prod (TensorPower a n) S) where
  map := permControlledMap (a := a) n (S := S) act
  completelyPositive := permControlledMap_completelyPositive n act
  tracePreserving := permControlledMap_tracePreserving n act
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _
    (permControlledMap_completelyPositive n act)

@[simp]
theorem permControlledChannel_map (n : ℕ) (act : L → Equiv.Perm (Fin n))
    (Y : CMatrix (Prod (Prod (TensorPower a n) S) L)) :
    (permControlledChannel (a := a) (S := S) n act).map Y =
      permControlledMap (a := a) n (S := S) act Y := rfl

end ControlledPermutation

end QIT.ReverseShannonPermutation
