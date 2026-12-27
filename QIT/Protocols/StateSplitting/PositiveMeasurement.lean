/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Measurements.Projective
public import QIT.Protocols.Embezzling.Controlled

/-!
# Completing a projective measurement on retained outcomes

A protocol can omit zero-weight or discarded branches. Assigning the missing
subspace to one retained outcome completes the measurement on the full space
and preserves its action on every retained source branch.
-/

@[expose] public section

namespace QIT.SplittingReversal

noncomputable section

universe u v w

variable {ap : Type u} {ι : Type v}
variable [DecidableEq ap] [Fintype ι] [DecidableEq ι]

/-- Complete a finite family of orthogonal projectors by assigning the
complement to a distinguished label. -/
def completedProjector (P : ι → CMatrix ap) (i₀ i : ι) : CMatrix ap :=
  if i = i₀ then P i + (1 - ∑ j, P j) else P i

theorem completedProjector_apply (P : ι → CMatrix ap) (i₀ i : ι) :
    completedProjector P i₀ i =
      if i = i₀ then P i + (1 - ∑ j, P j) else P i := rfl

theorem completedProjector_eq_self (P : ι → CMatrix ap) {i₀ i : ι}
    (hi : i ≠ i₀) : completedProjector P i₀ i = P i := by
  simp [completedProjector, hi]

theorem completedProjector_eq_add (P : ι → CMatrix ap) (i₀ : ι) :
    completedProjector P i₀ i₀ = P i₀ + (1 - ∑ j, P j) := by
  simp [completedProjector]

theorem completedProjector_hermitian
    (P : ι → CMatrix ap) (hP : ∀ i, (P i).IsHermitian)
    (hsumHermitian : (∑ j, P j).IsHermitian) (i₀ i : ι) :
    (completedProjector P i₀ i).IsHermitian := by
  by_cases hi : i = i₀
  · subst i
    rw [completedProjector_eq_add]
    exact (hP i₀).add (Matrix.isHermitian_one.sub hsumHermitian)
  · rw [completedProjector_eq_self P hi]
    exact hP i

/-- Idempotence of the tail-augmented distinguished projector follows from
orthogonality to every other active projector. -/
theorem completedProjector_idempotent [Fintype ap]
    (P : ι → CMatrix ap) (hP : ∀ i, (P i).IsHermitian)
    (hP2 : ∀ i, P i * P i = P i)
    (horth : ∀ {i j : ι}, i ≠ j → P i * P j = 0)
    (i₀ i : ι) : completedProjector P i₀ i * completedProjector P i₀ i =
      completedProjector P i₀ i := by
  by_cases hi : i = i₀
  · subst i
    rw [completedProjector_eq_add]
    have hcross : P i₀ * (1 - ∑ j, P j) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sum]
      have hs : (∑ j, P i₀ * P j) = P i₀ := by
        rw [Finset.sum_eq_single i₀]
        · exact hP2 i₀
        · intro j _ hj
          exact horth (Ne.symm hj)
        · intro h
          exact False.elim (h (Finset.mem_univ i₀))
      rw [hs, sub_self]
    have hcross' : (1 - ∑ j, P j) * P i₀ = 0 := by
      have ht := congrArg Matrix.conjTranspose hcross
      rw [Matrix.conjTranspose_mul, (hP i₀).eq] at ht
      have hsumH : Matrix.conjTranspose (∑ j, P j) = ∑ j, P j := by
        rw [Matrix.conjTranspose_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact (hP j).eq
      simpa [Matrix.conjTranspose_sub, hsumH] using ht
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hP2, hcross, hcross']
    simp only [zero_add, add_zero]
    have hright : (∑ j, P j) * (1 - ∑ j, P j) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one]
      have hdiag : (∑ j, P j) * (∑ j, P j) = ∑ j, P j := by
        rw [Matrix.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Matrix.mul_sum, Finset.sum_eq_single j]
        · exact hP2 j
        · intro k _ hk
          exact horth (Ne.symm hk)
        · intro h
          exact False.elim (h (Finset.mem_univ j))
      rw [hdiag, sub_self]
    rw [Matrix.sub_mul, Matrix.one_mul, hright]
    abel
  · rw [completedProjector_eq_self P hi]
    exact hP2 i

/-- The enlarged family sums to the identity, including when the original
family omits zero-weight and discarded bins. -/
theorem completedProjector_sum (P : ι → CMatrix ap) (i₀ : ι) :
    (∑ i, completedProjector P i₀ i) = 1 := by
  classical
  calc
    (∑ i, completedProjector P i₀ i) =
        (∑ i, P i) + (1 - ∑ j, P j) := by
      rw [← Finset.sum_erase_add Finset.univ P (Finset.mem_univ i₀),
        ← Finset.sum_erase_add Finset.univ (completedProjector P i₀)
          (Finset.mem_univ i₀)]
      rw [completedProjector_eq_add]
      have herase : (∑ i ∈ Finset.univ.erase i₀, completedProjector P i₀ i) =
          ∑ i ∈ Finset.univ.erase i₀, P i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact completedProjector_eq_self P (Finset.mem_erase.mp hi).1
      rw [herase]
      have hsplit : (∑ i, P i) = P i₀ + ∑ i ∈ Finset.univ.erase i₀, P i :=
        (Finset.sum_erase_add Finset.univ P (Finset.mem_univ i₀)).symm.trans
          (add_comm _ _)
      rw [hsplit]
      abel
    _ = 1 := by abel

variable {κ : Type w} [Fintype κ] [Fintype ap] [Nonempty ι]
variable (P : ProjectiveMeasurement κ ap) (I : ι ↪ κ)

/-- Complete the retained effects by assigning their orthogonal complement
to a fixed retained label. -/
def completeMeasurement : ProjectiveMeasurement ι ap := by
  let i₀ : ι := Classical.choice inferInstance
  let F := fun i => P.effects (I i)
  have hF : ∀ i, (F i).IsHermitian := fun i => P.isHermitian _
  have hsum : (∑ i, F i).IsHermitian := by
    change Matrix.conjTranspose (∑ i, F i) = _
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => (hF i).eq
  have hH := completedProjector_hermitian F hF hsum i₀
  have h2 := completedProjector_idempotent F hF (fun _ => P.idempotent _)
    (fun {_ _} h => P.orthogonal _ _ (I.injective.ne h)) i₀
  have h1 := completedProjector_sum F i₀
  exact {
    effects := completedProjector F i₀
    isHermitian := hH
    idempotent := h2
    orthogonal := fun _ _ h => spectralProjector_mul_eq_zero _ hH h2 h1 h
    sum_eq_one := h1 }

/-- The completed measurement reads each retained projector exactly. -/
theorem completeMeasurement_mul_effect (i j : ι) :
    (completeMeasurement P I).effects i * P.effects (I j) =
      if i = j then P.effects (I j) else 0 := by
  have hs : (1 - ∑ k, P.effects (I k)) * P.effects (I j) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul, Finset.sum_eq_single j]
    · rw [P.idempotent, sub_self]
    · intro k _ hk
      exact P.orthogonal _ _ (I.injective.ne hk)
    · simp
  have he : P.effects (I i) * P.effects (I j) =
      if i = j then P.effects (I j) else 0 := by
    split
    · subst i
      exact P.idempotent _
    · rename_i h
      exact P.orthogonal _ _ (I.injective.ne h)
  change completedProjector (fun k => P.effects (I k)) (Classical.choice inferInstance) i * _ = _
  rw [completedProjector_apply]
  split
  · rw [Matrix.add_mul, hs, add_zero, he]
  · exact he

end

end QIT.SplittingReversal
