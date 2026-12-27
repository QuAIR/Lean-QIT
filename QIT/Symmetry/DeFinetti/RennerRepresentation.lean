/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Symmetry.DeFinetti.RennerBarycenter

/-!
# Renner's finite de-Finetti representation

This module develops the Gamma/profile and combinatorial estimates behind the
finite supported-subnormalized representation theorem
[Renner2007SymmetryIndependence, sub.tex:619-632]. The arithmetic estimates follow the
source proof route [Renner2007SymmetryIndependence, sub.tex:919-988], with binomial ratios
used instead of factorial expressions involving truncated natural subtraction.
-/

@[expose] public section

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

open MeasureTheory

/-- The untwirled operator whose trace against the symmetric projection defines
Renner's real Gamma scalar [Renner2007SymmetryIndependence, sub.tex:919-988]. -/
def rennerGammaSeed (ν : PureVector a) (m k r : ℕ) :
    CMatrix (TensorPower a ((m + r) + k)) :=
  ((Matrix.kronecker
      ((1 : CMatrix (TensorPower a (m + r))) -
        rennerMIIDProjectorId (a := a) m r ν)
      (rennerMIIDProjectorIdZero (a := a) k ν)).submatrix
        (tensorPowerTakeDropEquiv a (m + r) k)
        (tensorPowerTakeDropEquiv a (m + r) k))

/-- Renner's scalar as a real trace average over the symmetric subspace. -/
def rennerGammaScalar [Nonempty a] (ν : PureVector a) (m k r : ℕ) : ℝ :=
  (symmetricProjectionMatrix (a := a) ((m + r) + k) *
      rennerGammaSeed (a := a) ν m k r).trace.re /
    (Fintype.card (TensorPowerProfile a ((m + r) + k)) : ℝ)

theorem rennerGammaSeed_posSemidef (ν : PureVector a) (m k r : ℕ) :
    (rennerGammaSeed (a := a) ν m k r).PosSemidef := by
  unfold rennerGammaSeed
  apply Matrix.PosSemidef.submatrix
  have hle := rennerMIIDProjectorFor_le_one (a := a) (m := m) (r := r) ν
  rw [Matrix.le_iff] at hle
  exact hle.kronecker (rennerMIIDProjectorIdZero_posSemidef (a := a) k ν)

theorem rennerGammaSeed_isHermitian (ν : PureVector a) (m k r : ℕ) :
    (rennerGammaSeed (a := a) ν m k r).IsHermitian :=
  (rennerGammaSeed_posSemidef (a := a) ν m k r).isHermitian

theorem rennerGammaScalar_nonneg [Nonempty a] (ν : PureVector a) (m k r : ℕ) :
    0 ≤ rennerGammaScalar (a := a) ν m k r := by
  apply div_nonneg
  · exact cMatrix_trace_mul_posSemidef_re_nonneg
      (symmetricProjectionMatrix_posSemidef (a := a) ((m + r) + k))
      (rennerGammaSeed_posSemidef (a := a) ν m k r)
  · positivity

theorem rennerGammaMatrix_eq_twirl_seed [Nonempty a]
    (ν : PureVector a) (m k r : ℕ) :
    rennerGammaMatrix (a := a) ν m k r =
      unitaryTwirl ((m + r) + k) (rennerGammaSeed (a := a) ν m k r) := rfl

/-- Schur scalarization identifies the complex coefficient with the real Gamma
scalar, including the zero-scalar case. -/
theorem rennerGammaMatrix_mul_symmetricProjectionMatrix [Nonempty a]
    (ν : PureVector a) (m k r : ℕ) :
    rennerGammaMatrix (a := a) ν m k r *
        symmetricProjectionMatrix (a := a) ((m + r) + k) =
      (rennerGammaScalar (a := a) ν m k r : ℂ) •
        symmetricProjectionMatrix (a := a) ((m + r) + k) := by
  rw [rennerGammaMatrix_eq_twirl_seed,
    unitaryTwirl_mul_symmetricProjectionMatrix_eq_trace_smul]
  have him : (symmetricProjectionMatrix (a := a) ((m + r) + k) *
      rennerGammaSeed (a := a) ν m k r).trace.im = 0 :=
    trace_mul_isHermitian_im_eq_zero
      (symmetricProjectionMatrix_posSemidef (a := a) ((m + r) + k)).isHermitian
      (rennerGammaSeed_isHermitian (a := a) ν m k r)
  have hreal : (symmetricProjectionMatrix (a := a) ((m + r) + k) *
      rennerGammaSeed (a := a) ν m k r).trace =
      (((symmetricProjectionMatrix (a := a) ((m + r) + k) *
        rennerGammaSeed (a := a) ν m k r).trace.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [symmetricProjectionMatrix_trace_eq_profile_card, hreal]
  simp [rennerGammaScalar]

namespace State

/-- The Haar defect has exact unnormalized trace norm `dimSym^k * γ`
[Renner2007SymmetryIndependence, sub.tex:919-988]. -/
theorem rennerDefect_traceNorm_eq_dim_mul_gamma [Nonempty a] {m k r : ℕ}
    (ρ : State (TensorPower a ((m + r) + k))) (ν : PureVector a)
    (hρ : ρ.SupportedOnSymmetricSubspace (a := a)) :
    traceNorm
        (∫ U : Matrix.unitaryGroup a ℂ,
          ((1 : CMatrix (TensorPower a (m + r))) -
            rennerMIIDProjector (a := a) m r ν U) *
            ρ.rennerRhoUMatrix (a := a) (n := m + r) (k := k) ν U
          ∂unitaryHaarMeasure (a := a)) =
      (Fintype.card (TensorPowerProfile a k) : ℝ) *
        rennerGammaScalar (a := a) ν m k r := by
  let P : CMatrix (TensorPower a ((m + r) + k)) :=
    symmetricProjectionMatrix (a := a) ((m + r) + k)
  let e := tensorPowerTakeDropEquiv a (m + r) k
  have hsandwich : P * ρ.matrix * P = ρ.matrix := by
    simpa [P] using State.symmetricProjectionMatrix_sandwich_of_supported (a := a) hρ
  have hscalar :
      rennerGammaMatrix (a := a) ν m k r * P =
        (rennerGammaScalar (a := a) ν m k r : ℂ) • P := by
    simpa [P] using rennerGammaMatrix_mul_symmetricProjectionMatrix
      (a := a) ν m k r
  have hGamma : rennerGammaMatrix (a := a) ν m k r * ρ.matrix =
      (rennerGammaScalar (a := a) ν m k r : ℂ) • ρ.matrix := by
    calc
      rennerGammaMatrix (a := a) ν m k r * ρ.matrix =
          rennerGammaMatrix (a := a) ν m k r * (P * ρ.matrix * P) :=
        congrArg (fun X => rennerGammaMatrix (a := a) ν m k r * X) hsandwich.symm
      _ = (rennerGammaMatrix (a := a) ν m k r * P) * ρ.matrix * P := by
        noncomm_ring
      _ = ((rennerGammaScalar (a := a) ν m k r : ℂ) • P) * ρ.matrix * P := by
        rw [hscalar]
      _ = (rennerGammaScalar (a := a) ν m k r : ℂ) • (P * ρ.matrix * P) := by
        simp [Matrix.mul_assoc]
      _ = (rennerGammaScalar (a := a) ν m k r : ℂ) • ρ.matrix := by
        rw [hsandwich]
  have hsplit :
      (rennerGammaMatrix (a := a) ν m k r).submatrix e.symm e.symm *
          (ρ.reindex e).matrix =
        (rennerGammaScalar (a := a) ν m k r : ℂ) • (ρ.reindex e).matrix := by
    have h := congrArg
      (fun X : CMatrix (TensorPower a ((m + r) + k)) => X.submatrix e.symm e.symm)
      hGamma
    rw [← Matrix.submatrix_mul_equiv
      (rennerGammaMatrix (a := a) ν m k r) ρ.matrix e.symm e.symm e.symm] at h
    rw [Matrix.submatrix_smul] at h
    simpa [State.reindex_matrix, e] using h
  rw [rennerProjectedFamily_gamma_rewrite]
  change traceNorm (((Fintype.card (TensorPowerProfile a k) : ℝ) : ℂ) •
    partialTraceB ((rennerGammaMatrix (a := a) ν m k r).submatrix e.symm e.symm *
      (ρ.reindex e).matrix)) = _
  rw [hsplit, partialTraceB_smul]
  rw [← State.traceOutLastK_matrix (a := a) ρ]
  rw [traceNorm_real_smul_eq (by positivity :
      0 ≤ (Fintype.card (TensorPowerProfile a k) : ℝ)),
    traceNorm_real_smul_eq (rennerGammaScalar_nonneg (a := a) ν m k r),
    traceNorm_posSemidef_eq_trace_re _ (ρ.traceOutLastK (a := a) (n := m + r) (k := k)).pos,
    (ρ.traceOutLastK (a := a) (n := m + r) (k := k)).trace_re_eq_one]
  ring

end State

/-- The normalized computational-basis vector at a specified index. -/
def basisPureVectorAt {ι : Type v} [Fintype ι] [DecidableEq ι] (x : ι) :
    PureVector ι where
  amp := fun y => if y = x then 1 else 0
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace, dotProduct]
    simp

@[simp]
theorem basisPureVectorAt_amp {ι : Type v} [Fintype ι] [DecidableEq ι]
    (x y : ι) : (basisPureVectorAt x).amp y = if y = x then 1 else 0 := rfl

theorem basisPureVectorAt_prod {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (x : ι) (y : κ) :
    (basisPureVectorAt x).prod (basisPureVectorAt y) = basisPureVectorAt (x, y) := by
  apply PureVector.ext_amp
  funext p
  by_cases hx : p.1 = x <;> by_cases hy : p.2 = y <;>
    simp [PureVector.prod_amp, hx, hy, Prod.ext_iff]

theorem basisPureVectorAt_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (x : ι) (e : ι ≃ κ) :
    (basisPureVectorAt x).reindex e = basisPureVectorAt (e x) := by
  apply PureVector.ext_amp
  funext y
  simp [PureVector.reindex_amp, Equiv.symm_apply_eq]

/-- A computational prototype's tensor power is the delta at the constant word. -/
theorem basisPureVectorAt_tensorPower (z : a) (k : ℕ) :
    (basisPureVectorAt z).tensorPower k =
      basisPureVectorAt (constantTensorPowerWord (a := a) z k) := by
  apply PureVector.ext_amp
  funext x
  rw [PureVector.tensorPower_amp_eq_fin_prod]
  by_cases hx : x = constantTensorPowerWord (a := a) z k
  · subst x
    simp [tensorPowerEquiv_constantTensorPowerWord]
  · have hcoord : ∃ i : Fin k, tensorPowerEquiv k x i ≠ z := by
      by_contra h
      push Not at h
      apply hx
      apply (tensorPowerEquiv (a := a) k).injective
      funext i
      rw [h i, tensorPowerEquiv_constantTensorPowerWord]
    obtain ⟨i, hi⟩ := hcoord
    simp only [basisPureVectorAt_amp, hx, ↓reduceIte]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- Total mass away from one distinguished profile coordinate. -/
theorem profileBaseDistance_add_base {n : ℕ} (z : a) (p : TensorPowerProfile a n) :
    profileBaseDistance (a := a) z p + p.1 z = n := by
  classical
  have hdist : profileBaseDistance (a := a) z p =
      ∑ x ∈ (Finset.univ : Finset a).erase z, p.1 x := by
    unfold profileBaseDistance
    symm
    calc
      (∑ x ∈ (Finset.univ : Finset a).erase z, p.1 x) =
          ∑ x ∈ (Finset.univ : Finset a).erase z,
            if x = z then 0 else p.1 x := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [(Finset.mem_erase.mp hx).1]
      _ = ∑ x : a, if x = z then 0 else p.1 x := by
        apply Finset.sum_subset (Finset.erase_subset _ _)
        intro x _ hx
        have hxz : x = z := by
          by_contra hne
          exact hx (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩)
        simp [hxz]
  calc
    profileBaseDistance (a := a) z p + p.1 z =
        (∑ x ∈ (Finset.univ : Finset a).erase z, p.1 x) + p.1 z := by rw [hdist]
    _ = ∑ x : a, p.1 x := Finset.sum_erase_add _ _ (Finset.mem_univ z)
    _ = n := tensorPowerTypeProfile_sum_of_mem_profiles n p.2

/-- Split the coordinate count over the retained and dropped tensor factors. -/
theorem tensorPowerTypeProfile_takeDrop (n k : ℕ)
    (x : TensorPower a (n + k)) (y : a) :
    tensorPowerTypeProfile (a := a) (n + k) x y =
      tensorPowerTypeProfile (a := a) n
          ((tensorPowerTakeDropEquiv a n k x).1) y +
        tensorPowerTypeProfile (a := a) k
          ((tensorPowerTakeDropEquiv a n k x).2) y := by
  classical
  simp only [tensorPowerTypeProfile, Fintype.card_subtype, Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [tensorPowerTakeDropEquiv_fst_apply,
    tensorPowerTakeDropEquiv_snd_apply]

omit [Fintype a] in
/-- The profile of a constant word is a single delta of weight its length. -/
theorem tensorPowerTypeProfile_constantTensorPowerWord (z y : a) (k : ℕ) :
    tensorPowerTypeProfile (a := a) k
        (constantTensorPowerWord (a := a) z k) y =
      if y = z then k else 0 := by
  classical
  by_cases hy : y = z
  · subst y
    simp [tensorPowerTypeProfile, Fintype.card_subtype]
  · have hzy : z ≠ y := Ne.symm hy
    simp [tensorPowerTypeProfile, hy, hzy]

theorem tensorPowerTypeProfile_takeDrop_symm (n k : ℕ)
    (x : TensorPower a n) (w : TensorPower a k) (y : a) :
    tensorPowerTypeProfile (a := a) (n + k)
        ((tensorPowerTakeDropEquiv a n k).symm (x, w)) y =
      tensorPowerTypeProfile (a := a) n x y +
        tensorPowerTypeProfile (a := a) k w y := by
  simpa using tensorPowerTypeProfile_takeDrop (a := a) n k
    ((tensorPowerTakeDropEquiv a n k).symm (x, w)) y

theorem tensorPowerTypeProfile_takeDrop_symm_constant (n k : ℕ)
    (z : a) (x : TensorPower a n) (y : a) :
    tensorPowerTypeProfile (a := a) (n + k)
        ((tensorPowerTakeDropEquiv a n k).symm
          (x, constantTensorPowerWord (a := a) z k)) y =
      tensorPowerTypeProfile (a := a) n x y + if y = z then k else 0 := by
  rw [tensorPowerTypeProfile_takeDrop_symm,
    tensorPowerTypeProfile_constantTensorPowerWord]

/-- Remove exactly `k` occurrences of the distinguished symbol `z`. -/
noncomputable def dropBaseProfile {n k : ℕ} (z : a)
    (p : TensorPowerProfile a (n + k)) (hk : k ≤ p.1 z) :
    TensorPowerProfile a n :=
  (TensorPowerProfile.equivWeakCompositions (a := a) (n := n)).symm
    ⟨fun y => p.1 y - if y = z then k else 0, by
      have hsum : ∑ y : a, p.1 y = n + k :=
        tensorPowerTypeProfile_sum_of_mem_profiles (n + k) p.2
      have hle : ∀ y ∈ (Finset.univ : Finset a),
          (if y = z then k else 0) ≤ p.1 y := by
        intro y _
        by_cases hy : y = z
        · subst y
          simpa using hk
        · simp [hy]
      calc
        (∑ y : a, (p.1 y - if y = z then k else 0)) =
            (∑ y : a, p.1 y) - ∑ y : a, (if y = z then k else 0) := by
          exact Finset.sum_tsub_distrib Finset.univ hle
        _ = (n + k) - k := by
          rw [hsum]
          simp
        _ = n := by omega⟩

@[simp]
theorem dropBaseProfile_apply {n k : ℕ} (z : a)
    (p : TensorPowerProfile a (n + k)) (hk : k ≤ p.1 z) (y : a) :
    (dropBaseProfile (a := a) z p hk).1 y =
      p.1 y - if y = z then k else 0 := rfl

theorem dropBaseProfile_apply_of_ne {n k : ℕ} (z : a)
    (p : TensorPowerProfile a (n + k)) (hk : k ≤ p.1 z)
    {y : a} (hy : y ≠ z) :
    (dropBaseProfile (a := a) z p hk).1 y = p.1 y := by
  simp [dropBaseProfile_apply, hy]

@[simp]
theorem dropBaseProfile_base_add {n k : ℕ} (z : a)
    (p : TensorPowerProfile a (n + k)) (hk : k ≤ p.1 z) :
    (dropBaseProfile (a := a) z p hk).1 z + k = p.1 z := by
  simp [dropBaseProfile_apply, Nat.sub_add_cancel hk]

/-- With a constant right block, membership in the original class is exactly
membership of the left block in the drop-base class. -/
theorem mem_tensorPowerProfileClass_takeDrop_symm_constant_iff {n k : ℕ}
    (z : a) (p : TensorPowerProfile a (n + k)) (hk : k ≤ p.1 z)
    (x : TensorPower a n) :
    (tensorPowerTakeDropEquiv a n k).symm
        (x, constantTensorPowerWord (a := a) z k) ∈
          tensorPowerProfileClass (a := a) p ↔
      x ∈ tensorPowerProfileClass (a := a) (dropBaseProfile (a := a) z p hk) := by
  classical
  simp only [mem_tensorPowerProfileClass]
  constructor
  · intro h
    funext y
    have hy := congrFun h y
    rw [tensorPowerTypeProfile_takeDrop_symm_constant] at hy
    rw [dropBaseProfile_apply]
    by_cases hyz : y = z <;> simp [hyz] at hy ⊢ <;> omega
  · intro h
    funext y
    have hy := congrFun h y
    rw [dropBaseProfile_apply] at hy
    rw [tensorPowerTypeProfile_takeDrop_symm_constant]
    by_cases hyz : y = z <;> simp [hyz] at hy ⊢ <;> omega

/-- Dropping base occurrences leaves every off-base coordinate, hence the
base distance, unchanged. -/
theorem profileBaseDistance_dropBaseProfile {n k : ℕ} (z : a)
    (p : TensorPowerProfile a (n + k)) (hk : k ≤ p.1 z) :
    profileBaseDistance (a := a) z (dropBaseProfile (a := a) z p hk) =
      profileBaseDistance (a := a) z p := by
  classical
  unfold profileBaseDistance
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : y = z <;> simp [hy, dropBaseProfile_apply]

theorem profileBaseDistance_le_length {n : ℕ}
    (z : a) (p : TensorPowerProfile a n) :
    profileBaseDistance (a := a) z p ≤ n := by
  have h := profileBaseDistance_add_base (a := a) z p
  omega

/-- Peel off the distinguished coordinate of a type-class multinomial.  The
leading binomial is indexed by the off-base mass after choose symmetry. -/
theorem tensorPowerProfileClass_card_eq_choose_baseDistance_mul {n : ℕ}
    (z : a) (p : TensorPowerProfile a n) :
    (tensorPowerProfileClass (a := a) p).card =
      Nat.choose n (profileBaseDistance (a := a) z p) *
        Nat.multinomial ((Finset.univ : Finset a).erase z) p.1 := by
  classical
  have hsum : ∑ y : a, p.1 y = n :=
    tensorPowerTypeProfile_sum_of_mem_profiles n p.2
  have hdist := profileBaseDistance_add_base (a := a) z p
  have heraseAdd :
      (∑ y ∈ (Finset.univ : Finset a).erase z, p.1 y) + p.1 z =
        ∑ y : a, p.1 y :=
    Finset.sum_erase_add _ _ (Finset.mem_univ z)
  have herase :
      (∑ y ∈ (Finset.univ : Finset a).erase z, p.1 y) =
        profileBaseDistance (a := a) z p := by
    omega
  have hfactor :
      Nat.multinomial (insert z ((Finset.univ : Finset a).erase z)) p.1 =
        Nat.choose
            (p.1 z + ∑ y ∈ (Finset.univ : Finset a).erase z, p.1 y)
            (p.1 z) *
          Nat.multinomial ((Finset.univ : Finset a).erase z) p.1 :=
    Nat.multinomial_insert (Finset.notMem_erase z _) p.1
  rw [Finset.insert_erase (Finset.mem_univ z)] at hfactor
  calc
    (tensorPowerProfileClass (a := a) p).card =
        Nat.multinomial (Finset.univ : Finset a) p.1 :=
      tensorPowerProfileClass_card_eq_multinomial (a := a) p
    _ = Nat.choose
          (p.1 z + ∑ y ∈ (Finset.univ : Finset a).erase z, p.1 y)
          (p.1 z) *
        Nat.multinomial ((Finset.univ : Finset a).erase z) p.1 := hfactor
    _ = Nat.choose
          (p.1 z + profileBaseDistance (a := a) z p)
          (profileBaseDistance (a := a) z p) *
        Nat.multinomial ((Finset.univ : Finset a).erase z) p.1 := by
      rw [herase, Nat.choose_symm_add]
    _ = Nat.choose n (profileBaseDistance (a := a) z p) *
        Nat.multinomial ((Finset.univ : Finset a).erase z) p.1 := by
      rw [show p.1 z + profileBaseDistance (a := a) z p = n by omega]

/-- The drop-base class has the same off-base multinomial factor. -/
theorem dropBaseProfile_class_card_eq_choose_mul {n k : ℕ} (z : a)
    (p : TensorPowerProfile a (n + k)) (hk : k ≤ p.1 z) :
    (tensorPowerProfileClass (a := a) (dropBaseProfile (a := a) z p hk)).card =
      Nat.choose n (profileBaseDistance (a := a) z p) *
        Nat.multinomial ((Finset.univ : Finset a).erase z) p.1 := by
  classical
  have hmult :
      Nat.multinomial ((Finset.univ : Finset a).erase z)
          (dropBaseProfile (a := a) z p hk).1 =
        Nat.multinomial ((Finset.univ : Finset a).erase z) p.1 := by
    apply Nat.multinomial_congr
    intro y hy
    exact dropBaseProfile_apply_of_ne (a := a) z p hk
      (Finset.mem_erase.mp hy).1
  calc
    (tensorPowerProfileClass (a := a) (dropBaseProfile (a := a) z p hk)).card =
        Nat.choose n
            (profileBaseDistance (a := a) z (dropBaseProfile (a := a) z p hk)) *
          Nat.multinomial ((Finset.univ : Finset a).erase z)
            (dropBaseProfile (a := a) z p hk).1 :=
      tensorPowerProfileClass_card_eq_choose_baseDistance_mul (a := a) z _
    _ = Nat.choose n (profileBaseDistance (a := a) z p) *
          Nat.multinomial ((Finset.univ : Finset a).erase z)
            (dropBaseProfile (a := a) z p hk).1 := by
      rw [profileBaseDistance_dropBaseProfile]
    _ = Nat.choose n (profileBaseDistance (a := a) z p) *
          Nat.multinomial ((Finset.univ : Finset a).erase z) p.1 := by
      rw [hmult]

/-- Denominator-free exact class-cardinality ratio, useful for finite sums. -/
theorem dropBaseProfile_class_card_mul_choose {n k : ℕ} (z : a)
    (p : TensorPowerProfile a (n + k)) (hk : k ≤ p.1 z) :
    (tensorPowerProfileClass (a := a) (dropBaseProfile (a := a) z p hk)).card *
        Nat.choose (n + k) (profileBaseDistance (a := a) z p) =
      Nat.choose n (profileBaseDistance (a := a) z p) *
        (tensorPowerProfileClass (a := a) p).card := by
  rw [dropBaseProfile_class_card_eq_choose_mul,
    tensorPowerProfileClass_card_eq_choose_baseDistance_mul]
  ring

/-- Exact real class-cardinality ratio. -/
theorem dropBaseProfile_class_card_div {n k : ℕ} (z : a)
    (p : TensorPowerProfile a (n + k)) (hk : k ≤ p.1 z) :
    ((tensorPowerProfileClass (a := a)
        (dropBaseProfile (a := a) z p hk)).card : ℝ) /
        ((tensorPowerProfileClass (a := a) p).card : ℝ) =
      (Nat.choose n (profileBaseDistance (a := a) z p) : ℝ) /
        (Nat.choose (n + k) (profileBaseDistance (a := a) z p) : ℝ) := by
  have hs : profileBaseDistance (a := a) z p ≤ n := by
    rw [← profileBaseDistance_dropBaseProfile (a := a) z p hk]
    exact profileBaseDistance_le_length (a := a) z (dropBaseProfile (a := a) z p hk)
  have hcross := dropBaseProfile_class_card_mul_choose (a := a) z p hk
  have hp0 : ((tensorPowerProfileClass (a := a) p).card : ℝ) ≠ 0 := by
    exact_mod_cast (TensorPowerProfile.class_card_ne_zero (a := a) p)
  have hCpos : 0 < Nat.choose (n + k) (profileBaseDistance (a := a) z p) :=
    Nat.choose_pos (by omega)
  have hC0 :
      (Nat.choose (n + k) (profileBaseDistance (a := a) z p) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hCpos)
  apply (div_eq_div_iff hp0 hC0).mpr
  exact_mod_cast hcross

/-- Number of tensor positions not carrying the distinguished alphabet symbol. -/
def tensorWordNonbaseCount (z : a) (n : ℕ) (x : TensorPower a n) : ℕ :=
  Fintype.card {i : Fin n // tensorPowerEquiv n x i ≠ z}

omit [Fintype a] in
theorem tensorWordNonbaseCount_perm (z : a) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (x : TensorPower a n) :
    tensorWordNonbaseCount (a := a) z n (permEquiv (a := a) n σ x) =
      tensorWordNonbaseCount (a := a) z n x := by
  unfold tensorWordNonbaseCount
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv σ.symm (fun i => by simp [tensorPowerEquiv_permEquiv])

theorem tensorWordNonbaseCount_eq_profileBaseDistance {n : ℕ}
    (z : a) (p : TensorPowerProfile a n) {x : TensorPower a n}
    (hx : x ∈ tensorPowerProfileClass (a := a) p) :
    tensorWordNonbaseCount (a := a) z n x = profileBaseDistance (a := a) z p := by
  have hcompl := Fintype.card_subtype_compl
    (fun i : Fin n => tensorPowerEquiv n x i = z)
  have hprofile := congrFun ((mem_tensorPowerProfileClass (a := a) p x).mp hx) z
  have htotal := profileBaseDistance_add_base (a := a) z p
  unfold tensorWordNonbaseCount
  rw [hcompl]
  simp only [Fintype.card_fin] at hcompl ⊢
  change tensorPowerTypeProfile (a := a) n x z = _ at hprofile
  unfold tensorPowerTypeProfile at hprofile
  omega

omit [Fintype a] in
/-- A word with at most `r` non-`z` coordinates can be permuted so that its
first `m` coordinates are all `z`. -/
theorem exists_permEquiv_base_prefix_of_nonbaseCount_le
    (z : a) (m r : ℕ) (x : TensorPower a (m + r))
    (hx : tensorWordNonbaseCount (a := a) z (m + r) x ≤ r) :
    ∃ σ : Equiv.Perm (Fin (m + r)),
      ∀ i : Fin m,
        tensorPowerEquiv (m + r) (permEquiv (a := a) (m + r) σ x)
          (Fin.castAdd r i) = z := by
  classical
  have hm : m ≤ Fintype.card
      {i : Fin (m + r) // tensorPowerEquiv (m + r) x i = z} := by
    have hcompl := Fintype.card_subtype_compl
      (fun i : Fin (m + r) => tensorPowerEquiv (m + r) x i = z)
    have hbase := Fintype.card_subtype_le
      (fun i : Fin (m + r) => tensorPowerEquiv (m + r) x i = z)
    change Fintype.card
      {i : Fin (m + r) // ¬tensorPowerEquiv (m + r) x i = z} ≤ r at hx
    rw [hcompl] at hx
    simp only [Fintype.card_fin] at hx hbase
    omega
  let e : Fin m ↪ {i : Fin (m + r) // tensorPowerEquiv (m + r) x i = z} :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hm))
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : Fin m => Fin.castAdd r i)
    (fun i => (e i : Fin (m + r)))
    (Fin.castAdd_injective m r)
    (fun _ _ hij => e.injective (Subtype.ext hij))
  refine ⟨τ.symm, fun i => ?_⟩
  rw [tensorPowerEquiv_permEquiv]
  simpa only [Equiv.Perm.inv_def, Equiv.symm_symm, hτ i] using (e i).property

/-- Explicit witnesses for Renner `m`-IID membership of a low-nonbase-count
computational basis word. -/
theorem basisPureVectorAt_exists_rennerMIIDIn_of_nonbaseCount_le
    (z : a) (m r : ℕ) (x : TensorPower a (m + r))
    (hx : tensorWordNonbaseCount (a := a) z (m + r) x ≤ r) :
    ∃ σ : Equiv.Perm (Fin (m + r)), ∃ η : PureVector (TensorPower a r),
      (basisPureVectorAt x).state =
        ((((basisPureVectorAt z).tensorPower m).prod η).reindex
          (tensorPowerTakeDropEquiv a m r).symm).state.reindex
            (permEquiv (a := a) (m + r) σ).symm := by
  classical
  obtain ⟨σ, hσ⟩ :=
    exists_permEquiv_base_prefix_of_nonbaseCount_le (a := a) z m r x hx
  let y : TensorPower a r :=
    ((tensorPowerTakeDropEquiv a m r)
      (permEquiv (a := a) (m + r) σ x)).2
  have hsplit :
      tensorPowerTakeDropEquiv a m r (permEquiv (a := a) (m + r) σ x) =
        (constantTensorPowerWord (a := a) z m, y) := by
    apply Prod.ext
    · apply (tensorPowerEquiv (a := a) m).injective
      funext i
      rw [tensorPowerTakeDropEquiv_fst_apply]
      simp only [tensorPowerEquiv_constantTensorPowerWord]
      exact hσ i
    · rfl
  have hword :
      permEquiv (a := a) (m + r) σ x =
        (tensorPowerTakeDropEquiv a m r).symm
          (constantTensorPowerWord (a := a) z m, y) := by
    apply (tensorPowerTakeDropEquiv a m r).injective
    simpa only [Equiv.apply_symm_apply] using hsplit
  refine ⟨σ, basisPureVectorAt y, ?_⟩
  rw [← PureVector.reindex_state]
  apply congrArg (fun ψ : PureVector (TensorPower a (m + r)) => ψ.state)
  simp only [basisPureVectorAt_reindex, basisPureVectorAt_prod,
    basisPureVectorAt_tensorPower]
  apply congrArg (fun w : TensorPower a (m + r) => basisPureVectorAt w)
  apply (permEquiv (a := a) (m + r) σ).injective
  simpa only [Equiv.apply_symm_apply] using hword

/-- A tensor basis word with at most `r` nonbase coordinates is Renner `m`-IID
for the corresponding computational prototype. -/
theorem basisPureVectorAt_isRennerMIIDIn_of_nonbaseCount_le
    (z : a) (m r : ℕ) (x : TensorPower a (m + r))
    (hx : tensorWordNonbaseCount (a := a) z (m + r) x ≤ r) :
    (basisPureVectorAt x).IsRennerMIIDIn (a := a) (m := m) (r := r)
      (basisPureVectorAt z) := by
  exact basisPureVectorAt_exists_rennerMIIDIn_of_nonbaseCount_le
    (a := a) z m r x hx

/-- The fixed Renner projector fixes every low-nonbase-count basis delta. -/
theorem rennerMIIDProjectorFor_mulVec_tensorPowerBasisDelta_of_nonbaseCount_le
    (z : a) (m r : ℕ) (x : TensorPower a (m + r))
    (hx : tensorWordNonbaseCount (a := a) z (m + r) x ≤ r) :
    (rennerMIIDProjectorFor (a := a) m r (basisPureVectorAt z)).mulVec
        (tensorPowerBasisDelta (a := a) x) =
      tensorPowerBasisDelta (a := a) x := by
  change (rennerMIIDProjectorFor (a := a) m r (basisPureVectorAt z)).mulVec
      (basisPureVectorAt x).amp = (basisPureVectorAt x).amp
  exact rennerMIIDProjectorFor_mulVec_pure_eq_self (a := a)
    (basisPureVectorAt_isRennerMIIDIn_of_nonbaseCount_le (a := a) z m r x hx)

/-- Non-base positions split exactly across the retained/residual tensor blocks. -/
theorem tensorWordNonbaseCount_takeDrop (z : a) (m r : ℕ)
    (x : TensorPower a (m + r)) :
    tensorWordNonbaseCount (a := a) z (m + r) x =
      tensorWordNonbaseCount (a := a) z m
          ((tensorPowerTakeDropEquiv a m r x).1) +
        tensorWordNonbaseCount (a := a) z r
          ((tensorPowerTakeDropEquiv a m r x).2) := by
  classical
  let p : (Fin m ⊕ Fin r) → Prop
    | .inl i =>
        tensorPowerEquiv m ((tensorPowerTakeDropEquiv a m r x).1) i ≠ z
    | .inr j =>
        tensorPowerEquiv r ((tensorPowerTakeDropEquiv a m r x).2) j ≠ z
  let e : {s : Fin m ⊕ Fin r // p s} ≃
      {i : Fin (m + r) // tensorPowerEquiv (m + r) x i ≠ z} :=
    Equiv.subtypeEquiv finSumFinEquiv (by
      intro s
      cases s with
      | inl i => simp [p]
      | inr j => simp [p])
  unfold tensorWordNonbaseCount
  calc
    Fintype.card {i : Fin (m + r) // tensorPowerEquiv (m + r) x i ≠ z} =
        Fintype.card {s : Fin m ⊕ Fin r // p s} :=
      (Fintype.card_congr e).symm
    _ = Fintype.card
        ({i : Fin m // tensorPowerEquiv m
            ((tensorPowerTakeDropEquiv a m r x).1) i ≠ z} ⊕
         {j : Fin r // tensorPowerEquiv r
            ((tensorPowerTakeDropEquiv a m r x).2) j ≠ z}) := by
      simpa [p] using (Fintype.card_congr (Equiv.subtypeSum (p := p)))
    _ = _ := by rw [Fintype.card_sum]

/-- More than `r` non-base positions force one into the retained block. -/
theorem exists_take_nonbase_of_lt_tensorWordNonbaseCount
    (z : a) {m r : ℕ} (x : TensorPower a (m + r))
    (hx : r < tensorWordNonbaseCount (a := a) z (m + r) x) :
    ∃ i : Fin m,
      tensorPowerEquiv m ((tensorPowerTakeDropEquiv a m r x).1) i ≠ z := by
  classical
  have hright :
      tensorWordNonbaseCount (a := a) z r
          ((tensorPowerTakeDropEquiv a m r x).2) ≤ r := by
    unfold tensorWordNonbaseCount
    simpa only [Fintype.card_fin] using
      (Fintype.card_subtype_le
        (fun j : Fin r =>
          tensorPowerEquiv r ((tensorPowerTakeDropEquiv a m r x).2) j ≠ z))
  have hsplit := tensorWordNonbaseCount_takeDrop (a := a) z m r x
  have hleft :
      0 < tensorWordNonbaseCount (a := a) z m
        ((tensorPowerTakeDropEquiv a m r x).1) := by
    omega
  change 0 < Fintype.card
    {i : Fin m // tensorPowerEquiv m
      ((tensorPowerTakeDropEquiv a m r x).1) i ≠ z} at hleft
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hleft
  exact ⟨i.1, i.2⟩

/-- A Renner MIID vector in a computational prototype has no amplitude on a
word with more than `r` non-base positions. -/
theorem PureVector.amp_eq_zero_of_isRennerMIIDIn_basisPureVectorAt
    {m r : ℕ} {ψ : PureVector (TensorPower a (m + r))} (z : a)
    {x : TensorPower a (m + r)}
    (hx : r < tensorWordNonbaseCount (a := a) z (m + r) x)
    (hψ : ψ.IsRennerMIIDIn (a := a) (m := m) (r := r)
      (basisPureVectorAt z)) :
    ψ.amp x = 0 := by
  classical
  rcases hψ with ⟨σ, η, hψ⟩
  have hxperm :
      r < tensorWordNonbaseCount (a := a) z (m + r)
        (permEquiv (a := a) (m + r) σ x) := by
    simpa only [tensorWordNonbaseCount_perm] using hx
  obtain ⟨i, hi⟩ := exists_take_nonbase_of_lt_tensorWordNonbaseCount
    (a := a) z (m := m) (r := r) (permEquiv (a := a) (m + r) σ x) hxperm
  have hleft :
      ((basisPureVectorAt z).tensorPower m).amp
        ((tensorPowerTakeDropEquiv a m r
          (permEquiv (a := a) (m + r) σ x)).1) = 0 := by
    rw [basisPureVectorAt_tensorPower]
    have hne :
        (tensorPowerTakeDropEquiv a m r
            (permEquiv (a := a) (m + r) σ x)).1 ≠
          constantTensorPowerWord (a := a) z m := by
      intro hconst
      apply hi
      rw [hconst]
      exact tensorPowerEquiv_constantTensorPowerWord z m i
    simp [hne]
  have hentry := congrArg
    (fun ρ : State (TensorPower a (m + r)) => ρ.matrix x x) hψ
  have hdiag : ψ.amp x * star (ψ.amp x) = 0 := by
    simpa [State.reindex_matrix, Matrix.submatrix_apply, hleft] using hentry
  rcases mul_eq_zero.mp hdiag with h | h
  · exact h
  · simpa using h

/-- The Renner projector annihilates every computational basis vector whose
word has more than `r` non-base positions. -/
theorem rennerMIIDProjectorFor_mulVec_tensorPowerBasisDelta_eq_zero_of_lt
    {m r : ℕ} (z : a) {x : TensorPower a (m + r)}
    (hx : r < tensorWordNonbaseCount (a := a) z (m + r) x) :
    (rennerMIIDProjectorFor (a := a) m r (basisPureVectorAt z)).mulVec
      (tensorPowerBasisDelta (a := a) x) = 0 := by
  classical
  let K := RennerMIIDSubspace a m r (basisPureVectorAt z)
  let δ : EuclideanSpace ℂ (TensorPower a (m + r)) :=
    WithLp.toLp 2 (tensorPowerBasisDelta (a := a) x)
  have hinner (ψ : PureVector (TensorPower a (m + r))) :
      inner ℂ δ (WithLp.toLp 2 ψ.amp) = ψ.amp x := by
    simp [δ, EuclideanSpace.inner_toLp_toLp, dotProduct,
      tensorPowerBasisDelta]
  have hδ : δ ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal']
    intro v hv
    change v ∈ RennerMIIDSubspace a m r (basisPureVectorAt z) at hv
    rw [RennerMIIDSubspace] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
        rcases hv with ⟨ψ, hψ, rfl⟩
        rw [hinner,
          PureVector.amp_eq_zero_of_isRennerMIIDIn_basisPureVectorAt
            (a := a) z hx hψ]
    | zero => simp
    | add u v _ _ hu hv => simp [inner_add_right, hu, hv]
    | smul c v _ hv => simp [inner_smul_right, hv]
  have hproj : K.starProjection δ = 0 :=
    K.starProjection_apply_eq_zero_iff.mpr hδ
  have hlin :
      (rennerMIIDProjectorFor (a := a) m r (basisPureVectorAt z)).toEuclideanLin
        δ = 0 := by
    rw [rennerMIIDProjectorFor_toEuclideanLin]
    simpa [K] using hproj
  have hlin' := congrArg WithLp.ofLp hlin
  change
    (rennerMIIDProjectorFor (a := a) m r (basisPureVectorAt z)).mulVec
      (tensorPowerBasisDelta (a := a) x) = 0 at hlin'
  exact hlin'

/-- The symmetric trace expands as diagonal normalized-profile coefficients. -/
theorem trace_symmetricProjectionMatrix_mul_eq_sum_profileMatrixCoeff
    {n : ℕ} (A : CMatrix (TensorPower a n)) :
    (symmetricProjectionMatrix (a := a) n * A).trace =
      ∑ p : TensorPowerProfile a n, profileMatrixCoeff (a := a) A p p := by
  classical
  rw [symmetricProjectionMatrix_eq_sum_rankOne_profileUnitVector]
  rw [Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Matrix.trace, profileMatrixCoeff, Matrix.mulVec,
    dotProduct, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change rankOneMatrix (tensorPowerProfileUnitVector (a := a) p) x y * A y x = _
  rw [rankOneMatrix_apply]
  ring

/-- A normalized profile coefficient is the inverse class size times the raw
class-restricted matrix-entry sum. -/
theorem profileMatrixCoeff_eq_inv_card_mul_sum {n : ℕ}
    (A : CMatrix (TensorPower a n)) (p : TensorPowerProfile a n) :
    profileMatrixCoeff (a := a) A p p =
      ((tensorPowerProfileClass (a := a) p).card : ℂ)⁻¹ *
        ∑ x : TensorPower a n, ∑ y : TensorPower a n,
          if x ∈ tensorPowerProfileClass (a := a) p ∧
              y ∈ tensorPowerProfileClass (a := a) p then A x y else 0 := by
  classical
  unfold profileMatrixCoeff
  simp only [Matrix.mulVec, dotProduct]
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  conv_rhs => rw [Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  calc
    star (tensorPowerProfileUnitVector (a := a) p x) *
        (A x y * tensorPowerProfileUnitVector (a := a) p y) =
      (star (tensorPowerProfileUnitVector (a := a) p x) *
        tensorPowerProfileUnitVector (a := a) p y) * A x y := by ring
    _ = ((tensorPowerProfileClass (a := a) p).card : ℂ)⁻¹ *
        (if x ∈ tensorPowerProfileClass (a := a) p ∧
            y ∈ tensorPowerProfileClass (a := a) p then A x y else 0) := by
      rw [tensorPowerProfileUnitVector_star_mul]
      by_cases hx : x ∈ tensorPowerProfileClass (a := a) p <;>
        by_cases hy : y ∈ tensorPowerProfileClass (a := a) p <;> simp [hx, hy]

/-- The aligned Renner seed coefficient is an inverse-global-class-size times
the complementary-projector entries on the drop-base class. -/
theorem rennerGammaSeed_profileMatrixCoeff_eq_classSum
    (z : a) (m k r : ℕ) (p : TensorPowerProfile a ((m + r) + k))
    (q : TensorPowerProfile a (m + r))
    (hsplit : ∀ x : TensorPower a (m + r),
      (tensorPowerTakeDropEquiv a (m + r) k).symm
          (x, constantTensorPowerWord (a := a) z k) ∈
        tensorPowerProfileClass (a := a) p ↔
      x ∈ tensorPowerProfileClass (a := a) q) :
    profileMatrixCoeff (a := a)
        (rennerGammaSeed (a := a) (basisPureVectorAt z) m k r) p p =
      ((tensorPowerProfileClass (a := a) p).card : ℂ)⁻¹ *
        ∑ x : TensorPower a (m + r), ∑ y : TensorPower a (m + r),
          if x ∈ tensorPowerProfileClass (a := a) q ∧
              y ∈ tensorPowerProfileClass (a := a) q then
            ((1 : CMatrix (TensorPower a (m + r))) -
              rennerMIIDProjectorId (a := a) m r (basisPureVectorAt z)) x y
          else 0 := by
  classical
  let e := tensorPowerTakeDropEquiv a (m + r) k
  let c := constantTensorPowerWord (a := a) z k
  let P := rennerMIIDProjectorId (a := a) m r (basisPureVectorAt z)
  let A := rennerGammaSeed (a := a) (basisPureVectorAt z) m k r
  let F : TensorPower a ((m + r) + k) → TensorPower a ((m + r) + k) → ℂ :=
    fun X Y => if X ∈ tensorPowerProfileClass (a := a) p ∧
      Y ∈ tensorPowerProfileClass (a := a) p then A X Y else 0
  have hA_pair (x : TensorPower a (m + r) × TensorPower a k)
      (y : TensorPower a (m + r) × TensorPower a k) :
      A (e.symm x) (e.symm y) =
        ((1 : CMatrix (TensorPower a (m + r))) - P) x.1 y.1 *
          (if x.2 = c ∧ y.2 = c then 1 else 0) := by
    by_cases hx : x.2 = c <;> by_cases hy : y.2 = c <;>
      simp [A, e, c, P, rennerGammaSeed,
        rennerMIIDProjectorIdZero_eq_rankOneTensorPower,
        basisPureVectorAt_tensorPower, Matrix.kronecker,
        Matrix.kroneckerMap_apply, rankOneMatrix_apply, hx, hy]
  rw [profileMatrixCoeff_eq_inv_card_mul_sum]
  congr 1
  change (∑ X, ∑ Y, F X Y) = _
  calc
    (∑ X, ∑ Y, F X Y) =
        ∑ xp : TensorPower a (m + r) × TensorPower a k,
          ∑ Y, F (e.symm xp) Y := (Equiv.sum_comp e.symm _).symm
    _ = ∑ x : TensorPower a (m + r), ∑ xr : TensorPower a k,
          ∑ Y, F (e.symm (x, xr)) Y := by
      rw [Fintype.sum_prod_type]
    _ = ∑ x : TensorPower a (m + r), ∑ xr : TensorPower a k,
          ∑ yp : TensorPower a (m + r) × TensorPower a k,
            F (e.symm (x, xr)) (e.symm yp) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro xr _
      exact (Equiv.sum_comp e.symm _).symm
    _ = ∑ x : TensorPower a (m + r), ∑ xr : TensorPower a k,
          ∑ y : TensorPower a (m + r), ∑ yr : TensorPower a k,
            F (e.symm (x, xr)) (e.symm (y, yr)) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro xr _
      rw [Fintype.sum_prod_type]
    _ = ∑ x : TensorPower a (m + r), ∑ y : TensorPower a (m + r),
          ∑ xr : TensorPower a k, ∑ yr : TensorPower a k,
            F (e.symm (x, xr)) (e.symm (y, yr)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = ∑ x : TensorPower a (m + r), ∑ y : TensorPower a (m + r),
          if x ∈ tensorPowerProfileClass (a := a) q ∧
              y ∈ tensorPowerProfileClass (a := a) q then (1 - P) x y else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single c]
        · simp only [F, e, c]
          rw [hA_pair]
          simp [hsplit, P, c]
        · intro yr _ hyr
          simp only [F, e, c]
          rw [hA_pair]
          simp [hyr]
        · simp
      · intro xr _ hxr
        apply Finset.sum_eq_zero
        intro yr _
        simp only [F, e]
        rw [hA_pair]
        simp [hxr]
      · simp

/-- The aligned Renner seed has nonzero entries only on right-constant words. -/
theorem rennerGammaSeed_basisPureVectorAt_apply
    (z : a) (m k r : ℕ) (X Y : TensorPower a ((m + r) + k)) :
    rennerGammaSeed (basisPureVectorAt z) m k r X Y =
      (((1 : CMatrix (TensorPower a (m + r))) -
        rennerMIIDProjectorId (a := a) m r (basisPureVectorAt z))
        ((tensorPowerTakeDropEquiv a (m + r) k X).1)
        ((tensorPowerTakeDropEquiv a (m + r) k Y).1)) *
      (if (tensorPowerTakeDropEquiv a (m + r) k X).2 =
            constantTensorPowerWord (a := a) z k ∧
          (tensorPowerTakeDropEquiv a (m + r) k Y).2 =
            constantTensorPowerWord (a := a) z k then 1 else 0) := by
  classical
  unfold rennerGammaSeed
  rw [rennerMIIDProjectorIdZero_eq_rankOneTensorPower,
    basisPureVectorAt_tensorPower]
  by_cases hX : (tensorPowerTakeDropEquiv a (m + r) k X).2 =
      constantTensorPowerWord (a := a) z k <;>
    by_cases hY : (tensorPowerTakeDropEquiv a (m + r) k Y).2 =
      constantTensorPowerWord (a := a) z k <;>
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply,
      rankOneMatrix_apply, basisPureVectorAt_amp, hX, hY]

/-- A fixed basis column makes every complementary-projector entry vanish. -/
theorem one_sub_apply_eq_zero_of_mulVec_basisDelta_eq_self
    {n : ℕ} (P : CMatrix (TensorPower a n)) {x y : TensorPower a n}
    (hy : P.mulVec (tensorPowerBasisDelta (a := a) y) =
      tensorPowerBasisDelta (a := a) y) :
    ((1 : CMatrix (TensorPower a n)) - P) x y = 0 := by
  have h := congrFun hy x
  simp [Matrix.mulVec, dotProduct, tensorPowerBasisDelta] at h
  simp [Matrix.sub_apply, Matrix.one_apply, h]

/-- An annihilated basis column leaves only the identity diagonal entry. -/
theorem one_sub_apply_of_mulVec_basisDelta_eq_zero
    {n : ℕ} (P : CMatrix (TensorPower a n)) {x y : TensorPower a n}
    (hy : P.mulVec (tensorPowerBasisDelta (a := a) y) = 0) :
    ((1 : CMatrix (TensorPower a n)) - P) x y =
      if x = y then 1 else 0 := by
  have h := congrFun hy x
  simp [Matrix.mulVec, dotProduct, tensorPowerBasisDelta] at h
  simp [Matrix.sub_apply, Matrix.one_apply, h]

/-- Fixed right columns make the complementary-projector class sum vanish. -/
theorem rennerComplement_classSum_eq_zero_of_fixed {n : ℕ}
    (P : CMatrix (TensorPower a n)) (q : TensorPowerProfile a n)
    (hP : ∀ y ∈ tensorPowerProfileClass (a := a) q,
      P.mulVec (tensorPowerBasisDelta (a := a) y) =
        tensorPowerBasisDelta (a := a) y) :
    (∑ x : TensorPower a n, ∑ y : TensorPower a n,
      if x ∈ tensorPowerProfileClass (a := a) q ∧
          y ∈ tensorPowerProfileClass (a := a) q then
        ((1 : CMatrix (TensorPower a n)) - P) x y else 0) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  by_cases hx : x ∈ tensorPowerProfileClass (a := a) q
  · by_cases hy : y ∈ tensorPowerProfileClass (a := a) q
    · simp only [hx, hy, and_self, ↓reduceIte]
      exact one_sub_apply_eq_zero_of_mulVec_basisDelta_eq_self P (hP y hy)
    · simp [hx, hy]
  · simp [hx]

/-- Annihilated right columns reduce the class sum to the class cardinality. -/
theorem rennerComplement_classSum_eq_card_of_zero {n : ℕ}
    (P : CMatrix (TensorPower a n)) (q : TensorPowerProfile a n)
    (hP : ∀ y ∈ tensorPowerProfileClass (a := a) q,
      P.mulVec (tensorPowerBasisDelta (a := a) y) = 0) :
    (∑ x : TensorPower a n, ∑ y : TensorPower a n,
      if x ∈ tensorPowerProfileClass (a := a) q ∧
          y ∈ tensorPowerProfileClass (a := a) q then
        ((1 : CMatrix (TensorPower a n)) - P) x y else 0) =
      ((tensorPowerProfileClass (a := a) q).card : ℂ) := by
  classical
  calc
    (∑ x : TensorPower a n, ∑ y : TensorPower a n,
        if x ∈ tensorPowerProfileClass (a := a) q ∧
            y ∈ tensorPowerProfileClass (a := a) q then
          ((1 : CMatrix (TensorPower a n)) - P) x y else 0) =
        ∑ x : TensorPower a n, ∑ y : TensorPower a n,
          if x ∈ tensorPowerProfileClass (a := a) q ∧
              y ∈ tensorPowerProfileClass (a := a) q then
            (if x = y then 1 else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hx : x ∈ tensorPowerProfileClass (a := a) q
      · by_cases hy : y ∈ tensorPowerProfileClass (a := a) q
        · simp only [hx, hy, and_self, ↓reduceIte]
          exact one_sub_apply_of_mulVec_basisDelta_eq_zero P (hP y hy)
        · simp [hx, hy]
      · simp [hx]
    _ = ∑ x : TensorPower a n,
          if x ∈ tensorPowerProfileClass (a := a) q then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ tensorPowerProfileClass (a := a) q <;>
        simp [hx]
    _ = ((tensorPowerProfileClass (a := a) q).card : ℂ) := by
      simp

/-- Exact diagonal profile coefficients of the aligned Renner seed. -/
theorem rennerGammaSeed_profileMatrixCoeff_basisPureVectorAt
    (z : a) (m k r : ℕ) (p : TensorPowerProfile a ((m + r) + k)) :
    profileMatrixCoeff (a := a)
        (rennerGammaSeed (a := a) (basisPureVectorAt z) m k r) p p =
      if profileBaseDistance (a := a) z p ≤ r then 0
      else (Nat.choose (m + r) (profileBaseDistance (a := a) z p) : ℂ) /
        (Nat.choose ((m + r) + k) (profileBaseDistance (a := a) z p) : ℂ) := by
  classical
  let s := profileBaseDistance (a := a) z p
  have htotal := profileBaseDistance_add_base (a := a) z p
  by_cases hs : s ≤ r
  · have hk : k ≤ p.1 z := by dsimp [s] at hs; omega
    have hs' : profileBaseDistance (a := a) z p ≤ r := hs
    simp only [hs', ↓reduceIte]
    let q := dropBaseProfile (a := a) z p hk
    have hsplit : ∀ x : TensorPower a (m + r),
        (tensorPowerTakeDropEquiv a (m + r) k).symm
            (x, constantTensorPowerWord (a := a) z k) ∈
          tensorPowerProfileClass (a := a) p ↔
        x ∈ tensorPowerProfileClass (a := a) q := by
      intro x
      exact mem_tensorPowerProfileClass_takeDrop_symm_constant_iff
        (a := a) z p hk x
    rw [rennerGammaSeed_profileMatrixCoeff_eq_classSum
      (a := a) z m k r p q hsplit]
    rw [rennerComplement_classSum_eq_zero_of_fixed]
    · simp
    · intro y hy
      apply rennerMIIDProjectorFor_mulVec_tensorPowerBasisDelta_of_nonbaseCount_le
      rw [tensorWordNonbaseCount_eq_profileBaseDistance (a := a) z q hy]
      rw [show q = dropBaseProfile (a := a) z p hk from rfl,
        profileBaseDistance_dropBaseProfile]
      exact hs
  · have hrs : r < s := Nat.lt_of_not_ge hs
    have hs' : ¬profileBaseDistance (a := a) z p ≤ r := hs
    simp only [hs', ↓reduceIte]
    by_cases hk : k ≤ p.1 z
    · let q := dropBaseProfile (a := a) z p hk
      have hsplit : ∀ x : TensorPower a (m + r),
          (tensorPowerTakeDropEquiv a (m + r) k).symm
              (x, constantTensorPowerWord (a := a) z k) ∈
            tensorPowerProfileClass (a := a) p ↔
          x ∈ tensorPowerProfileClass (a := a) q := by
        intro x
        exact mem_tensorPowerProfileClass_takeDrop_symm_constant_iff
          (a := a) z p hk x
      rw [rennerGammaSeed_profileMatrixCoeff_eq_classSum
        (a := a) z m k r p q hsplit]
      rw [rennerComplement_classSum_eq_card_of_zero]
      · have hp0 : ((tensorPowerProfileClass (a := a) p).card : ℂ) ≠ 0 := by
          exact_mod_cast (TensorPowerProfile.class_card_ne_zero (a := a) p)
        have hCpos : 0 < Nat.choose ((m + r) + k) s :=
          Nat.choose_pos (by dsimp [s]; omega)
        have hC0 : (Nat.choose ((m + r) + k) s : ℂ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt hCpos)
        have hratioC :
            ((tensorPowerProfileClass (a := a) q).card : ℂ) /
                ((tensorPowerProfileClass (a := a) p).card : ℂ) =
              (Nat.choose (m + r) s : ℂ) /
                (Nat.choose ((m + r) + k) s : ℂ) := by
          apply (div_eq_div_iff hp0 hC0).mpr
          exact_mod_cast dropBaseProfile_class_card_mul_choose (a := a) z p hk
        change ((tensorPowerProfileClass (a := a) p).card : ℂ)⁻¹ *
          ((tensorPowerProfileClass (a := a) q).card : ℂ) = _
        rw [show ((tensorPowerProfileClass (a := a) p).card : ℂ)⁻¹ *
            ((tensorPowerProfileClass (a := a) q).card : ℂ) =
          ((tensorPowerProfileClass (a := a) q).card : ℂ) /
            ((tensorPowerProfileClass (a := a) p).card : ℂ) by
          simp [div_eq_mul_inv, mul_comm]]
        exact hratioC
      · intro y hy
        apply rennerMIIDProjectorFor_mulVec_tensorPowerBasisDelta_eq_zero_of_lt
        rw [tensorWordNonbaseCount_eq_profileBaseDistance (a := a) z q hy]
        rw [show q = dropBaseProfile (a := a) z p hk from rfl,
          profileBaseDistance_dropBaseProfile]
        exact hrs
    · have hns : m + r < s := by dsimp [s] at hrs hs ⊢; omega
      rw [profileMatrixCoeff_eq_inv_card_mul_sum]
      have hsum :
          (∑ x : TensorPower a ((m + r) + k),
            ∑ y : TensorPower a ((m + r) + k),
              if x ∈ tensorPowerProfileClass (a := a) p ∧
                  y ∈ tensorPowerProfileClass (a := a) p then
                rennerGammaSeed (a := a) (basisPureVectorAt z) m k r x y
              else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        apply Finset.sum_eq_zero
        intro y _
        by_cases hx : x ∈ tensorPowerProfileClass (a := a) p
        · have hxright : (tensorPowerTakeDropEquiv a (m + r) k x).2 ≠
              constantTensorPowerWord (a := a) z k := by
            intro hright
            have hprofile := congrFun
              ((mem_tensorPowerProfileClass (a := a) p x).mp hx) z
            rw [tensorPowerTypeProfile_takeDrop] at hprofile
            rw [hright, tensorPowerTypeProfile_constantTensorPowerWord] at hprofile
            simp at hprofile
            omega
          by_cases hy : y ∈ tensorPowerProfileClass (a := a) p
          · simp only [hx, hy, and_self, ↓reduceIte]
            rw [rennerGammaSeed_basisPureVectorAt_apply]
            simp [hxright]
          · simp [hx, hy]
        · simp [hx]
      rw [hsum, mul_zero]
      change 0 = (Nat.choose (m + r) s : ℂ) /
        (Nat.choose ((m + r) + k) s : ℂ)
      rw [Nat.choose_eq_zero_of_lt hns]
      simp

private theorem choose_add_self_le_pow_succ (k : ℕ) (hk : 2 ≤ k) :
    ∀ t : ℕ, Nat.choose (k + t) t ≤ k ^ (t + 1)
  | 0 => by simp; omega
  | 1 => by
      rw [Nat.choose_one_right]
      simp only [pow_succ, pow_zero, one_mul]
      have hsq : k * 2 ≤ k * k := Nat.mul_le_mul_left k hk
      nlinarith
  | t + 2 => by
      have ih := choose_add_self_le_pow_succ k hk (t + 1)
      have hrec := Nat.add_one_mul_choose_eq (k + (t + 1)) (t + 1)
      have hfactor : k + (t + 1) + 1 ≤ k * (t + 2) := by
        nlinarith
      have hmul :
          Nat.choose (k + (t + 1) + 1) (t + 2) * (t + 2) ≤
            k ^ (t + 2 + 1) * (t + 2) := by
        calc
          Nat.choose (k + (t + 1) + 1) (t + 2) * (t + 2) =
              (k + (t + 1) + 1) * Nat.choose (k + (t + 1)) (t + 1) := by
                simpa [Nat.add_assoc] using hrec.symm
          _ ≤ (k * (t + 2)) * Nat.choose (k + (t + 1)) (t + 1) :=
                Nat.mul_le_mul_right _ hfactor
          _ ≤ (k * (t + 2)) * k ^ (t + 1 + 1) :=
                Nat.mul_le_mul_left _ ih
          _ = k ^ (t + 2 + 1) * (t + 2) := by ring
      refine Nat.le_of_mul_le_mul_right ?_ (show 0 < t + 2 by omega)
      simpa only [Nat.add_assoc] using hmul

/-- The exact symmetric-dimension estimate needed for Renner's `d * log k`
term [Renner2007SymmetryIndependence, sub.tex:919-988]. The weaker `(k+1)^d` estimate would
change the final constant. -/
theorem tensorPowerProfile_card_le_pow [Nonempty a] {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (TensorPowerProfile a k) ≤ k ^ Fintype.card a := by
  rw [tensorPowerProfile_card_eq_choose]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, Fintype.card a = t + 1 := by
    refine ⟨Fintype.card a - 1, ?_⟩
    have := Fintype.card_pos (α := a)
    omega
  rw [ht]
  calc
    Nat.choose (k + (t + 1) - 1) k = Nat.choose (k + t) k := by congr 2
    _ = Nat.choose (k + t) t := Nat.choose_symm_add
    _ ≤ k ^ (t + 1) := choose_add_self_le_pow_succ k hk t

/-- The factorial-ratio estimate is converted to the exact source exponential
[Renner2007SymmetryIndependence, sub.tex:919-988] without any real-power or
nonzero-retained-length assumption. -/
theorem rennerRetainedRatio_pow_le_exp (n k r : ℕ) (hk : 0 < k) :
    ((n : ℝ) / ((n : ℝ) + (k : ℝ))) ^ (r + 1) ≤
      Real.exp (-((k : ℝ) * ((r : ℝ) + 1) / ((n : ℝ) + (k : ℝ)))) := by
  have hN : 0 < (n : ℝ) + (k : ℝ) := by positivity
  have hratio : (n : ℝ) / ((n : ℝ) + (k : ℝ)) =
      1 - (k : ℝ) / ((n : ℝ) + (k : ℝ)) := by
    field_simp
    ring
  have hkdiv : (k : ℝ) / ((n : ℝ) + (k : ℝ)) ≤ 1 := by
    apply (div_le_one hN).mpr
    linarith
  calc
    ((n : ℝ) / ((n : ℝ) + (k : ℝ))) ^ (r + 1) =
        (1 - (k : ℝ) / ((n : ℝ) + (k : ℝ))) ^ (r + 1) := by rw [hratio]
    _ ≤ (Real.exp (-((k : ℝ) / ((n : ℝ) + (k : ℝ))))) ^ (r + 1) := by
      exact pow_le_pow_left₀ (sub_nonneg.mpr hkdiv)
        (Real.one_sub_le_exp_neg ((k : ℝ) / ((n : ℝ) + (k : ℝ)))) _
    _ = Real.exp (((r + 1 : ℕ) : ℝ) *
        (-((k : ℝ) / ((n : ℝ) + (k : ℝ))))) := by
      rw [Real.exp_natCast_mul]
    _ = Real.exp (-((k : ℝ) * ((r : ℝ) + 1) / ((n : ℝ) + (k : ℝ)))) := by
      congr 1
      push_cast
      ring

/-- The binomial profile ratio is bounded by the corresponding power of the
retained-length ratio [Renner2007SymmetryIndependence, sub.tex:919-988], including the zero
branch `n < s`. -/
theorem rennerChooseRatio_le_pow (n k s : ℕ) (hk : 0 < k) :
    (Nat.choose n s : ℝ) / (Nat.choose (n + k) s : ℝ) ≤
      ((n : ℝ) / ((n : ℝ) + (k : ℝ))) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
      by_cases hs : s + 1 ≤ n
      · have hns : 0 < Nat.choose n s := Nat.choose_pos (by omega)
        have hNs : 0 < Nat.choose (n + k) s := Nat.choose_pos (by omega)
        have hNsucc : 0 < Nat.choose (n + k) (s + 1) := Nat.choose_pos (by omega)
        have hN : 0 < (n : ℝ) + (k : ℝ) := by positivity
        have hNsreal : 0 < (n : ℝ) + (k : ℝ) - (s : ℝ) := by
          have hle : (s : ℝ) < (n : ℝ) + (k : ℝ) := by
            exact_mod_cast (show s < n + k by omega)
          linarith
        have hrecn :
            (Nat.choose n (s + 1) : ℝ) * ((s : ℝ) + 1) =
              (Nat.choose n s : ℝ) * ((n : ℝ) - (s : ℝ)) := by
          have h := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq n s)
          simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
          rw [Nat.cast_sub (show s ≤ n by omega)] at h
          exact h
        have hrecN :
            (Nat.choose (n + k) (s + 1) : ℝ) * ((s : ℝ) + 1) =
              (Nat.choose (n + k) s : ℝ) * ((n : ℝ) + (k : ℝ) - (s : ℝ)) := by
          have h := congrArg (fun t : ℕ => (t : ℝ))
            (Nat.choose_succ_right_eq (n + k) s)
          simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
          rw [Nat.cast_sub (show s ≤ n + k by omega)] at h
          push_cast at h
          exact h
        have hcross :
            (Nat.choose n (s + 1) : ℝ) *
                ((Nat.choose (n + k) s : ℝ) *
                  ((n : ℝ) + (k : ℝ) - (s : ℝ))) =
              (Nat.choose n s : ℝ) * ((n : ℝ) - (s : ℝ)) *
                (Nat.choose (n + k) (s + 1) : ℝ) := by
          apply mul_right_cancel₀ (show (s : ℝ) + 1 ≠ 0 by positivity)
          calc
            ((Nat.choose n (s + 1) : ℝ) *
                ((Nat.choose (n + k) s : ℝ) *
                  ((n : ℝ) + (k : ℝ) - (s : ℝ)))) * ((s : ℝ) + 1) =
                ((Nat.choose n (s + 1) : ℝ) * ((s : ℝ) + 1)) *
                  ((Nat.choose (n + k) s : ℝ) *
                    ((n : ℝ) + (k : ℝ) - (s : ℝ))) := by ring
            _ = ((Nat.choose n s : ℝ) * ((n : ℝ) - (s : ℝ))) *
                  ((Nat.choose (n + k) s : ℝ) *
                    ((n : ℝ) + (k : ℝ) - (s : ℝ))) := by rw [hrecn]
            _ = ((Nat.choose n s : ℝ) * ((n : ℝ) - (s : ℝ))) *
                  ((Nat.choose (n + k) (s + 1) : ℝ) * ((s : ℝ) + 1)) := by
                    rw [hrecN]
            _ = ((Nat.choose n s : ℝ) * ((n : ℝ) - (s : ℝ)) *
                  (Nat.choose (n + k) (s + 1) : ℝ)) * ((s : ℝ) + 1) := by ring
        have hratio :
            (Nat.choose n (s + 1) : ℝ) / (Nat.choose (n + k) (s + 1) : ℝ) =
              ((Nat.choose n s : ℝ) / (Nat.choose (n + k) s : ℝ)) *
                (((n : ℝ) - (s : ℝ)) /
                  ((n : ℝ) + (k : ℝ) - (s : ℝ))) := by
          have hn0 : (Nat.choose n s : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt hns)
          have hN0 : (Nat.choose (n + k) s : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt hNs)
          have hNsucc0 : (Nat.choose (n + k) (s + 1) : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt hNsucc)
          field_simp
          linear_combination hcross
        have hfactor :
            ((n : ℝ) - (s : ℝ)) / ((n : ℝ) + (k : ℝ) - (s : ℝ)) ≤
              (n : ℝ) / ((n : ℝ) + (k : ℝ)) := by
          apply (div_le_div_iff₀ hNsreal hN).mpr
          have hsreal : 0 ≤ (s : ℝ) := by positivity
          have hkreal : 0 ≤ (k : ℝ) := by positivity
          nlinarith
        have hfactor_nonneg :
            0 ≤ ((n : ℝ) - (s : ℝ)) / ((n : ℝ) + (k : ℝ) - (s : ℝ)) := by
          apply div_nonneg
          · have : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show s ≤ n by omega)
            linarith
          · exact le_of_lt hNsreal
        rw [hratio]
        calc
          ((Nat.choose n s : ℝ) / (Nat.choose (n + k) s : ℝ)) *
              (((n : ℝ) - (s : ℝ)) / ((n : ℝ) + (k : ℝ) - (s : ℝ))) ≤
            ((n : ℝ) / ((n : ℝ) + (k : ℝ))) ^ s *
              ((n : ℝ) / ((n : ℝ) + (k : ℝ))) := by
            exact mul_le_mul ih hfactor hfactor_nonneg (by positivity)
          _ = ((n : ℝ) / ((n : ℝ) + (k : ℝ))) ^ (s + 1) := by ring
      · rw [Nat.choose_eq_zero_of_lt (show n < s + 1 by omega)]
        simp
        positivity

/-- Once `r < s`, the exponent in the profile-ratio bound can be lowered to
`r+1`; this is the source estimate without a truncated factorial quotient. -/
theorem rennerChooseRatio_le_pow_of_lt (n k r s : ℕ) (hk : 0 < k) (hrs : r < s) :
    (Nat.choose n s : ℝ) / (Nat.choose (n + k) s : ℝ) ≤
      ((n : ℝ) / ((n : ℝ) + (k : ℝ))) ^ (r + 1) := by
  have hN : 0 < (n : ℝ) + (k : ℝ) := by positivity
  have hq0 : 0 ≤ (n : ℝ) / ((n : ℝ) + (k : ℝ)) := by positivity
  have hq1 : (n : ℝ) / ((n : ℝ) + (k : ℝ)) ≤ 1 := by
    apply (div_le_one hN).mpr
    have : 0 ≤ (k : ℝ) := by positivity
    linarith
  exact (rennerChooseRatio_le_pow n k s hk).trans
    (pow_le_pow_of_le_one hq0 hq1 (by omega))

/-- The aligned Renner Gamma average obeys the exact source exponential bound. -/
theorem rennerGammaScalar_basisPureVectorAt_le_exp [Nonempty a]
    (z : a) (m k r : ℕ) (hk : 0 < k) :
    rennerGammaScalar (a := a) (basisPureVectorAt z) m k r ≤
      Real.exp (-((k : ℝ) * ((r : ℝ) + 1) /
        (((m + r : ℕ) : ℝ) + (k : ℝ)))) := by
  classical
  let c : TensorPowerProfile a ((m + r) + k) → ℝ := fun p =>
    if profileBaseDistance (a := a) z p ≤ r then 0 else
      (Nat.choose (m + r) (profileBaseDistance (a := a) z p) : ℝ) /
        (Nat.choose ((m + r) + k) (profileBaseDistance (a := a) z p) : ℝ)
  let q : ℝ := ((m + r : ℕ) : ℝ) / (((m + r : ℕ) : ℝ) + (k : ℝ))
  have hdiag (p : TensorPowerProfile a ((m + r) + k)) :
      profileMatrixCoeff (a := a)
          (rennerGammaSeed (a := a) (basisPureVectorAt z) m k r) p p =
        if profileBaseDistance (a := a) z p ≤ r then 0 else
          (Nat.choose (m + r) (profileBaseDistance (a := a) z p) : ℂ) /
            (Nat.choose ((m + r) + k) (profileBaseDistance (a := a) z p) : ℂ) :=
    rennerGammaSeed_profileMatrixCoeff_basisPureVectorAt (a := a) z m k r p
  have htrace :
      (symmetricProjectionMatrix (a := a) ((m + r) + k) *
        rennerGammaSeed (a := a) (basisPureVectorAt z) m k r).trace.re =
          ∑ p : TensorPowerProfile a ((m + r) + k), c p := by
    rw [trace_symmetricProjectionMatrix_mul_eq_sum_profileMatrixCoeff,
      Complex.re_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [hdiag p]
    by_cases hs : profileBaseDistance (a := a) z p ≤ r <;> simp [c, hs]
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hc_le (p : TensorPowerProfile a ((m + r) + k)) :
      c p ≤ q ^ (r + 1) := by
    by_cases hs : profileBaseDistance (a := a) z p ≤ r
    · rw [show c p = 0 by simp [c, hs]]
      exact pow_nonneg hq _
    · have hrs : r < profileBaseDistance (a := a) z p := by omega
      simpa only [c, hs, ↓reduceIte, q] using
        rennerChooseRatio_le_pow_of_lt (m + r) k r
          (profileBaseDistance (a := a) z p) hk hrs
  have hsum_le :
      (∑ p : TensorPowerProfile a ((m + r) + k), c p) ≤
        ∑ _p : TensorPowerProfile a ((m + r) + k), q ^ (r + 1) := by
    exact Finset.sum_le_sum fun p _ => hc_le p
  have hcard :
      0 < (Fintype.card (TensorPowerProfile a ((m + r) + k)) : ℝ) := by
    exact_mod_cast TensorPowerProfile.card_pos (a := a) ((m + r) + k)
  calc
    rennerGammaScalar (a := a) (basisPureVectorAt z) m k r =
        (∑ p : TensorPowerProfile a ((m + r) + k), c p) /
          (Fintype.card (TensorPowerProfile a ((m + r) + k)) : ℝ) := by
      unfold rennerGammaScalar
      rw [htrace]
    _ ≤ (∑ _p : TensorPowerProfile a ((m + r) + k), q ^ (r + 1)) /
          (Fintype.card (TensorPowerProfile a ((m + r) + k)) : ℝ) :=
      div_le_div_of_nonneg_right hsum_le hcard.le
    _ = q ^ (r + 1) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hcard.ne']
    _ ≤ Real.exp (-((k : ℝ) * ((r : ℝ) + 1) /
        (((m + r : ℕ) : ℝ) + (k : ℝ)))) := by
      simpa only [q] using rennerRetainedRatio_pow_le_exp (m + r) k r hk

/-- Multiply a Gamma exponential bound by the sharp symmetric-dimension bound
and rewrite it with the exact logarithmic source exponent
[Renner2007SymmetryIndependence, sub.tex:919-988]. -/
theorem rennerDimension_mul_gamma_le_exp (n k r d : ℕ) (hk : 2 ≤ k)
    (D γ : ℝ) (hDle : D ≤ (k : ℝ) ^ d)
    (hγ : 0 ≤ γ)
    (hγle : γ ≤ Real.exp (-((k : ℝ) * ((r : ℝ) + 1) /
      ((n : ℝ) + (k : ℝ))))) :
    D * γ ≤ Real.exp (-((k : ℝ) * ((r : ℝ) + 1) /
      ((n : ℝ) + (k : ℝ))) + (d : ℝ) * Real.log k) := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkpow : (k : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log k) := by
    calc
      (k : ℝ) ^ d = Real.exp (Real.log ((k : ℝ) ^ d)) :=
        (Real.exp_log (by positivity)).symm
      _ = Real.exp ((d : ℝ) * Real.log k) := by rw [Real.log_pow]
  calc
    D * γ ≤ (k : ℝ) ^ d * Real.exp (-((k : ℝ) * ((r : ℝ) + 1) /
      ((n : ℝ) + (k : ℝ)))) :=
      mul_le_mul hDle hγle hγ (by positivity)
    _ = Real.exp (-((k : ℝ) * ((r : ℝ) + 1) /
      ((n : ℝ) + (k : ℝ))) + (d : ℝ) * Real.log k) := by
      rw [hkpow, ← Real.exp_add]
      congr 1
      ring

/-- Shared packaging step: the gentle bound, exact defect evaluation, and arithmetic. -/
private theorem State.rennerTraceNorm_le_three_exp_of_gentle
    [Nonempty a] {m k r d : ℕ} (hk : 2 ≤ k)
    (hd : Fintype.card a = d) (z : a)
    (ρ : State (TensorPower a ((m + r) + k)))
    (hρ : ρ.SupportedOnSymmetricSubspace (a := a))
    (hγle : rennerGammaScalar (a := a) (basisPureVectorAt z) m k r ≤
      Real.exp (-((k : ℝ) * ((r : ℝ) + 1) /
        (((m + r : ℕ) : ℝ) + (k : ℝ)))))
    {B : CMatrix (TensorPower a (m + r))}
    (hgentle : traceNorm
        ((ρ.traceOutLastK (a := a) (n := m + r) (k := k)).matrix - B) ≤
      3 * traceNorm
        (∫ U : Matrix.unitaryGroup a ℂ,
          ((1 : CMatrix (TensorPower a (m + r))) -
            rennerMIIDProjector (a := a) m r (basisPureVectorAt z) U) *
            ρ.rennerRhoUMatrix (a := a) (n := m + r) (k := k)
              (basisPureVectorAt z) U
          ∂unitaryHaarMeasure (a := a))) :
    traceNorm
        ((ρ.traceOutLastK (a := a) (n := m + r) (k := k)).matrix - B) ≤
      3 * Real.exp (-((k : ℝ) * ((r : ℝ) + 1) /
        (((m + r : ℕ) : ℝ) + (k : ℝ))) + (d : ℝ) * Real.log (k : ℝ)) := by
  have hDle : (Fintype.card (TensorPowerProfile a k) : ℝ) ≤ (k : ℝ) ^ d := by
    calc
      (Fintype.card (TensorPowerProfile a k) : ℝ) ≤
          (k : ℝ) ^ Fintype.card a := by
        exact_mod_cast (tensorPowerProfile_card_le_pow (a := a) hk)
      _ = (k : ℝ) ^ d := by rw [hd]
  calc
    traceNorm
        ((ρ.traceOutLastK (a := a) (n := m + r) (k := k)).matrix - B) ≤
      3 * traceNorm
        (∫ U : Matrix.unitaryGroup a ℂ,
          ((1 : CMatrix (TensorPower a (m + r))) -
            rennerMIIDProjector (a := a) m r (basisPureVectorAt z) U) *
            ρ.rennerRhoUMatrix (a := a) (n := m + r) (k := k)
              (basisPureVectorAt z) U
          ∂unitaryHaarMeasure (a := a)) := hgentle
    _ = 3 * ((Fintype.card (TensorPowerProfile a k) : ℝ) *
        rennerGammaScalar (a := a) (basisPureVectorAt z) m k r) := by
      rw [State.rennerDefect_traceNorm_eq_dim_mul_gamma
        (a := a) ρ (basisPureVectorAt z) hρ]
    _ ≤ 3 * Real.exp (-((k : ℝ) * ((r : ℝ) + 1) /
        (((m + r : ℕ) : ℝ) + (k : ℝ))) + (d : ℝ) * Real.log (k : ℝ)) := by
      exact mul_le_mul_of_nonneg_left
        (rennerDimension_mul_gamma_le_exp (m + r) k r d hk
          (Fintype.card (TensorPowerProfile a k) : ℝ)
          (rennerGammaScalar (a := a) (basisPureVectorAt z) m k r)
          hDle
          (rennerGammaScalar_nonneg (a := a) (basisPureVectorAt z) m k r)
          hγle)
        (by norm_num : (0 : ℝ) ≤ 3)

/-- Fresh-retained-length mixed realization. -/
theorem State.rennerDeFinetti_exists_supportedSubnormalizedMixture_traceNorm_le_add
    [Nonempty a] {m k r d : ℕ} (hk : 2 ≤ k)
    (hd : Fintype.card a = d) (z : a)
    (ρ : State (TensorPower a ((m + r) + k)))
    (hρ : ρ.SupportedOnSymmetricSubspace (a := a)) :
    ∃ (ι : Type u) (_ : Fintype ι)
      (M : FiniteRennerMIIDSupportedSubnormalizedMixture ι a m r),
      M.matrix = ρ.rennerProjectedRhoUAverageMatrix
        (a := a) (m := m) (k := k) (r := r) (basisPureVectorAt z) ∧
      (∀ i, symmetricProjectionMatrix (a := a) (m + r) *
          (M.components i).matrix *
        symmetricProjectionMatrix (a := a) (m + r) =
          (M.components i).matrix) ∧
      traceNorm
          ((ρ.traceOutLastK (a := a) (n := m + r) (k := k)).matrix - M.matrix) ≤
        3 * Real.exp (-((k : ℝ) * ((r : ℝ) + 1) /
          (((m + r : ℕ) : ℝ) + (k : ℝ))) + (d : ℝ) * Real.log (k : ℝ)) := by
  have hγle : rennerGammaScalar (a := a) (basisPureVectorAt z) m k r ≤
      Real.exp (-((k : ℝ) * ((r : ℝ) + 1) /
        (((m + r : ℕ) : ℝ) + (k : ℝ)))) := by
    exact rennerGammaScalar_basisPureVectorAt_le_exp
      (a := a) z m k r (by omega)
  obtain ⟨ι, hι, M, hM, hsym, hgentle⟩ :=
    State.rennerProjectedFamily_exists_supportedSymmetricSubnormalizedMixture_gentle_bound
      (a := a) ρ (basisPureVectorAt z) hρ
  refine ⟨ι, hι, M, hM, hsym, ?_⟩
  exact State.rennerTraceNorm_le_three_exp_of_gentle
    (a := a) hk hd z ρ hρ hγle hgentle

/-- Fresh-retained-length rank-at-most-one companion. -/
theorem State.rennerDeFinetti_exists_supportedRankOneSubnormalizedMixture_traceNorm_le_add
    [Nonempty a] {m k r d : ℕ} (hk : 2 ≤ k)
    (hd : Fintype.card a = d) (z : a)
    (ψ : PureVector (TensorPower a ((m + r) + k)))
    (hψ : ψ.state.SupportedOnSymmetricSubspace (a := a)) :
    ∃ (ι : Type u) (_ : Fintype ι)
      (M : FiniteRennerMIIDSupportedRankOneSubnormalizedMixture ι a m r),
      M.matrix = ψ.state.rennerProjectedRhoUAverageMatrix
        (a := a) (m := m) (k := k) (r := r) (basisPureVectorAt z) ∧
      (∀ i, symmetricProjectionMatrix (a := a) (m + r) *
          (M.components i).matrix *
        symmetricProjectionMatrix (a := a) (m + r) =
          (M.components i).matrix) ∧
      traceNorm
          ((ψ.state.traceOutLastK (a := a) (n := m + r) (k := k)).matrix - M.matrix) ≤
        3 * Real.exp (-((k : ℝ) * ((r : ℝ) + 1) /
          (((m + r : ℕ) : ℝ) + (k : ℝ))) + (d : ℝ) * Real.log (k : ℝ)) := by
  have hγle : rennerGammaScalar (a := a) (basisPureVectorAt z) m k r ≤
      Real.exp (-((k : ℝ) * ((r : ℝ) + 1) /
        (((m + r : ℕ) : ℝ) + (k : ℝ)))) := by
    exact rennerGammaScalar_basisPureVectorAt_le_exp
      (a := a) z m k r (by omega)
  obtain ⟨ι, hι, M, hM, hsym, hgentle⟩ :=
    State.rennerProjectedFamily_exists_supportedSymmetricRankOneSubnormalizedMixture_gentle_bound
      (a := a) ψ (basisPureVectorAt z) hψ
  refine ⟨ι, hι, M, hM, hsym, ?_⟩
  exact State.rennerTraceNorm_le_three_exp_of_gentle
    (a := a) hk hd z ψ.state hψ hγle hgentle

/-- Finite supported-subnormalized Renner de-Finetti representation
[Renner2007SymmetryIndependence, sub.tex:619-632]. -/
theorem State.rennerDeFinetti_exists_supportedSubnormalizedMixture_traceNorm_le
    [Nonempty a] (n k r d : ℕ) (hk : 2 ≤ k) (hrn : r ≤ n)
    (hd : Fintype.card a = d)
    (ρ : State (TensorPower a (n + k)))
    (hρ : ρ.SupportedOnSymmetricSubspace (a := a)) :
    let m := n - r
    let hmr : m + r = n := Nat.sub_add_cancel hrn
    let e : TensorPower a (m + r) ≃ TensorPower a n :=
      Equiv.cast (congrArg (TensorPower a) hmr)
    let eK : TensorPower a (n + k) ≃ TensorPower a ((m + r) + k) :=
      Equiv.cast (congrArg (fun t : ℕ => TensorPower a (t + k)) hmr.symm)
    let z : a := Classical.choice (inferInstance : Nonempty a)
    ∃ (ι : Type u) (_ : Fintype ι)
      (M : FiniteRennerMIIDSupportedSubnormalizedMixture ι a m r),
      M.matrix = (ρ.reindex eK).rennerProjectedRhoUAverageMatrix
        (a := a) (m := m) (k := k) (r := r) (basisPureVectorAt z) ∧
      (∀ i, symmetricProjectionMatrix (a := a) n *
          ((M.components i).reindex e).matrix *
        symmetricProjectionMatrix (a := a) n =
          ((M.components i).reindex e).matrix) ∧
      traceNorm
          ((ρ.traceOutLastK (a := a) (n := n) (k := k)).matrix -
            (M.state.reindex e).matrix) ≤
        3 * Real.exp (-((k : ℝ) * ((r : ℝ) + 1) /
          ((n : ℝ) + (k : ℝ))) + (d : ℝ) * Real.log (k : ℝ)) := by
  classical
  let m := n - r
  have hmr : m + r = n := Nat.sub_add_cancel hrn
  let e : TensorPower a (m + r) ≃ TensorPower a n :=
    Equiv.cast (congrArg (TensorPower a) hmr)
  let eK : TensorPower a (n + k) ≃ TensorPower a ((m + r) + k) :=
    Equiv.cast (congrArg (fun t : ℕ => TensorPower a (t + k)) hmr.symm)
  let z : a := Classical.choice (inferInstance : Nonempty a)
  change ∃ (ι : Type u) (_ : Fintype ι)
    (M : FiniteRennerMIIDSupportedSubnormalizedMixture ι a m r),
    M.matrix = (ρ.reindex eK).rennerProjectedRhoUAverageMatrix
      (a := a) (m := m) (k := k) (r := r) (basisPureVectorAt z) ∧
    (∀ i, symmetricProjectionMatrix (a := a) n *
        ((M.components i).reindex e).matrix *
      symmetricProjectionMatrix (a := a) n =
        ((M.components i).reindex e).matrix) ∧
    traceNorm
        ((ρ.traceOutLastK (a := a) (n := n) (k := k)).matrix -
          (M.state.reindex e).matrix) ≤
      3 * Real.exp (-((k : ℝ) * ((r : ℝ) + 1) /
        ((n : ℝ) + (k : ℝ))) + (d : ℝ) * Real.log (k : ℝ))
  clear_value m
  subst n
  simpa [e, eK, State.reindex_matrix, SubnormalizedState.reindex_matrix] using
    (State.rennerDeFinetti_exists_supportedSubnormalizedMixture_traceNorm_le_add
      (a := a) (m := m) (k := k) (r := r) (d := d) hk hd z ρ hρ)

/-- Rank-at-most-one finite Renner companion for pure input
[Renner2007SymmetryIndependence, sub.tex:619-632]. -/
theorem State.rennerDeFinetti_exists_supportedRankOneSubnormalizedMixture_traceNorm_le
    [Nonempty a] (n k r d : ℕ) (hk : 2 ≤ k) (hrn : r ≤ n)
    (hd : Fintype.card a = d)
    (ψ : PureVector (TensorPower a (n + k)))
    (hψ : ψ.state.SupportedOnSymmetricSubspace (a := a)) :
    let m := n - r
    let hmr : m + r = n := Nat.sub_add_cancel hrn
    let e : TensorPower a (m + r) ≃ TensorPower a n :=
      Equiv.cast (congrArg (TensorPower a) hmr)
    let eK : TensorPower a (n + k) ≃ TensorPower a ((m + r) + k) :=
      Equiv.cast (congrArg (fun t : ℕ => TensorPower a (t + k)) hmr.symm)
    let z : a := Classical.choice (inferInstance : Nonempty a)
    ∃ (ι : Type u) (_ : Fintype ι)
      (M : FiniteRennerMIIDSupportedRankOneSubnormalizedMixture ι a m r),
      M.matrix = (ψ.state.reindex eK).rennerProjectedRhoUAverageMatrix
        (a := a) (m := m) (k := k) (r := r) (basisPureVectorAt z) ∧
      (∀ i, symmetricProjectionMatrix (a := a) n *
          ((M.components i).reindex e).matrix *
        symmetricProjectionMatrix (a := a) n =
          ((M.components i).reindex e).matrix) ∧
      traceNorm
          ((ψ.state.traceOutLastK (a := a) (n := n) (k := k)).matrix -
            (M.state.reindex e).matrix) ≤
        3 * Real.exp (-((k : ℝ) * ((r : ℝ) + 1) /
          ((n : ℝ) + (k : ℝ))) + (d : ℝ) * Real.log (k : ℝ)) := by
  classical
  let m := n - r
  have hmr : m + r = n := Nat.sub_add_cancel hrn
  let e : TensorPower a (m + r) ≃ TensorPower a n :=
    Equiv.cast (congrArg (TensorPower a) hmr)
  let eK : TensorPower a (n + k) ≃ TensorPower a ((m + r) + k) :=
    Equiv.cast (congrArg (fun t : ℕ => TensorPower a (t + k)) hmr.symm)
  let z : a := Classical.choice (inferInstance : Nonempty a)
  change ∃ (ι : Type u) (_ : Fintype ι)
    (M : FiniteRennerMIIDSupportedRankOneSubnormalizedMixture ι a m r),
    M.matrix = (ψ.state.reindex eK).rennerProjectedRhoUAverageMatrix
      (a := a) (m := m) (k := k) (r := r) (basisPureVectorAt z) ∧
    (∀ i, symmetricProjectionMatrix (a := a) n *
        ((M.components i).reindex e).matrix *
      symmetricProjectionMatrix (a := a) n =
        ((M.components i).reindex e).matrix) ∧
    traceNorm
        ((ψ.state.traceOutLastK (a := a) (n := n) (k := k)).matrix -
          (M.state.reindex e).matrix) ≤
      3 * Real.exp (-((k : ℝ) * ((r : ℝ) + 1) /
        ((n : ℝ) + (k : ℝ))) + (d : ℝ) * Real.log (k : ℝ))
  clear_value m
  subst n
  simpa [e, eK, State.reindex_matrix, SubnormalizedState.reindex_matrix] using
    (State.rennerDeFinetti_exists_supportedRankOneSubnormalizedMixture_traceNorm_le_add
      (a := a) (m := m) (k := k) (r := r) (d := d) hk hd z ψ hψ)

end

end QIT
