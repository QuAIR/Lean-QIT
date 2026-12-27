/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Channels.Diamond
public import QIT.Core.Channel
public import QIT.Core.Pure
public import QIT.Core.State
public import QIT.Core.System
public import QIT.States.TraceNorm.Distance
public import QIT.Symmetry.DeFinetti.Domination
public import QIT.Symmetry.DeFinetti.Postselection
public import QIT.Symmetry.DeFinetti.ProfilesMixtures
public import QIT.Symmetry.DeFinetti.RennerBarycenter
public import QIT.Symmetry.DeFinetti.RennerProjectors
public import QIT.Symmetry.DeFinetti.Twirling
public import QIT.Symmetry.SymmetricSubspace
public import QIT.Symmetry.UnitaryTwirl
public import QIT.Util.Matrix
public import QIT.Util.TensorPower
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Polynomial-size CKR reference package

Sharp Caratheodory decomposition bounds for probability integrals, real dimension
bounds for traceless Hermitian matrices fixed by a projector sandwich, sharp
polynomial bounds on the symmetric-subspace dimension, the profile isometry, and
the Haar-integral representation of the symmetric reference state as the unitary
twirl of a pure tensor power. These are the ingredients of the exact finite
pure-IID decomposition of the CKR reference state with polynomially many terms.
-/

@[expose] public section

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal
open MeasureTheory

namespace QIT

universe u v w

noncomputable section

/-! ### Sharp Caratheodory bound for probability integrals -/

/-- A probability integral of a continuous function on a compact domain whose values
lie in one affine translate `x₀ + W` of a real subspace `W` is a strictly positive
convex combination of at most `finrank ℝ W + 1` values of the function. -/
theorem exists_convexCombination_le_finrank_succ_of_integral
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E]
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] [CompactSpace α]
    (f : α → E) (W : Submodule ℝ E) (x₀ : E)
    (hf : Continuous f) (hfi : Integrable f μ) (hW : ∀ x, f x - x₀ ∈ W) :
    ∃ (ι : Type u) (_ : Fintype ι) (z : ι → α) (w : ι → ℝ),
      Fintype.card ι ≤ Module.finrank ℝ W + 1 ∧ (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      (∫ x, f x ∂μ) = ∑ i, w i • f (z i) := by
  have hmem : (∫ x, f x ∂μ) ∈ convexHull ℝ (Set.range f) :=
    integral_mem_convexHull_range f hf hfi
  obtain ⟨ι, hι, z', w, hz', hai, hw, hsum, hrepr⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem
  have hspan : vectorSpan ℝ (Set.range z') ≤ W := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    obtain ⟨x₁, hx₁⟩ := hz' hy₁
    obtain ⟨x₂, hx₂⟩ := hz' hy₂
    have hsub : y₁ -ᵥ y₂ = (f x₁ - x₀) - (f x₂ - x₀) := by
      rw [vsub_eq_sub, ← hx₁, ← hx₂]
      abel
    dsimp only
    rw [hsub]
    exact W.sub_mem (hW x₁) (hW x₂)
  have hcard : Fintype.card ι ≤ Module.finrank ℝ W + 1 :=
    hai.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_mono hspan) 1)
  choose z hz using fun i => hz' (Set.mem_range_self i)
  refine ⟨ι, hι, z, w, hcard, hw, hsum, ?_⟩
  rw [← hrepr]
  exact Finset.sum_congr rfl fun i _ => by rw [hz i]

/-! ### Real dimension bounds for traceless Hermitian matrices -/

/-- The real subspace of Hermitian, traceless complex matrices fixed by the sandwich
`X ↦ P * X * P`. -/
def tracelessHermitianFixedSubmodule (α : Type*) [Fintype α] [DecidableEq α] (P : CMatrix α) :
    Submodule ℝ (CMatrix α) :=
  selfAdjoint.submodule ℝ (CMatrix α) ⊓
    LinearMap.ker (Matrix.traceLinearMap α ℝ ℂ) ⊓
    LinearMap.ker
      ({ toFun := fun X : CMatrix α => X - P * X * P
         map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul, sub_add_sub_comm]
         map_smul' := fun r X => by simp [smul_sub] } :
        CMatrix α →ₗ[ℝ] CMatrix α)

/-- A Hermitian, traceless matrix fixed by `P * X * P = X` belongs to
`tracelessHermitianFixedSubmodule α P`. -/
theorem mem_tracelessHermitianFixedSubmodule {α : Type*} [Fintype α] [DecidableEq α]
    {P X : CMatrix α} (hH : X.IsHermitian) (ht : X.trace = 0) (hfix : P * X * P = X) :
    X ∈ tracelessHermitianFixedSubmodule α P := by
  refine ⟨⟨hH.isSelfAdjoint, ?_⟩, ?_⟩
  · simpa [LinearMap.mem_ker] using ht
  · simp [LinearMap.mem_ker, hfix]

/-- The real dimension of the space of Hermitian complex `κ × κ` matrices equals
`Fintype.card κ * Fintype.card κ`. -/
theorem finrank_selfAdjointMatrix {κ : Type*} [Fintype κ] [DecidableEq κ] :
    Module.finrank ℝ (selfAdjoint.submodule ℝ (CMatrix κ)) =
      Fintype.card κ * Fintype.card κ := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (imaginaryPart (A := CMatrix κ))
  have hrange : LinearMap.range (imaginaryPart (A := CMatrix κ)) = ⊤ :=
    LinearMap.range_eq_top.mpr imaginaryPart_surjective
  let e : selfAdjoint.submodule ℝ (CMatrix κ) ≃ₗ[ℝ] selfAdjoint (CMatrix κ) :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdim : Module.finrank ℝ (CMatrix κ) = 2 * (Fintype.card κ * Fintype.card κ) := by
    rw [finrank_real_of_complex (CMatrix κ),
      Module.finrank_matrix (R := ℂ) (M := ℂ) κ κ, Module.finrank_self, mul_one]
  rw [hrange, finrank_top, ker_imaginaryPart, ← e.finrank_eq, hdim] at hrn
  omega

/-- For an isometry `V : Matrix α κ ℂ` (`Vᴴ * V = 1`) on a nonempty index type `κ`,
the real subspace of traceless Hermitian matrices fixed by `(V * Vᴴ) * · * (V * Vᴴ)`
has real dimension at most `Fintype.card κ * Fintype.card κ - 1`. -/
theorem finrank_tracelessHermitianFixedSubmodule_le {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] (V : Matrix α κ ℂ)
    (hV : V.conjTranspose * V = 1) :
    Module.finrank ℝ (tracelessHermitianFixedSubmodule α (V * V.conjTranspose)) + 1 ≤
      Fintype.card κ * Fintype.card κ := by
  let H : Submodule ℝ (CMatrix κ) := selfAdjoint.submodule ℝ (CMatrix κ)
  let trRe : H →ₗ[ℝ] ℝ :=
    (Complex.reLm.comp (Matrix.traceLinearMap κ ℝ ℂ)).comp H.subtype
  let E₀ : Submodule ℝ H := LinearMap.ker trRe
  have hP : (V * V.conjTranspose) * (V * V.conjTranspose) = V * V.conjTranspose := by
    calc (V * V.conjTranspose) * (V * V.conjTranspose)
        = V * (V.conjTranspose * V) * V.conjTranspose := by simp [Matrix.mul_assoc]
      _ = V * (1 : CMatrix κ) * V.conjTranspose := by rw [hV]
      _ = V * V.conjTranspose := by rw [Matrix.mul_one]
  let φ : tracelessHermitianFixedSubmodule α (V * V.conjTranspose) →ₗ[ℝ] E₀ :=
    { toFun := fun X =>
        ⟨⟨V.conjTranspose * X.1 * V, by
            show (V.conjTranspose * X.1 * V).IsHermitian
            rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, X.2.1.1.isHermitian.eq, Matrix.mul_assoc]⟩, by
          have hfix : (V * V.conjTranspose) * X.1 * (V * V.conjTranspose) = X.1 :=
            (sub_eq_zero.mp X.2.2).symm
          have hPX : (V * V.conjTranspose) * X.1 = X.1 := by
            calc (V * V.conjTranspose) * X.1
                = (V * V.conjTranspose) *
                    ((V * V.conjTranspose) * X.1 * (V * V.conjTranspose)) := by
                  rw [hfix]
              _ = ((V * V.conjTranspose) * (V * V.conjTranspose)) * X.1 *
                    (V * V.conjTranspose) := by
                  simp [Matrix.mul_assoc]
              _ = (V * V.conjTranspose) * X.1 * (V * V.conjTranspose) := by rw [hP]
              _ = X.1 := hfix
          have htrX : X.1.trace = 0 := X.2.1.2
          have htr : (V.conjTranspose * X.1 * V).trace = 0 := by
            rw [Matrix.trace_mul_cycle, hPX, htrX]
          show (V.conjTranspose * X.1 * V).trace.re = 0
          rw [htr]
          simp⟩
      map_add' := fun X Y => by
        ext i j
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X => by
        ext i j
        simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hφ_inj : Function.Injective φ := by
    intro X Y hXY
    have hmat : V.conjTranspose * X.1 * V = V.conjTranspose * Y.1 * V :=
      congrArg (fun Z => (Z.1 : CMatrix κ)) hXY
    apply Subtype.ext
    have hX : X.1 = (V * V.conjTranspose) * X.1 * (V * V.conjTranspose) :=
      sub_eq_zero.mp X.2.2
    have hY : Y.1 = (V * V.conjTranspose) * Y.1 * (V * V.conjTranspose) :=
      sub_eq_zero.mp Y.2.2
    calc X.1 = (V * V.conjTranspose) * X.1 * (V * V.conjTranspose) := hX
      _ = V * (V.conjTranspose * X.1 * V) * V.conjTranspose := by simp [Matrix.mul_assoc]
      _ = V * (V.conjTranspose * Y.1 * V) * V.conjTranspose := by rw [hmat]
      _ = (V * V.conjTranspose) * Y.1 * (V * V.conjTranspose) := by simp [Matrix.mul_assoc]
      _ = Y.1 := hY.symm
  have hle : Module.finrank ℝ (tracelessHermitianFixedSubmodule α (V * V.conjTranspose)) ≤
      Module.finrank ℝ E₀ :=
    LinearMap.finrank_le_finrank_of_injective hφ_inj
  have hne : E₀ ≠ ⊤ := by
    intro htop
    let oneH : H := ⟨(1 : CMatrix κ), Matrix.isHermitian_one.isSelfAdjoint⟩
    have hmem : oneH ∈ E₀ := by rw [htop]; trivial
    have htr : ((1 : CMatrix κ).trace).re = 0 := hmem
    rw [Matrix.trace_one, Complex.natCast_re] at htr
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) htr
  have hlt : Module.finrank ℝ E₀ < Module.finrank ℝ H :=
    Submodule.finrank_lt hne
  have hdim : Module.finrank ℝ H = Fintype.card κ * Fintype.card κ :=
    finrank_selfAdjointMatrix
  omega

/-! ### Sharp symmetric-dimension bounds and the profile isometry -/

variable {a : Type v}
variable [Fintype a] [DecidableEq a]

/-- The number of realized length-`n` tensor-power type profiles over a nonempty finite
alphabet `a` is bounded by `(n + 1) ^ (Fintype.card a - 1)`, since the sum constraint
uniquely determines one chosen coordinate from the remaining `Fintype.card a - 1`
coordinates. -/
theorem tensorPowerProfile_card_le_pow_sub_one [Nonempty a] (n : ℕ) :
    Fintype.card (TensorPowerProfile a n) ≤ (n + 1) ^ (Fintype.card a - 1) := by
  let z₀ : a := Classical.arbitrary a
  let f : TensorPowerProfile a n → ({z : a // z ≠ z₀} → Fin (n + 1)) :=
    fun p z => ⟨p.1 z.1, Nat.lt_succ_of_le (TensorPowerProfile.coord_le_length (a := a) p z.1)⟩
  have hfinj : Function.Injective f := by
    intro p q hpq
    have hne : ∀ z : a, z ≠ z₀ → p.1 z = q.1 z := fun z hz =>
      congrArg Fin.val (congrFun hpq ⟨z, hz⟩)
    have hsum_erase :
        ∑ z ∈ Finset.univ.erase z₀, p.1 z = ∑ z ∈ Finset.univ.erase z₀, q.1 z :=
      Finset.sum_congr rfl fun z hz => hne z (Finset.ne_of_mem_erase hz)
    have hp_sum : p.1 z₀ + ∑ z ∈ Finset.univ.erase z₀, p.1 z = n := by
      rw [Finset.add_sum_erase Finset.univ p.1 (Finset.mem_univ z₀)]
      exact tensorPowerTypeProfile_sum_of_mem_profiles (a := a) n p.2
    have hq_sum : q.1 z₀ + ∑ z ∈ Finset.univ.erase z₀, q.1 z = n := by
      rw [Finset.add_sum_erase Finset.univ q.1 (Finset.mem_univ z₀)]
      exact tensorPowerTypeProfile_sum_of_mem_profiles (a := a) n q.2
    have hz₀ : p.1 z₀ = q.1 z₀ := by omega
    apply Subtype.ext
    funext z
    by_cases hz : z = z₀
    · exact hz ▸ hz₀
    · exact hne z hz
  have hle :
      Fintype.card (TensorPowerProfile a n) ≤
        Fintype.card ({z : a // z ≠ z₀} → Fin (n + 1)) :=
    Fintype.card_le_of_injective f hfinj
  have hcard_sub : Fintype.card {z : a // z ≠ z₀} = Fintype.card a - 1 := by
    rw [Fintype.card_subtype]
    have hfilter : Finset.univ.filter (fun z : a => z ≠ z₀) = Finset.univ.erase z₀ := by
      ext z
      simp [Finset.mem_erase]
    rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ]
  simpa [Fintype.card_fun, Fintype.card_fin, hcard_sub] using hle

/-- The CKR purifying register has cardinality at most `(n + 1) ^ (Fintype.card a ^ 2 - 1)`. -/
theorem ckrPurifyingRegister_card_le_pow [Nonempty a] (n : ℕ) :
    Fintype.card (ckrPurifyingRegister a n) ≤ (n + 1) ^ (Fintype.card a ^ 2 - 1) := by
  simpa [ckrPurifyingRegister, Fintype.card_prod, sq] using
    tensorPowerProfile_card_le_pow_sub_one (a := Prod a a) n

/-- The natural logarithm of the CKR purifying-register dimension grows at most as
`(Fintype.card a ^ 2 - 1) * Real.log (n + 1)`. -/
theorem ckrPurifyingRegister_log_card_le [Nonempty a] (n : ℕ) :
    Real.log ((Fintype.card (ckrPurifyingRegister a n) : ℝ)) ≤
      ((Fintype.card a ^ 2 - 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (Fintype.card (ckrPurifyingRegister a n) : ℝ) := by
    exact_mod_cast TensorPowerProfile.card_pos (a := Prod a a) n
  have hcard :
      (Fintype.card (ckrPurifyingRegister a n) : ℝ) ≤
        ((n : ℝ) + 1) ^ (Fintype.card a ^ 2 - 1) := by
    exact_mod_cast ckrPurifyingRegister_card_le_pow (a := a) n
  calc
    Real.log ((Fintype.card (ckrPurifyingRegister a n) : ℝ))
        ≤ Real.log (((n : ℝ) + 1) ^ (Fintype.card a ^ 2 - 1)) :=
          Real.log_le_log hpos hcard
    _ = ((Fintype.card a ^ 2 - 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) :=
          Real.log_pow ((n : ℝ) + 1) (Fintype.card a ^ 2 - 1)

/-- The profile isometry whose columns are the normalized tensor-power profile unit
vectors for a general finite alphabet `a`. -/
def profileIsometryMatrix (a : Type v) [Fintype a] [DecidableEq a] (n : ℕ) :
    Matrix (TensorPower a n) (TensorPowerProfile a n) ℂ :=
  fun x p => tensorPowerProfileUnitVector (a := a) p x

/-- The profile isometry resolves the symmetric projection matrix as `V * Vᴴ = P_sym`. -/
theorem profileIsometryMatrix_mul_conjTranspose [Nonempty a] (n : ℕ) :
    profileIsometryMatrix a n * (profileIsometryMatrix a n).conjTranspose =
      symmetricProjectionMatrix (a := a) n := by
  classical
  ext x y
  calc
    (profileIsometryMatrix a n *
        (profileIsometryMatrix a n).conjTranspose) x y =
        ∑ p : TensorPowerProfile a n,
          tensorPowerProfileUnitVector (a := a) p x *
            star (tensorPowerProfileUnitVector (a := a) p y) := by
          simp [profileIsometryMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = (∑ p : TensorPowerProfile a n,
          rankOneMatrix (tensorPowerProfileUnitVector (a := a) p)) x y := by
          rw [Matrix.sum_apply]
          rfl
    _ = symmetricProjectionMatrix (a := a) n x y := by
          rw [symmetricProjectionMatrix_eq_sum_rankOne_profileUnitVector]

/-- The columns of the profile isometry are orthonormal, so `Vᴴ * V = 1`. -/
theorem profileIsometryMatrix_conjTranspose_mul (n : ℕ) :
    (profileIsometryMatrix a n).conjTranspose * profileIsometryMatrix a n = 1 := by
  classical
  ext p q
  calc
    ((profileIsometryMatrix a n).conjTranspose *
        profileIsometryMatrix a n) p q =
        ∑ x : TensorPower a n,
          star (tensorPowerProfileUnitVector (a := a) p x) *
            tensorPowerProfileUnitVector (a := a) q x := by
          simp [profileIsometryMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = (1 : CMatrix (TensorPowerProfile a n)) p q := by
          rw [tensorPowerProfileUnitVector_inner]
          by_cases hpq : p = q
          · subst q
            simp
          · simp [hpq]

/-- The CKR profile isometry is the profile isometry of the alphabet `a × a`. -/
theorem ckrProfileIsometryMatrix_eq (n : ℕ) :
    ckrProfileIsometryMatrix a n = profileIsometryMatrix (Prod a a) n := rfl

/-! ### Unitary rotations and the Haar representation of the symmetric reference -/

/-- Apply a unitary matrix to a pure state vector. -/
def PureVector.applyUnitary (U : Matrix.unitaryGroup a ℂ) (ν : PureVector a) : PureVector a where
  amp := (U : CMatrix a).mulVec ν.amp
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose]
    rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose,
      Matrix.UnitaryGroup.star_mul_self U, Matrix.one_mul]
    exact ν.trace_rankOne_eq_one

/-- Taking the `n`-fold tensor power commutes with single-system unitary rotation of a
pure vector. -/
theorem PureVector.tensorPower_applyUnitary (U : Matrix.unitaryGroup a ℂ) (ν : PureVector a)
    (n : ℕ) :
    ((ν.applyUnitary U).tensorPower n).amp =
      (unitaryTensorPowerMatrix U n : CMatrix (TensorPower a n)).mulVec (ν.tensorPower n).amp := by
  funext x
  rw [PureVector.tensorPower_amp_eq_fin_prod]
  have hcoord :
      ∀ i : Fin n,
        (ν.applyUnitary U).amp (tensorPowerEquiv n x i) =
          ∑ y : a, (U : CMatrix a) (tensorPowerEquiv n x i) y * ν.amp y := fun _ => rfl
  simp_rw [hcoord]
  rw [Fintype.prod_sum]
  calc
    ∑ g : Fin n → a,
        ∏ i : Fin n, ((U : CMatrix a) (tensorPowerEquiv n x i) (g i) * ν.amp (g i))
        = ∑ g : Fin n → a,
            (∏ i : Fin n, (U : CMatrix a) (tensorPowerEquiv n x i) (g i)) *
              (∏ i : Fin n, ν.amp (g i)) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          exact Finset.prod_mul_distrib
    _ = ∑ y : TensorPower a n,
        (∏ i : Fin n, (U : CMatrix a) (tensorPowerEquiv n x i) (tensorPowerEquiv n y i)) *
          (∏ i : Fin n, ν.amp (tensorPowerEquiv n y i)) := by
        exact (Fintype.sum_equiv (tensorPowerEquiv (a := a) n)
          (fun y : TensorPower a n =>
            (∏ i : Fin n, (U : CMatrix a) (tensorPowerEquiv n x i) (tensorPowerEquiv n y i)) *
              (∏ i : Fin n, ν.amp (tensorPowerEquiv n y i)))
          (fun g : Fin n → a =>
            (∏ i : Fin n, (U : CMatrix a) (tensorPowerEquiv n x i) (g i)) *
              (∏ i : Fin n, ν.amp (g i)))
          (fun _ => rfl)).symm
    _ = ((unitaryTensorPowerMatrix U n : CMatrix (TensorPower a n)).mulVec
          (ν.tensorPower n).amp) x := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [unitaryTensorPowerMatrix_apply_eq_fin_prod, PureVector.tensorPower_amp_eq_fin_prod]

/-- The density matrix of a unitarily rotated pure tensor power coincides with the
pointwise unitary-twirl integrand applied to the base pure tensor-power state. -/
theorem PureVector.applyUnitary_state_tensorPower_matrix (U : Matrix.unitaryGroup a ℂ)
    (ν : PureVector a) (n : ℕ) :
    ((ν.applyUnitary U).tensorPower n).state.matrix =
      unitaryTwirlIntegrand (a := a) n (ν.tensorPower n).state.matrix U := by
  rw [PureVector.state_matrix, PureVector.state_matrix]
  rw [PureVector.tensorPower_applyUnitary]
  rw [rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose]
  rw [← Matrix.star_eq_conjTranspose]
  rfl

/-- Right multiplication by a fixed matrix commutes with the unitary Haar twirl. -/
theorem unitaryTwirl_mul_matrix [Nonempty a] (n : ℕ) (A B : CMatrix (TensorPower a n)) :
    unitaryTwirl n A * B =
      ∫ U : Matrix.unitaryGroup a ℂ,
        unitaryTwirlIntegrand (a := a) n A U * B ∂unitaryHaarMeasure (a := a) := by
  let R : CMatrix (TensorPower a n) →L[ℝ] CMatrix (TensorPower a n) :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun X => X * B
         map_add' := fun X Y => Matrix.add_mul X Y B
         map_smul' := fun c X => by simp } :
        CMatrix (TensorPower a n) →ₗ[ℝ] CMatrix (TensorPower a n))
  have hf : Integrable (unitaryTwirlIntegrand (a := a) n A) (unitaryHaarMeasure (a := a)) :=
    unitaryTwirl_integrand_integrable (a := a) n A
  simpa [unitaryTwirl, R] using (R.integral_comp_comm hf).symm

/-- The unitary Haar twirl of any pure tensor-power state equals the normalized
symmetric projection reference state. -/
theorem unitaryTwirl_pureTensorPower_state_matrix [Nonempty a] (n : ℕ) (ν : PureVector a) :
    unitaryTwirl n (ν.tensorPower n).state.matrix =
      (State.symmetricProjectionReferenceState (a := a) n).matrix := by
  let A : CMatrix (TensorPower a n) := (ν.tensorPower n).state.matrix
  let P : CMatrix (TensorPower a n) := symmetricProjectionMatrix (a := a) n
  have hPA : P * A = A := by
    have hsand : P * A * P = A :=
      State.symmetricProjectionMatrix_sandwich_of_supported
        (State.pureTensorPower_supportedOnSymmetricSubspace (a := a) ν n)
    calc
      P * A = P * (P * A * P) := by rw [hsand]
      _ = (P * P) * A * P := by simp only [Matrix.mul_assoc]
      _ = P * A * P := by rw [symmetricProjectionMatrix_idempotent (a := a) n]
      _ = A := hsand
  have hint_mul_P : ∀ U : Matrix.unitaryGroup a ℂ,
      unitaryTwirlIntegrand (a := a) n A U * P =
        unitaryTwirlIntegrand (a := a) n A U := by
    intro U
    rw [← PureVector.applyUnitary_state_tensorPower_matrix (a := a) U ν n]
    have hUsand : P * ((ν.applyUnitary U).tensorPower n).state.matrix * P =
        ((ν.applyUnitary U).tensorPower n).state.matrix :=
      State.symmetricProjectionMatrix_sandwich_of_supported
        (State.pureTensorPower_supportedOnSymmetricSubspace (a := a) (ν.applyUnitary U) n)
    calc
      ((ν.applyUnitary U).tensorPower n).state.matrix * P
          = (P * ((ν.applyUnitary U).tensorPower n).state.matrix * P) * P := by rw [hUsand]
      _ = P * ((ν.applyUnitary U).tensorPower n).state.matrix * (P * P) := by
            rw [Matrix.mul_assoc]
      _ = P * ((ν.applyUnitary U).tensorPower n).state.matrix * P := by
            rw [symmetricProjectionMatrix_idempotent (a := a) n]
      _ = ((ν.applyUnitary U).tensorPower n).state.matrix := hUsand
  have htwirl_mul_P : unitaryTwirl n A * P = unitaryTwirl n A := by
    rw [unitaryTwirl_mul_matrix (a := a) n A P]
    simp_rw [hint_mul_P]
    rfl
  calc
    unitaryTwirl n A = unitaryTwirl n A * P := htwirl_mul_P.symm
    _ = (((P * A).trace) / P.trace) • P :=
          unitaryTwirl_mul_symmetricProjectionMatrix_eq_trace_smul (a := a) n A
    _ = (((Fintype.card (TensorPowerProfile a n) : ℂ)⁻¹) : ℂ) • P := by
          rw [hPA, (ν.tensorPower n).state.trace_eq_one,
            symmetricProjectionMatrix_trace_eq_profile_card (a := a) n, one_div]
    _ = ((Fintype.card (TensorPowerProfile a n) : ℝ)⁻¹) • P := by
          ext x y
          simp [Matrix.smul_apply]
    _ = (State.symmetricProjectionReferenceState (a := a) n).matrix := by
          rw [State.symmetricProjectionReferenceState_matrix]

/-! ### The finite pure-IID decomposition of the CKR reference -/

/-- Exact finite pure-IID decomposition of the symmetric reference state with the
sharp Caratheodory term bound: a convex combination of at most
`(n + 1) ^ (2 * Fintype.card a - 2)` pure product states. -/
theorem exists_finitePureStateMixture_symmetricProjectionReferenceState
    [Nonempty a] (n : ℕ) :
    ∃ (ι : Type v) (_ : Fintype ι) (M : FinitePureStateMixture ι a),
      Fintype.card ι ≤ (n + 1) ^ (2 * Fintype.card a - 2) ∧
      M.tensorPowerState n = State.symmetricProjectionReferenceState (a := a) n := by
  let z₀ : a := Classical.arbitrary a
  let ν : PureVector a :=
    { amp := fun x => if x = z₀ then 1 else 0
      trace_rankOne_eq_one := by
        rw [rankOneMatrix_trace]
        simp [dotProduct] }
  let A : CMatrix (TensorPower a n) := (ν.tensorPower n).state.matrix
  let P : CMatrix (TensorPower a n) := symmetricProjectionMatrix (a := a) n
  let ζ : CMatrix (TensorPower a n) :=
    (State.symmetricProjectionReferenceState (a := a) n).matrix
  let f : Matrix.unitaryGroup a ℂ → CMatrix (TensorPower a n) :=
    fun U => unitaryTwirlIntegrand (a := a) n A U
  let W : Submodule ℝ (CMatrix (TensorPower a n)) :=
    tracelessHermitianFixedSubmodule (TensorPower a n) P
  have hPζ : P * ζ * P = ζ :=
    State.symmetricProjectionMatrix_sandwich_of_supported
      (State.symmetricProjectionReferenceState_supportedOnSymmetricSubspace (a := a) n)
  have hW : ∀ U : Matrix.unitaryGroup a ℂ, f U - ζ ∈ W := by
    intro U
    let ρU : State (TensorPower a n) := ((ν.applyUnitary U).tensorPower n).state
    have hfU : f U = ρU.matrix :=
      (PureVector.applyUnitary_state_tensorPower_matrix (a := a) U ν n).symm
    have hPfU : P * ρU.matrix * P = ρU.matrix :=
      State.symmetricProjectionMatrix_sandwich_of_supported
        (State.pureTensorPower_supportedOnSymmetricSubspace (a := a) (ν.applyUnitary U) n)
    refine mem_tracelessHermitianFixedSubmodule ?_ ?_ ?_
    · rw [hfU]
      exact ρU.pos.isHermitian.sub
        (State.symmetricProjectionReferenceState (a := a) n).pos.isHermitian
    · rw [hfU, Matrix.trace_sub, ρU.trace_eq_one,
        (State.symmetricProjectionReferenceState (a := a) n).trace_eq_one, sub_self]
    · rw [hfU, Matrix.mul_sub, Matrix.sub_mul, hPfU, hPζ]
  obtain ⟨ι, hι, z, w, hcardW, hwpos, hwsum, hrepr⟩ :=
    exists_convexCombination_le_finrank_succ_of_integral
      (μ := unitaryHaarMeasure (a := a)) f W ζ
      (unitaryTwirl_integrand_continuous (a := a) n A)
      (unitaryTwirl_integrand_integrable (a := a) n A)
      hW
  have hζ_eq : ζ = ∑ i, w i • f (z i) := by
    calc
      ζ = unitaryTwirl n A := (unitaryTwirl_pureTensorPower_state_matrix (a := a) n ν).symm
      _ = ∫ U : Matrix.unitaryGroup a ℂ, f U ∂unitaryHaarMeasure (a := a) := rfl
      _ = ∑ i, w i • f (z i) := hrepr
  -- Local instance used by the dimension bound below.
  have profileNonempty : Nonempty (TensorPowerProfile a n) :=
    TensorPowerProfile.nonempty (a := a) n
  have hfinrank :
      Module.finrank ℝ W + 1 ≤
        Fintype.card (TensorPowerProfile a n) * Fintype.card (TensorPowerProfile a n) := by
    have hle := finrank_tracelessHermitianFixedSubmodule_le
      (profileIsometryMatrix a n) (profileIsometryMatrix_conjTranspose_mul (a := a) n)
    rwa [profileIsometryMatrix_mul_conjTranspose (a := a) n] at hle
  have hprof : Fintype.card (TensorPowerProfile a n) ≤ (n + 1) ^ (Fintype.card a - 1) :=
    tensorPowerProfile_card_le_pow_sub_one (a := a) n
  have hcard_exp : (Fintype.card a - 1) + (Fintype.card a - 1) = 2 * Fintype.card a - 2 := by
    have hpos : 0 < Fintype.card a := Fintype.card_pos
    omega
  have hcard : Fintype.card ι ≤ (n + 1) ^ (2 * Fintype.card a - 2) := by
    calc
      Fintype.card ι ≤ Module.finrank ℝ W + 1 := hcardW
      _ ≤ Fintype.card (TensorPowerProfile a n) * Fintype.card (TensorPowerProfile a n) :=
            hfinrank
      _ ≤ (n + 1) ^ (Fintype.card a - 1) * (n + 1) ^ (Fintype.card a - 1) :=
            Nat.mul_le_mul hprof hprof
      _ = (n + 1) ^ ((Fintype.card a - 1) + (Fintype.card a - 1)) := (pow_add _ _ _).symm
      _ = (n + 1) ^ (2 * Fintype.card a - 2) := by rw [hcard_exp]
  let probs : ι → ℝ≥0 := fun i => ⟨w i, (hwpos i).le⟩
  let M : FinitePureStateMixture ι a :=
    { probs := probs
      weights_sum := by
        apply NNReal.eq
        calc
          ((∑ i, probs i : ℝ≥0) : ℝ) = ∑ i, (probs i : ℝ) :=
            NNReal.coe_sum Finset.univ probs
          _ = 1 := hwsum
      vectors := fun i => ν.applyUnitary (z i) }
  refine ⟨ι, hι, M, hcard, ?_⟩
  apply State.ext
  rw [FinitePureStateMixture.tensorPowerState_matrix]
  change (∑ i, (M.probs i) • ((M.vectors i).state.tensorPower n).matrix) = ζ
  rw [hζ_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmat_i : ((M.vectors i).state.tensorPower n).matrix = f (z i) := by
    rw [← PureVector.tensorPower_state (M.vectors i) n]
    exact PureVector.applyUnitary_state_tensorPower_matrix (a := a) (z i) ν n
  rw [hmat_i, NNReal.smul_def]
  rfl

/-- Polynomial-size CKR reference package: the purified CKR reference state has a
purifying register of dimension at most `(n + 1) ^ (Fintype.card a ^ 2 - 1)`, and its
first marginal, the CKR reference state, is an exact convex combination of at most
`(n + 1) ^ (2 * Fintype.card a * Fintype.card a - 2)` pure product states.
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1426-1448] -/
theorem exists_ckrPolynomialSizeReferencePackage [Nonempty a] (n : ℕ) :
    ∃ (ι : Type v) (_ : Fintype ι) (M : FinitePureStateMixture ι (Prod a a)),
      Fintype.card (ckrPurifyingRegister a n) ≤ (n + 1) ^ (Fintype.card a ^ 2 - 1) ∧
      Fintype.card ι ≤ (n + 1) ^ (2 * Fintype.card a * Fintype.card a - 2) ∧
      (ckrPostSelectionPurifiedReferenceStatePair (a := a) n).marginalA =
        (M.tensorPowerState n).reindex (tensorPowerProdEquiv a a n) := by
  obtain ⟨ι, hι, M, hcard, hstate⟩ :=
    exists_finitePureStateMixture_symmetricProjectionReferenceState (a := Prod a a) n
  refine ⟨ι, hι, M, ckrPurifyingRegister_card_le_pow (a := a) n, ?_, ?_⟩
  · simpa [Fintype.card_prod, mul_assoc] using hcard
  · rw [ckrPostSelectionPurifiedReferenceStatePair_marginalA (a := a) n]
    change (State.symmetricProjectionReferenceState (a := Prod a a) n).reindex
        (tensorPowerProdEquiv a a n) =
      (M.tensorPowerState n).reindex (tensorPowerProdEquiv a a n)
    rw [hstate]

/-- Flat form of the CKR decomposition: on `H^n × H^n`, the CKR reference state is a
convex combination of at most `(n + 1) ^ (2 * Fintype.card a * Fintype.card a - 2)`
pure product states `(ω i).state.tensorPowerBipartite n`, indexed by `Fin m` with
nonnegative real weights summing to one. -/
theorem exists_finitePureIidDecomposition_ckrPostSelectionReferenceState
    [Nonempty a] (n : ℕ) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (ω : Fin m → PureVector (Prod a a)),
      0 < m ∧ m ≤ (n + 1) ^ (2 * Fintype.card a * Fintype.card a - 2) ∧
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (ckrPostSelectionReferenceState (a := a) n).matrix =
        ∑ i, p i • (((ω i).state.tensorPowerBipartite n).matrix) := by
  obtain ⟨ι, hι, M, _, hcard, hmarg⟩ :=
    exists_ckrPolynomialSizeReferencePackage (a := a) n
  let m : ℕ := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let p : Fin m → ℝ := fun j => (M.probs (e j) : ℝ)
  let ω : Fin m → PureVector (Prod a a) := fun j => M.vectors (e j)
  have hm_pos : 0 < m := by
    by_contra h
    have hm0 : Fintype.card ι = 0 := Nat.eq_zero_of_not_pos h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hm0
    have hsum0 : (∑ i : ι, M.probs i) = 0 := Finset.sum_eq_zero fun i _ => isEmptyElim i
    rw [M.weights_sum] at hsum0
    exact one_ne_zero hsum0
  have hp_nonneg : ∀ j : Fin m, 0 ≤ p j := fun j => (M.probs (e j)).coe_nonneg
  have hp_sum : (∑ j : Fin m, p j) = 1 := by
    have hsum_ι : (∑ i : ι, (M.probs i : ℝ)) = 1 := by
      exact_mod_cast M.weights_sum
    calc
      (∑ j : Fin m, p j) = ∑ i : ι, (M.probs i : ℝ) :=
        Fintype.sum_equiv e (fun j => (M.probs (e j) : ℝ)) (fun i => (M.probs i : ℝ))
          (fun _ => rfl)
      _ = 1 := hsum_ι
  have hmat :
      (ckrPostSelectionReferenceState (a := a) n).matrix =
        ∑ j : Fin m, p j • (((ω j).state.tensorPowerBipartite n).matrix) := by
    rw [ckrPostSelectionPurifiedReferenceStatePair_marginalA (a := a) n] at hmarg
    rw [hmarg]
    ext x y
    simp only [State.reindex_matrix, FinitePureStateMixture.tensorPowerState_matrix,
      Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      State.tensorPowerBipartite_matrix]
    refine (Fintype.sum_equiv e
      (fun j : Fin m =>
        p j • ((ω j).state.tensorPower n).matrix
          ((tensorPowerProdEquiv a a n).symm x)
          ((tensorPowerProdEquiv a a n).symm y))
      (fun i : ι =>
        (M.probs i) • ((M.vectors i).state.tensorPower n).matrix
          ((tensorPowerProdEquiv a a n).symm x)
          ((tensorPowerProdEquiv a a n).symm y))
      (fun j => by simp [p, ω, NNReal.smul_def])).symm
  exact ⟨m, p, ω, hm_pos, hcard, hp_nonneg, hp_sum, hmat⟩

/-- Polynomial-factor form of the CKR post-selection bound: the exact profile count is
replaced by the purifying-register bound `(n + 1) ^ (Fintype.card a ^ 2 - 1)`. -/
theorem Channel.postSelection_diamondTraceDistance_le_pow {n : ℕ} {b : Type w}
    [Fintype b] [DecidableEq b] [Nonempty a] (Φ Ψ : Channel (QIT.TensorPower a n) b)
    (hcov : PostSelectionCovariantDifference (a := a) (n := n) Φ Ψ) :
    Φ.diamondTraceDistance Ψ ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        (MatrixMap.channelDifference Φ Ψ).ancillaNormalizedTraceAction
          (ckrPostSelectionPurifiedReferenceState (a := a) n) := by
  have hbase := Channel.postSelection_diamondTraceDistance_le_profile_count
    (a := a) (n := n) (b := b) Φ Ψ hcov
  have hcard_nat :
      Fintype.card (TensorPowerProfile (Prod a a) n) ≤
        (n + 1) ^ (Fintype.card a ^ 2 - 1) := by
    simpa only [ckrPurifyingRegister] using ckrPurifyingRegister_card_le_pow (a := a) n
  have hcard :
      (Fintype.card (TensorPowerProfile (Prod a a) n) : ℝ) ≤
        ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) := by
    exact_mod_cast hcard_nat
  have hnonneg :
      0 ≤ (MatrixMap.channelDifference Φ Ψ).ancillaNormalizedTraceAction
        (ckrPostSelectionPurifiedReferenceState (a := a) n) := by
    dsimp [MatrixMap.ancillaNormalizedTraceAction, MatrixMap.normalizedTraceAction]
    exact mul_nonneg (by positivity) (traceNorm_nonneg _)
  exact hbase.trans (mul_le_mul_of_nonneg_right hcard hnonneg)

end

end QIT
