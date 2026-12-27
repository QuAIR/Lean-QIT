/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.Embezzling.Basic
public import QIT.Channels.CoIsometry
public import QIT.Information.Entropy.Entropy

/-!
# Controlled coherent embezzlement

Controlled local Alice/Bob isometries extract variable numbers of ebits from
one shared embezzling resource while retaining every coherent spectral branch
and the purifying reference.  Common-register embeddings use the canonical
tensor-power pairing, branch scalar phases align all branch overlaps, and a CPTP
inverse-on-image decoder removes the flag coherently.  Only the explicitly
named embezzling catalyst is discarded afterwards.

The construction and the whole-superposition purified-distance estimate
formalize [BertaChristandlRenner2009Qrst, QRST_v18.tex:453-510].  The retained
branch sums include branch zero, `e_i` counts ebits while the Schmidt rank is
`2^e_i`, and zero-weight branches are normalized by the common weight sum.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w x u₁ u₂ u₃ u₄

noncomputable section

namespace PureVector

variable {s : Type u} {ι : Type v}
variable [Fintype s] [DecidableEq s] [Fintype ι] [DecidableEq ι]

private theorem star_realCast (r : ℝ) : star (r : ℂ) = (r : ℂ) :=
  Complex.conj_ofReal r

/-- The normalized coherent superposition of a finite family of pure vectors,
with the branch index stored orthogonally in the second tensor factor.  The
unnormalized weights are nonnegative and sum to the positive normalizer `Υ`. -/
def flaggedSuperposition (p : ι → ℝ) (Υ : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = Υ) (hΥ : 0 < Υ) (ψ : ι → PureVector s) :
    PureVector (Prod s ι) where
  amp z := ((Real.sqrt (p z.2 / Υ) : ℝ) : ℂ) * (ψ z.2).amp z.1
  trace_rankOne_eq_one := by
    classical
    have hΥ0 : Υ ≠ 0 := ne_of_gt hΥ
    have hq : ∀ i, 0 ≤ p i / Υ := fun i => div_nonneg (hp i) hΥ.le
    have hqsum : ∑ i, p i / Υ = 1 := by
      rw [← Finset.sum_div, hsum, div_self hΥ0]
    rw [rankOneMatrix_trace, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    calc
      (∑ i : ι, ∑ x : s,
          (((Real.sqrt (p i / Υ) : ℝ) : ℂ) * (ψ i).amp x) *
            star ((((Real.sqrt (p i / Υ) : ℝ) : ℂ) * (ψ i).amp x))) =
          ∑ i : ι, ((p i / Υ : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hc : (((Real.sqrt (p i / Υ) : ℝ) : ℂ) *
            ((Real.sqrt (p i / Υ) : ℝ) : ℂ)) = ((p i / Υ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq i)]
        have hnorm : ∑ x : s, (ψ i).amp x * star ((ψ i).amp x) = 1 := by
          simpa [rankOneMatrix_trace, dotProduct] using (ψ i).trace_rankOne_eq_one
        calc
          (∑ x : s, (((Real.sqrt (p i / Υ) : ℝ) : ℂ) * (ψ i).amp x) *
              star ((((Real.sqrt (p i / Υ) : ℝ) : ℂ) * (ψ i).amp x))) =
              (((Real.sqrt (p i / Υ) : ℝ) : ℂ) *
                ((Real.sqrt (p i / Υ) : ℝ) : ℂ)) *
                ∑ x : s, (ψ i).amp x * star ((ψ i).amp x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [star_mul, star_realCast]
            ring
          _ = ((p i / Υ : ℝ) : ℂ) * ∑ x : s, (ψ i).amp x * star ((ψ i).amp x) := by
            rw [hc]
          _ = ((p i / Υ : ℝ) : ℂ) := by rw [hnorm, mul_one]
      _ = 1 := by
        rw [← Complex.ofReal_sum, hqsum]
        norm_num

@[simp]
theorem flaggedSuperposition_amp (p : ι → ℝ) (Υ : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = Υ) (hΥ : 0 < Υ) (ψ : ι → PureVector s) (z : Prod s ι) :
    (flaggedSuperposition p Υ hp hsum hΥ ψ).amp z =
      ((Real.sqrt (p z.2 / Υ) : ℝ) : ℂ) * (ψ z.2).amp z.1 :=
  rfl

omit [DecidableEq ι] in
/-- The normalized weights sum to one. -/
theorem flaggedSuperposition_weights_sum (p : ι → ℝ) (Υ : ℝ)
    (hsum : ∑ i, p i = Υ) (hΥ : 0 < Υ) : ∑ i, p i / Υ = 1 := by
  rw [← Finset.sum_div, hsum, div_self (ne_of_gt hΥ)]

/-- The squared norm of a flagged superposition is one, stated entrywise as
its rank-one trace normalization. -/
theorem flaggedSuperposition_norm (p : ι → ℝ) (Υ : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = Υ) (hΥ : 0 < Υ) (ψ : ι → PureVector s) :
    (rankOneMatrix (flaggedSuperposition p Υ hp hsum hΥ ψ).amp).trace = 1 :=
  (flaggedSuperposition p Υ hp hsum hΥ ψ).trace_rankOne_eq_one

/-- The coherent overlap of flagged superpositions with common weights is the
weighted sum of the unflagged branch overlaps. -/
theorem flaggedSuperposition_overlap (p : ι → ℝ) (Υ : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = Υ) (hΥ : 0 < Υ) (ψ φ : ι → PureVector s) :
    (flaggedSuperposition p Υ hp hsum hΥ ψ).overlap
        (flaggedSuperposition p Υ hp hsum hΥ φ) =
      ∑ i, ((p i / Υ : ℝ) : ℂ) * (ψ i).overlap (φ i) := by
  classical
  rw [PureVector.overlap_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PureVector.overlap_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hc : (((Real.sqrt (p i / Υ) : ℝ) : ℂ) *
      ((Real.sqrt (p i / Υ) : ℝ) : ℂ)) = ((p i / Υ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hp i) hΥ.le)]
  simp only [flaggedSuperposition_amp, star_mul, star_realCast]
  calc
    star ((ψ i).amp x) * ((Real.sqrt (p i / Υ) : ℝ) : ℂ) *
        (((Real.sqrt (p i / Υ) : ℝ) : ℂ) * (φ i).amp x) =
        (((Real.sqrt (p i / Υ) : ℝ) : ℂ) * ((Real.sqrt (p i / Υ) : ℝ) : ℂ)) *
          (star ((ψ i).amp x) * (φ i).amp x) := by ring
    _ = ((p i / Υ : ℝ) : ℂ) * (star ((ψ i).amp x) * (φ i).amp x) := by rw [hc]

/-- Every entry of the flagged state matrix, including entries between distinct
branches, is the product of the two real amplitudes and the unflagged rank-one
entry. -/
theorem flaggedSuperposition_state_matrix_apply (p : ι → ℝ) (Υ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = Υ) (hΥ : 0 < Υ)
    (ψ : ι → PureVector s) (x y : s) (i j : ι) :
    (flaggedSuperposition p Υ hp hsum hΥ ψ).state.matrix (x, i) (y, j) =
      (((Real.sqrt (p i / Υ) * Real.sqrt (p j / Υ) : ℝ) : ℂ)) *
        (ψ i).amp x * star ((ψ j).amp y) := by
  simp only [PureVector.state_matrix_apply, flaggedSuperposition_amp, star_mul,
    star_realCast, Complex.ofReal_mul]
  ring

/-- The off-diagonal branch blocks retain their coherent amplitudes; no
orthogonality of the unflagged branch vectors is used. -/
theorem flaggedSuperposition_state_matrix_off_diagonal (p : ι → ℝ) (Υ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = Υ) (hΥ : 0 < Υ)
    (ψ : ι → PureVector s) (x y : s) {i j : ι} (_hij : i ≠ j) :
    (flaggedSuperposition p Υ hp hsum hΥ ψ).state.matrix (x, i) (y, j) =
      (((Real.sqrt (p i / Υ) * Real.sqrt (p j / Υ) : ℝ) : ℂ)) *
        (ψ i).amp x * star ((ψ j).amp y) := by
  exact flaggedSuperposition_state_matrix_apply p Υ hp hsum hΥ ψ x y i j

/-- The diagonal branch block is the weighted unflagged state matrix. -/
theorem flaggedSuperposition_state_matrix_diagonal (p : ι → ℝ) (Υ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = Υ) (hΥ : 0 < Υ)
    (ψ : ι → PureVector s) (x y : s) (i : ι) :
    (flaggedSuperposition p Υ hp hsum hΥ ψ).state.matrix (x, i) (y, i) =
      ((p i / Υ : ℝ) : ℂ) * (ψ i).state.matrix x y := by
  rw [flaggedSuperposition_state_matrix_apply, PureVector.state_matrix_apply,
    Real.mul_self_sqrt (div_nonneg (hp i) hΥ.le)]
  ring

/-- The unit-modulus phase that rotates a complex number onto the nonnegative
real axis when it conjugates the left argument of an overlap. -/
def overlapPhase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem overlapPhase_normSq (z : ℂ) : Complex.normSq (overlapPhase z) = 1 := by
  by_cases hz : z = 0
  · simp [overlapPhase, hz]
  · rw [overlapPhase, ite_eq_right hz, Complex.normSq_div, Complex.normSq_eq_norm_sq,
      Complex.normSq_ofReal]
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    field_simp [hn]

theorem overlapPhase_norm (z : ℂ) : ‖overlapPhase z‖ = 1 := by
  have hsq : ‖overlapPhase z‖ ^ 2 = (1 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, overlapPhase_normSq]
  nlinarith [norm_nonneg (overlapPhase z)]

/-- Conjugating the alignment phase cancels the phase of `z`, including when
`z = 0`. -/
theorem star_overlapPhase_mul (z : ℂ) : star (overlapPhase z) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [overlapPhase, hz]
  · rw [overlapPhase, ite_eq_right hz, star_div₀]
    have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    field_simp [hn]
    change (starRingEnd ℂ) z * z = (starRingEnd ℂ) (‖z‖ : ℂ) * (‖z‖ : ℂ)
    rw [← Complex.normSq_eq_conj_mul_self]
    simp only [Complex.conj_ofReal]
    exact_mod_cast (Complex.norm_mul_self_eq_normSq z).symm

/-- Rotate the first of two pure vectors so that their overlap is real and
nonnegative. -/
def phaseAlign (ψ φ : PureVector s) : PureVector s where
  amp x := overlapPhase (ψ.overlap φ) * ψ.amp x
  trace_rankOne_eq_one := by
    have hmatrix : rankOneMatrix (fun x => overlapPhase (ψ.overlap φ) * ψ.amp x) =
        (overlapPhase (ψ.overlap φ) * star (overlapPhase (ψ.overlap φ)) : ℂ) •
          rankOneMatrix ψ.amp := by
      ext i j
      simp [rankOneMatrix_apply, mul_assoc, mul_left_comm]
    rw [hmatrix, Matrix.trace_smul, ψ.trace_rankOne_eq_one]
    have hunit : overlapPhase (ψ.overlap φ) * star (overlapPhase (ψ.overlap φ)) = 1 := by
      have hc : (Complex.normSq (overlapPhase (ψ.overlap φ)) : ℂ) = 1 := by
        exact_mod_cast overlapPhase_normSq (ψ.overlap φ)
      simpa [Complex.normSq_eq_conj_mul_self, mul_comm] using hc
    change (overlapPhase (ψ.overlap φ) * star (overlapPhase (ψ.overlap φ))) * 1 = 1
    rw [hunit, one_mul]

@[simp]
theorem phaseAlign_amp (ψ φ : PureVector s) (x : s) :
    (phaseAlign ψ φ).amp x = overlapPhase (ψ.overlap φ) * ψ.amp x :=
  rfl

/-- The overlap after rotating the left vector is conjugated by the alignment
phase. -/
theorem phaseAlign_overlap_left (ψ φ χ : PureVector s) :
    (phaseAlign ψ φ).overlap χ =
      star (overlapPhase (ψ.overlap φ)) * ψ.overlap χ := by
  change (∑ x, star (overlapPhase (ψ.overlap φ) * ψ.amp x) * χ.amp x) =
    star (overlapPhase (ψ.overlap φ)) * ∑ x, star (ψ.amp x) * χ.amp x
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [star_mul]
  ring

/-- Phase alignment makes the branch overlap equal to its original modulus,
with the zero-overlap case included. -/
theorem phaseAlign_overlap (ψ φ : PureVector s) :
    (phaseAlign ψ φ).overlap φ = (‖ψ.overlap φ‖ : ℂ) := by
  rw [phaseAlign_overlap_left, star_overlapPhase_mul]

/-- Left phase alignment preserves every squared overlap. -/
theorem overlapSq_phaseAlign_left (ψ φ χ : PureVector s) :
    (phaseAlign ψ φ).overlapSq χ = ψ.overlapSq χ := by
  rw [PureVector.overlapSq_eq_normSq, PureVector.overlapSq_eq_normSq,
    phaseAlign_overlap_left, Complex.normSq_mul]
  simp [Complex.normSq_eq_norm_sq, overlapPhase_norm]

/-- Right phase alignment preserves every squared overlap. -/
theorem overlapSq_phaseAlign_right (ψ φ χ : PureVector s) :
    χ.overlapSq (phaseAlign ψ φ) = χ.overlapSq ψ := by
  rw [PureVector.overlapSq_comm, overlapSq_phaseAlign_left,
    PureVector.overlapSq_comm]

/-- Phase alignment does not change the induced density state. -/
theorem phaseAlign_state (ψ φ : PureVector s) : (phaseAlign ψ φ).state = ψ.state := by
  apply State.ext
  ext x y
  simp only [PureVector.state_matrix_apply, phaseAlign_amp, star_mul]
  have hc : (Complex.normSq (overlapPhase (ψ.overlap φ)) : ℂ) = 1 := by
    exact_mod_cast overlapPhase_normSq (ψ.overlap φ)
  have hunit : overlapPhase (ψ.overlap φ) * star (overlapPhase (ψ.overlap φ)) = 1 := by
    simpa [Complex.normSq_eq_conj_mul_self, mul_comm] using hc
  calc
    overlapPhase (ψ.overlap φ) * ψ.amp x *
        (star (ψ.amp y) * star (overlapPhase (ψ.overlap φ))) =
        (overlapPhase (ψ.overlap φ) * star (overlapPhase (ψ.overlap φ))) *
          (ψ.amp x * star (ψ.amp y)) := by ring
    _ = ψ.amp x * star (ψ.amp y) := by rw [hunit, one_mul]

/-- Left phase alignment preserves subnormalized purified distance to every
pure target. -/
theorem toSub_purifiedDistance_phaseAlign_left (ψ φ χ : PureVector s) :
    (phaseAlign ψ φ).state.toSubnormalized.purifiedDistance χ.state.toSubnormalized =
      ψ.state.toSubnormalized.purifiedDistance χ.state.toSubnormalized := by
  rw [phaseAlign_state]

/-- Right phase alignment preserves subnormalized purified distance from every
pure source. -/
theorem toSub_purifiedDistance_phaseAlign_right (ψ φ χ : PureVector s) :
    χ.state.toSubnormalized.purifiedDistance
        (phaseAlign ψ φ).state.toSubnormalized =
      χ.state.toSubnormalized.purifiedDistance ψ.state.toSubnormalized := by
  rw [phaseAlign_state]

/-- After independent phase alignment of the approximate branches, the whole
coherent overlap is the nonnegative weighted sum of the branch overlap moduli. -/
theorem flaggedSuperposition_overlap_phaseAlign (p : ι → ℝ) (Υ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = Υ) (hΥ : 0 < Υ)
    (ψ φ : ι → PureVector s) :
    (flaggedSuperposition p Υ hp hsum hΥ
        (fun i => phaseAlign (ψ i) (φ i))).overlap
        (flaggedSuperposition p Υ hp hsum hΥ φ) =
      ((∑ i, (p i / Υ) * ‖(ψ i).overlap (φ i)‖ : ℝ) : ℂ) := by
  rw [flaggedSuperposition_overlap]
  simp only [phaseAlign_overlap, ← Complex.ofReal_mul, ← Complex.ofReal_sum]

/-- A branch purified-distance bound at radius at most one gives the
corresponding lower bound on the overlap modulus. -/
theorem sqrt_one_sub_sq_le_norm_overlap_of_toSub_purifiedDistance_le
    (ψ φ : PureVector s) (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (h : ψ.state.toSubnormalized.purifiedDistance φ.state.toSubnormalized ≤ η) :
    Real.sqrt (1 - η ^ 2) ≤ ‖ψ.overlap φ‖ := by
  have hdist : Real.sqrt (1 - ψ.overlapSq φ) ≤ η := by
    rwa [← PureVector.toSub_purifiedDistance_eq]
  have hsq : 1 - ψ.overlapSq φ ≤ η ^ 2 := (Real.sqrt_le_left hη).mp hdist
  have hsquare : (Real.sqrt (1 - η ^ 2)) ^ 2 ≤ ‖ψ.overlap φ‖ ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - η ^ 2), ← Complex.normSq_eq_norm_sq]
    change 1 - η ^ 2 ≤ ψ.overlapSq φ
    linarith
  nlinarith [Real.sqrt_nonneg (1 - η ^ 2), norm_nonneg (ψ.overlap φ)]

/-- Uniform per-branch purified-distance bounds lift to a coherent flagged
superposition after explicit phase alignment of the approximate branches.
The proof treats radii at most one by weighted overlap addition and radii above
one by the universal bound, without assuming orthogonality of the unflagged
vectors. -/
theorem flaggedSuperposition_toSub_purifiedDistance_le (p : ι → ℝ) (Υ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = Υ) (hΥ : 0 < Υ)
    (ψ φ : ι → PureVector s) (η : ℝ) (hη : 0 ≤ η)
    (hbranch : ∀ i, (ψ i).state.toSubnormalized.purifiedDistance
      (φ i).state.toSubnormalized ≤ η) :
    (flaggedSuperposition p Υ hp hsum hΥ
        (fun i => phaseAlign (ψ i) (φ i))).state.toSubnormalized.purifiedDistance
      (flaggedSuperposition p Υ hp hsum hΥ φ).state.toSubnormalized ≤ η := by
  classical
  by_cases hη1 : η ≤ 1
  · have hq : ∀ i, 0 ≤ p i / Υ := fun i => div_nonneg (hp i) hΥ.le
    have hqsum : ∑ i, p i / Υ = 1 := flaggedSuperposition_weights_sum p Υ hsum hΥ
    have hnorm : ∀ i, Real.sqrt (1 - η ^ 2) ≤ ‖(ψ i).overlap (φ i)‖ := fun i =>
      sqrt_one_sub_sq_le_norm_overlap_of_toSub_purifiedDistance_le
        (ψ i) (φ i) η hη hη1 (hbranch i)
    have hconst : (∑ i, (p i / Υ) * Real.sqrt (1 - η ^ 2)) =
        Real.sqrt (1 - η ^ 2) := by
      rw [← Finset.sum_mul, hqsum, one_mul]
    have havg : Real.sqrt (1 - η ^ 2) ≤
        ∑ i, (p i / Υ) * ‖(ψ i).overlap (φ i)‖ := by
      calc
        Real.sqrt (1 - η ^ 2) = ∑ i, (p i / Υ) * Real.sqrt (1 - η ^ 2) := hconst.symm
        _ ≤ ∑ i, (p i / Υ) * ‖(ψ i).overlap (φ i)‖ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hnorm i) (hq i)
    have havg0 : 0 ≤ ∑ i, (p i / Υ) * ‖(ψ i).overlap (φ i)‖ :=
      (Real.sqrt_nonneg _).trans havg
    have hmul : Real.sqrt (1 - η ^ 2) * Real.sqrt (1 - η ^ 2) ≤
        (∑ i, (p i / Υ) * ‖(ψ i).overlap (φ i)‖) *
          (∑ i, (p i / Υ) * ‖(ψ i).overlap (φ i)‖) :=
      mul_le_mul havg havg (Real.sqrt_nonneg _) havg0
    rw [PureVector.toSub_purifiedDistance_eq]
    apply (Real.sqrt_le_left hη).mpr
    rw [PureVector.overlapSq_eq_normSq, flaggedSuperposition_overlap_phaseAlign,
      Complex.normSq_ofReal]
    have hs : Real.sqrt (1 - η ^ 2) * Real.sqrt (1 - η ^ 2) = 1 - η ^ 2 :=
      Real.mul_self_sqrt (by nlinarith)
    nlinarith
  · have h1 : 1 < η := lt_of_not_ge hη1
    exact (PureVector.toSub_purifiedDistance_le_one _ _).trans h1.le

/-- Variable branch radii `ε + δ * e i` give a coherent bound at their common
upper envelope `ε + δ * M`, with no separate small-radius hypothesis. -/
theorem flaggedSuperposition_toSub_purifiedDistance_le_add_mul (p : ι → ℝ) (Υ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = Υ) (hΥ : 0 < Υ)
    (ψ φ : ι → PureVector s) (ε δ M : ℝ) (e : ι → ℝ)
    (hδ : 0 ≤ δ) (hεM : 0 ≤ ε + δ * M) (he : ∀ i, e i ≤ M)
    (hbranch : ∀ i, (ψ i).state.toSubnormalized.purifiedDistance
      (φ i).state.toSubnormalized ≤ ε + δ * e i) :
    (flaggedSuperposition p Υ hp hsum hΥ
        (fun i => phaseAlign (ψ i) (φ i))).state.toSubnormalized.purifiedDistance
      (flaggedSuperposition p Υ hp hsum hΥ φ).state.toSubnormalized ≤ ε + δ * M := by
  apply flaggedSuperposition_toSub_purifiedDistance_le p Υ hp hsum hΥ ψ φ
    (ε + δ * M) hεM
  intro i
  have hmul : δ * e i ≤ δ * M := mul_le_mul_of_nonneg_left (he i) hδ
  exact (hbranch i).trans (by linarith)

end PureVector

namespace ReferenceIsometry

/-- Postcompose an isometry with a relabeling of its output register. -/
def reindexOutputRegister {a : Type u} {b : Type v} {c : Type w}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] (V : ReferenceIsometry a b) (e : b ≃ c) :
    ReferenceIsometry a c :=
  (ReferenceIsometry.ofEquiv e).comp V

end ReferenceIsometry

/-- The right-unital register equivalence for a zeroth tensor power. -/
def tensorPowerZeroProdEquiv (a : Type u) (b : Type v) :
    a ≃ Prod a (TensorPower b 0) where
  toFun x := (x, PUnit.unit)
  invFun x := x.1
  left_inv x := rfl
  right_inv x := by
    obtain ⟨x, p⟩ := x
    cases p
    rfl

/-- Pure vectors with the same amplitudes are equal. -/
theorem PureVector.amp_ext {a : Type u} [Fintype a] [DecidableEq a]
    {ψ φ : PureVector a} (h : ∀ z, ψ.amp z = φ.amp z) : ψ = φ := by
  cases ψ with
  | mk amp₁ _ =>
      cases φ with
      | mk amp₂ _ =>
          have hamp : amp₁ = amp₂ := funext h
          subst hamp
          rfl

private theorem sum_reorder_four {a : Type u} {b : Type v} {c : Type w} {d : Type x}
    {M : Type u₂} [Fintype a] [Fintype b] [Fintype c] [Fintype d] [AddCommMonoid M]
    (F : a → b → c → d → M) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ l, ∑ k, ∑ i, ∑ j, F i j k l := by
  calc
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ i, ∑ j, ∑ l, ∑ k, F i j k l :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ l, ∑ j, ∑ k, F i j k l :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ j, ∑ k, F i j k l := Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ k, ∑ j, F i j k l :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l, ∑ k, ∑ i, ∑ j, F i j k l :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Composition of independent local isometries acts by iterating their joint
local action on a bipartite pure vector. -/
theorem bipartiteLocalApply_comp
    {a : Type u} {b : Type v} {a' : Type w} {b' : Type x}
    {a'' : Type u₁} {b'' : Type u₂}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    [Fintype a''] [DecidableEq a''] [Fintype b''] [DecidableEq b'']
    (SA : ReferenceIsometry a' a'') (SB : ReferenceIsometry b' b'')
    (VA : ReferenceIsometry a a') (VB : ReferenceIsometry b b')
    (ψ : PureVector (Prod a b)) :
    bipartiteLocalApply (SA.comp VA) (SB.comp VB) ψ =
      bipartiteLocalApply SA SB (bipartiteLocalApply VA VB ψ) := by
  apply PureVector.amp_ext
  intro z
  rw [bipartiteLocalApply_amp, bipartiteLocalApply_amp]
  simp only [ReferenceIsometry.comp, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum, bipartiteLocalApply_amp]
  let F : b → a → a' → b' → ℂ := fun b₀ a₀ a₂ b₂ =>
    SB.matrix z.2 b₂ * VB.matrix b₂ b₀ *
      (SA.matrix z.1 a₂ * VA.matrix a₂ a₀ * ψ.amp (a₀, b₀))
  change (∑ b₀, ∑ a₀, ∑ a₂, ∑ b₂, F b₀ a₀ a₂ b₂) =
    ∑ b₂, ∑ a₂, ∑ b₀, ∑ a₀,
      SB.matrix z.2 b₂ * (SA.matrix z.1 a₂ *
        (VB.matrix b₂ b₀ * (VA.matrix a₂ a₀ * ψ.amp (a₀, b₀))))
  rw [sum_reorder_four F]
  apply Finset.sum_congr rfl
  intro b₂ _
  apply Finset.sum_congr rfl
  intro a₂ _
  apply Finset.sum_congr rfl
  intro b₀ _
  apply Finset.sum_congr rfl
  intro a₀ _
  dsimp [F]
  ring

/-- Relabeling the two output factors commutes with the joint local action. -/
theorem bipartiteLocalApply_reindexOutputRegister
    {a : Type u} {b : Type v} {a' : Type w} {b' : Type x}
    {a'' : Type u₁} {b'' : Type u₂}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    [Fintype a''] [DecidableEq a''] [Fintype b''] [DecidableEq b'']
    (VA : ReferenceIsometry a a') (VB : ReferenceIsometry b b')
    (eA : a' ≃ a'') (eB : b' ≃ b'') (ψ : PureVector (Prod a b)) :
    bipartiteLocalApply (VA.reindexOutputRegister eA) (VB.reindexOutputRegister eB) ψ =
      (bipartiteLocalApply VA VB ψ).reindex (eA.prodCongr eB) := by
  rw [ReferenceIsometry.reindexOutputRegister, ReferenceIsometry.reindexOutputRegister,
    bipartiteLocalApply_comp]
  apply PureVector.amp_ext
  intro z
  rw [bipartiteLocalApply_amp, PureVector.reindex_amp]
  simp only [ReferenceIsometry.ofEquiv, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
  have hA : ∀ a' : a', (if z.1 = eA a' then (1 : ℂ) else 0) =
      if eA.symm z.1 = a' then 1 else 0 := by
    intro a'
    by_cases h : z.1 = eA a'
    · simp [h]
    · have h' : eA.symm z.1 ≠ a' := by
        intro hh
        apply h
        rw [← hh, Equiv.apply_symm_apply]
      simp [h, h']
  have hB : ∀ b' : b', (if z.2 = eB b' then (1 : ℂ) else 0) =
      if eB.symm z.2 = b' then 1 else 0 := by
    intro b'
    by_cases h : z.2 = eB b'
    · simp [h]
    · have h' : eB.symm z.2 ≠ b' := by
        intro hh
        apply h
        rw [← hh, Equiv.apply_symm_apply]
      simp [h, h']
  simp only [hA, hB]
  rw [Finset.sum_eq_single (eB.symm z.2)]
  · rw [Finset.sum_eq_single (eA.symm z.1)]
    · simp [Prod.map]
    · intro a' _ ha'
      have ha'' : eA.symm z.1 ≠ a' := Ne.symm ha'
      simp [ha'']
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · intro b' _ hb'
    have hb'' : eB.symm z.2 ≠ b' := Ne.symm hb'
    simp [hb'']
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- The joint action of the two identity isometries is the identity. -/
theorem bipartiteLocalApply_idIso
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : PureVector (Prod a b)) :
    bipartiteLocalApply (ReferenceIsometry.idIso a) (ReferenceIsometry.idIso b) ψ = ψ := by
  apply PureVector.amp_ext
  intro z
  rw [bipartiteLocalApply_amp]
  simp [ReferenceIsometry.idIso, ReferenceIsometry.ofInjective]

private theorem idIso_prod_matrix
    {a : Type u} {r : Type v} {r' : Type w}
    [Fintype a] [DecidableEq a] [Fintype r] [DecidableEq r]
    [Fintype r'] [DecidableEq r'] (V : ReferenceIsometry r r')
    (a₀ a₁ : a) (x : r') (y : r) :
    ((ReferenceIsometry.idIso a).prod V).matrix (a₀, x) (a₁, y) =
      if a₀ = a₁ then V.matrix x y else 0 := by
  change (if a₀ = a₁ then (1 : ℂ) else 0) * V.matrix x y = _
  by_cases h : a₀ = a₁ <;> simp [h]

/-- Local isometries on the extracted factors commute with attachment of a
shared bipartite resource and the target-register regrouping. -/
theorem bipartiteLocalApply_prod_reindex_right
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
    {qa : Type u₁} {qb : Type u₂}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Fintype pb] [DecidableEq pb]
    [Fintype qa] [DecidableEq qa] [Fintype qb] [DecidableEq qb]
    (VA : ReferenceIsometry pa qa) (VB : ReferenceIsometry pb qb)
    (ψ : PureVector (Prod ea eb)) (χ : PureVector (Prod pa pb)) :
    bipartiteLocalApply ((ReferenceIsometry.idIso ea).prod VA)
        ((ReferenceIsometry.idIso eb).prod VB)
        ((ψ.prod χ).reindex (embezzlingTargetEquiv ea eb pa pb)) =
      (ψ.prod (bipartiteLocalApply VA VB χ)).reindex
        (embezzlingTargetEquiv ea eb qa qb) := by
  apply PureVector.amp_ext
  intro z
  obtain ⟨⟨a, p'⟩, ⟨b, q'⟩⟩ := z
  have hT : ∀ (a' : ea) (p : pa) (b' : eb) (q : pb),
      (embezzlingTargetEquiv ea eb pa pb).symm ((a', p), (b', q)) =
        ((a', b'), (p, q)) := fun _ _ _ _ => rfl
  have hU : ∀ (a' : ea) (p : qa) (b' : eb) (q : qb),
      (embezzlingTargetEquiv ea eb qa qb).symm ((a', p), (b', q)) =
        ((a', b'), (p, q)) := fun _ _ _ _ => rfl
  simp only [bipartiteLocalApply_amp, PureVector.reindex_amp, Fintype.sum_prod_type,
    idIso_prod_matrix, PureVector.prod_amp]
  simp [hT, hU]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  ring

namespace EmbezzlingResource

variable {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa]
variable [Fintype pb] [DecidableEq pb]
variable (R : EmbezzlingResource ea eb pa pb)

/-- Alice's unilateral `e`-round extraction isometry.  Fresh registers are
prepended, matching `tensorPowerExtractionOutput`. -/
def aliceExtractionPower : (e : ℕ) →
    ReferenceIsometry ea (Prod ea (TensorPower pa e))
  | 0 => (ReferenceIsometry.idIso ea).reindexOutputRegister (tensorPowerZeroProdEquiv ea pa)
  | e + 1 =>
      ((R.aliceExtraction.prod (ReferenceIsometry.idIso (TensorPower pa e))).comp
        (aliceExtractionPower e)).reindexOutputRegister
          (Equiv.prodAssoc ea pa (TensorPower pa e))

/-- Bob's unilateral `e`-round extraction isometry.  Fresh registers are
prepended, matching `tensorPowerExtractionOutput`. -/
def bobExtractionPower : (e : ℕ) →
    ReferenceIsometry eb (Prod eb (TensorPower pb e))
  | 0 => (ReferenceIsometry.idIso eb).reindexOutputRegister (tensorPowerZeroProdEquiv eb pb)
  | e + 1 =>
      ((R.bobExtraction.prod (ReferenceIsometry.idIso (TensorPower pb e))).comp
        (bobExtractionPower e)).reindexOutputRegister
          (Equiv.prodAssoc eb pb (TensorPower pb e))

/-- The joint action of the two unilateral repeated-extraction isometries is
exactly the existing recursively defined repeated-extraction output. -/
theorem tensorPowerExtractionOutput_eq_bipartiteLocalApply (e : ℕ) :
    R.tensorPowerExtractionOutput e =
      bipartiteLocalApply (R.aliceExtractionPower e) (R.bobExtractionPower e) R.state := by
  induction e with
  | zero =>
      change R.tensorPowerTargetVector 0 =
        bipartiteLocalApply
          ((ReferenceIsometry.idIso ea).reindexOutputRegister (tensorPowerZeroProdEquiv ea pa))
          ((ReferenceIsometry.idIso eb).reindexOutputRegister (tensorPowerZeroProdEquiv eb pb)) R.state
      rw [bipartiteLocalApply_reindexOutputRegister, bipartiteLocalApply_idIso]
      apply PureVector.amp_ext
      intro z
      have hpA : z.1.2 = PUnit.unit := by cases z.1.2; rfl
      have hpB : z.2.2 = PUnit.unit := by cases z.2.2; rfl
      have hpair : R.tensorPowerPairing 0 z.1.2 = z.2.2 := by rw [hpA, hpB]; rfl
      simp [EmbezzlingResource.tensorPowerTargetVector, embezzlingTargetEquiv,
        tensorPowerZeroProdEquiv, PureVector.reindex, PureVector.prod,
        PureVector.maximallyEntangled_amp, tensorPower_card, hpair, Prod.map]
  | succ e ih =>
      change (bipartiteLocalApply
          (R.aliceExtraction.prod (ReferenceIsometry.idIso (TensorPower pa e)))
          (R.bobExtraction.prod (ReferenceIsometry.idIso (TensorPower pb e)))
          (R.tensorPowerExtractionOutput e)).reindex
        (embezzlingStepEquiv ea eb pa pb (TensorPower pa e) (TensorPower pb e)) = _
      rw [ih]
      show (bipartiteLocalApply
          (R.aliceExtraction.prod (ReferenceIsometry.idIso (TensorPower pa e)))
          (R.bobExtraction.prod (ReferenceIsometry.idIso (TensorPower pb e)))
          (bipartiteLocalApply (R.aliceExtractionPower e) (R.bobExtractionPower e)
            R.state)).reindex
        (embezzlingStepEquiv ea eb pa pb (TensorPower pa e) (TensorPower pb e)) =
          bipartiteLocalApply
            (((R.aliceExtraction.prod (ReferenceIsometry.idIso (TensorPower pa e))).comp
              (R.aliceExtractionPower e)).reindexOutputRegister
                (Equiv.prodAssoc ea pa (TensorPower pa e)))
            (((R.bobExtraction.prod (ReferenceIsometry.idIso (TensorPower pb e))).comp
              (R.bobExtractionPower e)).reindexOutputRegister
                (Equiv.prodAssoc eb pb (TensorPower pb e))) R.state
      rw [bipartiteLocalApply_reindexOutputRegister, bipartiteLocalApply_comp]
      rfl

include R in
/-- Cardinality of Alice's repeated-extraction register, without any
additional nonemptiness assumption on Bob's local label type. -/
theorem tensorPowerAliceRegister_card (e : ℕ) :
    Fintype.card (TensorPower pa e) = 2 ^ e := by
  rw [tensorPower_card, R.ebitRankTwo]

include R in
/-- The canonical finite enumeration of Alice's repeated-extraction register. -/
def tensorPowerFinEquiv (e : ℕ) : TensorPower pa e ≃ Fin (2 ^ e) :=
  (Fintype.equivFin (TensorPower pa e)).trans
    (Equiv.cast (congrArg Fin (R.tensorPowerAliceRegister_card e)))

/-- Inclusion of the rank-`2 ^ e` index set into the common rank-`2 ^ E`
register. -/
def commonRegisterEmbedding (e E : ℕ) (h : e ≤ E) : Fin (2 ^ e) → Fin (2 ^ E) :=
  Fin.castLE (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) h)

/-- Injectivity of the common-register inclusion. -/
theorem commonRegisterEmbedding_injective (e E : ℕ) (h : e ≤ E) :
    Function.Injective (commonRegisterEmbedding e E h) :=
  Fin.castLE_injective _

include R in
/-- Alice's embedding of her extracted register into the common register. -/
def aliceCommonEmbedding {e E : ℕ} (h : e ≤ E) :
    TensorPower pa e → Fin (2 ^ E) :=
  fun x => commonRegisterEmbedding e E h (R.tensorPowerFinEquiv e x)

include R in
/-- Bob's embedding, conjugated through the iterated ebit pairing so that its
graph agrees with Alice's embedding on paired inputs. -/
def bobCommonEmbedding {e E : ℕ} (h : e ≤ E) :
    TensorPower pb e → Fin (2 ^ E) :=
  fun y => commonRegisterEmbedding e E h
    (R.tensorPowerFinEquiv e ((R.tensorPowerPairing e).symm y))

/-- Alice's common-register embedding is injective. -/
theorem aliceCommonEmbedding_injective {e E : ℕ} (h : e ≤ E) :
    Function.Injective (R.aliceCommonEmbedding h) := by
  intro x y hxy
  apply (R.tensorPowerFinEquiv e).injective
  exact commonRegisterEmbedding_injective e E h hxy

/-- Bob's common-register embedding is injective. -/
theorem bobCommonEmbedding_injective {e E : ℕ} (h : e ≤ E) :
    Function.Injective (R.bobCommonEmbedding h) := by
  intro x y hxy
  apply (R.tensorPowerPairing e).symm.injective
  apply (R.tensorPowerFinEquiv e).injective
  exact commonRegisterEmbedding_injective e E h hxy

/-- The two common-register embeddings have the same graph on paired inputs. -/
theorem bobCommonEmbedding_tensorPowerPairing {e E : ℕ} (h : e ≤ E)
    (x : TensorPower pa e) :
    R.bobCommonEmbedding h (R.tensorPowerPairing e x) = R.aliceCommonEmbedding h x := by
  simp [bobCommonEmbedding, aliceCommonEmbedding]

include R in
/-- Alice's basis isometry into the common extracted register. -/
def aliceCommonIsometry {e E : ℕ} (h : e ≤ E) :
    ReferenceIsometry (TensorPower pa e) (Fin (2 ^ E)) :=
  ReferenceIsometry.ofInjective (R.aliceCommonEmbedding h)
    (R.aliceCommonEmbedding_injective h)

include R in
/-- Bob's basis isometry into the common extracted register. -/
def bobCommonIsometry {e E : ℕ} (h : e ≤ E) :
    ReferenceIsometry (TensorPower pb e) (Fin (2 ^ E)) :=
  ReferenceIsometry.ofInjective (R.bobCommonEmbedding h)
    (R.bobCommonEmbedding_injective h)

include R in
/-- Alice's unilateral repeated extraction followed by common-register
padding. -/
def alicePaddedExtractionPower {e E : ℕ} (h : e ≤ E) :
    ReferenceIsometry ea (Prod ea (Fin (2 ^ E))) :=
  ((ReferenceIsometry.idIso ea).prod (R.aliceCommonIsometry h)).comp
    (R.aliceExtractionPower e)

include R in
/-- Bob's unilateral repeated extraction followed by common-register
padding. -/
def bobPaddedExtractionPower {e E : ℕ} (h : e ≤ E) :
    ReferenceIsometry eb (Prod eb (Fin (2 ^ E))) :=
  ((ReferenceIsometry.idIso eb).prod (R.bobCommonIsometry h)).comp
    (R.bobExtractionPower e)

include R in
/-- The joint output of the two actual padded unilateral extraction
isometries. -/
def paddedExtractionOutput {e E : ℕ} (h : e ≤ E) :
    PureVector (Prod (Prod ea (Fin (2 ^ E))) (Prod eb (Fin (2 ^ E)))) :=
  bipartiteLocalApply (R.alicePaddedExtractionPower h)
    (R.bobPaddedExtractionPower h) R.state

include R in
/-- The common-register maximally entangled vector, supported on the diagonal
graph of the two pairing-compatible embeddings. -/
def paddedMaximallyEntangled {e E : ℕ} (h : e ≤ E) :
    PureVector (Prod (Fin (2 ^ E)) (Fin (2 ^ E))) :=
  bipartiteLocalApply (R.aliceCommonIsometry h) (R.bobCommonIsometry h)
    (PureVector.maximallyEntangled (R.tensorPowerPairing e))

include R in
/-- The padded resource-plus-target vector. -/
def paddedTargetVector {e E : ℕ} (h : e ≤ E) :
    PureVector (Prod (Prod ea (Fin (2 ^ E))) (Prod eb (Fin (2 ^ E)))) :=
  (R.state.prod (R.paddedMaximallyEntangled h)).reindex
    (embezzlingTargetEquiv ea eb (Fin (2 ^ E)) (Fin (2 ^ E)))

/-- The padded output is the common-register local padding of the existing
repeated-extraction output. -/
theorem paddedExtractionOutput_eq_bipartiteLocalApply {e E : ℕ} (h : e ≤ E) :
    R.paddedExtractionOutput h =
      bipartiteLocalApply ((ReferenceIsometry.idIso ea).prod (R.aliceCommonIsometry h))
        ((ReferenceIsometry.idIso eb).prod (R.bobCommonIsometry h))
        (R.tensorPowerExtractionOutput e) := by
  rw [paddedExtractionOutput, alicePaddedExtractionPower, bobPaddedExtractionPower,
    bipartiteLocalApply_comp, R.tensorPowerExtractionOutput_eq_bipartiteLocalApply]

/-- The padded target is the same local padding applied to the existing
resource-plus-target vector. -/
theorem paddedTargetVector_eq_bipartiteLocalApply {e E : ℕ} (h : e ≤ E) :
    R.paddedTargetVector h =
      bipartiteLocalApply ((ReferenceIsometry.idIso ea).prod (R.aliceCommonIsometry h))
        ((ReferenceIsometry.idIso eb).prod (R.bobCommonIsometry h))
        (R.tensorPowerTargetVector e) := by
  rw [paddedTargetVector, paddedMaximallyEntangled,
    EmbezzlingResource.tensorPowerTargetVector]
  exact (bipartiteLocalApply_prod_reindex_right (R.aliceCommonIsometry h)
    (R.bobCommonIsometry h) R.state
      (PureVector.maximallyEntangled (R.tensorPowerPairing e))).symm

/-- The padded maximally entangled register is obtained by applying Alice's
common-register isometry to the embedded maximally entangled vector.  The
left enumeration is transferred through `tensorPowerFinEquiv`, while the
right register is already the common register. -/
theorem paddedMaximallyEntangled_eq_apply_maximallyEntangledOfEmbedding
    {e E : ℕ} (h : e ≤ E) :
    R.paddedMaximallyEntangled h =
      (R.aliceCommonIsometry h).applyPureVector
        ((PureVector.maximallyEntangledOfEmbedding
          (commonRegisterEmbedding e E h) (commonRegisterEmbedding_injective e E h)).reindex
        ((R.tensorPowerFinEquiv e).symm.prodCongr (Equiv.refl (Fin (2 ^ E))))) := by
  apply PureVector.amp_ext
  intro z
  obtain ⟨k, l⟩ := z
  simp only [paddedMaximallyEntangled, bipartiteLocalApply_amp,
    ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp,
    Matrix.mulVec, dotProduct, PureVector.reindex_amp,
    PureVector.maximallyEntangledOfEmbedding_amp, PureVector.maximallyEntangled_amp,
    aliceCommonIsometry, bobCommonIsometry, ReferenceIsometry.ofInjective,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.symm_symm, Fintype.card_fin]
  rw [R.tensorPowerAliceRegister_card]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (R.tensorPowerPairing e x)]
  · have hb := R.bobCommonEmbedding_tensorPowerPairing h x
    by_cases hk : k = R.aliceCommonEmbedding h x
    · by_cases hl : l = R.aliceCommonEmbedding h x
      · have hl' : commonRegisterEmbedding e E h (R.tensorPowerFinEquiv e x) = l := by
          exact hl.symm
        simp [hk, hl, hl', hb]
      · have hl' : commonRegisterEmbedding e E h (R.tensorPowerFinEquiv e x) ≠ l := by
          intro hh
          exact hl hh.symm
        simp [hk, hl, hl', hb]
    · simp [hk]
  · intro y _ hy
    have hy' : R.tensorPowerPairing e x ≠ y := Ne.symm hy
    simp [hy']
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- Padding into the common register preserves the repeated-extraction error,
which is therefore bounded by `e` times the single-extraction accuracy. -/
theorem paddedExtraction_purifiedDistance_le {e E : ℕ} (h : e ≤ E) :
    (R.paddedExtractionOutput h).state.toSubnormalized.purifiedDistance
      (R.paddedTargetVector h).state.toSubnormalized ≤ (e : ℝ) * R.accuracy := by
  rw [R.paddedExtractionOutput_eq_bipartiteLocalApply h,
    R.paddedTargetVector_eq_bipartiteLocalApply h,
    bipartiteLocalApply_toSub_purifiedDistance]
  exact R.extraction_purifiedDistance_le_mul e

end EmbezzlingResource

/-- A trivial right-singleton register, used to apply a reference isometry to a
pure vector with no additional spectator. -/
def pureVectorUnitEquiv (a : Type u) : a ≃ Prod a PUnit.{1} where
  toFun x := (x, PUnit.unit)
  invFun x := x.1
  left_inv x := rfl
  right_inv x := by
    obtain ⟨x, p⟩ := x
    cases p
    rfl

namespace ReferenceIsometry

variable {a : Type u} {b : Type v} {c : Type w} {d : Type x}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

/-- Apply a reference isometry to a pure vector on exactly its input register.
The singleton spectator is only a formal device for reusing the established
left-reference action; it is removed immediately afterwards. -/
def applyToPureVector (V : ReferenceIsometry a b) (ψ : PureVector a) : PureVector b :=
  (V.applyPureVector (ψ.reindex (pureVectorUnitEquiv a))).reindex
    (pureVectorUnitEquiv b).symm

@[simp]
theorem applyToPureVector_amp (V : ReferenceIsometry a b) (ψ : PureVector a) (z : b) :
    (V.applyToPureVector ψ).amp z = ∑ x, V.matrix z x * ψ.amp x := by
  simp [applyToPureVector, ReferenceIsometry.applyPureVector_amp,
    ReferenceIsometry.applyAmp, Matrix.mulVec, dotProduct, pureVectorUnitEquiv]

/-- A reference isometry preserves overlaps when no spectator is present. -/
theorem applyToPureVector_overlap (V : ReferenceIsometry a b) (ψ φ : PureVector a) :
    (V.applyToPureVector ψ).overlap (V.applyToPureVector φ) = ψ.overlap φ := by
  rw [applyToPureVector, applyToPureVector, PureVector.overlap_reindex,
    V.overlap_applyPureVector, PureVector.overlap_reindex]

/-- A reference isometry preserves pure-state purified distance when no
spectator is present. -/
theorem applyToPureVector_toSub_purifiedDistance
    (V : ReferenceIsometry a b) (ψ φ : PureVector a) :
    (V.applyToPureVector ψ).state.toSubnormalized.purifiedDistance
      (V.applyToPureVector φ).state.toSubnormalized =
      ψ.state.toSubnormalized.purifiedDistance φ.state.toSubnormalized := by
  rw [PureVector.toSub_purifiedDistance_eq, PureVector.toSub_purifiedDistance_eq,
    PureVector.overlapSq_eq_normSq, PureVector.overlapSq_eq_normSq,
    applyToPureVector_overlap]

/-- The identity isometry acts trivially on a pure vector. -/
@[simp]
theorem applyToPureVector_idIso (ψ : PureVector a) :
    (ReferenceIsometry.idIso a).applyToPureVector ψ = ψ := by
  apply PureVector.amp_ext
  intro z
  simp [ReferenceIsometry.idIso, ReferenceIsometry.ofInjective]

/-- Product isometries act factorwise on product pure vectors. -/
theorem applyToPureVector_prod (V : ReferenceIsometry a b) (W : ReferenceIsometry c d)
    (ψ : PureVector a) (χ : PureVector c) :
    (V.prod W).applyToPureVector (ψ.prod χ) =
      (V.applyToPureVector ψ).prod (W.applyToPureVector χ) := by
  apply PureVector.amp_ext
  rintro ⟨y, z⟩
  have hprod : ∀ (y : b) (z : d) (x : a) (t : c),
      (V.prod W).matrix (y, z) (x, t) = V.matrix y x * W.matrix z t := by
    intro y z x t
    exact Matrix.kronecker_apply V.matrix W.matrix y z x t
  simp only [applyToPureVector_amp, hprod, PureVector.prod_amp, Fintype.sum_prod_type,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- On an already bipartite vector, the product isometry is exactly the joint
local action used by the embezzling development. -/
theorem applyToPureVector_prod_eq_bipartiteLocalApply
    (V : ReferenceIsometry a b) (W : ReferenceIsometry c d)
    (ψ : PureVector (Prod a c)) :
    (V.prod W).applyToPureVector ψ = bipartiteLocalApply V W ψ := by
  apply PureVector.amp_ext
  intro z
  have hprod : ∀ (y : b) (z : d) (x : a) (t : c),
      (V.prod W).matrix (y, z) (x, t) = V.matrix y x * W.matrix z t := by
    intro y z x t
    exact Matrix.kronecker_apply V.matrix W.matrix y z x t
  rw [applyToPureVector_amp, bipartiteLocalApply_amp]
  simp only [hprod, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The coherent direct-sum isometry associated with a family of branch
isometries.  There is one shared flag tensor factor, not a pair of copied
classical branch registers. -/
def controlled {ι : Type u₁} [Fintype ι] [DecidableEq ι]
    (V : ι → ReferenceIsometry a b) : ReferenceIsometry (Prod a ι) (Prod b ι) where
  matrix y x := if y.2 = x.2 then (V x.2).matrix y.1 x.1 else 0
  isometry := by
    classical
    ext ⟨x, i⟩ ⟨y, j⟩
    change (∑ k : Prod b ι,
      star (if k.2 = i then (V i).matrix k.1 x else 0) *
        (if k.2 = j then (V j).matrix k.1 y else 0)) =
      if (x, i) = (y, j) then 1 else 0
    rw [Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst j
      simpa [mul_comm, eq_comm, Prod.ext_iff] using (V i).sum_mul_star y x
    · simp [hij, Ne.symm hij, Prod.ext_iff]

@[simp]
theorem controlled_matrix {ι : Type u₁} [Fintype ι] [DecidableEq ι]
    (V : ι → ReferenceIsometry a b) (y : b) (j : ι) (x : a) (i : ι) :
    (controlled V).matrix (y, j) (x, i) =
      if j = i then (V i).matrix y x else 0 :=
  rfl

/-- A scalar of modulus one multiplies an isometry without changing its
isometry property. -/
def phaseScale (c₀ : ℂ) (hc₀ : c₀ * star c₀ = 1) (V : ReferenceIsometry a b) :
    ReferenceIsometry a b where
  matrix y x := c₀ * V.matrix y x
  isometry := by
    classical
    ext x y
    change (∑ k, star (c₀ * V.matrix k x) * (c₀ * V.matrix k y)) =
      if x = y then 1 else 0
    have h : (∑ k, star (V.matrix k x) * V.matrix k y) =
        if x = y then 1 else 0 := by
      simpa [mul_comm, eq_comm] using V.sum_mul_star y x
    calc
      (∑ k, star (c₀ * V.matrix k x) * (c₀ * V.matrix k y)) =
          (star c₀ * c₀) * ∑ k, star (V.matrix k x) * V.matrix k y := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [star_mul]
        ring
      _ = if x = y then 1 else 0 := by
        have hc' : star c₀ * c₀ = 1 := by rw [mul_comm, hc₀]
        rw [hc', one_mul, h]

@[simp]
theorem phaseScale_applyToPureVector_amp (c₀ : ℂ) (hc₀ : c₀ * star c₀ = 1)
    (V : ReferenceIsometry a b) (ψ : PureVector a) (z : b) :
    ((phaseScale c₀ hc₀ V).applyToPureVector ψ).amp z =
      c₀ * (V.applyToPureVector ψ).amp z := by
  simp only [applyToPureVector_amp, phaseScale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

end ReferenceIsometry

namespace PureVector

/-- A controlled isometry acts branchwise on a normalized coherent flagged
superposition.  The proof keeps every branch amplitude, including zero-weight
branches and all cross-branch coherences. -/
theorem controlled_applyToPureVector_flaggedSuperposition
    {s : Type u} {t : Type v} {ι : Type w}
    [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    [Fintype ι] [DecidableEq ι]
    (V : ι → ReferenceIsometry s t) (p : ι → ℝ) (Υ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = Υ) (hΥ : 0 < Υ)
    (ψ : ι → PureVector s) :
    (ReferenceIsometry.controlled V).applyToPureVector
        (flaggedSuperposition p Υ hp hsum hΥ ψ) =
      flaggedSuperposition p Υ hp hsum hΥ
        (fun i => (V i).applyToPureVector (ψ i)) := by
  apply PureVector.amp_ext
  rintro ⟨y, j⟩
  simp only [ReferenceIsometry.applyToPureVector_amp, ReferenceIsometry.controlled,
    Fintype.sum_prod_type, flaggedSuperposition_amp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single j]
  · simp only [ite_true]
    ring
  · intro i _ hij
    have hji : j ≠ i := Ne.symm hij
    simp [hji]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ j))

/-- The unit-modulus identity used to place the WP1 phase alignment in an
explicit controlled correction circuit. -/
theorem overlapPhase_mul_star (z : ℂ) : overlapPhase z * star (overlapPhase z) = 1 := by
  have hc : (Complex.normSq (overlapPhase z) : ℂ) = 1 := by
    exact_mod_cast overlapPhase_normSq z
  simpa [Complex.normSq_eq_conj_mul_self, mul_comm] using hc

end PureVector

namespace EmbezzlingResource

variable {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa]
variable [Fintype pb] [DecidableEq pb]
variable (R : EmbezzlingResource ea eb pa pb)

/-- The extraction circuit controlled by one finite coherent flag.  Within a
branch it is the tensor product of Alice's and Bob's actual padded local
isometries; no measurement or copied classical branch register occurs. -/
def controlledPaddedExtraction {ι : Type u₁} [Fintype ι] [DecidableEq ι]
    (e : ι → ℕ) (E : ℕ) (h : ∀ i, e i ≤ E) :
    ReferenceIsometry (Prod (Prod ea eb) ι)
      (Prod (Prod (Prod ea (Fin (2 ^ E))) (Prod eb (Fin (2 ^ E)))) ι) :=
  ReferenceIsometry.controlled fun i =>
    (R.alicePaddedExtractionPower (h i)).prod (R.bobPaddedExtractionPower (h i))

/-- The actual controlled local extraction sends a flagged resource to the
flagged superposition of the WP2 padded outputs. -/
theorem controlledPaddedExtraction_apply_flaggedSuperposition
    {ι : Type u₁} [Fintype ι] [DecidableEq ι]
    (e : ι → ℕ) (E : ℕ) (h : ∀ i, e i ≤ E)
    (p : ι → ℝ) (Υ : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = Υ) (hΥ : 0 < Υ) :
    (R.controlledPaddedExtraction e E h).applyToPureVector
        (PureVector.flaggedSuperposition p Υ hp hsum hΥ (fun _ => R.state)) =
      PureVector.flaggedSuperposition p Υ hp hsum hΥ
        (fun i => R.paddedExtractionOutput (h i)) := by
  rw [controlledPaddedExtraction,
    PureVector.controlled_applyToPureVector_flaggedSuperposition]
  apply PureVector.amp_ext
  rintro ⟨z, i⟩
  simp only [PureVector.flaggedSuperposition_amp]
  rw [ReferenceIsometry.applyToPureVector_prod_eq_bipartiteLocalApply]
  rfl

/-- In particular, the controlled extraction retains the coherent
off-diagonal amplitudes between distinct branches. -/
theorem controlledPaddedExtraction_state_matrix_off_diagonal
    {ι : Type u₁} [Fintype ι] [DecidableEq ι]
    (e : ι → ℕ) (E : ℕ) (h : ∀ i, e i ≤ E)
    (p : ι → ℝ) (Υ : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = Υ) (hΥ : 0 < Υ)
    (z y : Prod (Prod ea (Fin (2 ^ E))) (Prod eb (Fin (2 ^ E))))
    {i j : ι} (hij : i ≠ j) :
    ((R.controlledPaddedExtraction e E h).applyToPureVector
        (PureVector.flaggedSuperposition p Υ hp hsum hΥ (fun _ => R.state))).state.matrix
      (z, i) (y, j) =
      (((Real.sqrt (p i / Υ) * Real.sqrt (p j / Υ) : ℝ) : ℂ)) *
        (R.paddedExtractionOutput (h i)).amp z *
          star ((R.paddedExtractionOutput (h j)).amp y) := by
  rw [R.controlledPaddedExtraction_apply_flaggedSuperposition e E h p Υ hp hsum hΥ]
  exact PureVector.flaggedSuperposition_state_matrix_off_diagonal
    p Υ hp hsum hΥ (fun i => R.paddedExtractionOutput (h i)) z y hij

end EmbezzlingResource

universe u₅ u₆ u₇

/-- Wire equivalence isolating Alice's extracted register and branch input.
The embezzling resource, Bob's extracted register, and the reference remain
spectators. -/
def embezzlingBranchInputEquiv
    (ea : Type u) (eb : Type v) (ca : Type w) (cb : Type x)
    (a : Type u₁) (a' : Type u₂) (r : Type u₃) :
    Prod (Prod (Prod ea ca) (Prod eb cb)) (Prod (Prod a a') r) ≃
      Prod (Prod ca (Prod a a')) (Prod (Prod ea eb) (Prod cb r)) where
  toFun z := ((z.1.1.2, z.2.1), ((z.1.1.1, z.1.2.1), (z.1.2.2, z.2.2)))
  invFun z := (((z.2.1.1, z.1.1), (z.2.1.2, z.2.2.1)), (z.1.2, z.2.2.2))
  left_inv _z := rfl
  right_inv _z := rfl

/-- After Alice's branch isometry, expose the message beside Bob's extracted
register while retaining the unchanged resource and reference as spectators. -/
def embezzlingBranchMessageEquiv
    (ea : Type u) (eb : Type v) (cb : Type x) (r : Type u₃)
    (ao : Type u₄) (m : Type u₅) :
    Prod (Prod ao m) (Prod (Prod ea eb) (Prod cb r)) ≃
      Prod (Prod cb m) (Prod (Prod ea eb) (Prod ao r)) where
  toFun z := ((z.2.2.1, z.1.2), (z.2.1, (z.1.1, z.2.2.2)))
  invFun z := ((z.2.2.1, z.1.2), (z.2.1, (z.1.1, z.2.2.2)))
  left_inv _z := rfl
  right_inv _z := rfl

/-- Final wire equivalence collecting Alice's and Bob's branch outputs with
the reference, followed by the unchanged embezzling resource. -/
def embezzlingBranchOutputEquiv
    (ea : Type u) (eb : Type v) (r : Type u₃) (ao : Type u₄) (bo : Type u₆) :
    Prod bo (Prod (Prod ea eb) (Prod ao r)) ≃
      Prod (Prod (Prod ao bo) r) (Prod ea eb) where
  toFun z := (((z.2.2.1, z.1), z.2.2.2), z.2.1)
  invFun z := (z.1.1.2, (z.2, (z.1.1.1, z.1.2)))
  left_inv _z := rfl
  right_inv _z := rfl

/-- The actual local branch circuit.  Alice acts on her extracted register and
the common `AA'` input, Bob acts on his extracted register and the message,
and all resource/reference spectators are transported by the three explicit
wire equivalences above. -/
def embezzlingBranchCircuitIsometry
    {ea : Type u} {eb : Type v} {ca : Type w} {cb : Type x}
    {a : Type u₁} {a' : Type u₂} {r : Type u₃}
    {ao : Type u₄} {m : Type u₅} {bo : Type u₆}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype ca] [DecidableEq ca] [Fintype cb] [DecidableEq cb]
    [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    [Fintype r] [DecidableEq r] [Fintype ao] [DecidableEq ao]
    [Fintype m] [DecidableEq m] [Fintype bo] [DecidableEq bo]
    (VA : ReferenceIsometry (Prod ca (Prod a a')) (Prod ao m))
    (VB : ReferenceIsometry (Prod cb m) bo) :
    ReferenceIsometry
      (Prod (Prod (Prod ea ca) (Prod eb cb)) (Prod (Prod a a') r))
      (Prod (Prod (Prod ao bo) r) (Prod ea eb)) :=
  (ReferenceIsometry.ofEquiv (embezzlingBranchOutputEquiv ea eb r ao bo)).comp
    ((VB.prod (ReferenceIsometry.idIso (Prod (Prod ea eb) (Prod ao r)))).comp
      ((ReferenceIsometry.ofEquiv (embezzlingBranchMessageEquiv ea eb cb r ao m)).comp
        ((VA.prod (ReferenceIsometry.idIso (Prod (Prod ea eb) (Prod cb r)))).comp
          (ReferenceIsometry.ofEquiv (embezzlingBranchInputEquiv ea eb ca cb a a' r)))))

/-- Apply the same local branch circuit to any computed extraction vector and
branch input. -/
def embezzlingBranchOutput
    {ea : Type u} {eb : Type v} {ca : Type w} {cb : Type x}
    {a : Type u₁} {a' : Type u₂} {r : Type u₃}
    {ao : Type u₄} {m : Type u₅} {bo : Type u₆}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype ca] [DecidableEq ca] [Fintype cb] [DecidableEq cb]
    [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    [Fintype r] [DecidableEq r] [Fintype ao] [DecidableEq ao]
    [Fintype m] [DecidableEq m] [Fintype bo] [DecidableEq bo]
    (VA : ReferenceIsometry (Prod ca (Prod a a')) (Prod ao m))
    (VB : ReferenceIsometry (Prod cb m) bo)
    (extraction : PureVector (Prod (Prod ea ca) (Prod eb cb)))
    (source : PureVector (Prod (Prod a a') r)) :
    PureVector (Prod (Prod (Prod ao bo) r) (Prod ea eb)) :=
  (embezzlingBranchCircuitIsometry VA VB).applyToPureVector (extraction.prod source)

namespace EmbezzlingResource

variable {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa]
variable [Fintype pb] [DecidableEq pb]
variable (R : EmbezzlingResource ea eb pa pb)

/-- Controlled-extraction branch map with a common source register carried as
an identity spectator. -/
def extractionWithSource {e E : ℕ} (h : e ≤ E)
    (s : Type u₁) [Fintype s] [DecidableEq s] :
    ReferenceIsometry (Prod (Prod ea eb) s)
      (Prod (Prod (Prod ea (Fin (2 ^ E))) (Prod eb (Fin (2 ^ E)))) s) :=
  ((R.alicePaddedExtractionPower h).prod (R.bobPaddedExtractionPower h)).prod
    (ReferenceIsometry.idIso s)

/-- The source-carrying extraction map computes exactly the WP2 padded output
tensored with the unchanged branch source. -/
theorem extractionWithSource_apply {e E : ℕ} (h : e ≤ E)
    {s : Type u₁} [Fintype s] [DecidableEq s] (source : PureVector s) :
    (R.extractionWithSource h s).applyToPureVector (R.state.prod source) =
      (R.paddedExtractionOutput h).prod source := by
  rw [extractionWithSource, ReferenceIsometry.applyToPureVector_prod,
    ReferenceIsometry.applyToPureVector_prod_eq_bipartiteLocalApply,
    ReferenceIsometry.applyToPureVector_idIso]
  rfl

end EmbezzlingResource

/-- Input-only data for coherent state splitting with one embezzling resource.
All branches share the same `AA'R` input and `ABR` output types.  The only
error field is the explicitly assumed ideal-protocol-to-target radius
`epsilon`; actual, ideal, and target states themselves are computed. -/
structure CoherentEmbezzlingProtocol
    (ea : Type u) (eb : Type v) (pa : Type w) (pb : Type x)
    (ι : Type u₇) (a : Type u₁) (a' : Type u₂) (r : Type u₃)
    (ao : Type u₄) (m : Type u₅) (bo : Type u₆)
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a]
    [Fintype a'] [DecidableEq a'] [Fintype r] [DecidableEq r]
    [Fintype ao] [DecidableEq ao] [Fintype m] [DecidableEq m]
    [Fintype bo] [DecidableEq bo] where
  resource : EmbezzlingResource ea eb pa pb
  E : ℕ
  ebits : ι → ℕ
  ebits_le_E : ∀ i, ebits i ≤ E
  weights : ι → ℝ
  weights_nonneg : ∀ i, 0 ≤ weights i
  weights_sum_pos : 0 < ∑ i, weights i
  sourceBranch : ι → PureVector (Prod (Prod a a') r)
  aliceBranch : ι → ReferenceIsometry
    (Prod (Fin (2 ^ E)) (Prod a a')) (Prod ao m)
  bobBranch : ι → ReferenceIsometry (Prod (Fin (2 ^ E)) m) bo
  targetBranch : ι → PureVector (Prod (Prod ao bo) r)
  epsilon : ℝ
  epsilon_nonneg : 0 ≤ epsilon
  ideal_purifiedDistance_le : ∀ i,
    (embezzlingBranchOutput (aliceBranch i) (bobBranch i)
      (resource.paddedTargetVector (ebits_le_E i)) (sourceBranch i)).state.toSubnormalized.purifiedDistance
        ((targetBranch i).prod resource.state).state.toSubnormalized ≤ epsilon

namespace CoherentEmbezzlingProtocol

variable {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
variable {ι : Type u₇} {a : Type u₁} {a' : Type u₂} {r : Type u₃}
variable {ao : Type u₄} {m : Type u₅} {bo : Type u₆}
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a]
variable [Fintype a'] [DecidableEq a'] [Fintype r] [DecidableEq r]
variable [Fintype ao] [DecidableEq ao] [Fintype m] [DecidableEq m]
variable [Fintype bo] [DecidableEq bo]
variable (P : CoherentEmbezzlingProtocol ea eb pa pb ι a a' r ao m bo)

/-- The largest requested ebit count, with the empty-finset convention supplied
by `ℕ`'s order bot.  No additional `Nonempty ι` instance is needed; positive
total branch weight already excludes an empty branch family. -/
def maxEbits : ℕ := Finset.univ.sup P.ebits

/-- Every branch count is bounded by the computed maximum. -/
theorem ebits_le_maxEbits (i : ι) : P.ebits i ≤ P.maxEbits := by
  exact Finset.le_sup (Finset.mem_univ i)

/-- The computed maximum is also bounded by the common padding level. -/
theorem maxEbits_le_E : P.maxEbits ≤ P.E := by
  exact Finset.sup_le fun i _ => P.ebits_le_E i

/-- The positive normalizer of the unnormalized branch weights. -/
def weightNormalizer : ℝ := ∑ i, P.weights i

/-- The branch weights sum to their computed normalizer. -/
theorem weights_sum : ∑ i, P.weights i = P.weightNormalizer := rfl

/-- The computed weight normalizer is positive. -/
theorem weightNormalizer_pos : 0 < P.weightNormalizer := P.weights_sum_pos

/-- Actual output of a branch, computed from the actual padded extraction. -/
def actualBranchOutput (i : ι) :
    PureVector (Prod (Prod (Prod ao bo) r) (Prod ea eb)) :=
  embezzlingBranchOutput (P.aliceBranch i) (P.bobBranch i)
    (P.resource.paddedExtractionOutput (P.ebits_le_E i)) (P.sourceBranch i)

/-- Ideal output of a branch, computed by the same local maps from the padded
resource-plus-target vector. -/
def idealBranchOutput (i : ι) :
    PureVector (Prod (Prod (Prod ao bo) r) (Prod ea eb)) :=
  embezzlingBranchOutput (P.aliceBranch i) (P.bobBranch i)
    (P.resource.paddedTargetVector (P.ebits_le_E i)) (P.sourceBranch i)

/-- The target is the supplied ideal branch target together with the unchanged
resource, not an independently supplied approximation to the actual output. -/
def targetBranchOutput (i : ι) :
    PureVector (Prod (Prod (Prod ao bo) r) (Prod ea eb)) :=
  (P.targetBranch i).prod P.resource.state

/-- The actual and ideal outputs of a branch inherit exactly the WP2 padded
extraction error through the common local branch circuit and source spectator. -/
theorem actual_ideal_purifiedDistance_le (i : ι) :
    (P.actualBranchOutput i).state.toSubnormalized.purifiedDistance
      (P.idealBranchOutput i).state.toSubnormalized ≤
        (P.ebits i : ℝ) * P.resource.accuracy := by
  simp only [actualBranchOutput, idealBranchOutput, embezzlingBranchOutput]
  rw [ReferenceIsometry.applyToPureVector_toSub_purifiedDistance,
    PureVector.toSub_purifiedDistance_prod_right]
  exact P.resource.paddedExtraction_purifiedDistance_le (P.ebits_le_E i)

/-- Per-branch actual-to-target estimate from the embezzling bound, the
explicit ideal-protocol hypothesis, and the triangle inequality. -/
theorem actual_target_purifiedDistance_le (i : ι) :
    (P.actualBranchOutput i).state.toSubnormalized.purifiedDistance
      (P.targetBranchOutput i).state.toSubnormalized ≤
        P.epsilon + P.resource.accuracy * (P.ebits i : ℝ) := by
  calc
    (P.actualBranchOutput i).state.toSubnormalized.purifiedDistance
        (P.targetBranchOutput i).state.toSubnormalized ≤
      (P.actualBranchOutput i).state.toSubnormalized.purifiedDistance
        (P.idealBranchOutput i).state.toSubnormalized +
      (P.idealBranchOutput i).state.toSubnormalized.purifiedDistance
        (P.targetBranchOutput i).state.toSubnormalized :=
      SubnormalizedState.purifiedDistance_triangle _ _ _
    _ ≤ (P.ebits i : ℝ) * P.resource.accuracy + P.epsilon :=
      add_le_add (P.actual_ideal_purifiedDistance_le i) (P.ideal_purifiedDistance_le i)
    _ = P.epsilon + P.resource.accuracy * (P.ebits i : ℝ) := by ring

end CoherentEmbezzlingProtocol

namespace CoherentEmbezzlingProtocol

variable {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
variable {ι : Type u₇} {a : Type u₁} {a' : Type u₂} {r : Type u₃}
variable {ao : Type u₄} {m : Type u₅} {bo : Type u₆}
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a]
variable [Fintype a'] [DecidableEq a'] [Fintype r] [DecidableEq r]
variable [Fintype ao] [DecidableEq ao] [Fintype m] [DecidableEq m]
variable [Fintype bo] [DecidableEq bo]
variable (P : CoherentEmbezzlingProtocol ea eb pa pb ι a a' r ao m bo)

/-- Coherent initial data: one resource and one branch source share a single
flag factor. -/
def initialFlaggedVector :
    PureVector (Prod (Prod (Prod ea eb) (Prod (Prod a a') r)) ι) :=
  PureVector.flaggedSuperposition P.weights P.weightNormalizer P.weights_nonneg
    P.weights_sum P.weightNormalizer_pos (fun i => P.resource.state.prod (P.sourceBranch i))

/-- Actual controlled extraction, with the common source carried by an
identity isometry in each branch. -/
def controlledExtraction :
    ReferenceIsometry (Prod (Prod (Prod ea eb) (Prod (Prod a a') r)) ι)
      (Prod (Prod (Prod (Prod ea (Fin (2 ^ P.E))) (Prod eb (Fin (2 ^ P.E))))
        (Prod (Prod a a') r)) ι) :=
  ReferenceIsometry.controlled fun i =>
    P.resource.extractionWithSource (P.ebits_le_E i) (Prod (Prod a a') r)

/-- The controlled local Alice/message/Bob circuit following extraction. -/
def controlledBranchCircuit :
    ReferenceIsometry
      (Prod (Prod (Prod (Prod ea (Fin (2 ^ P.E))) (Prod eb (Fin (2 ^ P.E))))
        (Prod (Prod a a') r)) ι)
      (Prod (Prod (Prod (Prod ao bo) r) (Prod ea eb)) ι) :=
  ReferenceIsometry.controlled fun i =>
    embezzlingBranchCircuitIsometry (P.aliceBranch i) (P.bobBranch i)

/-- The actual full flagged vector is obtained by the composed physical
circuit, rather than being postulated as a superposition of output states. -/
def actualFullFlaggedVector :
    PureVector (Prod (Prod (Prod (Prod ao bo) r) (Prod ea eb)) ι) := by
  letI : DecidableEq (Prod (Prod (Prod (Prod ea (Fin (2 ^ P.E)))
      (Prod eb (Fin (2 ^ P.E)))) (Prod (Prod a a') r)) ι) :=
    fun x y => instDecidableEqProd x y
  let extracted :
      PureVector (Prod (Prod (Prod (Prod ea (Fin (2 ^ P.E)))
        (Prod eb (Fin (2 ^ P.E)))) (Prod (Prod a a') r)) ι) :=
    P.controlledExtraction.applyToPureVector P.initialFlaggedVector
  exact P.controlledBranchCircuit.applyToPureVector extracted

/-- The physical circuit computes the flagged superposition of the actual
branch outputs, with all branches retained. -/
theorem actualFullFlaggedVector_eq_flaggedSuperposition :
    P.actualFullFlaggedVector =
      PureVector.flaggedSuperposition P.weights P.weightNormalizer P.weights_nonneg
        P.weights_sum P.weightNormalizer_pos P.actualBranchOutput := by
  rw [actualFullFlaggedVector, controlledBranchCircuit, controlledExtraction,
    initialFlaggedVector, PureVector.controlled_applyToPureVector_flaggedSuperposition,
    PureVector.controlled_applyToPureVector_flaggedSuperposition]
  apply PureVector.amp_ext
  rintro ⟨z, i⟩
  simp only [PureVector.flaggedSuperposition_amp]
  rw [P.resource.extractionWithSource_apply (P.ebits_le_E i) (P.sourceBranch i)]
  rfl

/-- The full target is the coherent superposition of the supplied ideal branch
targets, each accompanied by the unchanged resource. -/
def targetFullFlaggedVector :
    PureVector (Prod (Prod (Prod (Prod ao bo) r) (Prod ea eb)) ι) :=
  PureVector.flaggedSuperposition P.weights P.weightNormalizer P.weights_nonneg
    P.weights_sum P.weightNormalizer_pos P.targetBranchOutput

/-- The WP1 overlap phase for one actual/target branch pair. -/
def branchPhase (i : ι) : ℂ :=
  PureVector.overlapPhase ((P.actualBranchOutput i).overlap (P.targetBranchOutput i))

/-- The branch correction phase has modulus one. -/
theorem branchPhase_mul_star (i : ι) :
    P.branchPhase i * star (P.branchPhase i) = 1 := by
  exact PureVector.overlapPhase_mul_star _

/-- A proved branch-dependent scalar phase layer on the collected output.
This form avoids any measurement or classical branch duplication; it does not
assert a separate flag-communication circuit. -/
def phaseCorrection :
    ReferenceIsometry
      (Prod (Prod (Prod (Prod ao bo) r) (Prod ea eb)) ι)
      (Prod (Prod (Prod (Prod ao bo) r) (Prod ea eb)) ι) :=
  ReferenceIsometry.controlled fun i =>
    ReferenceIsometry.phaseScale (P.branchPhase i) (P.branchPhase_mul_star i)
      (ReferenceIsometry.idIso (Prod (Prod (Prod ao bo) r) (Prod ea eb)))

/-- The actual circuit followed by its coherent phase-correction layer. -/
def phaseCorrectedFullFlaggedVector :
    PureVector (Prod (Prod (Prod (Prod ao bo) r) (Prod ea eb)) ι) :=
  P.phaseCorrection.applyToPureVector P.actualFullFlaggedVector

/-- The corrected circuit realizes precisely WP1's left phase alignment on
every actual branch. -/
theorem phaseCorrectedFullFlaggedVector_eq_flaggedSuperposition :
    P.phaseCorrectedFullFlaggedVector =
      PureVector.flaggedSuperposition P.weights P.weightNormalizer P.weights_nonneg
        P.weights_sum P.weightNormalizer_pos
        (fun i => PureVector.phaseAlign (P.actualBranchOutput i) (P.targetBranchOutput i)) := by
  rw [phaseCorrectedFullFlaggedVector, phaseCorrection,
    actualFullFlaggedVector_eq_flaggedSuperposition,
    PureVector.controlled_applyToPureVector_flaggedSuperposition]
  apply PureVector.amp_ext
  rintro ⟨z, i⟩
  simp only [PureVector.flaggedSuperposition_amp,
    ReferenceIsometry.phaseScale_applyToPureVector_amp,
    ReferenceIsometry.applyToPureVector_idIso, PureVector.phaseAlign_amp]
  rfl

/-- The whole-superposition coherent embezzling estimate.  The common radius
uses the computed maximum ebit count and includes zero-ebit and zero-weight
branches without separate cases. -/
theorem flagged_purifiedDistance_le_delta :
    P.phaseCorrectedFullFlaggedVector.state.toSubnormalized.purifiedDistance
      P.targetFullFlaggedVector.state.toSubnormalized ≤
        P.epsilon + P.resource.accuracy * (P.maxEbits : ℝ) := by
  rw [phaseCorrectedFullFlaggedVector_eq_flaggedSuperposition,
    targetFullFlaggedVector]
  apply PureVector.flaggedSuperposition_toSub_purifiedDistance_le_add_mul
    P.weights P.weightNormalizer P.weights_nonneg P.weights_sum P.weightNormalizer_pos
    P.actualBranchOutput P.targetBranchOutput P.epsilon P.resource.accuracy
      (P.maxEbits : ℝ) (fun i => (P.ebits i : ℝ)) P.resource.accuracy_pos.le
  · exact add_nonneg P.epsilon_nonneg
      (mul_nonneg P.resource.accuracy_pos.le (Nat.cast_nonneg _))
  · intro i
    exact_mod_cast P.ebits_le_maxEbits i
  · exact P.actual_target_purifiedDistance_le

end CoherentEmbezzlingProtocol

/-- The stacked matrix of a finite family of square matrices, with the family
index stored in the second output factor. -/
def spectralBranchMatrix {a : Type u} {ι : Type v} (P : ι → CMatrix a) :
    Matrix (Prod a ι) a ℂ :=
  fun xi y => P xi.2 xi.1 y

@[simp]
theorem spectralBranchMatrix_apply {a : Type u} {ι : Type v}
    (P : ι → CMatrix a) (x : a) (i : ι) (y : a) :
    spectralBranchMatrix P (x, i) y = P i x y :=
  rfl

/-- The coherent branch isometry associated with a complete family of
Hermitian idempotents.  Its entry at output `(x, i)` and input `y` is
`P i x y`.  Pairwise orthogonality is not an additional premise: the Gram
matrix only uses Hermitianess, idempotence, and completeness on `a`. -/
def spectralBranchIsometry {a : Type u} {ι : Type v}
    [Fintype a] [DecidableEq a] [Fintype ι] [DecidableEq ι]
    (P : ι → CMatrix a) (hP : ∀ i, (P i).IsHermitian)
    (hP2 : ∀ i, P i * P i = P i) (hsum : ∑ i, P i = 1) :
    ReferenceIsometry a (Prod a ι) where
  matrix := spectralBranchMatrix P
  isometry := by
    classical
    ext y z
    have hstar (i : ι) (x : a) : star (P i x y) = P i y x := by
      have h := congrFun (congrFun (hP i) y) x
      simpa [Matrix.conjTranspose_apply] using h
    calc
      (Matrix.conjTranspose (spectralBranchMatrix P) * spectralBranchMatrix P) y z
          = ∑ i : ι, ∑ x : a, P i y x * P i x z := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
            simp [spectralBranchMatrix, Matrix.conjTranspose_apply, hstar]
      _ = ∑ i : ι, (P i * P i) y z := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.mul_apply]
      _ = (∑ i : ι, P i) y z := by
            simp [hP2, Matrix.sum_apply]
      _ = (1 : CMatrix a) y z := by rw [hsum]

@[simp]
theorem spectralBranchIsometry_matrix_apply {a : Type u} {ι : Type v}
    [Fintype a] [DecidableEq a] [Fintype ι] [DecidableEq ι]
    (P : ι → CMatrix a) (hP : ∀ i, (P i).IsHermitian)
    (hP2 : ∀ i, P i * P i = P i) (hsum : ∑ i, P i = 1)
    (x : a) (i : ι) (y : a) :
    (spectralBranchIsometry P hP hP2 hsum).matrix (x, i) y = P i x y :=
  rfl

/-- The stacked branch matrix is an isometry precisely because the Hermitian
idempotents sum to the identity on the declared input domain. -/
theorem spectralBranchIsometry_isometry {a : Type u} {ι : Type v}
    [Fintype a] [DecidableEq a] [Fintype ι] [DecidableEq ι]
    (P : ι → CMatrix a) (hP : ∀ i, (P i).IsHermitian)
    (hP2 : ∀ i, P i * P i = P i) (hsum : ∑ i, P i = 1) :
    Matrix.conjTranspose (spectralBranchIsometry P hP hP2 hsum).matrix *
      (spectralBranchIsometry P hP hP2 hsum).matrix = 1 :=
  (spectralBranchIsometry P hP hP2 hsum).isometry

/-- Amplitude formula for the coherent branch isometry with a spectator. -/
theorem spectralBranchIsometry_applyPureVector_amp {a : Type u} {ι : Type v}
    {s : Type w} [Fintype a] [DecidableEq a] [Fintype ι] [DecidableEq ι]
    [Fintype s] [DecidableEq s]
    (P : ι → CMatrix a) (hP : ∀ i, (P i).IsHermitian)
    (hP2 : ∀ i, P i * P i = P i) (hsum : ∑ i, P i = 1)
    (Ψ : PureVector (Prod a s)) (x : a) (i : ι) (z : s) :
    ((spectralBranchIsometry P hP hP2 hsum).applyPureVector Ψ).amp ((x, i), z) =
      ∑ y : a, P i x y * Ψ.amp (y, z) := by
  change (∑ y : a, P i x y * Ψ.amp (y, z)) = _
  rfl

/-- The adjoint is an exact left inverse after sandwiching any input matrix by
the spectral branch isometry. -/
theorem spectralBranchIsometry_leftInverse_on_image {a : Type u} {ι : Type v}
    [Fintype a] [DecidableEq a] [Fintype ι] [DecidableEq ι]
    (P : ι → CMatrix a) (hP : ∀ i, (P i).IsHermitian)
    (hP2 : ∀ i, P i * P i = P i) (hsum : ∑ i, P i = 1) (X : CMatrix a) :
    let W := spectralBranchIsometry P hP hP2 hsum
    Matrix.conjTranspose W.matrix * (W.matrix * X * Matrix.conjTranspose W.matrix) *
      W.matrix = X := by
  let W := spectralBranchIsometry P hP hP2 hsum
  change Matrix.conjTranspose W.matrix * (W.matrix * X * Matrix.conjTranspose W.matrix) *
    W.matrix = X
  simp only [Matrix.mul_assoc]
  rw [W.isometry, Matrix.mul_one, ← Matrix.mul_assoc, W.isometry, Matrix.one_mul]

/-- The co-isometry channel exactly decodes the spectral branch image, also in
the presence of a spectator matrix register. -/
theorem spectralBranchIsometry_coIsometry_prod_id_applyMatrix
    {a : Type u} {ι : Type v} {s : Type w}
    [Fintype a] [DecidableEq a] [Fintype ι] [DecidableEq ι]
    [Fintype s] [DecidableEq s]
    (P : ι → CMatrix a) (hP : ∀ i, (P i).IsHermitian)
    (hP2 : ∀ i, P i * P i = P i) (hsum : ∑ i, P i = 1)
    (y₀ : a) (X : CMatrix (Prod a s)) :
    let W := spectralBranchIsometry P hP hP2 hsum
    MatrixMap.kron (Channel.coIsometry W y₀).map (Channel.idChannel s).map
      (W.applyMatrix X) = X := by
  exact Channel.coIsometry_prod_id_applyMatrix
    (spectralBranchIsometry P hP hP2 hsum) y₀ X

/-- Decoding a spectral-branch pure state with the co-isometry channel and an
identity spectator channel returns the original pure state exactly. -/
theorem spectralBranchIsometry_coIsometry_prod_id_applyState
    {a : Type u} {ι : Type v} {s : Type w}
    [Fintype a] [DecidableEq a] [Fintype ι] [DecidableEq ι]
    [Fintype s] [DecidableEq s]
    (P : ι → CMatrix a) (hP : ∀ i, (P i).IsHermitian)
    (hP2 : ∀ i, P i * P i = P i) (hsum : ∑ i, P i = 1)
    (y₀ : a) (Ψ : PureVector (Prod a s)) :
    let W := spectralBranchIsometry P hP hP2 hsum
    ((Channel.coIsometry W y₀).prod (Channel.idChannel s)).applyState
      (W.applyPureVector Ψ).state = Ψ.state := by
  let W := spectralBranchIsometry P hP hP2 hsum
  apply State.ext
  change MatrixMap.kron (Channel.coIsometry W y₀).map (Channel.idChannel s).map
    (rankOneMatrix (W.applyAmp Ψ.amp)) = rankOneMatrix Ψ.amp
  rw [W.rankOne_applyAmp, Channel.coIsometry_prod_id_applyMatrix]

/-- Hermitian idempotents are positive semidefinite. -/
theorem spectralProjector_posSemidef {a : Type u} {ι : Type v}
    [Fintype a] [DecidableEq a] [Fintype ι]
    (P : ι → CMatrix a) (hP : ∀ i, (P i).IsHermitian)
    (hP2 : ∀ i, P i * P i = P i) (i : ι) : (P i).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (P i)
  rw [hP i, hP2 i] at h
  exact h

/-- A complete family of Hermitian idempotents is pairwise orthogonal.  The
proof takes the trace of the positive off-diagonal sandwich terms; no separate
orthogonality hypothesis is needed. -/
theorem spectralProjector_mul_eq_zero {a : Type u} {ι : Type v}
    [Fintype a] [DecidableEq a] [Fintype ι] [DecidableEq ι]
    (P : ι → CMatrix a) (hP : ∀ i, (P i).IsHermitian)
    (hP2 : ∀ i, P i * P i = P i) (hsum : ∑ i, P i = 1)
    {i j : ι} (hij : i ≠ j) : P i * P j = 0 := by
  classical
  let Q : ι → CMatrix a := fun k => P i * P k * P i
  have hQpos (k : ι) : (Q k).PosSemidef := by
    have h := (spectralProjector_posSemidef P hP hP2 k).mul_mul_conjTranspose_same (P i)
    have hPi : Matrix.conjTranspose (P i) = P i := hP i
    change (P i * P k * P i).PosSemidef
    simpa only [hPi] using h
  have hQii : Q i = P i := by
    simp only [Q, hP2 i]
  have hQsum : ∑ k, Q k = P i := by
    calc
      ∑ k, Q k = ∑ k, P i * (P k * P i) := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [Q, Matrix.mul_assoc]
      _ = P i * (∑ k, P k * P i) := by rw [Matrix.mul_sum]
      _ = P i * ((∑ k, P k) * P i) := by rw [Matrix.sum_mul]
      _ = P i := by simp [hsum, hP2 i]
  have hErase : (Finset.univ.erase i).sum Q = 0 := by
    have hdecomp := Finset.sum_erase_add Finset.univ Q (Finset.mem_univ i)
    rw [hQsum, hQii] at hdecomp
    apply add_right_cancel (b := P i)
    simpa using hdecomp
  have htraceErase : (Finset.univ.erase i).sum (fun k => (Q k).trace.re) = 0 := by
    have ht := congrArg (fun M : CMatrix a => M.trace.re) hErase
    simpa [Matrix.trace_sum] using ht
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have hjle : (Q j).trace.re ≤ (Finset.univ.erase i).sum (fun k => (Q k).trace.re) :=
    Finset.single_le_sum (fun k _ => (hQpos k).trace_nonneg.1) hjmem
  rw [htraceErase] at hjle
  have hjre : (Q j).trace.re = 0 := le_antisymm hjle (hQpos j).trace_nonneg.1
  have hjim : (Q j).trace.im = 0 := (hQpos j).trace_nonneg.2.symm
  have hjtrace : (Q j).trace = 0 := Complex.ext hjre hjim
  have hQjzero : Q j = 0 := (Matrix.PosSemidef.trace_eq_zero_iff (hQpos j)).mp hjtrace
  have hXX : (P i * P j) * Matrix.conjTranspose (P i * P j) = 0 := by
    rw [Matrix.conjTranspose_mul, hP i, hP j]
    calc
      P i * P j * (P j * P i) = (P i * (P j * P j)) * P i := by noncomm_ring
      _ = Q j := by rw [hP2 j]
      _ = 0 := hQjzero
  exact Matrix.self_mul_conjTranspose_eq_zero.mp hXX

namespace ReferenceIsometry

variable {a : Type u} {b : Type v} {s : Type w} [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b] [Fintype s] [DecidableEq s]

/-- An explicit amplitude preimage of a normalized vector under an isometry is
itself normalized.  This holds for arbitrary input amplitudes, so it can be
used before a `PureVector` wrapper has been constructed. -/
def pureVectorPreimage (V : ReferenceIsometry a b) (v : Prod a s → ℂ)
    (Φ : PureVector (Prod b s)) (h : V.applyAmp v = Φ.amp) : PureVector (Prod a s) where
  amp := v
  trace_rankOne_eq_one := by
    have ht := Φ.trace_rankOne_eq_one
    rw [← h, V.rankOne_applyAmp, V.trace_applyMatrix] at ht
    exact ht

@[simp]
theorem pureVectorPreimage_amp (V : ReferenceIsometry a b) (v : Prod a s → ℂ)
    (Φ : PureVector (Prod b s)) (h : V.applyAmp v = Φ.amp) (x : Prod a s) :
    (V.pureVectorPreimage v Φ h).amp x = v x := rfl

end ReferenceIsometry

/-- Wire equivalence placing Bob's output first while preserving Alice, the
purifying reference, and the embezzling catalyst as spectators. -/
def coherentBranchLayoutEquiv
    (ea : Type u) (eb : Type v) (r : Type u₃) (ao : Type u₄) (bo : Type u₆) :
    Prod (Prod (Prod ao bo) r) (Prod ea eb) ≃
      Prod bo (Prod (Prod ao r) (Prod ea eb)) where
  toFun z := (z.1.1.2, ((z.1.1.1, z.1.2), z.2))
  invFun z := (((z.2.1.1, z.1), z.2.1.2), z.2.2)
  left_inv _z := rfl
  right_inv _z := rfl

/-- Wire equivalence exposing the coherent flag beside Bob's output, with all
other systems retained in their original order as spectators. -/
def coherentFlagLayoutEquiv
    (ea : Type u) (eb : Type v) (r : Type u₃) (ao : Type u₄) (bo : Type u₆)
    (ι : Type u₇) :
    Prod (Prod (Prod (Prod ao bo) r) (Prod ea eb)) ι ≃
      Prod (Prod bo ι) (Prod (Prod ao r) (Prod ea eb)) where
  toFun z := ((z.1.1.1.2, z.2), ((z.1.1.1.1, z.1.1.2), z.1.2))
  invFun z := ((((z.2.1.1, z.1.1), z.2.1.2), z.2.2), z.1.2)
  left_inv _z := rfl
  right_inv _z := rfl

/-- Output wire equivalence restoring the conventional `ABR` order after the
spectral flag has been coherently decoded. -/
def coherentOutputLayoutEquiv (r : Type u₃) (ao : Type u₄) (bo : Type u₆) :
    Prod bo (Prod ao r) ≃ Prod (Prod ao bo) r where
  toFun z := ((z.2.1, z.1), z.2.2)
  invFun z := (z.1.2, (z.1.1, z.2))
  left_inv _z := rfl
  right_inv _z := rfl

/-- Move the embezzling catalyst to the last tensor factor without discarding
Alice, Bob, or the purifying reference. -/
def coherentCatalystLayoutEquiv
    (ea : Type u) (eb : Type v) (r : Type u₃) (ao : Type u₄) (bo : Type u₆) :
    Prod bo (Prod (Prod ao r) (Prod ea eb)) ≃
      Prod (Prod bo (Prod ao r)) (Prod ea eb) where
  toFun z := ((z.1, z.2.1), z.2.2)
  invFun z := (z.1.1, (z.1.2, z.2))
  left_inv _z := rfl
  right_inv _z := rfl

/-- Input-only spectral data authorizing coherent flag removal.  The support
condition says that each supplied ideal target branch lies in its corresponding
spectral range.  It does not assume exact decoding, an output approximation,
or any distance bound. -/
structure CoherentEmbezzlingDecode
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
    {ι : Type u₇} {a : Type u₁} {a' : Type u₂} {r : Type u₃}
    {ao : Type u₄} {m : Type u₅} {bo : Type u₆}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a]
    [Fintype a'] [DecidableEq a'] [Fintype r] [DecidableEq r]
    [Fintype ao] [DecidableEq ao] [Fintype m] [DecidableEq m]
    [Fintype bo] [DecidableEq bo]
    (P : CoherentEmbezzlingProtocol ea eb pa pb ι a a' r ao m bo) where
  projector : ι → CMatrix bo
  hermitian : ∀ i, (projector i).IsHermitian
  idempotent : ∀ i, projector i * projector i = projector i
  complete : ∑ i, projector i = 1
  fallback : bo
  target_support : ∀ i (b : bo) (z : Prod (Prod ao r) (Prod ea eb)),
    (∑ y : bo, projector i b y *
      ((P.targetBranchOutput i).reindex
        (coherentBranchLayoutEquiv ea eb r ao bo)).amp (y, z)) =
      ((P.targetBranchOutput i).reindex
        (coherentBranchLayoutEquiv ea eb r ao bo)).amp (b, z)

namespace CoherentEmbezzlingProtocol

variable {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
variable {ι : Type u₇} {a : Type u₁} {a' : Type u₂} {r : Type u₃}
variable {ao : Type u₄} {m : Type u₅} {bo : Type u₆}
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a]
variable [Fintype a'] [DecidableEq a'] [Fintype r] [DecidableEq r]
variable [Fintype ao] [DecidableEq ao] [Fintype m] [DecidableEq m]
variable [Fintype bo] [DecidableEq bo]
variable (P : CoherentEmbezzlingProtocol ea eb pa pb ι a a' r ao m bo)

/-- A target branch in the Bob-first layout used by the spectral decoder. -/
def decodeBranchTarget (i : ι) :
    PureVector (Prod bo (Prod (Prod ao r) (Prod ea eb))) :=
  (P.targetBranchOutput i).reindex (coherentBranchLayoutEquiv ea eb r ao bo)

/-- The stacked isometry determined by the declared spectral family. -/
def decodeIsometry (D : CoherentEmbezzlingDecode P) : ReferenceIsometry bo (Prod bo ι) :=
  spectralBranchIsometry D.projector D.hermitian D.idempotent D.complete

/-- Orthogonal spectral ranges act trivially on a different branch's supported
amplitudes. -/
theorem decodeProjector_apply_eq_zero (D : CoherentEmbezzlingDecode P)
    {i j : ι} (hji : j ≠ i) (ψ : bo → ℂ)
    (hsupp : ∀ b, (∑ y, D.projector i b y * ψ y) = ψ b) (b : bo) :
    (∑ y, D.projector j b y * ψ y) = 0 := by
  calc
    (∑ y, D.projector j b y * ψ y) =
        ∑ y, D.projector j b y * (∑ x, D.projector i y x * ψ x) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [hsupp]
    _ = ∑ x, (∑ y, D.projector j b y * D.projector i y x) * ψ x := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = ∑ x, (D.projector j * D.projector i) b x * ψ x := by rfl
    _ = 0 := by
      rw [spectralProjector_mul_eq_zero D.projector D.hermitian D.idempotent D.complete hji]
      simp

/-- Different declared target branches have orthogonal spectral ranges. -/
theorem decodeProjector_apply_branch_eq_zero (D : CoherentEmbezzlingDecode P)
    {i j : ι} (hji : j ≠ i) (b : bo) (z : Prod (Prod ao r) (Prod ea eb)) :
    (∑ y, D.projector j b y * (P.decodeBranchTarget i).amp (y, z)) = 0 := by
  exact P.decodeProjector_apply_eq_zero D hji _ (fun y => D.target_support i y z) b

/-- The full flagged target in the spectral decoder's wire layout. -/
def targetFlaggedLayout :
    PureVector (Prod (Prod bo ι) (Prod (Prod ao r) (Prod ea eb))) :=
  P.targetFullFlaggedVector.reindex (coherentFlagLayoutEquiv ea eb r ao bo ι)

/-- Source-shaped coherent amplitudes before the spectral flag is attached.
The sum is over every branch and is normalized by the common `Υ`, not by an
individual branch weight. -/
def unflaggedTargetAmp (z : Prod bo (Prod (Prod ao r) (Prod ea eb))) : ℂ :=
  ∑ i, ((Real.sqrt (P.weights i / P.weightNormalizer) : ℝ) : ℂ) *
    (P.decodeBranchTarget i).amp z

/-- The declared spectral support is exactly the condition that the coherent
unflagged amplitudes map to the full flagged target. -/
theorem decodeIsometry_applyAmp_unflaggedTargetAmp (D : CoherentEmbezzlingDecode P) :
    (P.decodeIsometry D).applyAmp P.unflaggedTargetAmp = P.targetFlaggedLayout.amp := by
  funext z
  rcases z with ⟨⟨b, j⟩, z⟩
  change (∑ y : bo, D.projector j b y *
      ∑ i, ((Real.sqrt (P.weights i / P.weightNormalizer) : ℝ) : ℂ) *
        (P.decodeBranchTarget i).amp (y, z)) =
    ((Real.sqrt (P.weights j / P.weightNormalizer) : ℝ) : ℂ) *
      (P.decodeBranchTarget j).amp (b, z)
  calc
    (∑ y : bo, D.projector j b y *
        ∑ i, ((Real.sqrt (P.weights i / P.weightNormalizer) : ℝ) : ℂ) *
          (P.decodeBranchTarget i).amp (y, z)) =
      ∑ y : bo, ∑ i, ((Real.sqrt (P.weights i / P.weightNormalizer) : ℝ) : ℂ) *
        (D.projector j b y * (P.decodeBranchTarget i).amp (y, z)) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = ∑ i, ∑ y : bo, ((Real.sqrt (P.weights i / P.weightNormalizer) : ℝ) : ℂ) *
        (D.projector j b y * (P.decodeBranchTarget i).amp (y, z)) := Finset.sum_comm
    _ = ∑ i, ((Real.sqrt (P.weights i / P.weightNormalizer) : ℝ) : ℂ) *
        (∑ y : bo, D.projector j b y * (P.decodeBranchTarget i).amp (y, z)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
    _ = ((Real.sqrt (P.weights j / P.weightNormalizer) : ℝ) : ℂ) *
        (P.decodeBranchTarget j).amp (b, z) := by
          rw [Finset.sum_eq_single j]
          · exact congrArg (((Real.sqrt (P.weights j / P.weightNormalizer) : ℝ) : ℂ) * ·)
              (D.target_support j b z)
          · intro i _ hij
            rw [P.decodeProjector_apply_branch_eq_zero D (Ne.symm hij), mul_zero]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ j))

/-- The normalized coherent source target.  Normalization is proved from its
explicit image under the spectral isometry, rather than postulated. -/
def unflaggedTargetVector (D : CoherentEmbezzlingDecode P) :
    PureVector (Prod bo (Prod (Prod ao r) (Prod ea eb))) :=
  (P.decodeIsometry D).pureVectorPreimage P.unflaggedTargetAmp P.targetFlaggedLayout
    (P.decodeIsometry_applyAmp_unflaggedTargetAmp D)

@[simp]
theorem unflaggedTargetVector_amp (D : CoherentEmbezzlingDecode P)
    (z : Prod bo (Prod (Prod ao r) (Prod ea eb))) :
    (P.unflaggedTargetVector D).amp z = P.unflaggedTargetAmp z := rfl

/-- Attaching the spectral flag to the source target gives exactly the target
of the coherent controlled circuit. -/
theorem decodeIsometry_applyPureVector_unflaggedTargetVector
    (D : CoherentEmbezzlingDecode P) :
    (P.decodeIsometry D).applyPureVector (P.unflaggedTargetVector D) =
      P.targetFlaggedLayout := by
  apply PureVector.amp_ext
  intro z
  exact congrFun (P.decodeIsometry_applyAmp_unflaggedTargetAmp D) z

/-- The CPTP inverse-on-image decoder.  Its fallback affects only off-range
actual states; the ideal target is decoded by the adjoint on the proved range. -/
def decodeChannel (D : CoherentEmbezzlingDecode P) :
    Channel (Prod (Prod bo ι) (Prod (Prod ao r) (Prod ea eb)))
      (Prod bo (Prod (Prod ao r) (Prod ea eb))) :=
  (Channel.coIsometry (P.decodeIsometry D) D.fallback).prod
    (Channel.idChannel (Prod (Prod ao r) (Prod ea eb)))

/-- Actual output immediately after coherent flag decoding and before any
register is discarded. -/
def decodedActualLayout (D : CoherentEmbezzlingDecode P) :
    State (Prod bo (Prod (Prod ao r) (Prod ea eb))) :=
  (P.decodeChannel D).applyState
    (P.phaseCorrectedFullFlaggedVector.reindex
      (coherentFlagLayoutEquiv ea eb r ao bo ι)).state

/-- Ideal target immediately after coherent flag decoding and before any
register is discarded. -/
def decodedTargetLayout (D : CoherentEmbezzlingDecode P) :
    State (Prod bo (Prod (Prod ao r) (Prod ea eb))) :=
  (P.decodeChannel D).applyState P.targetFlaggedLayout.state

/-- Exact ideal recovery with Alice, the purifying reference, and the catalyst
all present as spectators. -/
theorem decodedTargetLayout_eq_unflaggedTargetVector (D : CoherentEmbezzlingDecode P) :
    P.decodedTargetLayout D = (P.unflaggedTargetVector D).state := by
  unfold decodedTargetLayout decodeChannel
  rw [← P.decodeIsometry_applyPureVector_unflaggedTargetVector D]
  exact spectralBranchIsometry_coIsometry_prod_id_applyState D.projector D.hermitian
    D.idempotent D.complete D.fallback (P.unflaggedTargetVector D)

/-- Decoded actual state with the catalyst isolated as the final factor. -/
def decodedActualCatalystLayout (D : CoherentEmbezzlingDecode P) :
    State (Prod (Prod bo (Prod ao r)) (Prod ea eb)) :=
  (P.decodedActualLayout D).reindex (coherentCatalystLayoutEquiv ea eb r ao bo)

/-- Decoded target with the catalyst isolated as the final factor. -/
def decodedTargetCatalystLayout (D : CoherentEmbezzlingDecode P) :
    State (Prod (Prod bo (Prod ao r)) (Prod ea eb)) :=
  (P.decodedTargetLayout D).reindex (coherentCatalystLayoutEquiv ea eb r ao bo)

/-- Actual output after discarding only the authorized embezzling catalyst. -/
def actualOutputLayout (D : CoherentEmbezzlingDecode P) :
    SubnormalizedState (Prod bo (Prod ao r)) :=
  (P.decodedActualCatalystLayout D).toSubnormalized.applyTraceNonincreasingCP
    (MatrixMap.partialTraceB (Prod bo (Prod ao r)) (Prod ea eb))
    MatrixMap.partialTraceB_traceNonincreasingCP

/-- Ideal target after discarding only the authorized embezzling catalyst. -/
def targetOutputLayout (D : CoherentEmbezzlingDecode P) :
    SubnormalizedState (Prod bo (Prod ao r)) :=
  (P.decodedTargetCatalystLayout D).toSubnormalized.applyTraceNonincreasingCP
    (MatrixMap.partialTraceB (Prod bo (Prod ao r)) (Prod ea eb))
    MatrixMap.partialTraceB_traceNonincreasingCP

/-- Computed final output on the conventional `ABR` wires. -/
def outputState (D : CoherentEmbezzlingDecode P) :
    SubnormalizedState (Prod (Prod ao bo) r) :=
  (P.actualOutputLayout D).applyTraceNonincreasingCP
    (Channel.reindex (coherentOutputLayoutEquiv r ao bo)).map
    (Channel.reindex (coherentOutputLayoutEquiv r ao bo)).traceNonincreasingCP_map

/-- Computed ideal target on the conventional `ABR` wires. -/
def targetState (D : CoherentEmbezzlingDecode P) :
    SubnormalizedState (Prod (Prod ao bo) r) :=
  (P.targetOutputLayout D).applyTraceNonincreasingCP
    (Channel.reindex (coherentOutputLayoutEquiv r ao bo)).map
    (Channel.reindex (coherentOutputLayoutEquiv r ao bo)).traceNonincreasingCP_map

/-- The physical coherent circuit, exact flag decoding, and disposal of only
`ea × eb` preserve the whole-superposition error estimate. -/
theorem output_purifiedDistance_le (D : CoherentEmbezzlingDecode P) :
    (P.outputState D).purifiedDistance (P.targetState D) ≤
      P.epsilon + P.resource.accuracy * (P.maxEbits : ℝ) := by
  have hout := SubnormalizedState.purifiedDistance_mono_traceNonincreasingCP
    (P.actualOutputLayout D) (P.targetOutputLayout D)
    (Channel.reindex (coherentOutputLayoutEquiv r ao bo)).map
    (Channel.reindex (coherentOutputLayoutEquiv r ao bo)).traceNonincreasingCP_map
  have htrace := SubnormalizedState.purifiedDistance_mono_traceNonincreasingCP
    (P.decodedActualCatalystLayout D).toSubnormalized
    (P.decodedTargetCatalystLayout D).toSubnormalized
    (MatrixMap.partialTraceB (Prod bo (Prod ao r)) (Prod ea eb))
    MatrixMap.partialTraceB_traceNonincreasingCP
  have hcatalyst := SubnormalizedState.purifiedDistance_mono_traceNonincreasingCP
    (P.decodedActualLayout D).toSubnormalized (P.decodedTargetLayout D).toSubnormalized
    (Channel.reindex (coherentCatalystLayoutEquiv ea eb r ao bo)).map
    (Channel.reindex (coherentCatalystLayoutEquiv ea eb r ao bo)).traceNonincreasingCP_map
  rw [← State.toSubnormalized_reindex_eq, ← State.toSubnormalized_reindex_eq] at hcatalyst
  have hdecode := SubnormalizedState.purifiedDistance_mono_traceNonincreasingCP
    (P.phaseCorrectedFullFlaggedVector.reindex
      (coherentFlagLayoutEquiv ea eb r ao bo ι)).state.toSubnormalized
    P.targetFlaggedLayout.state.toSubnormalized
    (P.decodeChannel D).map (P.decodeChannel D).traceNonincreasingCP_map
  change (P.decodedActualLayout D).toSubnormalized.purifiedDistance
    (P.decodedTargetLayout D).toSubnormalized ≤ _ at hdecode
  unfold targetFlaggedLayout at hdecode
  rw [PureVector.toSub_purifiedDistance_reindex] at hdecode
  calc
    (P.outputState D).purifiedDistance (P.targetState D) ≤
        (P.actualOutputLayout D).purifiedDistance (P.targetOutputLayout D) := hout
    _ ≤ (P.decodedActualCatalystLayout D).toSubnormalized.purifiedDistance
        (P.decodedTargetCatalystLayout D).toSubnormalized := htrace
    _ ≤ (P.decodedActualLayout D).toSubnormalized.purifiedDistance
        (P.decodedTargetLayout D).toSubnormalized := hcatalyst
    _ ≤ P.phaseCorrectedFullFlaggedVector.state.toSubnormalized.purifiedDistance
        P.targetFullFlaggedVector.state.toSubnormalized := hdecode
    _ ≤ P.epsilon + P.resource.accuracy * (P.maxEbits : ℝ) :=
      P.flagged_purifiedDistance_le_delta

/-- Registered coherent variable-entanglement extraction bound, with an
explicit upper accuracy budget `δ` supplied independently of the resource. -/
theorem output_purifiedDistance_le_delta (D : CoherentEmbezzlingDecode P)
    {δ : ℝ} (hδ : 0 ≤ δ) (haccuracy : P.resource.accuracy ≤ δ) :
    (P.outputState D).purifiedDistance (P.targetState D) ≤
      P.epsilon + δ * (P.maxEbits : ℝ) := by
  have hbase := P.output_purifiedDistance_le D
  have hmul := mul_le_mul_of_nonneg_right haccuracy (Nat.cast_nonneg P.maxEbits)
  have hnonneg : 0 ≤ δ * (P.maxEbits : ℝ) := mul_nonneg hδ (Nat.cast_nonneg _)
  nlinarith

/-- The entropy-domain form of coherent variable-entanglement extraction.  The
comparison between the maximum ebit count and `log₂ |A'|` is an explicit
hypothesis, not a hidden communication-cost theorem. -/
theorem output_purifiedDistance_le_log (D : CoherentEmbezzlingDecode P)
    {δ : ℝ} (hδ : 0 ≤ δ) (haccuracy : P.resource.accuracy ≤ δ)
    (hmax : (P.maxEbits : ℝ) ≤ log2 (Fintype.card a' : ℝ)) :
    (P.outputState D).purifiedDistance (P.targetState D) ≤
      P.epsilon + δ * log2 (Fintype.card a' : ℝ) := by
  calc
    (P.outputState D).purifiedDistance (P.targetState D) ≤
        P.epsilon + δ * (P.maxEbits : ℝ) := P.output_purifiedDistance_le_delta D hδ haccuracy
    _ ≤ P.epsilon + δ * log2 (Fintype.card a' : ℝ) :=
      add_le_add (le_refl P.epsilon) (mul_le_mul_of_nonneg_left hmax hδ)

end CoherentEmbezzlingProtocol


end

end QIT
