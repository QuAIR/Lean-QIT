/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Core.Map
public import QIT.Core.Map.QuantumOperation
public import QIT.Core.Pure
public import QIT.Core.State
public import QIT.Information.Entropy.Entropy
public import QIT.Information.Entropy.Log2Lemmas
public import QIT.Measurements.Projective
public import QIT.OneShot.MaxInformation.DataProcessing
public import QIT.Protocols.StateSplitting.SpectralBinning
public import QIT.States.Geometry.PurifiedDistance
public import QIT.States.Purification.Conditioning
public import QIT.States.Schatten
public import QIT.States.Subnormalized
public import QIT.Util.Matrix
public import QIT.Util.Matrix.SpectralProjector

/-!
# Radix-4 spectral binning

A coarser spectral partition than the dyadic one
[BertaChristandlRenner2009Qrst, QRST_v18.tex:414-466]: a retained radix-4 bin
`j` collects eigenvalues in `(4^{-(j+1)}, 4^{-j}]` and the tail collects
eigenvalues at most `4^{-B}`.  For a register of dimension `d` the module
retains `B = ⌈log₂(2d)⌉` bins, so the tail threshold is at most `1/(4d²)`, the
discarded mass is at most `1/(4d)`, every positive retained branch has entropy
spread `H₀ ≤ H_min + 2`, and the retained-label overhead is at most
`log₂ log₂ d + 1`.  Spread two and overhead one are the two summands of an
additive constant four in a one-shot state-splitting communication cost.

The canonical truncation is at purified distance at most `(2√d)⁻¹` from the
source, and a trace-nonincreasing map that is `η`-accurate on the truncated
state is `η + d^{-1/2}`-accurate on the original: both truncation radii are
absorbed by the single term `d^{-1/2}`.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QIT

namespace SpectralBinning

namespace Quaternary

noncomputable section

attribute [local instance] Classical.propDecidable

section Bins
universe u

variable {a : Type u} [Fintype a] [DecidableEq a]

/-! ## Radix-4 bin definitions -/

/-- Number of retained radix-4 bins for a register of dimension `d`. -/
def quaternaryBinCount (d : ℕ) : ℕ := Nat.ceil (log2 (2 * (d : ℝ)))

/-- Upper endpoint `4^{-j}` of bin `j`, written with base-two real powers. -/
def quaternaryBinUpper (j : ℕ) : ℝ := (2 : ℝ) ^ (-(2 * (j : ℝ)))

/-- Lower endpoint `4^{-(j+1)}` of bin `j`. -/
def quaternaryBinLower (j : ℕ) : ℝ := (2 : ℝ) ^ (-(2 * ((j + 1 : ℕ) : ℝ)))

/-- Tail threshold `4^{-B}` for `B` retained bins. -/
def quaternaryThreshold (B : ℕ) : ℝ := (2 : ℝ) ^ (-(2 * (B : ℝ)))

/-- The final radix-4 outcome collecting the discarded eigenvalues. -/
def quaternaryTailOutcome (B : ℕ) : Fin (B + 1) :=
  ⟨B, Nat.lt_succ_self B⟩

/-- The retained radix-4 outcome computed from the eigenvalue magnitude. -/
def quaternaryRetainedOutcome (B : ℕ) (lam : ℝ) : Fin (B + 1) :=
  ⟨min (Nat.floor (-log2 lam) / 2) (B - 1), by
    apply Nat.lt_succ_of_le
    exact (min_le_right _ _).trans (Nat.sub_le B 1)⟩

/-- Assign every real eigenvalue candidate a unique radix-4 outcome. -/
def quaternaryOutcome (B : ℕ) (lam : ℝ) : Fin (B + 1) :=
  if lam ≤ quaternaryThreshold B then
    quaternaryTailOutcome B
  else
    quaternaryRetainedOutcome B lam

/-- Spectral predicates obtained from the computed unique radix-4 outcome. -/
def quaternaryBinPredicate (B : ℕ) (i : Fin (B + 1)) (lam : ℝ) : Prop :=
  i = quaternaryOutcome B lam

/-- Every real candidate has exactly one computed radix-4 outcome. -/
theorem quaternaryBinPredicate_unique (B : ℕ) (lam : ℝ) :
    ∃! i, quaternaryBinPredicate B i lam := by
  refine ⟨quaternaryOutcome B lam, rfl, ?_⟩
  intro i hi
  exact hi

@[simp]
theorem quaternaryOutcome_tail (B : ℕ) {lam : ℝ}
    (h : lam ≤ quaternaryThreshold B) :
    quaternaryOutcome B lam = quaternaryTailOutcome B := by
  simp [quaternaryOutcome, h]

@[simp]
theorem quaternaryOutcome_retained (B : ℕ) {lam : ℝ}
    (h : ¬ lam ≤ quaternaryThreshold B) :
    quaternaryOutcome B lam = quaternaryRetainedOutcome B lam := by
  simp [quaternaryOutcome, h]

theorem quaternaryThreshold_pos (B : ℕ) : 0 < quaternaryThreshold B :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem quaternaryThreshold_nonneg (B : ℕ) : 0 ≤ quaternaryThreshold B :=
  (quaternaryThreshold_pos B).le

theorem quaternaryBinLower_pos (j : ℕ) : 0 < quaternaryBinLower j :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem quaternaryBinUpper_pos (j : ℕ) : 0 < quaternaryBinUpper j :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- The computed radix-4 outcome satisfies the radix-4 half-open intervals:
each retained bin is `(4^{-(j+1)}, 4^{-j}]`, and the tail is `[0, 4^{-B}]`. -/
theorem quaternaryOutcome_spec {B : ℕ} (hB : 1 ≤ B) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    if (quaternaryOutcome B lam).val < B then
      quaternaryBinLower (quaternaryOutcome B lam).val < lam ∧
        lam ≤ quaternaryBinUpper (quaternaryOutcome B lam).val
    else
      0 ≤ lam ∧ lam ≤ quaternaryThreshold B := by
  classical
  by_cases htail : lam ≤ quaternaryThreshold B
  · rw [quaternaryOutcome_tail B htail]
    simp [quaternaryTailOutcome, hlam0, htail]
  · have hpos : 0 < lam :=
      (quaternaryThreshold_pos B).trans (lt_of_not_ge htail)
    have hlog_nonneg : 0 ≤ -log2 lam := by
      have hanti := neg_log2_antitone_of_pos hpos hlam1
      simpa only [log2_one, neg_zero] using hanti
    rw [quaternaryOutcome_retained B htail]
    set t : ℕ := Nat.floor (-log2 lam) with htdef
    have hfloor : (t : ℝ) ≤ -log2 lam := by
      rw [htdef]
      exact Nat.floor_le hlog_nonneg
    have hfloor1 : -log2 lam < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    have hbase_lt : (2 : ℝ) ^ (-(2 * (B : ℝ))) < lam := by
      have hlt : quaternaryThreshold B < lam := lt_of_not_ge htail
      simpa [quaternaryThreshold] using hlt
    have hlog_lt : -log2 lam < 2 * (B : ℝ) := by
      have hle := log2_mono_of_pos
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(2 * (B : ℝ))))
        hbase_lt.le
      rw [log2_rpow_pos (by norm_num : (0 : ℝ) < 2), log2_two, mul_one] at hle
      have hlt : -(2 * (B : ℝ)) < log2 lam := by
        by_contra hnot
        have heq : log2 lam = -(2 * (B : ℝ)) :=
          le_antisymm (le_of_not_gt hnot) hle
        have hlam_eq : lam = quaternaryThreshold B := by
          unfold quaternaryThreshold
          rw [← heq]
          exact (rpow_two_log2_pos hpos).symm
        exact htail (le_of_eq hlam_eq)
      linarith
    have ht_lt : t < 2 * B := by
      have ht_real : (t : ℝ) < ((2 * B : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast ht_real
    have ht_le : t ≤ 2 * B - 1 := by omega
    have hdiv_le : t / 2 ≤ B - 1 := by
      have h1 : t / 2 ≤ (2 * B - 1) / 2 := Nat.div_le_div_right ht_le
      have h2 : (2 * B - 1) / 2 = B - 1 := by omega
      rw [h2] at h1
      exact h1
    have hmin : min (t / 2) (B - 1) = t / 2 := min_eq_left hdiv_le
    have hval : (quaternaryRetainedOutcome B lam).val = t / 2 := by
      unfold quaternaryRetainedOutcome
      dsimp only
      rw [← htdef, hmin]
    have hjlt : t / 2 < B := by omega
    rw [hval]
    simp only [hjlt, ite_true]
    have htwoj_le : 2 * (t / 2) ≤ t := by
      have hdm := Nat.div_add_mod t 2
      omega
    have ht_lt_twoj2 : t < 2 * (t / 2 + 1) := by
      have hmod := Nat.mod_lt t (by norm_num : 0 < 2)
      have hdm := Nat.div_add_mod t 2
      omega
    constructor
    · have hlog_gt :
          -(2 * ((t / 2 + 1 : ℕ) : ℝ)) < log2 lam := by
        have hone : t + 1 ≤ 2 * (t / 2 + 1) := by omega
        have hone_real : ((t : ℝ) + 1) ≤
            ((2 * (t / 2 + 1) : ℕ) : ℝ) := by
          exact_mod_cast hone
        have hcast : ((2 * (t / 2 + 1) : ℕ) : ℝ) =
            2 * ((t / 2 + 1 : ℕ) : ℝ) := by push_cast; ring
        have hlt_log : -log2 lam < 2 * ((t / 2 + 1 : ℕ) : ℝ) := by
          linarith
        linarith
      calc
        quaternaryBinLower (t / 2) =
            (2 : ℝ) ^ (-(2 * ((t / 2 + 1 : ℕ) : ℝ))) := rfl
        _ < (2 : ℝ) ^ log2 lam :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog_gt
        _ = lam := rpow_two_log2_pos hpos
    · have hlog_le : log2 lam ≤ -(2 * ((t / 2 : ℕ) : ℝ)) := by
        have htwoj_real : (2 : ℝ) * ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) := by
          exact_mod_cast htwoj_le
        linarith
      calc
        lam = (2 : ℝ) ^ log2 lam := (rpow_two_log2_pos hpos).symm
        _ ≤ (2 : ℝ) ^ (-(2 * ((t / 2 : ℕ) : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
        _ = quaternaryBinUpper (t / 2) := rfl

/-- The tail outcome is exactly the set of eigenvalues at or below the
radix-4 threshold. -/
theorem quaternaryOutcome_eq_tail_iff {B : ℕ} (hB : 1 ≤ B) {lam : ℝ} :
    quaternaryOutcome B lam = quaternaryTailOutcome B ↔
      lam ≤ quaternaryThreshold B := by
  constructor
  · intro h
    by_cases hcut : lam ≤ quaternaryThreshold B
    · exact hcut
    · rw [quaternaryOutcome_retained B hcut] at h
      have hval := congrArg Fin.val h
      simp only [quaternaryRetainedOutcome, quaternaryTailOutcome] at hval
      have hmin : min (Nat.floor (-log2 lam) / 2) (B - 1) ≤ B - 1 :=
        min_le_right _ _
      omega
  · exact quaternaryOutcome_tail B

/-! ## Bin-count lower bounds -/

theorem log2_two_mul_natCast {d : ℕ} (hd : 0 < d) :
    log2 (2 * (d : ℝ)) = 1 + log2 (d : ℝ) := by
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [log2_mul (by norm_num : (2 : ℝ) ≠ 0) hdne, log2_two]

theorem two_le_quaternaryBinCount {d : ℕ} (hd : 2 ≤ d) :
    2 ≤ quaternaryBinCount d := by
  have hd4 : (4 : ℝ) ≤ 2 * (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlog : (2 : ℝ) ≤ log2 (2 * (d : ℝ)) := by
    have h := log2_mono_of_pos (by norm_num : (0 : ℝ) < 4) hd4
    simpa only [log2_four] using h
  have hceil : log2 (2 * (d : ℝ)) ≤ (quaternaryBinCount d : ℝ) := Nat.le_ceil _
  have : (2 : ℝ) ≤ (quaternaryBinCount d : ℝ) := hlog.trans hceil
  exact_mod_cast this

theorem one_le_quaternaryBinCount {d : ℕ} (hd : 2 ≤ d) :
    1 ≤ quaternaryBinCount d :=
  (by omega : 1 ≤ 2).trans (two_le_quaternaryBinCount hd)

/-! ## The radix-4 spectral PVM -/

/-- The radix-4 spectral PVM of a Hermitian matrix on a register of dimension
`Fintype.card a`. -/
def quaternaryPVM (H : CMatrix a) (hH : H.IsHermitian) :
    ProjectiveMeasurement (Fin (quaternaryBinCount (Fintype.card a) + 1)) a :=
  ProjectiveMeasurement.ofSpectralPredicates H hH
    (fun outcome i =>
      quaternaryBinPredicate (quaternaryBinCount (Fintype.card a))
        outcome (hH.eigenvalues i))
    (fun i => quaternaryBinPredicate_unique
      (quaternaryBinCount (Fintype.card a)) (hH.eigenvalues i))

@[simp]
theorem quaternaryPVM_effects (H : CMatrix a) (hH : H.IsHermitian)
    (outcome : Fin (quaternaryBinCount (Fintype.card a) + 1)) :
    (quaternaryPVM H hH).effects outcome =
      spectralPredicateProjector H hH
        (fun i => quaternaryBinPredicate (quaternaryBinCount (Fintype.card a))
          outcome (hH.eigenvalues i)) :=
  rfl

/-- The projector onto the discarded radix-4 tail outcome. -/
def quaternaryTailProjector (H : CMatrix a) (hH : H.IsHermitian) : CMatrix a :=
  (quaternaryPVM H hH).effects
    (quaternaryTailOutcome (quaternaryBinCount (Fintype.card a)))

/-- The real trace against the discarded radix-4 projector. -/
def quaternaryDiscardedMass (H : CMatrix a) (hH : H.IsHermitian) : ℝ :=
  ((H * quaternaryTailProjector H hH).trace).re

/-- Discarded radix-4 mass is the sum of the actual eigenvalues selected by the
tail outcome. -/
theorem quaternaryDiscardedMass_eq_sum (H : CMatrix a) (hH : H.IsHermitian) :
    quaternaryDiscardedMass H hH =
      ∑ i, if quaternaryTailOutcome (quaternaryBinCount (Fintype.card a)) =
          quaternaryOutcome (quaternaryBinCount (Fintype.card a)) (hH.eigenvalues i)
        then hH.eigenvalues i else 0 := by
  classical
  rw [quaternaryDiscardedMass, quaternaryTailProjector, quaternaryPVM_effects,
    spectralPredicateProjector_trace_mul_re]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : quaternaryTailOutcome (quaternaryBinCount (Fintype.card a)) =
      quaternaryOutcome (quaternaryBinCount (Fintype.card a)) (hH.eigenvalues i)
  · simp [quaternaryBinPredicate, hi]
  · simp [quaternaryBinPredicate, hi]

/-- Discarded radix-4 mass is nonnegative for a positive semidefinite matrix. -/
theorem quaternaryDiscardedMass_nonneg {H : CMatrix a} (hH : H.PosSemidef) :
    0 ≤ quaternaryDiscardedMass H hH.isHermitian := by
  classical
  rw [quaternaryDiscardedMass_eq_sum]
  apply Finset.sum_nonneg
  intro i _
  by_cases hi : quaternaryTailOutcome (quaternaryBinCount (Fintype.card a)) =
      quaternaryOutcome (quaternaryBinCount (Fintype.card a)) (hH.isHermitian.eigenvalues i)
  · simp only [hi, ite_true]
    exact hH.eigenvalues_nonneg i
  · simp [hi]

/-- Each eigenvalue selected by the radix-4 tail is at most `4^{-B}`. -/
theorem eigenvalue_le_quaternaryThreshold_of_tail
    {H : CMatrix a} (hH : H.IsHermitian) (hd : 2 ≤ Fintype.card a) {i : a}
    (hi : quaternaryTailOutcome (quaternaryBinCount (Fintype.card a)) =
      quaternaryOutcome (quaternaryBinCount (Fintype.card a)) (hH.eigenvalues i)) :
    hH.eigenvalues i ≤ quaternaryThreshold (quaternaryBinCount (Fintype.card a)) :=
  (quaternaryOutcome_eq_tail_iff (one_le_quaternaryBinCount hd)).mp hi.symm

/-- The discarded radix-4 mass is at most `d · 4^{-B}`, using the actual
cardinality `d = card a` as the number of terms. -/
theorem quaternaryDiscardedMass_le_card_mul
    {H : CMatrix a} (hH : H.PosSemidef) (hd : 2 ≤ Fintype.card a) :
    quaternaryDiscardedMass H hH.isHermitian ≤
      (Fintype.card a : ℝ) *
        quaternaryThreshold (quaternaryBinCount (Fintype.card a)) := by
  classical
  rw [quaternaryDiscardedMass_eq_sum]
  calc
    (∑ i, if quaternaryTailOutcome (quaternaryBinCount (Fintype.card a)) =
          quaternaryOutcome (quaternaryBinCount (Fintype.card a))
            (hH.isHermitian.eigenvalues i)
        then hH.isHermitian.eigenvalues i else 0) ≤
        ∑ _i : a, quaternaryThreshold (quaternaryBinCount (Fintype.card a)) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : quaternaryTailOutcome (quaternaryBinCount (Fintype.card a)) =
          quaternaryOutcome (quaternaryBinCount (Fintype.card a))
            (hH.isHermitian.eigenvalues i)
      · simp only [hi, ite_true]
        exact eigenvalue_le_quaternaryThreshold_of_tail hH.isHermitian hd hi
      · simp only [hi, ite_false]
        exact quaternaryThreshold_nonneg _
    _ = (Fintype.card a : ℝ) *
        quaternaryThreshold (quaternaryBinCount (Fintype.card a)) := by simp

/-! ## Bin-count and threshold arithmetic -/

private theorem sqrt_four' : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem rpow_two_three_halves_eq_sqrt_eight' :
    (2 : ℝ) ^ ((3 / 2 : ℝ)) = Real.sqrt 8 := by
  rw [show (3 / 2 : ℝ) = (1 : ℝ) / 2 + 1 by norm_num,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rw [show (2 : ℝ) ^ ((1 / 2 : ℝ)) = Real.sqrt 2 by
    rw [Real.sqrt_eq_rpow]]
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    rw [sqrt_four']
  rw [hsqrt8]
  ring

private theorem rpow_two_three_halves_le_three' :
    (2 : ℝ) ^ ((3 / 2 : ℝ)) ≤ 3 := by
  rw [rpow_two_three_halves_eq_sqrt_eight']
  have hsq : (Real.sqrt 8) ^ 2 ≤ (3 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  have h8 : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg _
  nlinarith

/-- `log₂ 3 ≥ 3/2` without decimal approximations. -/
theorem log2_three_ge_three_halves : (3 / 2 : ℝ) ≤ log2 3 := by
  rw [le_log2_iff_two_rpow_le (by norm_num : (0 : ℝ) < 3)]
  exact rpow_two_three_halves_le_three'

theorem quaternaryBinCount_two : quaternaryBinCount 2 = 2 := by
  unfold quaternaryBinCount
  have h4 : (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 := by norm_num
  rw [Nat.ceil_eq_iff (by norm_num : (2 : ℕ) ≠ 0)]
  constructor
  · rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, h4, log2_four]
    norm_num
  · rw [h4, show ((2 : ℕ) : ℝ) = 2 by norm_num, log2_four]

theorem quaternaryBinCount_three : quaternaryBinCount 3 = 3 := by
  unfold quaternaryBinCount
  have h6 : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
  rw [Nat.ceil_eq_iff (by norm_num : (3 : ℕ) ≠ 0)]
  have h2lt : (2 : ℝ) < log2 6 := by
    by_contra hle
    have hle' : log2 (6 : ℝ) ≤ 2 := le_of_not_gt hle
    have := (log2_le_iff_le_two_rpow (by norm_num : (0 : ℝ) < 6)).mp hle'
    norm_num at this
  have hle3 : log2 (6 : ℝ) ≤ 3 := by
    apply (log2_le_iff_le_two_rpow (by norm_num : (0 : ℝ) < 6)).mpr
    have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h8]
    norm_num
  constructor
  · rw [show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num, h6]
    exact h2lt
  · rw [h6, show ((3 : ℕ) : ℝ) = 3 by norm_num]
    exact hle3

/-- For every integer dimension `d ≥ 2`, `B = ⌈log₂(2d)⌉ ≤ 2 log₂ d`. -/
theorem quaternaryBinCount_le_two_mul_log2 {d : ℕ} (hd : 2 ≤ d) :
    (quaternaryBinCount d : ℝ) ≤ 2 * log2 (d : ℝ) := by
  have hdpos : 0 < d := by omega
  have hL1 : 1 ≤ log2 (d : ℝ) := one_le_log2_of_two_le hd
  have hlog2d : log2 (2 * (d : ℝ)) = 1 + log2 (d : ℝ) :=
    log2_two_mul_natCast hdpos
  have hnonneg : 0 ≤ log2 (2 * (d : ℝ)) := by rw [hlog2d]; linarith
  have hlt : (quaternaryBinCount d : ℝ) < 1 + log2 (d : ℝ) + 1 := by
    change (Nat.ceil (log2 (2 * (d : ℝ))) : ℝ) < 1 + log2 (d : ℝ) + 1
    rw [← hlog2d]
    exact Nat.ceil_lt_add_one hnonneg
  by_cases h2 : d = 2
  · subst h2
    rw [quaternaryBinCount_two]
    norm_num [log2_two]
  · by_cases h3 : d = 3
    · subst h3
      rw [quaternaryBinCount_three]
      have h := log2_three_ge_three_halves
      norm_num at h ⊢
      linarith
    · have hd4 : 4 ≤ d := by omega
      have hd4real : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
      have hL2 : (2 : ℝ) ≤ log2 (d : ℝ) := by
        have h := log2_mono_of_pos (by norm_num : (0 : ℝ) < 4) hd4real
        simpa only [log2_four] using h
      linarith

/-- Retained-label overhead at most `log₂ log₂ d + 1`. -/
theorem log2_quaternaryBinCount_le {d : ℕ} (hd : 2 ≤ d) :
    log2 (quaternaryBinCount d : ℝ) ≤ log2 (log2 (d : ℝ)) + 1 := by
  have hL1 : 1 ≤ log2 (d : ℝ) := one_le_log2_of_two_le hd
  have hLpos : 0 < log2 (d : ℝ) := by linarith
  have hBpos : (0 : ℝ) < (quaternaryBinCount d : ℝ) := by
    have hB2 := two_le_quaternaryBinCount hd
    exact_mod_cast (by omega : 0 < quaternaryBinCount d)
  have hBle := quaternaryBinCount_le_two_mul_log2 hd
  have hmono : log2 (quaternaryBinCount d : ℝ) ≤
      log2 (2 * log2 (d : ℝ)) :=
    log2_mono_of_pos hBpos hBle
  have hmul : log2 (2 * log2 (d : ℝ)) = 1 + log2 (log2 (d : ℝ)) := by
    rw [log2_mul (by norm_num : (2 : ℝ) ≠ 0) hLpos.ne', log2_two]
  rw [hmul] at hmono
  linarith

/-- The tail threshold at the radix-4 bin count is at most `1/(4d²)`. -/
theorem quaternaryThreshold_binCount_le_inv_four_sq {d : ℕ} (hd : 2 ≤ d) :
    quaternaryThreshold (quaternaryBinCount d) ≤
      ((4 : ℝ) * (d : ℝ) ^ 2)⁻¹ := by
  have hdpos : 0 < d := by omega
  have hdreal : 0 < (d : ℝ) := by exact_mod_cast hdpos
  have h2dpos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hB : log2 (2 * (d : ℝ)) ≤ (quaternaryBinCount d : ℝ) := Nat.le_ceil _
  have hexp : 2 * log2 (2 * (d : ℝ)) ≤ 2 * (quaternaryBinCount d : ℝ) := by
    linarith
  have hpow : (2 : ℝ) ^ (2 * log2 (2 * (d : ℝ))) ≤
      (2 : ℝ) ^ (2 * (quaternaryBinCount d : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hleft : (2 : ℝ) ^ (2 * log2 (2 * (d : ℝ))) =
      (4 : ℝ) * (d : ℝ) ^ 2 := by
    have hsplit : (2 : ℝ) ^ (2 * log2 (2 * (d : ℝ))) =
        (2 : ℝ) ^ (log2 (2 * (d : ℝ)) + log2 (2 * (d : ℝ))) := by
      congr 1
      ring
    have h1 : (2 : ℝ) ^ (log2 (2 * (d : ℝ)) + log2 (2 * (d : ℝ))) =
        (2 * (d : ℝ)) * (2 * (d : ℝ)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact congrArg₂ (fun x y => x * y)
        (rpow_two_log2_pos h2dpos) (rpow_two_log2_pos h2dpos)
    calc
      (2 : ℝ) ^ (2 * log2 (2 * (d : ℝ))) = _ := hsplit
      _ = (2 * (d : ℝ)) * (2 * (d : ℝ)) := h1
      _ = (4 : ℝ) * (d : ℝ) ^ 2 := by ring
  rw [hleft] at hpow
  have hXinv : quaternaryThreshold (quaternaryBinCount d) =
      ((2 : ℝ) ^ (2 * (quaternaryBinCount d : ℝ)))⁻¹ := by
    unfold quaternaryThreshold
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hXinv]
  have hYpos : (0 : ℝ) < (4 : ℝ) * (d : ℝ) ^ 2 := by positivity
  have hXpos : (0 : ℝ) < (2 : ℝ) ^ (2 * (quaternaryBinCount d : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  exact (inv_le_inv₀ hXpos hYpos).mpr hpow

/-- The discarded radix-4 mass is at most `1/(4d)`. -/
theorem quaternaryDiscardedMass_le_inv_four_card
    {H : CMatrix a} (hH : H.PosSemidef) (hd : 2 ≤ Fintype.card a) :
    quaternaryDiscardedMass H hH.isHermitian ≤
      ((4 : ℝ) * (Fintype.card a : ℝ))⁻¹ := by
  have hcard : (0 : ℝ) < (Fintype.card a : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card a)
  have hmass := quaternaryDiscardedMass_le_card_mul hH hd
  have hthr := quaternaryThreshold_binCount_le_inv_four_sq hd
  calc
    quaternaryDiscardedMass H hH.isHermitian ≤
        (Fintype.card a : ℝ) *
          quaternaryThreshold (quaternaryBinCount (Fintype.card a)) := hmass
    _ ≤ (Fintype.card a : ℝ) * ((4 : ℝ) * (Fintype.card a : ℝ) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left hthr (Nat.cast_nonneg _)
    _ = ((4 : ℝ) * (Fintype.card a : ℝ))⁻¹ := by
      field_simp [ne_of_gt hcard]

/-- Twice the square root of the radix-4 discarded mass is at most `d^{-1/2}`. -/
theorem two_mul_sqrt_quaternaryDiscardedMass_le_rpow_neg_half
    {H : CMatrix a} (hH : H.PosSemidef) (hd : 2 ≤ Fintype.card a) :
    2 * Real.sqrt (quaternaryDiscardedMass H hH.isHermitian) ≤
      (Fintype.card a : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hdpos : 0 < Fintype.card a := by omega
  have hcard : (0 : ℝ) < (Fintype.card a : ℝ) := by exact_mod_cast hdpos
  have hmass := quaternaryDiscardedMass_le_inv_four_card hH hd
  have hnonneg : 0 ≤ quaternaryDiscardedMass H hH.isHermitian :=
    quaternaryDiscardedMass_nonneg hH
  have hsqrt : Real.sqrt (quaternaryDiscardedMass H hH.isHermitian) ≤
      Real.sqrt (((4 : ℝ) * (Fintype.card a : ℝ))⁻¹) :=
    Real.sqrt_le_sqrt hmass
  have hrhs : Real.sqrt (((4 : ℝ) * (Fintype.card a : ℝ))⁻¹) =
      (1 / 2 : ℝ) * (Fintype.card a : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_inv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_four']
    have hd_sqrt : Real.sqrt (Fintype.card a : ℝ) =
        (Fintype.card a : ℝ) ^ ((1 / 2 : ℝ)) := Real.sqrt_eq_rpow _
    rw [hd_sqrt, Real.rpow_neg hcard.le]
    rw [mul_inv]
    norm_num
  calc
    2 * Real.sqrt (quaternaryDiscardedMass H hH.isHermitian) ≤
        2 * Real.sqrt (((4 : ℝ) * (Fintype.card a : ℝ))⁻¹) := by linarith
    _ = 2 * ((1 / 2 : ℝ) * (Fintype.card a : ℝ) ^ (-(1 / 2) : ℝ)) := by
      rw [hrhs]
    _ = (Fintype.card a : ℝ) ^ (-(1 / 2) : ℝ) := by ring

/-- The retained-label overhead used in the quaternary cost profile, with a
separate zero branch for dimension one. -/
def quaternaryIndexOverhead (d : ℕ) : ℝ :=
  if 2 ≤ d then log2 (quaternaryBinCount d : ℝ) else 0

@[simp]
theorem quaternaryIndexOverhead_one : quaternaryIndexOverhead 1 = 0 := by
  simp [quaternaryIndexOverhead]

theorem quaternaryIndexOverhead_nonneg (d : ℕ) : 0 ≤ quaternaryIndexOverhead d := by
  by_cases hd : 2 ≤ d
  · simp only [quaternaryIndexOverhead, hd, ite_true]
    apply log2_nonneg_of_one_le
    have h := two_le_quaternaryBinCount hd
    exact_mod_cast (by omega : 1 ≤ quaternaryBinCount d)
  · simp [quaternaryIndexOverhead, hd]

theorem quaternaryIndexOverhead_le {d : ℕ} (hd : 2 ≤ d) :
    quaternaryIndexOverhead d ≤ log2 (log2 (d : ℝ)) + 1 := by
  simp only [quaternaryIndexOverhead, hd, ite_true]
  exact log2_quaternaryBinCount_le hd

end Bins

section EntropySpread
universe u v

variable {a : Type u} [Fintype a] [DecidableEq a]
variable {b : Type v} [Fintype b] [DecidableEq b]

namespace Spread

/-- A product bound implies the base-two logarithm bound with additive
`log₂ c`. -/
theorem log2_le_neg_log2_add_of_mul_le {r lam c : ℝ}
    (_hc : 0 < c) (hr : 0 < r) (hlam : 0 < lam) (hmul : r * lam ≤ c) :
    log2 r ≤ -log2 lam + log2 c := by
  have hlog := log2_mono_of_pos (mul_pos hr hlam) hmul
  rw [log2_mul hr.ne' hlam.ne'] at hlog
  linarith

/-- For a trace-one positive semidefinite matrix whose nonzero spectrum lies
in `(lower, upper]` with `upper ≤ c * lower`, rank times operator norm is at
most `c`. -/
theorem rank_mul_opNorm_le_of_spread {M : CMatrix a} (hM : M.PosSemidef)
    (htrace : M.trace.re = 1) {lower upper c : ℝ} (hc : 0 ≤ c)
    (hlower : 0 < lower)
    (hupper : upper ≤ c * lower)
    (hspec : ∀ i, hM.isHermitian.eigenvalues i ≠ 0 →
      lower < hM.isHermitian.eigenvalues i ∧
        hM.isHermitian.eigenvalues i ≤ upper) :
    (M.rank : ℝ) * ‖M‖ ≤ c := by
  have hMne : M ≠ 0 := by
    intro hzero
    rw [hzero] at htrace
    simp at htrace
  let i0 : psdSupportIndex M hM :=
    Classical.choice (psdSupportIndex_nonempty_of_ne_zero hM hMne)
  have hi0 : hM.isHermitian.eigenvalues i0.1 ≠ 0 := ne_of_gt i0.2
  have hlower_upper : lower < upper :=
    ((hspec i0.1 hi0).1.trans_le (hspec i0.1 hi0).2)
  have hupper_pos : 0 < upper := hlower.trans hlower_upper
  have hnorm_upper : ‖M‖ ≤ upper := by
    apply EntropySpread.opNorm_le_of_eigenvalues_le hM hupper_pos.le
    intro i
    by_cases hi : hM.isHermitian.eigenvalues i = 0
    · simpa [hi] using hupper_pos.le
    · exact (hspec i hi).2
  have hrank_lower : (M.rank : ℝ) * lower ≤ 1 := by
    rw [← htrace]
    exact EntropySpread.rank_mul_lower_le_trace hM (fun i hi => (hspec i hi.ne').1.le)
  calc
    (M.rank : ℝ) * ‖M‖ ≤ (M.rank : ℝ) * (c * lower) := by
      exact mul_le_mul_of_nonneg_left (hnorm_upper.trans hupper) (by positivity)
    _ = c * ((M.rank : ℝ) * lower) := by ring
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left hrank_lower hc
    _ = c := by ring

/-- Scale-invariant entropy-spread inequality for a trace-one positive
semidefinite matrix with spread factor `c`: `log₂ rank ≤ -log₂ ‖M‖ + log₂ c`. -/
theorem log2_rank_le_neg_log2_opNorm_add_of_spread {M : CMatrix a} (hM : M.PosSemidef)
    (htrace : M.trace.re = 1) {lower upper c : ℝ} (hc : 0 < c)
    (hlower : 0 < lower)
    (hupper : upper ≤ c * lower)
    (hspec : ∀ i, hM.isHermitian.eigenvalues i ≠ 0 →
      lower < hM.isHermitian.eigenvalues i ∧
        hM.isHermitian.eigenvalues i ≤ upper) :
    log2 (M.rank : ℝ) ≤ -log2 ‖M‖ + log2 c := by
  have hMne : M ≠ 0 := by
    intro hzero
    rw [hzero] at htrace
    simp at htrace
  have hrankNat : 0 < M.rank := by
    rw [QIT.Matrix.rank_eq_card_psdSupportIndex M hM]
    exact Fintype.card_pos_iff.mpr (psdSupportIndex_nonempty_of_ne_zero hM hMne)
  have hrank : 0 < (M.rank : ℝ) := by exact_mod_cast hrankNat
  have hnorm : 0 < ‖M‖ := norm_pos_iff.mpr hMne
  exact log2_le_neg_log2_add_of_mul_le hc hrank hnorm
    (rank_mul_opNorm_le_of_spread hM htrace hc.le hlower hupper hspec)

end Spread

/-- Normalized-state form of the spread bound with `log₂ c`. -/
theorem State.toSubnormalized_H0_le_minEntropy_add_of_spread_of_le
    (ρ : State a) {lower upper c : ℝ} (hc : 0 < c)
    (hupper : upper ≤ c * lower)
    (hspec : ∀ i, ρ.pos.isHermitian.eigenvalues i ≠ 0 →
      lower ≤ ρ.pos.isHermitian.eigenvalues i ∧
        ρ.pos.isHermitian.eigenvalues i ≤ upper) :
    ρ.toSubnormalized.H0 ≤ (((ρ.minEntropy + log2 c : ℝ)) : EReal) := by
  have hrankNat : 0 < ρ.matrix.rank := by
    rw [QIT.Matrix.rank_eq_card_psdSupportIndex ρ.matrix ρ.pos]
    exact Fintype.card_pos_iff.mpr
      (psdSupportIndex_nonempty_of_ne_zero ρ.pos ρ.density_matrix_ne_zero)
  have hrank : 0 < (ρ.matrix.rank : ℝ) := by exact_mod_cast hrankNat
  have hnorm : 0 < ‖ρ.matrix‖ := ρ.matrix_opNorm_pos
  let i0 : psdSupportIndex ρ.matrix ρ.pos :=
    Classical.choice (psdSupportIndex_nonempty_of_ne_zero ρ.pos ρ.density_matrix_ne_zero)
  have hi0 : ρ.pos.isHermitian.eigenvalues i0.1 ≠ 0 := ne_of_gt i0.2
  have hi0pos : 0 < ρ.pos.isHermitian.eigenvalues i0.1 := i0.2
  have hupper_pos : 0 < upper := hi0pos.trans_le (hspec i0.1 hi0).2
  have hnorm_upper : ‖ρ.matrix‖ ≤ upper := by
    apply EntropySpread.opNorm_le_of_eigenvalues_le ρ.pos hupper_pos.le
    intro i
    by_cases hi : ρ.pos.isHermitian.eigenvalues i = 0
    · simpa [hi] using hupper_pos.le
    · exact (hspec i hi).2
  have hrank_lower : (ρ.matrix.rank : ℝ) * lower ≤ 1 := by
    calc
      (ρ.matrix.rank : ℝ) * lower ≤ ρ.matrix.trace.re :=
        EntropySpread.rank_mul_lower_le_trace ρ.pos
          (fun i hi => (hspec i hi.ne').1)
      _ = 1 := ρ.trace_re_eq_one
  have hmul : (ρ.matrix.rank : ℝ) * ‖ρ.matrix‖ ≤ c := by
    calc
      (ρ.matrix.rank : ℝ) * ‖ρ.matrix‖ ≤ (ρ.matrix.rank : ℝ) * (c * lower) :=
        mul_le_mul_of_nonneg_left (hnorm_upper.trans hupper) (by positivity)
      _ = c * ((ρ.matrix.rank : ℝ) * lower) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hrank_lower hc.le
      _ = c := by ring
  have hsubne : ρ.toSubnormalized.matrix ≠ 0 := by
    simpa using ρ.density_matrix_ne_zero
  rw [SubnormalizedState.H0_eq_log2_rank_of_ne_zero hsubne,
    State.toSubnormalized_matrix]
  exact EReal.coe_le_coe_iff.mpr (by
    simpa [State.minEntropy] using
      Spread.log2_le_neg_log2_add_of_mul_le hc hrank hnorm hmul)

namespace Spread

/-- Compression bounds on the original left marginal give the spread bound
for a normalized positive joint branch with factor `c`. -/
theorem ProjectiveMeasurement.jointBranchState_marginalA_H0_le_minEntropy_add_of_compression
    {y : Type} [Fintype y] [DecidableEq y]
    (P : ProjectiveMeasurement y a) (ρ : SubnormalizedState (Prod a b))
    {i : y} (hi : 0 < P.jointBranchWeight ρ i) {lower upper c : ℝ} (hc : 0 < c)
    (hupper : upper ≤ c * lower)
    (hClower : (lower : ℂ) • P.effects i ≤
      P.effects i * ρ.marginalA.matrix * P.effects i)
    (hCupper : P.effects i * ρ.marginalA.matrix * P.effects i ≤
      (upper : ℂ) • (1 : CMatrix a)) :
    (P.jointBranchState ρ hi).marginalA.toSubnormalized.H0 ≤
      (((P.jointBranchState ρ hi).marginalA.minEntropy + log2 c : ℝ) : EReal) := by
  have hPM : P.effects i * (P.jointBranchState ρ hi).marginalA.matrix =
      (P.jointBranchState ρ hi).marginalA.matrix := by
    have hPC : P.effects i * (P.effects i * ρ.marginalA.matrix * P.effects i) =
        P.effects i * ρ.marginalA.matrix * P.effects i := by
      calc
        P.effects i * (P.effects i * ρ.marginalA.matrix * P.effects i) =
            (P.effects i * P.effects i) * ρ.marginalA.matrix * P.effects i := by
          noncomm_ring
        _ = P.effects i * ρ.marginalA.matrix * P.effects i := by rw [P.idempotent]
    rw [ProjectiveMeasurement.jointBranchState_marginalA_matrix, Matrix.mul_smul, hPC]
  have hMlower :
      ((lower / P.jointBranchWeight ρ i : ℝ) : ℂ) • P.effects i ≤
        (P.jointBranchState ρ hi).marginalA.matrix := by
    rw [ProjectiveMeasurement.jointBranchState_marginalA_matrix]
    have hs := cMatrix_ofReal_smul_le_smul (inv_nonneg.mpr hi.le) hClower
    rw [smul_smul] at hs
    simpa only [div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv] using hs
  have hMupper : (P.jointBranchState ρ hi).marginalA.matrix ≤
      ((upper / P.jointBranchWeight ρ i : ℝ) : ℂ) • (1 : CMatrix a) := by
    rw [ProjectiveMeasurement.jointBranchState_marginalA_matrix]
    have hs := cMatrix_ofReal_smul_le_smul (inv_nonneg.mpr hi.le) hCupper
    rw [smul_smul] at hs
    simpa only [div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv] using hs
  apply State.toSubnormalized_H0_le_minEntropy_add_of_spread_of_le
    (P.jointBranchState ρ hi).marginalA hc
  · calc
      upper / P.jointBranchWeight ρ i ≤ (c * lower) / P.jointBranchWeight ρ i :=
        div_le_div_of_nonneg_right hupper hi.le
      _ = c * (lower / P.jointBranchWeight ρ i) := by ring
  · intro j hj
    exact DyadicBranchSpread.eigenvalue_bounds_of_left_factor
      (P.jointBranchState ρ hi).marginalA.pos hPM hMlower hMupper j hj

end Spread

/-! ## Radix-4 retained-branch spread -/

/-- Every actual positive retained radix-4 branch has left-marginal `H₀` at
most two bits above its unconditional min-entropy. -/
theorem quaternaryPVM_jointBranchState_spread
    (ρ : SubnormalizedState (Prod a b)) (hd : 2 ≤ Fintype.card a)
    {i : Fin (quaternaryBinCount (Fintype.card a) + 1)}
    (hiRetained : i.val < quaternaryBinCount (Fintype.card a))
    (hi : 0 < (quaternaryPVM ρ.marginalA.matrix
      ρ.marginalA.pos.isHermitian).jointBranchWeight ρ i) :
    ((quaternaryPVM ρ.marginalA.matrix ρ.marginalA.pos.isHermitian).jointBranchState
      ρ hi).marginalA.toSubnormalized.H0 ≤
      (((((quaternaryPVM ρ.marginalA.matrix
        ρ.marginalA.pos.isHermitian).jointBranchState
        ρ hi).marginalA.minEntropy) + 2 : ℝ) : EReal) := by
  classical
  have hB1 : 1 ≤ quaternaryBinCount (Fintype.card a) := one_le_quaternaryBinCount hd
  have hselected (j : a)
      (hj : quaternaryBinPredicate (quaternaryBinCount (Fintype.card a)) i
        (ρ.marginalA.pos.isHermitian.eigenvalues j)) :
      quaternaryBinLower i.val < ρ.marginalA.pos.isHermitian.eigenvalues j ∧
        ρ.marginalA.pos.isHermitian.eigenvalues j ≤ quaternaryBinUpper i.val := by
    have hs := quaternaryOutcome_spec hB1
      (ρ.marginalA.pos.eigenvalues_nonneg j)
      (DyadicBranchSpread.eigenvalue_le_one_of_subnormalized ρ.marginalA j)
    change i = quaternaryOutcome (quaternaryBinCount (Fintype.card a))
      (ρ.marginalA.pos.isHermitian.eigenvalues j) at hj
    rw [← hj] at hs
    simpa only [hiRetained, ite_true] using hs
  have hspread : quaternaryBinUpper i.val ≤ 4 * quaternaryBinLower i.val := by
    unfold quaternaryBinUpper quaternaryBinLower
    have hsplit : (2 : ℝ) ^ (-(2 * (i.val : ℝ))) =
        (2 : ℝ) ^ (2 + -(2 * ((i.val + 1 : ℕ) : ℝ))) := by
      congr 1
      push_cast
      ring
    rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have htwo : (2 : ℝ) ^ (2 : ℝ) = 4 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [htwo]
  have h := Spread.ProjectiveMeasurement.jointBranchState_marginalA_H0_le_minEntropy_add_of_compression
    (P := quaternaryPVM ρ.marginalA.matrix ρ.marginalA.pos.isHermitian) (ρ := ρ)
    (lower := quaternaryBinLower i.val) (upper := quaternaryBinUpper i.val) (c := 4)
    hi (by norm_num) hspread ?_ ?_
  · have h' : ((quaternaryPVM ρ.marginalA.matrix
        ρ.marginalA.pos.isHermitian).jointBranchState
        ρ hi).marginalA.toSubnormalized.H0 ≤
        (((((quaternaryPVM ρ.marginalA.matrix
          ρ.marginalA.pos.isHermitian).jointBranchState
          ρ hi).marginalA.minEntropy) + log2 4 : ℝ) : EReal) := h
    simpa only [log2_four] using h'
  · rw [quaternaryPVM_effects]
    apply spectralPredicateProjector_compress_ge
    intro j hj
    exact (hselected j hj).1.le
  · rw [quaternaryPVM_effects]
    apply spectralPredicateProjector_sandwich_le_smul_one _ ρ.marginalA.pos _
      (Real.rpow_nonneg (by norm_num) _)
    intro j hj
    exact (hselected j hj).2

end EntropySpread

section Truncation
universe u v w

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-! ## Quaternary retained projector and canonical truncation -/

/-- The projector retaining every radix-4 outcome except the final tail. -/
def quaternaryRetainedProjector (H : CMatrix a) (hH : H.IsHermitian) : CMatrix a :=
  1 - quaternaryTailProjector H hH

/-- The quaternary retained projector is Hermitian. -/
theorem quaternaryRetainedProjector_isHermitian
    (H : CMatrix a) (hH : H.IsHermitian) :
    (quaternaryRetainedProjector H hH).IsHermitian := by
  have hT : (quaternaryTailProjector H hH).IsHermitian :=
    (quaternaryPVM H hH).isHermitian _
  simp [quaternaryRetainedProjector, Matrix.IsHermitian, hT.eq]

/-- The quaternary retained projector is idempotent. -/
theorem quaternaryRetainedProjector_idempotent
    (H : CMatrix a) (hH : H.IsHermitian) :
    quaternaryRetainedProjector H hH * quaternaryRetainedProjector H hH =
      quaternaryRetainedProjector H hH := by
  have hTT : quaternaryTailProjector H hH * quaternaryTailProjector H hH =
      quaternaryTailProjector H hH := (quaternaryPVM H hH).idempotent _
  unfold quaternaryRetainedProjector
  calc
    (1 - quaternaryTailProjector H hH) * (1 - quaternaryTailProjector H hH) =
        1 - quaternaryTailProjector H hH - quaternaryTailProjector H hH +
          quaternaryTailProjector H hH * quaternaryTailProjector H hH := by
      noncomm_ring
    _ = 1 - quaternaryTailProjector H hH := by rw [hTT]; abel

/-- The retained quaternary projector extended by the identity on a spectator. -/
def jointQuaternaryRetainedProjector (ρ : SubnormalizedState (Prod a b)) :
    CMatrix (Prod a b) :=
  Matrix.kronecker
    (quaternaryRetainedProjector ρ.marginalA.matrix ρ.marginalA.pos.isHermitian)
    (1 : CMatrix b)

/-- The discarded quaternary projector extended by the identity on a spectator. -/
def jointQuaternaryTailProjector (ρ : SubnormalizedState (Prod a b)) :
    CMatrix (Prod a b) :=
  Matrix.kronecker
    (quaternaryTailProjector ρ.marginalA.matrix ρ.marginalA.pos.isHermitian)
    (1 : CMatrix b)

/-- The retained joint quaternary projector is Hermitian. -/
theorem jointQuaternaryRetainedProjector_isHermitian
    (ρ : SubnormalizedState (Prod a b)) :
    (jointQuaternaryRetainedProjector ρ).IsHermitian := by
  have hR := quaternaryRetainedProjector_isHermitian
    ρ.marginalA.matrix ρ.marginalA.pos.isHermitian
  change Matrix.conjTranspose (Matrix.kronecker
    (quaternaryRetainedProjector ρ.marginalA.matrix ρ.marginalA.pos.isHermitian)
    (1 : CMatrix b)) = Matrix.kronecker
      (quaternaryRetainedProjector ρ.marginalA.matrix ρ.marginalA.pos.isHermitian)
      (1 : CMatrix b)
  simp only [Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker, hR.eq, Matrix.conjTranspose_one]

/-- The retained joint quaternary projector is idempotent. -/
theorem jointQuaternaryRetainedProjector_idempotent
    (ρ : SubnormalizedState (Prod a b)) :
    jointQuaternaryRetainedProjector ρ * jointQuaternaryRetainedProjector ρ =
      jointQuaternaryRetainedProjector ρ := by
  simp only [jointQuaternaryRetainedProjector, Matrix.kronecker]
  rw [← Matrix.mul_kronecker_mul, quaternaryRetainedProjector_idempotent]
  simp

/-- Retained and discarded joint quaternary projectors are complementary. -/
theorem jointQuaternaryRetainedProjector_eq_one_sub_tail
    (ρ : SubnormalizedState (Prod a b)) :
    jointQuaternaryRetainedProjector ρ = 1 - jointQuaternaryTailProjector ρ := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [jointQuaternaryRetainedProjector, jointQuaternaryTailProjector,
    quaternaryRetainedProjector, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

/-- Source trace minus retained mass is exactly the quaternary discarded mass. -/
theorem sub_trace_sub_jointQuaternaryRetainedMass_eq_discardedMass
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ) {t U : ℝ}
    (hρ : ρ.matrix = rankOneMatrix ψ)
    (ht : (rankOneMatrix ψ).trace.re = t)
    (hU : (rankOneMatrix ((jointQuaternaryRetainedProjector ρ).mulVec ψ)).trace.re = U) :
    t - U = quaternaryDiscardedMass ρ.marginalA.matrix
      ρ.marginalA.pos.isHermitian := by
  have htρ : t = ρ.matrix.trace.re := by rw [hρ, ht]
  have hUρ : U = (ρ.matrix * jointQuaternaryRetainedProjector ρ).trace.re := by
    calc
      U = (rankOneMatrix ((jointQuaternaryRetainedProjector ρ).mulVec ψ)).trace.re :=
        hU.symm
      _ = (rankOneMatrix ψ * jointQuaternaryRetainedProjector ρ).trace.re :=
        congrArg Complex.re (trace_rankOne_projected_mulVec ψ _
          (jointQuaternaryRetainedProjector_isHermitian ρ)
          (jointQuaternaryRetainedProjector_idempotent ρ))
      _ = (ρ.matrix * jointQuaternaryRetainedProjector ρ).trace.re := by rw [← hρ]
  rw [jointQuaternaryRetainedProjector_eq_one_sub_tail, Matrix.mul_sub,
    Matrix.mul_one, Matrix.trace_sub] at hUρ
  rw [htρ, hUρ]
  change ρ.matrix.trace.re -
      (ρ.matrix.trace - (ρ.matrix * jointQuaternaryTailProjector ρ).trace).re =
    ((ρ.marginalA.matrix *
      quaternaryTailProjector ρ.marginalA.matrix
        ρ.marginalA.pos.isHermitian).trace).re
  simp only [SubnormalizedState.marginalA_matrix]
  rw [← trace_mul_kronecker_one_right_eq_partialTraceB]
  change ρ.matrix.trace.re -
      (ρ.matrix.trace - (ρ.matrix * jointQuaternaryTailProjector ρ).trace).re =
    (ρ.matrix * jointQuaternaryTailProjector ρ).trace.re
  simp only [Complex.sub_re]
  ring

/-- The quaternary discarded mass of a subnormalized bipartite state is the
discarded mass of its measured marginal. -/
abbrev quaternaryStateDiscardedMass (ρ : SubnormalizedState (Prod a b)) : ℝ :=
  quaternaryDiscardedMass ρ.marginalA.matrix ρ.marginalA.pos.isHermitian

/-- Retained mass of the exact rank-one source amplitude. -/
abbrev quaternaryStateRetainedMass (ρ : SubnormalizedState (Prod a b))
    (ψ : Prod a b → ℂ) : ℝ :=
  (rankOneMatrix ((jointQuaternaryRetainedProjector ρ).mulVec ψ)).trace.re

/-- The canonical subnormalized normalizer `Z = 1 - p_discarded`. -/
abbrev quaternaryNormalizer (ρ : SubnormalizedState (Prod a b)) : ℝ :=
  1 - quaternaryStateDiscardedMass ρ

/-- The quaternary normalizer is strictly positive. -/
theorem quaternaryNormalizer_pos (ρ : SubnormalizedState (Prod a b))
    (hd : 2 ≤ Fintype.card a) : 0 < quaternaryNormalizer ρ := by
  have hp := quaternaryDiscardedMass_le_inv_four_card (H := ρ.marginalA.matrix)
    ρ.marginalA.pos hd
  have hdR : (2 : ℝ) ≤ (Fintype.card a : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (Fintype.card a : ℝ) := by linarith
  have hinv : ((4 : ℝ) * (Fintype.card a : ℝ))⁻¹ ≤ 1 / 8 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (Fintype.card a : ℝ))).mpr
    nlinarith
  change 0 < 1 - quaternaryStateDiscardedMass ρ
  change quaternaryStateDiscardedMass ρ ≤ ((4 : ℝ) * (Fintype.card a : ℝ))⁻¹ at hp
  linarith

/-- The canonical quaternary truncation of an arbitrary subnormalized rank-one
source.  Its normalization is `Z = 1-p`, not retained mass `U`. -/
def quaternaryTruncatedState (ρ : SubnormalizedState (Prod a b))
    (ψ : Prod a b → ℂ) (hd : 2 ≤ Fintype.card a)
    (hρ : ρ.matrix = rankOneMatrix ψ) : SubnormalizedState (Prod a b) :=
  projectedSubnormalizedState ρ ψ (jointQuaternaryRetainedProjector ρ)
    hρ rfl rfl
    (sub_trace_sub_jointQuaternaryRetainedMass_eq_discardedMass ρ ψ hρ rfl rfl).symm
    rfl (quaternaryNormalizer_pos ρ hd)

@[simp]
theorem quaternaryTruncatedState_matrix (ρ : SubnormalizedState (Prod a b))
    (ψ : Prod a b → ℂ) (hd : 2 ≤ Fintype.card a)
    (hρ : ρ.matrix = rankOneMatrix ψ) :
    (quaternaryTruncatedState ρ ψ hd hρ).matrix =
      rankOneMatrix (projectedNormalizedAmplitude
        (jointQuaternaryRetainedProjector ρ) ψ (quaternaryNormalizer ρ)) := rfl

/-- Exact discarded-mass identity in terms of the original source weight `t`
and retained weight `U`. -/
theorem sourceTrace_sub_quaternaryRetainedMass
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ) {t U : ℝ}
    (hρ : ρ.matrix = rankOneMatrix ψ)
    (ht : (rankOneMatrix ψ).trace.re = t)
    (hU : quaternaryStateRetainedMass ρ ψ = U) :
    t - U = quaternaryStateDiscardedMass ρ :=
  sub_trace_sub_jointQuaternaryRetainedMass_eq_discardedMass ρ ψ hρ ht hU

/-- Exact distance of the canonical quaternary truncation, including the
zero-retained-weight case and the generalized-fidelity trace defect. -/
theorem purifiedDistance_quaternaryTruncatedState
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ)
    (hd : 2 ≤ Fintype.card a) (hρ : ρ.matrix = rankOneMatrix ψ) :
    ρ.purifiedDistance (quaternaryTruncatedState ρ ψ hd hρ) =
      Real.sqrt (quaternaryStateDiscardedMass ρ) := by
  unfold quaternaryTruncatedState
  exact purifiedDistance_projectedSubnormalizedState ρ ψ _
    (jointQuaternaryRetainedProjector_isHermitian ρ)
    (jointQuaternaryRetainedProjector_idempotent ρ)
    hρ rfl rfl
    (sub_trace_sub_jointQuaternaryRetainedMass_eq_discardedMass ρ ψ hρ rfl rfl).symm
    rfl (quaternaryNormalizer_pos ρ hd)

/-- Twice the truncation radius is at most `d^{-1/2}`. -/
theorem two_mul_purifiedDistance_quaternaryTruncatedState_le
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ)
    (hd : 2 ≤ Fintype.card a) (hρ : ρ.matrix = rankOneMatrix ψ) :
    2 * ρ.purifiedDistance (quaternaryTruncatedState ρ ψ hd hρ) ≤
      (Fintype.card a : ℝ) ^ (-(1 / 2) : ℝ) := by
  rw [purifiedDistance_quaternaryTruncatedState ρ ψ hd hρ]
  simpa [quaternaryStateDiscardedMass] using
    two_mul_sqrt_quaternaryDiscardedMass_le_rpow_neg_half ρ.marginalA.pos hd

/-- The truncation radius itself is at most `d^{-1/2}`. -/
theorem purifiedDistance_quaternaryTruncatedState_le_dimension
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ)
    (hd : 2 ≤ Fintype.card a) (hρ : ρ.matrix = rankOneMatrix ψ) :
    ρ.purifiedDistance (quaternaryTruncatedState ρ ψ hd hρ) ≤
      (Fintype.card a : ℝ) ^ (-(1 / 2) : ℝ) := by
  have h := two_mul_purifiedDistance_quaternaryTruncatedState_le ρ ψ hd hρ
  have hnn : 0 ≤ ρ.purifiedDistance (quaternaryTruncatedState ρ ψ hd hρ) :=
    Real.sqrt_nonneg _
  have hrpow : 0 ≤ (Fintype.card a : ℝ) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- `radius ≤ 2 * radius ≤ d^{-1/2}`
  linarith

/-- Exact target weight: `U / Z`, where `U` is retained mass and `Z = 1-p`.
No retained-mass-only renormalization is hidden in this formula. -/
theorem quaternaryTruncatedState_trace_re
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ)
    (hd : 2 ≤ Fintype.card a) (hρ : ρ.matrix = rankOneMatrix ψ) :
    (quaternaryTruncatedState ρ ψ hd hρ).matrix.trace.re =
      quaternaryStateRetainedMass ρ ψ / quaternaryNormalizer ρ := by
  rw [quaternaryTruncatedState_matrix]
  exact projectedNormalizedAmplitude_trace_re ψ _ rfl (quaternaryNormalizer_pos ρ hd)

/-- Exact target trace defect.  If the original rank-one source has weight `t`,
then `1 - U/Z = (1-t)/Z`. -/
theorem one_sub_quaternaryTruncatedState_trace_re
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ) {t : ℝ}
    (hd : 2 ≤ Fintype.card a) (hρ : ρ.matrix = rankOneMatrix ψ)
    (ht : (rankOneMatrix ψ).trace.re = t) :
    1 - (quaternaryTruncatedState ρ ψ hd hρ).matrix.trace.re =
      (1 - t) / quaternaryNormalizer ρ := by
  rw [quaternaryTruncatedState_trace_re]
  have hmass := sub_trace_sub_jointQuaternaryRetainedMass_eq_discardedMass
    ρ ψ hρ ht (rfl :
      (rankOneMatrix ((jointQuaternaryRetainedProjector ρ).mulVec ψ)).trace.re =
        quaternaryStateRetainedMass ρ ψ)
  have hZ : quaternaryNormalizer ρ ≠ 0 := ne_of_gt (quaternaryNormalizer_pos ρ hd)
  change 1 - quaternaryStateRetainedMass ρ ψ / quaternaryNormalizer ρ = _
  field_simp [hZ]
  change quaternaryNormalizer ρ - quaternaryStateRetainedMass ρ ψ = 1 - t
  change 1 - quaternaryStateDiscardedMass ρ - quaternaryStateRetainedMass ρ ψ = 1 - t
  linarith

/-! ## Honest protocol-on-original error composition -/

/-- Generic two-radius transfer.  One radius pays for changing the protocol
input, and the second pays for comparing the candidate target back to the
original target. -/
theorem purifiedDistance_transfer_two_radius
    {s : Type w} [Fintype s] [DecidableEq s]
    (ρ τ : SubnormalizedState s) (E : MatrixMap s s)
    (hE : MatrixMap.TraceNonincreasingCP E) {r η : ℝ}
    (hr : ρ.purifiedDistance τ ≤ r)
    (hη : (τ.applyTraceNonincreasingCP E hE).purifiedDistance τ ≤ η) :
    (ρ.applyTraceNonincreasingCP E hE).purifiedDistance ρ ≤ η + 2 * r := by
  have hstep := (SubnormalizedState.purifiedDistance_mono_traceNonincreasingCP
    ρ τ E hE).trans hr
  have htri₁ := SubnormalizedState.purifiedDistance_triangle
    (ρ.applyTraceNonincreasingCP E hE) (τ.applyTraceNonincreasingCP E hE) ρ
  have htri₂ := SubnormalizedState.purifiedDistance_triangle
    (τ.applyTraceNonincreasingCP E hE) τ ρ
  have hr' : τ.purifiedDistance ρ ≤ r := by
    rw [SubnormalizedState.purifiedDistance_comm]
    exact hr
  linarith

/-- Applying a protocol designed for the canonical quaternary truncated target
to the original source costs `η + 2·√(discarded mass)`. -/
theorem quaternary_protocol_on_original
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ)
    (hd : 2 ≤ Fintype.card a) (hρ : ρ.matrix = rankOneMatrix ψ)
    (E : MatrixMap (Prod a b) (Prod a b))
    (hE : MatrixMap.TraceNonincreasingCP E) {η : ℝ}
    (hη : ((quaternaryTruncatedState ρ ψ hd hρ).applyTraceNonincreasingCP E hE).purifiedDistance
      (quaternaryTruncatedState ρ ψ hd hρ) ≤ η) :
    (ρ.applyTraceNonincreasingCP E hE).purifiedDistance ρ ≤
      η + 2 * Real.sqrt (quaternaryStateDiscardedMass ρ) := by
  have hd' := purifiedDistance_quaternaryTruncatedState ρ ψ hd hρ
  have h := purifiedDistance_transfer_two_radius ρ (quaternaryTruncatedState ρ ψ hd hρ)
    E hE (le_of_eq hd') hη
  simpa using h

/-- Final public-scale error bound for the honest protocol-on-original
composition: `η + 2·√(discarded mass) ≤ η + d^{-1/2}`. -/
theorem quaternary_protocol_on_original_le_dimension_rpow_neg_half
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ)
    (hd : 2 ≤ Fintype.card a) (hρ : ρ.matrix = rankOneMatrix ψ)
    (E : MatrixMap (Prod a b) (Prod a b))
    (hE : MatrixMap.TraceNonincreasingCP E) {η : ℝ}
    (hη : ((quaternaryTruncatedState ρ ψ hd hρ).applyTraceNonincreasingCP E hE).purifiedDistance
      (quaternaryTruncatedState ρ ψ hd hρ) ≤ η) :
    (ρ.applyTraceNonincreasingCP E hE).purifiedDistance ρ ≤
      η + (Fintype.card a : ℝ) ^ (-(1 / 2) : ℝ) := by
  have htransfer := quaternary_protocol_on_original ρ ψ hd hρ E hE hη
  have harith := two_mul_sqrt_quaternaryDiscardedMass_le_rpow_neg_half
    (H := ρ.marginalA.matrix) ρ.marginalA.pos hd
  have harith' : 2 * Real.sqrt (quaternaryStateDiscardedMass ρ) ≤
      (Fintype.card a : ℝ) ^ (-(1 / 2) : ℝ) := by
    simpa [quaternaryStateDiscardedMass] using harith
  linarith

/-! ## Explicit normalized-pure-source specialization -/

/-- Real scalar multiplication on a complex matrix as multiplication by the
coerced complex scalar. -/
theorem real_smul_matrix_eq_ofReal_smul {s : Type w} [Fintype s] [DecidableEq s]
    (t : ℝ) (X : CMatrix s) : t • X = (t : ℂ) • X := by
  ext i j
  simp [Complex.real_smul]

/-- Rank-one matrices of real-scaled vectors have the squared real scale. -/
theorem rankOneMatrix_ofReal_smul {s : Type w} [Fintype s] [DecidableEq s]
    (c : ℝ) (v : s → ℂ) :
    rankOneMatrix ((c : ℂ) • v) = ((c ^ 2 : ℝ) : ℂ) • rankOneMatrix v := by
  ext i j
  simp only [rankOneMatrix_apply, Pi.smul_apply, smul_eq_mul, star_mul,
    Complex.star_def, Matrix.smul_apply, Complex.ofReal_pow]
  rw [show (starRingEnd ℂ) (c : ℂ) = (c : ℂ) by simp]
  ring

/-- Amplitude of a normalized pure vector scaled to exact source weight `t`. -/
def scaledPureAmplitude {s : Type w} [Fintype s] [DecidableEq s]
    (Ψ : PureVector s) (t : ℝ) : s → ℂ :=
  ((Real.sqrt t : ℝ) : ℂ) • Ψ.amp

/-- The scaled pure amplitude represents exactly `ofStateScale Ψ.state t`. -/
theorem rankOneMatrix_scaledPureAmplitude {s : Type w} [Fintype s] [DecidableEq s]
    (Ψ : PureVector s) {t : ℝ} (ht0 : 0 ≤ t) :
    rankOneMatrix (scaledPureAmplitude Ψ t) = (t : ℂ) • Ψ.state.matrix := by
  rw [scaledPureAmplitude, rankOneMatrix_ofReal_smul, Real.sq_sqrt ht0]
  rfl

/-- Canonical quaternary truncation of the exactly weighted normalized pure
source `ofStateScale Ψ.state t`. -/
def quaternaryPureTruncatedState (Ψ : PureVector (Prod a b))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hd : 2 ≤ Fintype.card a) :
    SubnormalizedState (Prod a b) :=
  quaternaryTruncatedState
    (SubnormalizedState.ofStateScale Ψ.state t ht0 ht1)
    (scaledPureAmplitude Ψ t) hd (by
      rw [rankOneMatrix_scaledPureAmplitude Ψ ht0,
        SubnormalizedState.ofStateScale_matrix, real_smul_matrix_eq_ofReal_smul])

/-- The exact source weight remains `t`. -/
theorem quaternaryPureTruncatedState_source_trace_re
    (Ψ : PureVector (Prod a b)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (SubnormalizedState.ofStateScale Ψ.state t ht0 ht1).matrix.trace.re = t :=
  SubnormalizedState.ofStateScale_trace_re Ψ.state t ht0 ht1

/-- The exact source trace of the scaled amplitude is also `t`. -/
theorem scaledPureAmplitude_trace_re (Ψ : PureVector (Prod a b))
    {t : ℝ} (ht0 : 0 ≤ t) :
    (rankOneMatrix (scaledPureAmplitude Ψ t)).trace.re = t := by
  rw [rankOneMatrix_scaledPureAmplitude Ψ ht0, Matrix.trace_smul, Ψ.state.trace_eq_one]
  simp

/-- The target trace defect for an exactly `t`-weighted normalized pure source
is `(1-t)/Z`. -/
theorem one_sub_quaternaryPureTruncatedState_trace_re
    (Ψ : PureVector (Prod a b)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hd : 2 ≤ Fintype.card a) :
    1 - (quaternaryPureTruncatedState Ψ t ht0 ht1 hd).matrix.trace.re =
      (1 - t) / quaternaryNormalizer
        (SubnormalizedState.ofStateScale Ψ.state t ht0 ht1) := by
  unfold quaternaryPureTruncatedState
  exact one_sub_quaternaryTruncatedState_trace_re
    (SubnormalizedState.ofStateScale Ψ.state t ht0 ht1)
    (scaledPureAmplitude Ψ t) hd _ (scaledPureAmplitude_trace_re Ψ ht0)

/-- Distance bound for an exactly weighted normalized pure source. -/
theorem purifiedDistance_quaternaryPureTruncatedState_le
    (Ψ : PureVector (Prod a b)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hd : 2 ≤ Fintype.card a) :
    (SubnormalizedState.ofStateScale Ψ.state t ht0 ht1).purifiedDistance
      (quaternaryPureTruncatedState Ψ t ht0 ht1 hd) ≤
        (Fintype.card a : ℝ) ^ (-(1 / 2) : ℝ) :=
  purifiedDistance_quaternaryTruncatedState_le_dimension
    (SubnormalizedState.ofStateScale Ψ.state t ht0 ht1)
    (scaledPureAmplitude Ψ t) hd _

/-- Twice the radius for an exactly weighted normalized pure source. -/
theorem two_mul_purifiedDistance_quaternaryPureTruncatedState_le
    (Ψ : PureVector (Prod a b)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hd : 2 ≤ Fintype.card a) :
    2 * (SubnormalizedState.ofStateScale Ψ.state t ht0 ht1).purifiedDistance
      (quaternaryPureTruncatedState Ψ t ht0 ht1 hd) ≤
        (Fintype.card a : ℝ) ^ (-(1 / 2) : ℝ) :=
  two_mul_purifiedDistance_quaternaryTruncatedState_le
    (SubnormalizedState.ofStateScale Ψ.state t ht0 ht1)
    (scaledPureAmplitude Ψ t) hd _

/-- Protocol-on-original transfer for an exactly weighted normalized pure
source. -/
theorem quaternary_pure_protocol_on_original
    (Ψ : PureVector (Prod a b)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hd : 2 ≤ Fintype.card a) (E : MatrixMap (Prod a b) (Prod a b))
    (hE : MatrixMap.TraceNonincreasingCP E) {η : ℝ}
    (hη : ((quaternaryPureTruncatedState Ψ t ht0 ht1 hd).applyTraceNonincreasingCP
      E hE).purifiedDistance (quaternaryPureTruncatedState Ψ t ht0 ht1 hd) ≤ η) :
    ((SubnormalizedState.ofStateScale Ψ.state t ht0 ht1).applyTraceNonincreasingCP
      E hE).purifiedDistance (SubnormalizedState.ofStateScale Ψ.state t ht0 ht1) ≤
        η + 2 * Real.sqrt (quaternaryStateDiscardedMass
          (SubnormalizedState.ofStateScale Ψ.state t ht0 ht1)) := by
  unfold quaternaryPureTruncatedState at hη
  exact quaternary_protocol_on_original
    (SubnormalizedState.ofStateScale Ψ.state t ht0 ht1)
    (scaledPureAmplitude Ψ t) hd _ E hE hη

/-- The corresponding `η + d^{-1/2}` bound for a weighted normalized pure source. -/
theorem quaternary_pure_protocol_on_original_le_dimension_rpow_neg_half
    (Ψ : PureVector (Prod a b)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hd : 2 ≤ Fintype.card a) (E : MatrixMap (Prod a b) (Prod a b))
    (hE : MatrixMap.TraceNonincreasingCP E) {η : ℝ}
    (hη : ((quaternaryPureTruncatedState Ψ t ht0 ht1 hd).applyTraceNonincreasingCP
      E hE).purifiedDistance (quaternaryPureTruncatedState Ψ t ht0 ht1 hd) ≤ η) :
    ((SubnormalizedState.ofStateScale Ψ.state t ht0 ht1).applyTraceNonincreasingCP
      E hE).purifiedDistance (SubnormalizedState.ofStateScale Ψ.state t ht0 ht1) ≤
        η + (Fintype.card a : ℝ) ^ (-(1 / 2) : ℝ) := by
  have htransfer := quaternary_pure_protocol_on_original Ψ t ht0 ht1 hd E hE hη
  have harith := two_mul_sqrt_quaternaryDiscardedMass_le_rpow_neg_half
    (H := (SubnormalizedState.ofStateScale Ψ.state t ht0 ht1).marginalA.matrix)
    (SubnormalizedState.ofStateScale Ψ.state t ht0 ht1).marginalA.pos hd
  have harith' : 2 * Real.sqrt (quaternaryStateDiscardedMass
      (SubnormalizedState.ofStateScale Ψ.state t ht0 ht1)) ≤
      (Fintype.card a : ℝ) ^ (-(1 / 2) : ℝ) := by
    simpa [quaternaryStateDiscardedMass] using harith
  linarith

/-- The normalized retained pure vector, available under the explicit
positive-retained-weight hypothesis. -/
def quaternaryRetainedPure (ρ : SubnormalizedState (Prod a b))
    (ψ : Prod a b → ℂ) (hU : 0 < quaternaryStateRetainedMass ρ ψ) :
    PureVector (Prod a b) :=
  PureVector.normalize ((jointQuaternaryRetainedProjector ρ).mulVec ψ) hU

/-- Matrix of the normalized retained pure vector. -/
theorem quaternaryRetainedPure_state_matrix
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ)
    (hU : 0 < quaternaryStateRetainedMass ρ ψ) :
    (quaternaryRetainedPure ρ ψ hU).state.matrix =
      (((quaternaryStateRetainedMass ρ ψ)⁻¹ : ℝ) : ℂ) •
        rankOneMatrix ((jointQuaternaryRetainedProjector ρ).mulVec ψ) := by
  unfold quaternaryRetainedPure
  rw [PureVector.normalize_state_matrix _ hU]

/-- The canonical target is the normalized retained pure state scaled by its
exact weight `U/Z`. -/
theorem quaternaryTruncatedState_eq_scaledRetainedPure
    (ρ : SubnormalizedState (Prod a b)) (ψ : Prod a b → ℂ)
    (hd : 2 ≤ Fintype.card a) (hρ : ρ.matrix = rankOneMatrix ψ)
    (hU : 0 < quaternaryStateRetainedMass ρ ψ) :
    quaternaryTruncatedState ρ ψ hd hρ =
      SubnormalizedState.ofStateScale (quaternaryRetainedPure ρ ψ hU).state
        (quaternaryStateRetainedMass ρ ψ / quaternaryNormalizer ρ)
        (div_nonneg hU.le (quaternaryNormalizer_pos ρ hd).le)
        (by
          rw [← quaternaryTruncatedState_trace_re ρ ψ hd hρ]
          exact (quaternaryTruncatedState ρ ψ hd hρ).trace_le_one) := by
  apply SubnormalizedState.ext
  rw [SubnormalizedState.ofStateScale_matrix, real_smul_matrix_eq_ofReal_smul,
    quaternaryRetainedPure_state_matrix, quaternaryTruncatedState_matrix]
  unfold projectedNormalizedAmplitude
  rw [rankOneMatrix_ofReal_smul, smul_smul, ← Complex.ofReal_mul]
  have hZ := quaternaryNormalizer_pos ρ hd
  have hscalar : (((Real.sqrt (quaternaryNormalizer ρ))⁻¹) ^ 2 : ℝ) =
      (quaternaryStateRetainedMass ρ ψ / quaternaryNormalizer ρ) *
        (quaternaryStateRetainedMass ρ ψ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hZ.le]
    field_simp [ne_of_gt hU, ne_of_gt hZ]
  rw [hscalar]

end Truncation

end

end Quaternary

end SpectralBinning

end QIT

