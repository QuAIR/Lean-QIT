/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Asymptotic.MaxInformationAEP
public import QIT.Information.Entropy.Log2Lemmas

/-!
# QRST smoothing-radius schedule

The direct (achievability) part of the quantum reverse Shannon theorem
[BertaChristandlRenner2009Qrst, QRST_v18.tex:631-696] runs quantum state splitting
at smoothing radius `ε' = (1/6) β (n+1)^{-(|A|²−1)} − (1/3) |B|^{−n/2}` with per-block
smoothing error `δ = ε' / (n log₂ |B|)`, so that the total purified error is
`6 ε' + 2 |B|^{−n/2} = β (n+1)^{-(|A|²−1)}`.

The raw radius is only eventually positive and, because of the subtracted
exponential, is strictly *smaller* than the canonical polynomial radius with the
same numerator.  The finite-block smooth max-information AEP interface
`finiteNAEP_max_information_uniform_o_of_ge` needs an eventual lower bound with a
smaller numerator together with an all-`n` positivity / `< 1` premise.  This file
therefore patches the finite prefix by taking the maximum with the half-numerator
radius `β / (12 (n+1)^k)`, and proves the elementary real facts needed downstream.

-/

@[expose] public section

open Filter
open scoped Topology

namespace QIT.ReverseShannonRate

noncomputable section

universe u v

section Schedule

/-- The polynomial exponent of the CKR post-selection factor, `k = |A|² − 1`. -/
def ckrPolyExponent (a : Type*) [Fintype a] : ℕ := (Fintype.card a) ^ 2 - 1

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty b]

/-- The source's raw smoothing radius
`(1/6) β (n+1)^{−k} − (1/3) |B|^{−n/2}` with `k = |A|² − 1`
[BertaChristandlRenner2009Qrst, QRST_v18.tex:631-696]. -/
def rawRadius (a : Type u) [Fintype a] (b : Type v) [Fintype b] (β : ℝ) (n : ℕ) : ℝ :=
  β / (6 * ((n : ℝ) + 1) ^ (ckrPolyExponent a)) -
    (1 / 3) * ((Fintype.card b : ℝ)) ^ (-(n : ℝ) / 2)

/-- The patched schedule: the raw radius floored at the half-numerator canonical
polynomial radius `β / (12 (n+1)^k)`.  The floor repairs the finite prefix where the
raw radius is below that bound (in particular where it is still negative). -/
def scheduleRadius (a : Type u) [Fintype a] (b : Type v) [Fintype b] (β : ℝ) (n : ℕ) : ℝ :=
  max (rawRadius a b β n) ((β / 2) / (6 * ((n : ℝ) + 1) ^ (ckrPolyExponent a)))

/-- The per-block smoothing error `δ_n = ε'_n / (n log₂ |B|)` of
[BertaChristandlRenner2009Qrst, QRST_v18.tex:631-696], with the patched radius. -/
def blockDelta (a : Type u) [Fintype a] (b : Type v) [Fintype b] (β : ℝ) (n : ℕ) : ℝ :=
  scheduleRadius a b β n / ((n : ℝ) * log2 (Fintype.card b : ℝ))

theorem dimTail_nonneg (b : Type v) [Fintype b] (n : ℕ) :
    (0 : ℝ) ≤ ((Fintype.card b : ℝ)) ^ (-(n : ℝ) / 2) :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- The canonical polynomial factor `(n+1)^k` is at least one. -/
theorem one_le_poly_factor (a : Type u) [Fintype a] (n : ℕ) :
    (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (ckrPolyExponent a) := by
  exact_mod_cast Nat.one_le_pow (ckrPolyExponent a) (n + 1) (by omega)

theorem poly_factor_pos (a : Type u) [Fintype a] (n : ℕ) :
    (0 : ℝ) < ((n : ℝ) + 1) ^ (ckrPolyExponent a) :=
  lt_of_lt_of_le zero_lt_one (one_le_poly_factor a n)

/-- The dimension tail `|B|^{−n/2}` written as a real exponential. -/
theorem dimTail_eq_exp (b : Type v) [Fintype b] [Nonempty b] (n : ℕ) :
    ((Fintype.card b : ℝ)) ^ (-(n : ℝ) / 2) =
      Real.exp (-(Real.log (Fintype.card b : ℝ) / 2) * (n : ℝ)) := by
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < Fintype.card b)]
  congr 1
  ring

/-- Exponential beats polynomial: for `|B| ≥ 2` the product
`(n+1)^k |B|^{−n/2}` tends to zero. -/
theorem tendsto_poly_mul_dimTail (b : Type v) [Fintype b] (k : ℕ)
    (hb : 1 < Fintype.card b) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ k * ((Fintype.card b : ℝ)) ^ (-(n : ℝ) / 2))
      atTop (nhds 0) := by
  have hnonempty : Nonempty b := Fintype.card_pos_iff.mp (by omega)
  have hdb : (1 : ℝ) < Fintype.card b := by exact_mod_cast hb
  let c : ℝ := Real.log (Fintype.card b : ℝ) / 2
  have hc : 0 < c := div_pos (Real.log_pos hdb) (by norm_num)
  have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) c hc
  have hsucc : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hcomp := hbase.comp hsucc
  have heq : (fun n : ℕ => ((n : ℝ) + 1) ^ k *
      ((Fintype.card b : ℝ)) ^ (-(n : ℝ) / 2)) =
      fun n : ℕ => Real.exp c * (((n : ℝ) + 1) ^ (k : ℝ) *
        Real.exp (-c * ((n : ℝ) + 1))) := by
    funext n
    rw [dimTail_eq_exp b n, ← Real.rpow_natCast]
    have hexp : Real.exp (-(Real.log (Fintype.card b : ℝ) / 2) * (n : ℝ)) =
        Real.exp c * Real.exp (-c * ((n : ℝ) + 1)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [c]
      ring
    rw [hexp]
    ring
  rw [heq]
  simpa only [Function.comp_apply, mul_zero] using hcomp.const_mul (Real.exp c)

/-- Pure algebra: the gap between the raw radius and the half-numerator radius,
as a single fraction. -/
private theorem rawRadius_algebra (β X E : ℝ) (hX : 0 < X) :
    β / (6 * X) - (1 / 3) * E - (β / 2) / (6 * X) = (β - 4 * X * E) / (12 * X) := by
  field_simp [hX.ne']
  ring

/-! ### (1.1) The source's error identity -/

/-- The error identity for the raw schedule: six times the raw radius
plus twice the dimension tail is exactly the post-selection budget
`β (n+1)^{−k}`.  Hence choosing `ε = ε'` and `δ = ε' / (n log₂ |B|)` in the state
splitting bound gives total purified error `6 ε' + 2 |B|^{−n/2} = β (n+1)^{−k}`. -/
theorem six_mul_rawRadius_add_two_mul_dimTail (a : Type u) [Fintype a]
    (b : Type v) [Fintype b] (β : ℝ) (n : ℕ) :
    6 * rawRadius a b β n + 2 * ((Fintype.card b : ℝ)) ^ (-(n : ℝ) / 2) =
      β / ((n : ℝ) + 1) ^ (ckrPolyExponent a) := by
  have h6 : (6 : ℝ) * (β / (6 * ((n : ℝ) + 1) ^ (ckrPolyExponent a))) =
      β / ((n : ℝ) + 1) ^ (ckrPolyExponent a) := by
    field_simp
  have h13 : (6 : ℝ) * ((1 / 3 : ℝ) * ((Fintype.card b : ℝ)) ^ (-(n : ℝ) / 2)) =
      2 * ((Fintype.card b : ℝ)) ^ (-(n : ℝ) / 2) := by
    rw [← mul_assoc]
    norm_num
  rw [rawRadius, mul_sub, h6, h13]
  ring

/-! ### (1.2) The exponential-beats-polynomial step -/

/-- For `0 < β` and `|B| ≥ 2`, the raw radius is eventually at least the
half-numerator canonical radius `β / (12 (n+1)^k)`.  The proof is the
exponential-beats-polynomial limit `tendsto_poly_mul_dimTail`: the gap equals
`(β − 4 (n+1)^k |B|^{−n/2}) / (12 (n+1)^k)`. -/
theorem eventually_halfPoly_le_rawRadius (a : Type u) [Fintype a]
    (b : Type v) [Fintype b] {β : ℝ} (hβ0 : 0 < β) (hb : 2 ≤ Fintype.card b) :
    ∀ᶠ n : ℕ in atTop, (β / 2) / (6 * ((n : ℝ) + 1) ^ (ckrPolyExponent a)) ≤
      rawRadius a b β n := by
  have ht := tendsto_poly_mul_dimTail b (ckrPolyExponent a) (by omega)
  have hev : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + 1) ^ (ckrPolyExponent a) * ((Fintype.card b : ℝ)) ^ (-(n : ℝ) / 2) <
        β / 4 :=
    ht.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < β / 4))
  filter_upwards [hev] with n hn
  have hX := poly_factor_pos a n
  have hid := rawRadius_algebra β (((n : ℝ) + 1) ^ (ckrPolyExponent a))
    (((Fintype.card b : ℝ)) ^ (-(n : ℝ) / 2)) hX
  have hnonneg : (0 : ℝ) ≤
      (β - 4 * ((n : ℝ) + 1) ^ (ckrPolyExponent a) *
        ((Fintype.card b : ℝ)) ^ (-(n : ℝ) / 2)) / (12 * ((n : ℝ) + 1) ^ (ckrPolyExponent a)) := by
    apply div_nonneg _ (by positivity)
    linarith
  have hgap : (0 : ℝ) ≤ β / (6 * ((n : ℝ) + 1) ^ (ckrPolyExponent a)) -
      (1 / 3) * ((Fintype.card b : ℝ)) ^ (-(n : ℝ) / 2) -
      (β / 2) / (6 * ((n : ℝ) + 1) ^ (ckrPolyExponent a)) := by
    rw [hid]
    exact hnonneg
  rw [rawRadius]
  linarith

/-! ### (1.3) The schedule agrees with the raw radius eventually -/

/-- For `0 < β` and `|B| ≥ 2`, the patched schedule agrees with the
source's raw radius from some blocklength on. -/
theorem eventually_scheduleRadius_eq_rawRadius (a : Type u) [Fintype a]
    (b : Type v) [Fintype b] {β : ℝ} (hβ0 : 0 < β) (hb : 2 ≤ Fintype.card b) :
    ∀ᶠ n in atTop, scheduleRadius a b β n = rawRadius a b β n :=
  (eventually_halfPoly_le_rawRadius a b hβ0 hb).mono fun _ h => max_eq_left h

/-! ### (1.4) All-`n` positivity and the `< 1` premise -/

/-- The schedule is bounded below by the half-numerator radius for every `n`. -/
theorem halfPoly_le_scheduleRadius (a : Type u) [Fintype a] (b : Type v) [Fintype b]
    (β : ℝ) (n : ℕ) :
    (β / 2) / (6 * ((n : ℝ) + 1) ^ (ckrPolyExponent a)) ≤ scheduleRadius a b β n := by
  unfold scheduleRadius
  exact le_max_right _ _

/-- **(1.4, positivity)** The schedule is strictly positive for every `n`. -/
theorem scheduleRadius_pos (a : Type u) [Fintype a] (b : Type v) [Fintype b]
    {β : ℝ} (hβ0 : 0 < β) (n : ℕ) : 0 < scheduleRadius a b β n :=
  lt_of_lt_of_le
    (div_pos (div_pos hβ0 (by norm_num : (0 : ℝ) < 2)) (by positivity))
    (halfPoly_le_scheduleRadius a b β n)

/-- **(1.4, `< 1`)** For `β ≤ 1` the schedule is strictly below one for every `n`. -/
theorem scheduleRadius_lt_one (a : Type u) [Fintype a] (b : Type v) [Fintype b]
    {β : ℝ} (hβ1 : β ≤ 1) (n : ℕ) :
    scheduleRadius a b β n < 1 := by
  have hp := one_le_poly_factor a n
  have hX := poly_factor_pos a n
  have hE := dimTail_nonneg b n
  unfold scheduleRadius
  apply max_lt
  · have h1 : β / (6 * ((n : ℝ) + 1) ^ (ckrPolyExponent a)) ≤ (1 : ℝ) / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [rawRadius]
    have h16 : ((1 : ℝ) / 6) < 1 := by norm_num
    linarith
  · have h2 : (β / 2) / (6 * ((n : ℝ) + 1) ^ (ckrPolyExponent a)) ≤ (1 : ℝ) / 2 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h3 : ((1 : ℝ) / 2 / 6) < 1 := by norm_num
    linarith

/-- The raw radius never exceeds the canonical polynomial radius with the same
numerator. -/
theorem rawRadius_le_poly (a : Type u) [Fintype a] (b : Type v) [Fintype b]
    (β : ℝ) (n : ℕ) :
    rawRadius a b β n ≤ β / (6 * ((n : ℝ) + 1) ^ (ckrPolyExponent a)) := by
  have hE := dimTail_nonneg b n
  rw [rawRadius]
  linarith

/-! ### (1.5) The per-block smoothing error -/

theorem log2_card_pos (b : Type v) [Fintype b] (hb : 2 ≤ Fintype.card b) :
    0 < log2 (Fintype.card b : ℝ) := by
  have h2 : log2 (2 : ℝ) ≤ log2 (Fintype.card b : ℝ) :=
    log2_mono_of_pos (by norm_num) (by exact_mod_cast hb)
  rw [log2_two] at h2
  linarith

/-- The source's per-block smoothing error `δ_n = ε'_n / (n log₂ |B|)`
satisfies `δ_n · n · log₂ |B| = ε'_n`, so that the `δ n log₂ |B|` error term of the
state splitting bound is exactly the radius.  Hypotheses: `n ≥ 1` and `|B| ≥ 2`
(so `log₂ |B| ≠ 0`). -/
theorem blockDelta_mul_n_log2 (a : Type u) [Fintype a] (b : Type v) [Fintype b]
    (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b) :
    blockDelta a b β n * (n : ℝ) * log2 (Fintype.card b : ℝ) = scheduleRadius a b β n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hlog := log2_card_pos b hb
  have hid : scheduleRadius a b β n / ((n : ℝ) * log2 (Fintype.card b : ℝ)) *
      ((n : ℝ) * log2 (Fintype.card b : ℝ)) = scheduleRadius a b β n :=
    div_mul_cancel₀ _ (mul_ne_zero hn0 hlog.ne')
  calc blockDelta a b β n * (n : ℝ) * log2 (Fintype.card b : ℝ)
      = scheduleRadius a b β n / ((n : ℝ) * log2 (Fintype.card b : ℝ)) *
          ((n : ℝ) * log2 (Fintype.card b : ℝ)) := by rw [blockDelta]; ring
    _ = scheduleRadius a b β n := hid

/-! ### The degenerate case `|B| = 1` -/

/-- For `|B| = 1` and `β ≤ 1` the raw radius is at most `-1/6` for *every*
blocklength, so no positivity premise can ever be repaired by a threshold: the
schedule is not an admissible smoothing radius in this degenerate case. -/
theorem rawRadius_of_card_one_le (a : Type u) [Fintype a] (b : Type v) [Fintype b]
    {β : ℝ} (hβ1 : β ≤ 1) (hcard : Fintype.card b = 1) (n : ℕ) :
    rawRadius a b β n ≤ -(1 / 6 : ℝ) := by
  have hc : ((Fintype.card b : ℕ) : ℝ) = 1 := Nat.cast_eq_one.mpr hcard
  have hE : ((Fintype.card b : ℝ)) ^ (-(n : ℝ) / 2) = 1 := by
    simp [hc]
  have hp := one_le_poly_factor a n
  have h1 : β / (6 * ((n : ℝ) + 1) ^ (ckrPolyExponent a)) ≤ (1 : ℝ) / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [rawRadius, hE]
  linarith

end Schedule

end

end QIT.ReverseShannonRate
