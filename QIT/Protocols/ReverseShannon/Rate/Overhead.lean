/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Information.Entropy.Log2Lemmas
public import QIT.Protocols.ReverseShannon.Rate.Schedule

/-!
# Overhead limits for the QRST direct rate

Generic real limits behind the vanishing-rate overhead of the QRST direct construction
[BertaChristandlRenner2009Qrst, QRST_v18.tex:698-719]: the post-selection polynomials
`log₂ (n+1)`, the `log₂ n` and `log₂ log₂ |B|^n` terms of `χ`, the `2 / n` ceiling slack,
and the `log₂ (1/ε'_n) ≤ log₂ (12/β) + k log₂ (n+1)` growth of the inverse radius.  They
are collected into one sum `overheadSum` whose rate tends to zero.

-/

@[expose] public section

open Filter
open scoped Topology

namespace QIT.ReverseShannonRate

universe u v

noncomputable section

/-! ### Base-two logarithm helpers -/

/-- Quotient rule for the base-two logarithm away from zero (both arguments: the
mathlib convention `log 0 = 0` breaks the rule at `x = 0`). -/
theorem log2_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : log2 (x / y) = log2 x - log2 y := by
  unfold log2
  rw [Real.log_div hx hy]
  ring

/-- Natural powers linearize under the base-two logarithm. -/
theorem log2_natCast_pow (x : ℝ) (n : ℕ) : log2 (x ^ n) = (n : ℝ) * log2 x := by
  unfold log2
  rw [Real.log_pow]
  ring

/-- The base-two logarithm is nonnegative on `[1, ∞)`. -/
theorem log2_nonneg_of_one_le {x : ℝ} (hx : 1 ≤ x) : 0 ≤ log2 x := by
  unfold log2
  exact div_nonneg (Real.log_nonneg hx) (Real.log_pos one_lt_two).le

/-! ### The individual overhead limits -/

/-- `log₂ n / n → 0`. -/
theorem tendsto_log2_natCast_div_natCast :
    Tendsto (fun n : ℕ => log2 (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hreal : Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := (hreal.comp tendsto_natCast_atTop_atTop).const_mul (1 / Real.log 2)
  have heq : (fun n : ℕ => log2 (n : ℝ) / (n : ℝ)) =
      fun n : ℕ => (1 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) := by
    funext n
    unfold log2
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [heq]
  simpa using h

/-- `log₂ (n+1) / n → 0`. -/
theorem tendsto_log2_natCast_add_one_div_natCast :
    Tendsto (fun n : ℕ => log2 ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hlo : ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) ≤ log2 ((n : ℝ) + 1) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_nonneg (log2_nonneg_of_one_le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)) hn0.le
  have hhi : ∀ᶠ n : ℕ in Filter.atTop, log2 ((n : ℝ) + 1) / (n : ℝ) ≤
      ((1 : ℝ) + log2 (n : ℝ)) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hle : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have h2 : log2 ((n : ℝ) + 1) ≤ log2 (2 * (n : ℝ)) :=
      log2_mono_of_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1) hle
    have hmul : log2 (2 * (n : ℝ)) = 1 + log2 (n : ℝ) := by
      rw [log2_mul (by norm_num) (ne_of_gt hn0), log2_two]
    rw [hmul] at h2
    exact div_le_div_of_nonneg_right h2 hn0.le
  have hupper : Tendsto (fun n : ℕ => ((1 : ℝ) + log2 (n : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1).add
      tendsto_log2_natCast_div_natCast
    simpa only [add_div, add_zero] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper hlo hhi

/-- For every fixed natural exponent `m`, `log₂ ((n+1)^m) / n → 0`. -/
theorem tendsto_log2_pow_div_natCast (m : ℕ) :
    Tendsto (fun n : ℕ => log2 (((n : ℝ) + 1) ^ m) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have heq : (fun n : ℕ => log2 (((n : ℝ) + 1) ^ m) / (n : ℝ)) =
      fun n : ℕ => (m : ℝ) * (log2 ((n : ℝ) + 1) / (n : ℝ)) := by
    funext n
    rw [log2_natCast_pow, mul_div_assoc]
  rw [heq]
  simpa using tendsto_log2_natCast_add_one_div_natCast.const_mul (m : ℝ)

theorem log2_card_ge_two_pos {d : ℕ} (hd : 2 ≤ d) : 0 < log2 (d : ℝ) := by
  have h := log2_mono_of_pos (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd)
  rw [log2_two] at h
  linarith

/-- For `d ≥ 2`, `log₂ (log₂ (d ^ n)) / n → 0`; more generally any fixed additive constant
inside the numerator (the `+ log₂ 5` of the overhead) is allowed. -/
theorem tendsto_log2_log2_pow_add_div_natCast {d : ℕ} (hd : 2 ≤ d) (C : ℝ) :
    Tendsto (fun n : ℕ => (log2 (log2 ((d : ℝ) ^ n)) + C) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  have hlogd := log2_card_ge_two_pos hd
  have heq : (fun n : ℕ => (log2 (log2 ((d : ℝ) ^ n)) + C) / (n : ℝ)) =ᶠ[Filter.atTop]
      (fun n : ℕ => ((log2 (n : ℝ) + log2 (log2 (d : ℝ))) + C) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [log2_natCast_pow, log2_mul (ne_of_gt hn0) (ne_of_gt hlogd)]
  refine Tendsto.congr' heq.symm ?_
  have h := (tendsto_log2_natCast_div_natCast.add
      (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (log2 (log2 (d : ℝ))))).add
    (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) C)
  simpa only [add_div, add_assoc, add_zero] using h

/-- The `+ log₂ 5` form used by the overhead. -/
theorem tendsto_log2_log2_pow_add_log2_five_div_natCast {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ => (log2 (log2 ((d : ℝ) ^ n)) + log2 5) / (n : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_log2_log2_pow_add_div_natCast hd (log2 5)

/-- The ceiling slack: `2⌈q n⌉ / n ≤ 2 q n / n + 2 / n` for `n ≥ 1`. -/
theorem two_mul_ceil_div_le (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    2 * (⌈q n⌉ : ℝ) / (n : ℝ) ≤ 2 * q n / (n : ℝ) + 2 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hceil : (⌈q n⌉ : ℝ) ≤ q n + 1 := (Int.ceil_lt_add_one (q n)).le
  have h : 2 * (⌈q n⌉ : ℝ) / (n : ℝ) ≤ 2 * (q n + 1) / (n : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hceil (by norm_num)) hn0.le
  calc 2 * (⌈q n⌉ : ℝ) / (n : ℝ) ≤ 2 * (q n + 1) / (n : ℝ) := h
    _ = 2 * q n / (n : ℝ) + 2 / (n : ℝ) := by rw [mul_add, add_div, mul_one]

/-- The inverse of the patched radius grows at most logarithmically in the blocklength,
with the explicit constant `log₂ (12/β)`: this holds for **every** `n`, not only
eventually. -/
theorem log2_inv_scheduleRadius_le (a : Type u) [Fintype a] (b : Type v) [Fintype b]
    {β : ℝ} (hβ0 : 0 < β) (n : ℕ) :
    log2 (1 / scheduleRadius a b β n) ≤
      log2 (12 / β) + (ckrPolyExponent a : ℝ) * log2 ((n : ℝ) + 1) := by
  have hpos := scheduleRadius_pos a b hβ0 n
  have hge := halfPoly_le_scheduleRadius a b β n
  have hlow : (0 : ℝ) < (β / 2) / (6 * ((n : ℝ) + 1) ^ (ckrPolyExponent a)) :=
    div_pos (div_pos hβ0 (by norm_num : (0 : ℝ) < 2)) (by positivity)
  have hXne : ((n : ℝ) + 1) ^ (ckrPolyExponent a : ℕ) ≠ 0 := ne_of_gt (poly_factor_pos a n)
  have hinv : 1 / scheduleRadius a b β n ≤
      1 / ((β / 2) / (6 * ((n : ℝ) + 1) ^ (ckrPolyExponent a))) :=
    one_div_le_one_div_of_le hlow hge
  have hid : 1 / ((β / 2) / (6 * ((n : ℝ) + 1) ^ (ckrPolyExponent a))) =
      12 * ((n : ℝ) + 1) ^ (ckrPolyExponent a) / β := by
    rw [div_div, one_div_div]
    congr 1
    ring
  rw [hid] at hinv
  calc log2 (1 / scheduleRadius a b β n) ≤
        log2 (12 * ((n : ℝ) + 1) ^ (ckrPolyExponent a) / β) :=
      log2_mono_of_pos (one_div_pos.mpr hpos) hinv
    _ = log2 (12 / β) + (ckrPolyExponent a : ℝ) * log2 ((n : ℝ) + 1) := by
      rw [log2_div (by positivity : (12 : ℝ) * ((n : ℝ) + 1) ^ (ckrPolyExponent a) ≠ 0)
          hβ0.ne', log2_mul (by norm_num) hXne, log2_natCast_pow,
        log2_div (by norm_num : (12 : ℝ) ≠ 0) hβ0.ne']
      ring

/-! ### The combined overhead -/

/-- All vanishing-rate overhead terms of the QRST direct construction in one numerator:
the post-selection polynomial `log₂ ((n+1)^m)`, the `log₂ n` and `log₂ log₂ |B|^n + log₂ 5`
terms of `χ`, and the radius growth `C + k log₂ (n+1)` (where `C = 2 log₂ (12/β)` and `k`
is the CKR exponent). -/
def overheadSum (C : ℝ) (k m d : ℕ) (n : ℕ) : ℝ :=
  log2 (((n : ℝ) + 1) ^ m) + log2 (n : ℝ) + (log2 (log2 ((d : ℝ) ^ n)) + log2 5) +
    (C + (k : ℝ) * log2 ((n : ℝ) + 1))

/-- The combined overhead has zero rate. -/
theorem tendsto_overheadSum_div {C : ℝ} {k m d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ => overheadSum C k m d n / (n : ℝ)) Filter.atTop (nhds 0) := by
  have h1 := tendsto_log2_pow_div_natCast m
  have h2 := tendsto_log2_natCast_div_natCast
  have h3 := tendsto_log2_log2_pow_add_log2_five_div_natCast hd
  have h4 : Tendsto (fun n : ℕ => (C + (k : ℝ) * log2 ((n : ℝ) + 1)) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have hk : Tendsto (fun n : ℕ => (k : ℝ) * log2 ((n : ℝ) + 1) / (n : ℝ))
        Filter.atTop (nhds 0) := by
      simpa only [mul_div_assoc, mul_zero] using
        tendsto_log2_natCast_add_one_div_natCast.const_mul (k : ℝ)
    simpa only [add_div, add_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) C).add hk
  have h := ((h1.add h2).add h3).add h4
  unfold overheadSum
  simpa only [add_div, add_assoc, add_zero] using h

/-- **Combined lemma.**  If `f n = g n + (sum of the overhead terms)` eventually, then
`(f n − g n) / n → 0`. -/
theorem tendsto_sub_div_of_eventually_eq_add_overheadSum (f g : ℕ → ℝ) (C : ℝ) (k m d : ℕ)
    (hd : 2 ≤ d) (heq : ∀ᶠ n in Filter.atTop, f n = g n + overheadSum C k m d n) :
    Tendsto (fun n => (f n - g n) / (n : ℝ)) Filter.atTop (nhds 0) := by
  refine Tendsto.congr' ?_ (tendsto_overheadSum_div (C := C) (k := k) (m := m) (d := d) hd)
  filter_upwards [heq] with n hn
  rw [hn]
  ring

/-- One-sided form: if `f n − g n` is eventually bounded above by the overhead, then
`limsup ((f n − g n) / n) ≤ 0`. -/
theorem limsup_sub_div_le_zero_of_le_overheadSum (f g : ℕ → ℝ) (C : ℝ) (k m d : ℕ)
    (hd : 2 ≤ d) (hle : ∀ᶠ n in Filter.atTop, f n - g n ≤ overheadSum C k m d n) :
    Filter.limsup (fun n => ((f n - g n) / (n : ℝ) : EReal)) Filter.atTop ≤ 0 := by
  have htend := tendsto_overheadSum_div (C := C) (k := k) (m := m) (d := d) hd
  have hco : Filter.Tendsto (fun n : ℕ => ((overheadSum C k m d n / (n : ℝ) : ℝ) : EReal))
      Filter.atTop (nhds ((0 : ℝ) : EReal)) :=
    (EReal.tendsto_coe).mpr htend
  have h : ∀ᶠ n in Filter.atTop, ((f n - g n) / (n : ℝ) : EReal) ≤
      ((overheadSum C k m d n / (n : ℝ) : ℝ) : EReal) := by
    filter_upwards [hle] with n hn
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right hn (by positivity))
  refine (Filter.limsup_le_limsup h).trans ?_
  rw [Filter.Tendsto.limsup_eq hco]
  simp

end

end QIT.ReverseShannonRate
