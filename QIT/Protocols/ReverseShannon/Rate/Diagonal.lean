/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import Mathlib.Data.Nat.Find
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Diagonal stage selection for the QRST direct rate

Abstract diagonal-selection infrastructure turning "for each stage `j`, from the
threshold `N j` on" bounds into statements about the single sequence obtained by
inserting the stage `stage n = Nat.findGreatest (N · ≤ n) n`.  Both the cost
limsup bound (EReal) and the error-term limit (real squeeze) are proved, keeping
everything about real-valued functions.

-/

@[expose] public section

open Filter
open scoped Topology

namespace QIT.ReverseShannonRate

noncomputable section

/-- The diagonal stage: the greatest `j ≤ n` whose threshold `N j` has already
been passed at `n` (and `0` if none has been passed). -/
def diagStage (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun j => N j ≤ n) n

/-- The diagonal stage tends to infinity: for every `J`, from `max (N J) J` on,
the stage is at least `J`.  (Monotonicity of `N` is not needed for this.) -/
theorem tendsto_diagStage_atTop (N : ℕ → ℕ) :
    Tendsto (diagStage N) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun J => ⟨max (N J) J, fun n hn => ?_⟩
  exact Nat.le_findGreatest (le_trans (Nat.le_max_right (N J) J) hn)
    (le_trans (Nat.le_max_left (N J) J) hn)

/-- Eventually the diagonal stage is admissible: for `n ≥ N 0` the stage value
satisfies its own threshold, `N (stage n) ≤ n`. -/
theorem eventually_diagStage_admissible (N : ℕ → ℕ) :
    ∀ᶠ n in atTop, N (diagStage N n) ≤ n := by
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  exact Nat.findGreatest_spec (P := fun j => N j ≤ n) (Nat.zero_le n) hn

section Diagonal

variable {C : ℝ} {N : ℕ → ℕ} {c e : ℕ → ℕ → ℝ} {μ ν : ℕ → ℝ}

/-- Diagonal cost bound.  If for every stage `j` and every `n ≥ N j` the
cost is at most `C + μ j`, and `μ → 0`, then the limsup along the diagonal stage
is at most `C` (real-valued, coerced to `EReal`).  Monotonicity of `N` is part of
the specified setting but is not needed: the argument only fixes an arbitrary
stage `J` and waits until `stage n ≥ J`. -/
theorem diag_limsup_le (_hNmono : Monotone N)
    (hbc : ∀ j, ∀ n ≥ N j, c j n ≤ C + μ j) (hμ : Tendsto μ atTop (𝓝 0)) :
    Filter.limsup (fun n => ((c (diagStage N n) n : ℝ) : EReal)) Filter.atTop ≤ C := by
  have hstage := tendsto_diagStage_atTop N
  have hkey := eventually_diagStage_admissible N
  have hbound : ∀ᶠ n in atTop,
      ((c (diagStage N n) n : ℝ) : EReal) ≤ ((C + μ (diagStage N n) : ℝ) : EReal) := by
    filter_upwards [hkey] with n hn
    exact EReal.coe_le_coe_iff.mpr (hbc _ n hn)
  have hconv : Tendsto (fun n => ((C + μ (diagStage N n) : ℝ) : EReal)) atTop (𝓝 (↑C : EReal)) := by
    have h1 : Tendsto (fun n : ℕ => C + μ (diagStage N n)) atTop (𝓝 (C + 0)) :=
      (hμ.comp hstage).const_add C
    have h2 : Tendsto (fun n : ℕ => C + μ (diagStage N n)) atTop (𝓝 C) := by
      simpa using h1
    exact (EReal.tendsto_coe).mpr h2
  have hle := Filter.limsup_le_limsup hbound
  rw [hconv.limsup_eq] at hle
  exact hle

/-- Diagonal error bound.  If for every stage `j` and every `n ≥ N j`
the error is at most `ν j`, errors are nonnegative, and `ν → 0`, then the error
along the diagonal stage tends to `0`.  (Nonnegativity `0 ≤ e j n` is the
explicit extra hypothesis, needed for the squeeze; error terms in the
construction satisfy it.) -/
theorem diag_tendsto_zero (_hNmono : Monotone N)
    (he : ∀ j, ∀ n ≥ N j, e j n ≤ ν j) (hge : ∀ j n, 0 ≤ e j n)
    (hν : Tendsto ν atTop (𝓝 0)) :
    Tendsto (fun n => e (diagStage N n) n) atTop (𝓝 0) := by
  have hstage := tendsto_diagStage_atTop N
  have hkey := eventually_diagStage_admissible N
  have hupper : ∀ᶠ n in atTop, e (diagStage N n) n ≤ ν (diagStage N n) := by
    filter_upwards [hkey] with n hn
    exact he _ n hn
  have hlower : ∀ᶠ n in atTop, (0 : ℝ) ≤ e (diagStage N n) n :=
    Filter.Eventually.of_forall fun n => hge _ _
  have hνstage : Tendsto (fun n => ν (diagStage N n)) atTop (𝓝 0) := hν.comp hstage
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hνstage hlower hupper

end Diagonal

end

end QIT.ReverseShannonRate
