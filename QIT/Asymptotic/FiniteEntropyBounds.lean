/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Asymptotic.FixedEpsilonAEP
public import QIT.Asymptotic.FixedSmoothMinEntropy.AEPAssembly
public import QIT.Information.Renyi.AlphaEntropyDimensionBound

/-!
# Dimension-uniform finite-block smooth entropy estimates

Finite-blocklength lower and upper bounds for the smooth conditional
min-entropy and the smooth conditional max-entropy on tensor powers, with an
error constant depending only on the local dimension of the conditioned
system and the smoothing radius, uniformly over all normalized input states
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1172-1180].

The constants are a documented source-derived alternative to the printed
`eta(eps)` curve: the dimension-uniform eta bound `2 * sqrt(card A) + 1`
replaces the state-dependent convergence parameter, which keeps the
normalized overhead vanishing at inverse-polynomial smoothing schedules
while remaining uniform over input states.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Dimension-uniform finite-AEP eta constant: twice the square root of the
conditioned system's cardinality plus one. -/
def finiteEntropyAEPUniformEta (a : Type u) [Fintype a] : ℝ :=
  2 * Real.sqrt (Fintype.card a : ℝ) + 1

/-- The finite-AEP error constant at the dimension-uniform eta. -/
def finiteAEPDelta_uniform (a : Type u) [Fintype a] (ε : ℝ) : ℝ :=
  finiteAEPDelta ε (finiteEntropyAEPUniformEta a)

theorem finiteEntropyAEPUniformEta_pos (a : Type u) [Fintype a] [Nonempty a] :
    0 < finiteEntropyAEPUniformEta a := by
  unfold finiteEntropyAEPUniformEta
  have hcard : 0 < (Fintype.card a : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr inferInstance)
  positivity

/-- Dimension-uniform finite-block smooth min-entropy lower bound: for every
normalized input state, every smoothing radius in `(0, 1)`, and every
blocklength above the assembly threshold, the normalized smooth conditional
min-entropy is at least the conditional von Neumann entropy minus the
dimension-uniform error divided by the square root of the blocklength. -/
theorem finiteNAEP_min_entropy_uniform
    (ρ : State (Prod a b)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (n : ℕ) (hn : (8 / 5 : ℝ) * log2 (2 / ε ^ 2) ≤ (n : ℝ)) :
    (1 / (n : ℝ)) *
        ρ.tensorPowerSubnormalizedSmoothConditionalMinEntropy ε n hε0.le hε1 ≥
      ρ.conditionalEntropy - finiteAEPDelta_uniform a ε / Real.sqrt (n : ℝ) := by
  have heta := ρ.finiteAEPEtaTrace_le_two_sqrt_card_add_one
  have hetapos : 0 < ρ.finiteAEPEtaTrace := lt_of_lt_of_le zero_lt_one ρ.one_le_finiteAEPEtaTrace
  have : Nonempty a := by
    obtain ⟨x⟩ := ρ.nonempty
    exact ⟨x.1⟩
  have huniformpos : 0 < finiteEntropyAEPUniformEta a :=
    finiteEntropyAEPUniformEta_pos a
  have hnz : (0 : ℝ) < (n : ℝ) := by
    have hthresh : 0 < (8 / 5 : ℝ) * log2 (2 / ε ^ 2) := by
      have hlogpos : 0 < log2 (2 / ε ^ 2) := by
        have hsq : (1 : ℝ) < 2 / ε ^ 2 :=
          (one_lt_div (by positivity : (0:ℝ) < ε ^ 2)).mpr (by
            have : ε ^ 2 < 1 := by nlinarith
            linarith)
        have hlog : 0 < Real.log (2 / ε ^ 2) :=
          Real.log_pos hsq
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        unfold log2
        exact div_pos hlog hlog2
      positivity
    by_contra hle
    simp only [not_lt] at hle
    nlinarith
  have hmain := State.finiteNAEP_statement_traceEta ρ ε hε0.le hε1 n
  have hunfold := hmain hε0 hn
  have hdelta : finiteAEPDelta ε ρ.finiteAEPEtaTrace ≤ finiteAEPDelta_uniform a ε := by
    unfold finiteAEPDelta_uniform
    exact finiteAEPDelta_mono_eta hetapos heta
  have hsqrtn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnz
  have hweaken :
      ρ.conditionalEntropy - finiteAEPDelta_uniform a ε / Real.sqrt (n : ℝ) ≤
      ρ.conditionalEntropy - finiteAEPDelta ε ρ.finiteAEPEtaTrace / Real.sqrt (n : ℝ) := by
    have hdiv : finiteAEPDelta ε ρ.finiteAEPEtaTrace / Real.sqrt (n : ℝ) ≤
        finiteAEPDelta_uniform a ε / Real.sqrt (n : ℝ) :=
      div_le_div_of_nonneg_right hdelta hsqrtn.le
    linarith
  exact le_trans hweaken hunfold

/-- Dimension-uniform finite-block smooth max-entropy upper bound: for every
normalized input state, every smoothing radius in `(0, 1)`, and every
blocklength above the assembly threshold, the normalized smooth conditional
max-entropy is at most the conditional von Neumann entropy plus the
dimension-uniform error divided by the square root of the blocklength. -/
theorem finiteNAEP_max_entropy_uniform
    [Nonempty a] [Nonempty b]
    (ρ : State (Prod a b)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (n : ℕ) (hn : (8 / 5 : ℝ) * log2 (2 / ε ^ 2) ≤ (n : ℝ)) :
    ρ.tensorPowerSubnormalizedSmoothConditionalMaxEntropyRate
        ε n hε0.le hε1 ≤
      ρ.conditionalEntropy + finiteAEPDelta_uniform a ε / Real.sqrt (n : ℝ) := by
  classical
  let Ω : PureVector (Prod (Prod a b) (Prod a b)) :=
    ρ.canonicalPurification.reindex (Equiv.prodComm (Prod a b) (Prod a b))
  let σ : State (Prod a (Prod a b)) := Ω.state.marginalAC
  have hAB : Ω.state.marginalAB = ρ :=
    State.canonicalAEPpurification_marginalAB ρ
  have hduality :
      ρ.tensorPowerSubnormalizedSmoothConditionalMaxEntropyRate
          ε n hε0.le hε1 =
        -σ.tensorPowerSubnormalizedSmoothConditionalMinEntropyRate
          ε n hε0.le hε1 := by
    have h :=
      PureVector.tensorPowerSubnormalizedSmoothConditionalMaxEntropyRate_marginalAB_eq_neg_min_marginalAC
        Ω hε0.le hε1 n
    rw [hAB] at h
    simpa [σ] using h
  have hentropyDual : σ.conditionalEntropy = -ρ.conditionalEntropy := by
    have h := State.PureVector.conditionalEntropy_marginalAB_eq_neg_marginalAC Ω
    rw [hAB] at h
    show Ω.state.marginalAC.conditionalEntropy = _
    linarith
  have hmin := finiteNAEP_min_entropy_uniform σ hε0 hε1 n hn
  rw [hduality]
  have hnz : (0 : ℝ) < (n : ℝ) := by
    have hthresh : 0 < (8 / 5 : ℝ) * log2 (2 / ε ^ 2) := by
      have hlogpos : 0 < log2 (2 / ε ^ 2) := by
        have hsq : (1 : ℝ) < 2 / ε ^ 2 :=
          (one_lt_div (by positivity : (0:ℝ) < ε ^ 2)).mpr (by
            have : ε ^ 2 < 1 := by nlinarith
            linarith)
        have hlog : 0 < Real.log (2 / ε ^ 2) :=
          Real.log_pos hsq
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        unfold log2
        exact div_pos hlog hlog2
      positivity
    by_contra hle
    simp only [not_lt] at hle
    nlinarith
  have hminrate : σ.conditionalEntropy -
      finiteAEPDelta_uniform a ε / Real.sqrt (n : ℝ) ≤
      σ.tensorPowerSubnormalizedSmoothConditionalMinEntropyRate
        ε n hε0.le hε1 := hmin
  have hterm :
      -σ.tensorPowerSubnormalizedSmoothConditionalMinEntropyRate
          ε n hε0.le hε1 ≤
        -σ.conditionalEntropy + finiteAEPDelta_uniform a ε / Real.sqrt (n : ℝ) := by
    linarith
  linarith

end

end QIT
