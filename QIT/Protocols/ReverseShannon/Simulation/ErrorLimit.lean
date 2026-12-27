/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Simulation.PostSelection
public import QIT.Protocols.ReverseShannon.Rate.Diagonal

/-!
# Reverse Shannon simulation — Error Limit
-/

@[expose] public section

open QIT QIT.ReverseShannonSimulation TeleportationSimulation
open QIT.ReverseShannonEstimates
open QIT.ReverseShannonRate
open scoped ComplexOrder MatrixOrder BigOperators

namespace QIT.ReverseShannonPostSelection

noncomputable section

universe u v w x y z s t p

variable {a : Type u} {b : Type v} {q : Type w} {tA : Type x} {tB : Type y}
  {ea : Type z} {eb : Type s} {pa : Type t} {pb : Type p}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
variable [Fintype q] [DecidableEq q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]

section Asymptotic

variable [Nonempty b]
variable (N : Channel a b)

/-- Asymptotic channel-level corollary for arbitrary shared-permutation laws:
if for each blocklength `n ≥ 1` a state-splitting protocol exists on the fixed
CKR source with the raw-radius source-schedule envelope, and if the
permutation-law L1 defect tends to zero, then the randomly permuted simulator
channel converges to `N^⊗n` in full diamond norm. -/
theorem tendsto_randomlyPermuted_ckrStateSplittingSimulationChannel_rawRadius_diamondNorm
    {β : ℕ → ℝ}
    (hβ : Filter.Tendsto β Filter.atTop (nhds 0))
    (r : (n : ℕ) → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)), 0 ≤ r n σ)
    (hrsum : ∀ n : ℕ, ∑ σ, r n σ = 1)
    (hL1 : Filter.Tendsto (fun n : ℕ => permutationL1Defect n (r n))
      Filter.atTop (nhds 0))
    (P : (n : ℕ) → StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (Prod (TensorPower a n) (ckrPurifyingRegister a n))
      q tA tB ea eb pa pb (FiniteBlock.ckrStateSplittingSourceVector N n) 1)
    (hb : 2 ≤ Fintype.card b)
    (hP : ∀ n : ℕ, 1 ≤ n → (P n).purifiedError ≤
      stateSplittingErrorEnvelope b n (rawRadius a b (β n) n) (rawRadius a b (β n) n)
        (rawRadius a b (β n) n / ((n : ℝ) * log2 (Fintype.card b : ℝ)))) :
    Filter.Tendsto
      (fun n : ℕ => (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n
          (ckrStateSplittingSimulationChannel N n (P n))
          (r n) (hr n) (hrsum n)))
      Filter.atTop (nhds 0) := by
  let e : ℕ → ℝ := fun n => (N.tensorPower n).diamondNorm
    (Channel.randomlyPermutedChannel n
      (ckrStateSplittingSimulationChannel N n (P n))
      (r n) (hr n) (hrsum n))
  have hbound : ∀ᶠ n in Filter.atTop, e n ≤ β n + permutationL1Defect n (r n) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    exact diamondNorm_randomlyPermuted_ckrStateSplittingSimulationChannel_le_beta_of_radius_budget
      (N := N) (n := n) (P := P n) (r := r n) (hr := hr n) (hrsum := hrsum n)
      hn hb (hP n hn) (rawRadius_le_radius_budget a b (β n) n)
  have hnonneg : ∀ᶠ n in Filter.atTop, 0 ≤ e n :=
    Filter.Eventually.of_forall fun n => Channel.diamondNorm_nonneg _ _
  have hlim : Filter.Tendsto (fun n => β n + permutationL1Defect n (r n))
      Filter.atTop (nhds 0) := by
    simpa using hβ.add hL1
  change Filter.Tendsto e Filter.atTop (nhds 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim hnonneg hbound

/-- Asymptotic channel-level corollary for the ideal shared-permutation law
(equivalently, the symmetrized simulator channel). -/
theorem tendsto_symmetrizedChannel_ckrStateSplittingSimulationChannel_rawRadius_diamondNorm
    {β : ℕ → ℝ}
    (hβ : Filter.Tendsto β Filter.atTop (nhds 0))
    (P : (n : ℕ) → StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (Prod (TensorPower a n) (ckrPurifyingRegister a n))
      q tA tB ea eb pa pb (FiniteBlock.ckrStateSplittingSourceVector N n) 1)
    (hb : 2 ≤ Fintype.card b)
    (hP : ∀ n : ℕ, 1 ≤ n → (P n).purifiedError ≤
      stateSplittingErrorEnvelope b n (rawRadius a b (β n) n) (rawRadius a b (β n) n)
        (rawRadius a b (β n) n / ((n : ℝ) * log2 (Fintype.card b : ℝ)))) :
    Filter.Tendsto
      (fun n : ℕ => (N.tensorPower n).diamondNorm
        (Channel.symmetrizedChannel n
          (ckrStateSplittingSimulationChannel N n (P n))))
      Filter.atTop (nhds 0) := by
  have hbound : ∀ᶠ n in Filter.atTop,
      (N.tensorPower n).diamondNorm
        (Channel.symmetrizedChannel n
          (ckrStateSplittingSimulationChannel N n (P n))) ≤ β n := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    exact diamondNorm_symmetrizedChannel_ckrStateSplittingSimulationChannel_rawRadius_le_beta
      (N := N) (n := n) (P := P n) hn hb (hP n hn)
  have hnonneg : ∀ᶠ n in Filter.atTop,
      0 ≤ (N.tensorPower n).diamondNorm
        (Channel.symmetrizedChannel n
          (ckrStateSplittingSimulationChannel N n (P n))) :=
    Filter.Eventually.of_forall fun n => Channel.diamondNorm_nonneg _ _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hβ hnonneg hbound

/-- Existence-form variant: if for each blocklength `n` there is some protocol
(whose error satisfies the raw-radius envelope for `n ≥ 1`), then a sequence of
protocols can be chosen whose symmetrized simulator channels converge to
`N^⊗n` in full diamond norm.  For `n = 0` only protocol existence is used. -/
theorem tendsto_symmetrizedChannel_ckrStateSplittingSimulationChannel_rawRadius_diamondNorm_of_forall_exists
    {β : ℕ → ℝ}
    (hβ : Filter.Tendsto β Filter.atTop (nhds 0))
    (hb : 2 ≤ Fintype.card b)
    (hex : ∀ n : ℕ, ∃ P : StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (Prod (TensorPower a n) (ckrPurifyingRegister a n))
      q tA tB ea eb pa pb (FiniteBlock.ckrStateSplittingSourceVector N n) 1,
        1 ≤ n → P.purifiedError ≤
          stateSplittingErrorEnvelope b n (rawRadius a b (β n) n) (rawRadius a b (β n) n)
            (rawRadius a b (β n) n / ((n : ℝ) * log2 (Fintype.card b : ℝ)))) :
    ∃ P : (n : ℕ) → StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (Prod (TensorPower a n) (ckrPurifyingRegister a n))
      q tA tB ea eb pa pb (FiniteBlock.ckrStateSplittingSourceVector N n) 1,
        (∀ n : ℕ, 1 ≤ n → (P n).purifiedError ≤
          stateSplittingErrorEnvelope b n (rawRadius a b (β n) n) (rawRadius a b (β n) n)
            (rawRadius a b (β n) n / ((n : ℝ) * log2 (Fintype.card b : ℝ)))) ∧
        Filter.Tendsto
          (fun n : ℕ => (N.tensorPower n).diamondNorm
            (Channel.symmetrizedChannel n
              (ckrStateSplittingSimulationChannel N n (P n))))
          Filter.atTop (nhds 0) := by
  let P : (n : ℕ) → StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (Prod (TensorPower a n) (ckrPurifyingRegister a n))
      q tA tB ea eb pa pb (FiniteBlock.ckrStateSplittingSourceVector N n) 1 :=
    fun n => Classical.choose (hex n)
  have hP : ∀ n : ℕ, 1 ≤ n → (P n).purifiedError ≤
      stateSplittingErrorEnvelope b n (rawRadius a b (β n) n) (rawRadius a b (β n) n)
        (rawRadius a b (β n) n / ((n : ℝ) * log2 (Fintype.card b : ℝ))) :=
    fun n hn => Classical.choose_spec (hex n) hn
  exact ⟨P, hP,
    tendsto_symmetrizedChannel_ckrStateSplittingSimulationChannel_rawRadius_diamondNorm
      (N := N) hβ P hb hP⟩

end Asymptotic

end

end QIT.ReverseShannonPostSelection
