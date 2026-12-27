/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Simulation.ErrorLimit
public import QIT.Protocols.ReverseShannon.Rate.Diagonal

/-!
# Reverse Shannon simulation — Diagonal Error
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

/-- Diagonal-stage corollary in the sense of the direct `diagStage` API.  For
each stage `j`, from threshold `thresh j` on, the protocol family has the
raw-radius envelope for budget `β j`; along the diagonal stage the symmetrized
simulator error tends to zero. -/
theorem diag_tendsto_symmetrizedChannel_ckrStateSplittingSimulationChannel_rawRadius_diamondNorm
    {β : ℕ → ℝ}
    (hβ : Filter.Tendsto β Filter.atTop (nhds 0))
    (thresh : ℕ → ℕ) (hmono : Monotone thresh) (hthresh1 : ∀ j, 1 ≤ thresh j)
    (P : (j n : ℕ) → StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (Prod (TensorPower a n) (ckrPurifyingRegister a n))
      q tA tB ea eb pa pb (FiniteBlock.ckrStateSplittingSourceVector N n) 1)
    (hb : 2 ≤ Fintype.card b)
    (hP : ∀ (j n : ℕ), n ≥ thresh j → (P j n).purifiedError ≤
      stateSplittingErrorEnvelope b n (rawRadius a b (β j) n) (rawRadius a b (β j) n)
        (rawRadius a b (β j) n / ((n : ℝ) * log2 (Fintype.card b : ℝ)))) :
    Filter.Tendsto
      (fun n : ℕ => (N.tensorPower n).diamondNorm
        (Channel.symmetrizedChannel n
          (ckrStateSplittingSimulationChannel N n (P (diagStage thresh n) n))))
      Filter.atTop (nhds 0) := by
  have hmain := diag_tendsto_zero (N := thresh) (ν := β)
    (e := fun j n => (N.tensorPower n).diamondNorm
      (Channel.symmetrizedChannel n
        (ckrStateSplittingSimulationChannel N n (P j n))))
    hmono
    (fun j n hn =>
      diamondNorm_symmetrizedChannel_ckrStateSplittingSimulationChannel_rawRadius_le_beta
        (N := N) (n := n) (P := P j n) (le_trans (hthresh1 j) hn) hb (hP j n hn))
    (fun j n => Channel.diamondNorm_nonneg _ _)
    hβ
  simpa only using hmain

/-- Diagonal-stage corollary with the patched `scheduleRadius`/`blockDelta`
envelope of the direct schedule.  `M j` is a threshold beyond which the patched
schedule agrees with the raw radius; `thresh j` must dominate both `M j` and
`1` (for example, it can also dominate the direct AEP threshold). -/
theorem diag_tendsto_symmetrizedChannel_ckrStateSplittingSimulationChannel_scheduleRadius_diamondNorm
    {β : ℕ → ℝ}
    (hβ : Filter.Tendsto β Filter.atTop (nhds 0))
    (thresh M : ℕ → ℕ) (hmono : Monotone thresh)
    (hthresh1 : ∀ j, 1 ≤ thresh j) (hthreshM : ∀ j, M j ≤ thresh j)
    (hM : ∀ (j n : ℕ), n ≥ M j →
      scheduleRadius a b (β j) n = rawRadius a b (β j) n)
    (P : (j n : ℕ) → StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (Prod (TensorPower a n) (ckrPurifyingRegister a n))
      q tA tB ea eb pa pb (FiniteBlock.ckrStateSplittingSourceVector N n) 1)
    (hb : 2 ≤ Fintype.card b)
    (hP : ∀ (j n : ℕ), n ≥ thresh j → (P j n).purifiedError ≤
      stateSplittingErrorEnvelope b n (scheduleRadius a b (β j) n) (scheduleRadius a b (β j) n)
        (blockDelta a b (β j) n)) :
    Filter.Tendsto
      (fun n : ℕ => (N.tensorPower n).diamondNorm
        (Channel.symmetrizedChannel n
          (ckrStateSplittingSimulationChannel N n (P (diagStage thresh n) n))))
      Filter.atTop (nhds 0) := by
  have hbound : ∀ (j n : ℕ), n ≥ thresh j →
      (N.tensorPower n).diamondNorm
        (Channel.symmetrizedChannel n
          (ckrStateSplittingSimulationChannel N n (P j n))) ≤ β j := by
    intro j n hn
    have hn1 : 1 ≤ n := le_trans (hthresh1 j) hn
    have hMn : M j ≤ n := le_trans (hthreshM j) hn
    exact diamondNorm_symmetrizedChannel_ckrStateSplittingSimulationChannel_scheduleRadius_le_beta_of_eq_raw
      (N := N) (n := n) (P := P j n) hn1 hb (hM j n hMn) (hP j n hn)
  have hmain := diag_tendsto_zero (N := thresh) (ν := β)
    (e := fun j n => (N.tensorPower n).diamondNorm
      (Channel.symmetrizedChannel n
        (ckrStateSplittingSimulationChannel N n (P j n))))
    hmono hbound (fun j n => Channel.diamondNorm_nonneg _ _) hβ
  simpa only using hmain

end Asymptotic

end

end QIT.ReverseShannonPostSelection
