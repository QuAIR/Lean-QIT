/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.QuaternaryBinning

/-!
# Positive retained bins for state splitting

The protocol uses only retained outcomes of strictly positive weight. Its
normalizer is the trace of the source minus the discarded spectral mass.
For a unit-trace source this is the normalizer of the canonical truncation.
-/

@[expose] public section

namespace QIT.SplittingReversal

open SpectralBinning.Quaternary
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {ap r : Type}
variable [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
variable (μ : SubnormalizedState (Prod ap r))

/-- The radix-four measurement of the marginal on the transferred register. -/
abbrev binMeasurement :=
  quaternaryPVM μ.marginalA.matrix μ.marginalA.pos.isHermitian

/-- Retained outcomes with nonzero branch weight. -/
abbrev PositiveBin :=
  {i : Fin (quaternaryBinCount (Fintype.card ap)) //
    0 < (binMeasurement μ).jointBranchWeight μ i.castSucc}

/-- The communication label records just the retained bin index. -/
def positiveBinLabel : PositiveBin μ ↪ Fin (quaternaryBinCount (Fintype.card ap)) :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- Inclusion into the original spectral measurement, which also has a tail. -/
def positiveBinOutcome :
    PositiveBin μ ↪ Fin (quaternaryBinCount (Fintype.card ap) + 1) :=
  ⟨fun i => i.val.castSucc, fun _ _ h => Subtype.ext (Fin.castSucc_inj.mp h)⟩

/-- Summing over all retained bins gives the canonical truncation projector. -/
theorem sum_binMeasurement_effects :
    (∑ i : Fin (quaternaryBinCount (Fintype.card ap)), (binMeasurement μ).effects i.castSucc) =
      quaternaryRetainedProjector μ.marginalA.matrix μ.marginalA.pos.isHermitian := by
  have h := (binMeasurement μ).sum_eq_one
  rw [Fin.sum_univ_castSucc] at h
  exact eq_sub_of_add_eq h

/-- The tail outcome has exactly the discarded weight of the marginal. -/
theorem binMeasurement_tail_weight :
    (binMeasurement μ).jointBranchWeight μ (Fin.last (quaternaryBinCount (Fintype.card ap))) =
      quaternaryStateDiscardedMass μ := by
  let P := binMeasurement μ
  let j := Fin.last (quaternaryBinCount (Fintype.card ap))
  change (P.jointBranchMatrix μ j).trace.re = (μ.marginalA.matrix * P.effects j).trace.re
  rw [← partialTraceB_trace, P.partialTraceB_jointBranchMatrix,
    Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, P.idempotent]

/-- Removing zero-weight outcomes does not change the weight of the retained
subspace, also for subnormalized inputs. -/
theorem sum_positiveBin_weights_eq_trace_sub :
    (∑ i : PositiveBin μ, (binMeasurement μ).jointBranchWeight μ i.val.castSucc) =
      μ.matrix.trace.re - quaternaryStateDiscardedMass μ := by
  let P := binMeasurement μ
  have h := P.sum_jointBranchWeight μ
  rw [Fin.sum_univ_castSucc, binMeasurement_tail_weight μ] at h
  rw [← eq_sub_of_add_eq h]
  conv_rhs =>
    rw [← Fintype.sum_subtype_add_sum_subtype
      (fun j : Fin (quaternaryBinCount (Fintype.card ap)) => 0 < P.jointBranchWeight μ j.castSucc)
      (fun j => P.jointBranchWeight μ j.castSucc)]
  have hzero :
      (∑ i : {j : Fin (quaternaryBinCount (Fintype.card ap)) //
        ¬ 0 < P.jointBranchWeight μ j.castSucc}, P.jointBranchWeight μ i.val.castSucc) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact le_antisymm (not_lt.mp i.property) (P.jointBranchWeight_nonneg μ i.val.castSucc)
  rw [hzero, add_zero]

/-- The positive retained branches have exactly the required total weight. -/
theorem sum_positiveBin_weights (hμ : μ.matrix.trace.re = 1) :
    (∑ i : PositiveBin μ, (binMeasurement μ).jointBranchWeight μ i.val.castSucc) =
      quaternaryNormalizer μ := by
  rw [sum_positiveBin_weights_eq_trace_sub, hμ]

/-- The dimensional cutoff guarantees a positive retained outcome. -/
theorem positiveBin_nonempty (hμ : μ.matrix.trace.re = 1) (hd : 2 ≤ Fintype.card ap) :
    Nonempty (PositiveBin μ) := by
  have h := quaternaryNormalizer_pos μ hd
  rw [← sum_positiveBin_weights μ hμ] at h
  by_contra hempty
  have : IsEmpty (PositiveBin μ) := not_nonempty_iff.mp hempty
  simp at h

end

end QIT.SplittingReversal
