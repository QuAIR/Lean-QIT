/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Channels.Diamond
public import QIT.Channels.DiamondNorm
public import QIT.Core.Channel
public import QIT.Core.State
public import QIT.Information.Entropy.Entropy
public import QIT.Information.Entropy.Log2Lemmas
public import QIT.OneShot.MaxInformation.DataProcessing
public import QIT.OneShot.MaxInformation.EntropyBound
public import QIT.Protocols.Embezzling.Basic
public import QIT.Protocols.ReverseShannon.Basic
public import QIT.Protocols.ReverseShannon.FiniteBlock
public import QIT.Protocols.ReverseShannon.Symmetrization
public import QIT.Protocols.ReverseShannon.Teleportation
public import QIT.Protocols.StateSplitting.Converse
public import QIT.Protocols.StateSplitting.Core
public import QIT.States.Geometry.PurifiedDistance
public import QIT.States.Subnormalized
public import QIT.States.TraceNorm.Distance
public import QIT.States.TraceNorm.PositivePart
public import QIT.Symmetry.DeFinetti.RennerProjectors
public import QIT.Util.Matrix
public import QIT.Util.TensorPower

/-!
# Reverse Shannon simulation — Error Bounds
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder BigOperators

namespace QIT
namespace ReverseShannonEstimates

open TeleportationSimulation

noncomputable section

universe u v w x y z s t p

variable {n : ℕ}
variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]

/-- Unhalved trace norm is at most twice subnormalized purified distance.
The proof applies the library effect comparison
`trace_sub_mul_effect_le_purifiedDistance` to the two positive spectral
projectors; it does not reprove that comparison. -/
theorem traceNorm_sub_le_two_mul_purifiedDistance {α : Type w} [Fintype α] [DecidableEq α]
    (ρ σ : SubnormalizedState α) :
    traceNorm (ρ.matrix - σ.matrix) ≤ 2 * ρ.purifiedDistance σ := by
  let H : CMatrix α := ρ.matrix - σ.matrix
  have hH : H.IsHermitian := ρ.isHermitian.sub σ.isHermitian
  have hHneg : -H = σ.matrix - ρ.matrix := by
    simp only [H, neg_sub]
  have hAbs : H⁺ + H⁻ = CFC.abs H := CFC.posPart_add_negPart H hH.isSelfAdjoint
  have htrace_abs : (CFC.abs H).trace.re = (H⁺).trace.re + (H⁻).trace.re := by
    have h := congrArg Complex.re (congrArg Matrix.trace hAbs)
    simpa [Matrix.trace_add] using h.symm
  have hpos : (H⁺).trace.re ≤ ρ.purifiedDistance σ := by
    have hscore : ((H * positiveSpectralProjector H hH).trace).re = (H⁺).trace.re :=
      positiveSpectralProjector_score_eq_posPart_trace H hH
    have hbound := trace_sub_mul_effect_le_purifiedDistance ρ σ
      (positiveSpectralProjector H hH)
      (positiveSpectralProjector_posSemidef H hH)
      (positiveSpectralProjector_le_one H hH)
    rw [← hscore]
    exact hbound
  have hneg : (H⁻).trace.re ≤ ρ.purifiedDistance σ := by
    have hGn : (σ.matrix - ρ.matrix).IsHermitian := σ.isHermitian.sub ρ.isHermitian
    have hnegpart : H⁻ = (σ.matrix - ρ.matrix)⁺ := by
      calc
        H⁻ = (-H)⁺ := (CFC.posPart_neg H).symm
        _ = (σ.matrix - ρ.matrix)⁺ := congrArg (fun X : CMatrix α => X⁺) hHneg
    have hscore : (((σ.matrix - ρ.matrix) *
        positiveSpectralProjector (σ.matrix - ρ.matrix) hGn).trace).re =
        ((σ.matrix - ρ.matrix)⁺).trace.re :=
      positiveSpectralProjector_score_eq_posPart_trace (σ.matrix - ρ.matrix) hGn
    have hbound := trace_sub_mul_effect_le_purifiedDistance σ ρ
      (positiveSpectralProjector (σ.matrix - ρ.matrix) hGn)
      (positiveSpectralProjector_posSemidef (σ.matrix - ρ.matrix) hGn)
      (positiveSpectralProjector_le_one (σ.matrix - ρ.matrix) hGn)
    rw [SubnormalizedState.purifiedDistance_comm] at hbound
    rw [hnegpart, ← hscore]
    exact hbound
  calc
    traceNorm (ρ.matrix - σ.matrix) = (CFC.abs H).trace.re := rfl
    _ = (H⁺).trace.re + (H⁻).trace.re := htrace_abs
    _ ≤ ρ.purifiedDistance σ + ρ.purifiedDistance σ := add_le_add hpos hneg
    _ = 2 * ρ.purifiedDistance σ := by ring

/-- Output of a candidate tensor-power channel on the purified CKR reference. -/
def ckrReferenceOutput (P : Channel (TensorPower a n) (TensorPower b n)) :
    State (TensorPower b n × (TensorPower a n × ckrPurifyingRegister a n)) :=
  (P.prod (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n))).applyState
    (ckrPostSelectionPurifiedReferenceState n)

/-- The channel difference on the CKR state is the difference of the two
reference outputs, in target-minus-candidate order. -/
theorem channelDifference_ckrReferenceOutput
    (F P : Channel (TensorPower a n) (TensorPower b n)) :
    (MatrixMap.channelDifference F P).kron
        (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix =
      (ckrReferenceOutput F).matrix - (ckrReferenceOutput P).matrix :=
  MatrixMap.channelDifference_kron_id_apply_eq_output_sub F P
    (ckrPostSelectionPurifiedReferenceState n)

/-- The adapted CKR ideal target is definitionally the reference output of the
ideal tensor-power channel. -/
theorem ckrIdealTarget_eq_referenceOutput (N : Channel a b) (n : ℕ) :
    FiniteBlock.ckrIdealStateSplittingTargetMarginal N n =
      ckrReferenceOutput (N.tensorPower n) := rfl

/-- Conditional T1 interface: once a subnormalized state `ω` is identified
with the candidate's reference output, its purified distance to the adapted
ideal target controls the CKR reference trace error. -/
theorem ckrReferenceTraceNorm_le_two_mul_purifiedDistance_of_output
    (N : Channel a b) (n : ℕ)
    (P : Channel (TensorPower a n) (TensorPower b n))
    (ω : SubnormalizedState
      (TensorPower b n × (TensorPower a n × ckrPurifyingRegister a n)))
    (hω : ω = (ckrReferenceOutput P).toSubnormalized) :
    traceNorm ((MatrixMap.channelDifference (N.tensorPower n) P).kron
      (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
      (ckrPostSelectionPurifiedReferenceState n).matrix) ≤
    2 * ω.purifiedDistance
      (FiniteBlock.ckrIdealStateSplittingTargetMarginal N n).toSubnormalized := by
  subst ω
  rw [channelDifference_ckrReferenceOutput]
  have h := traceNorm_sub_le_two_mul_purifiedDistance
    (ckrReferenceOutput (N.tensorPower n)).toSubnormalized
    (ckrReferenceOutput P).toSubnormalized
  rw [ckrIdealTarget_eq_referenceOutput]
  rw [← SubnormalizedState.purifiedDistance_comm
    (ckrReferenceOutput P).toSubnormalized
    (ckrReferenceOutput (N.tensorPower n)).toSubnormalized]
  exact h

/-- Unconditional trace-versus-purified comparison for the two reference
outputs. State-splitting hypotheses enter only when the purified distance is
bounded by an explicit state-splitting error expression. -/
theorem ckrReferenceTraceNorm_le_two_mul_purifiedDistance
    (N : Channel a b) (n : ℕ)
    (P : Channel (TensorPower a n) (TensorPower b n)) :
    traceNorm ((MatrixMap.channelDifference (N.tensorPower n) P).kron
      (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
      (ckrPostSelectionPurifiedReferenceState n).matrix) ≤
    2 * (ckrReferenceOutput P).toSubnormalized.purifiedDistance
      (FiniteBlock.ckrIdealStateSplittingTargetMarginal N n).toSubnormalized :=
  ckrReferenceTraceNorm_le_two_mul_purifiedDistance_of_output N n P _ rfl

/-- CKR post-selection polynomial factor `(n+1)^(|a|^2-1)`. -/
def postSelectionFactor (a : Type u) [Fintype a] (n : ℕ) : ℝ :=
  ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ)

/-- Reference trace error of a candidate `P` against an ideal channel `F` on
the fixed purified CKR reference. -/
def ckrReferenceTraceError
    (F P : Channel (TensorPower a n) (TensorPower b n)) : ℝ :=
  traceNorm ((MatrixMap.channelDifference F P).kron
    (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
    (ckrPostSelectionPurifiedReferenceState n).matrix)

/-- Total-variation defect of the joint law of the two shared permutations. -/
def permutationL1Defect (n : ℕ)
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ) : ℝ :=
  ∑ q, |r q - Channel.idealPermutationWeights n q|

/-- T2, exact library perturbation form: replacing the ideal quantum-message
circuit `I` by the teleported candidate `P` adds at most their full diamond
distance to the reference trace error. -/
theorem ckrReferenceTraceError_le_referenceTraceError_add_diamondNorm
    (N : Channel a b) (n : ℕ)
    (P I : Channel (TensorPower a n) (TensorPower b n)) :
    ckrReferenceTraceError (N.tensorPower n) P ≤
      ckrReferenceTraceError (N.tensorPower n) I + P.diamondNorm I :=
  FiniteBlock.referenceTraceNorm_le_referenceTraceNorm_add_diamondNorm
    (N.tensorPower n) P I (ckrPostSelectionPurifiedReferenceState n)

/-- T2 with explicit numerical hypotheses. Neither `R` nor `T` is assumed
nonnegative: the hypotheses themselves carry all required information. -/
theorem ckrReferenceTraceError_le_add_of_teleportation
    (N : Channel a b) (n : ℕ)
    (P I : Channel (TensorPower a n) (TensorPower b n)) {R T : ℝ}
    (hideal : ckrReferenceTraceError (N.tensorPower n) I ≤ R)
    (hteleportation : P.diamondNorm I ≤ T) :
    ckrReferenceTraceError (N.tensorPower n) P ≤ R + T :=
  (ckrReferenceTraceError_le_referenceTraceError_add_diamondNorm N n P I).trans
    (add_le_add hideal hteleportation)

/-- Existing imperfect-randomness symmetrization bound, renamed through the
explicit error and defect interfaces. -/
theorem diamondNorm_randomlyPermuted_le_referenceError
    (N : Channel a b) (n : ℕ)
    (P : Channel (TensorPower a n) (TensorPower b n))
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ q, 0 ≤ r q) (hrsum : ∑ q, r q = 1) :
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P r hr hrsum) ≤
      postSelectionFactor a n * ckrReferenceTraceError (N.tensorPower n) P +
        permutationL1Defect n r :=
  Channel.diamondNorm_tensorPower_randomlyPermutedChannel_le n N P r hr hrsum

/-- The source's dimension decay `|b|^(-n/2)`, written as a real power. -/
def dimensionDecay (b : Type v) [Fintype b] (n : ℕ) : ℝ :=
  (Fintype.card b : ℝ) ^ (-(n : ℝ) / 2)

/-- Purified-distance budget before lifting a state-splitting circuit to a
channel simulation. -/
def stateSplittingErrorEnvelope (b : Type v) [Fintype b] (n : ℕ)
    (eps eps' delta : ℝ) : ℝ :=
  eps + eps' + delta * (n : ℝ) * log2 (Fintype.card b : ℝ) + dimensionDecay b n

/-- Combined T1+T2+T3 conditional theorem. The ideal quantum-message circuit
is `I`, its teleported perturbation is `P`, and `ω` is the adapted
state-splitting output on the CKR reference. The output identification,
state-splitting error, and teleportation error are explicit hypotheses. -/
theorem diamondNorm_randomlyPermuted_le_stateSplittingEnvelope_add_teleportation
    (N : Channel a b) (n : ℕ)
    (P I : Channel (TensorPower a n) (TensorPower b n))
    (ω : SubnormalizedState
      (TensorPower b n × (TensorPower a n × ckrPurifyingRegister a n)))
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ q, 0 ≤ r q) (hrsum : ∑ q, r q = 1)
    {eps eps' delta T : ℝ}
    (hω : ω = (ckrReferenceOutput I).toSubnormalized)
    (hsplitting : ω.purifiedDistance
        (FiniteBlock.ckrIdealStateSplittingTargetMarginal N n).toSubnormalized ≤
      stateSplittingErrorEnvelope b n eps eps' delta)
    (hteleportation : P.diamondNorm I ≤ T) :
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P r hr hrsum) ≤
      postSelectionFactor a n *
          (2 * stateSplittingErrorEnvelope b n eps eps' delta + T) +
        permutationL1Defect n r := by
  have hidealTrace : ckrReferenceTraceError (N.tensorPower n) I ≤
      2 * stateSplittingErrorEnvelope b n eps eps' delta := by
    have htrace := ckrReferenceTraceNorm_le_two_mul_purifiedDistance_of_output
      N n I ω hω
    exact htrace.trans
      (mul_le_mul_of_nonneg_left hsplitting (by norm_num : (0 : ℝ) ≤ 2))
  have hactualTrace : ckrReferenceTraceError (N.tensorPower n) P ≤
      2 * stateSplittingErrorEnvelope b n eps eps' delta + T :=
    ckrReferenceTraceError_le_add_of_teleportation N n P I hidealTrace hteleportation
  have hfactor : 0 ≤ postSelectionFactor a n := by
    unfold postSelectionFactor
    positivity
  calc
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P r hr hrsum) ≤
      postSelectionFactor a n * ckrReferenceTraceError (N.tensorPower n) P +
        permutationL1Defect n r :=
      diamondNorm_randomlyPermuted_le_referenceError N n P r hr hrsum
    _ ≤ postSelectionFactor a n *
          (2 * stateSplittingErrorEnvelope b n eps eps' delta + T) +
        permutationL1Defect n r := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hactualTrace hfactor) (le_refl _)

/-- Fully expanded form of the combined conditional bound. -/
theorem diamondNorm_randomlyPermuted_le_explicit_errors
    (N : Channel a b) (n : ℕ)
    (P I : Channel (TensorPower a n) (TensorPower b n))
    (ω : SubnormalizedState
      (TensorPower b n × (TensorPower a n × ckrPurifyingRegister a n)))
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ q, 0 ≤ r q) (hrsum : ∑ q, r q = 1)
    {eps eps' delta T : ℝ}
    (hω : ω = (ckrReferenceOutput I).toSubnormalized)
    (hsplitting : ω.purifiedDistance
        (FiniteBlock.ckrIdealStateSplittingTargetMarginal N n).toSubnormalized ≤
      eps + eps' + delta * (n : ℝ) * log2 (Fintype.card b : ℝ) +
        (Fintype.card b : ℝ) ^ (-(n : ℝ) / 2))
    (hteleportation : P.diamondNorm I ≤ T) :
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P r hr hrsum) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
          (2 * (eps + eps' + delta * (n : ℝ) * log2 (Fintype.card b : ℝ) +
            (Fintype.card b : ℝ) ^ (-(n : ℝ) / 2)) + T) +
        ∑ q, |r q - Channel.idealPermutationWeights n q| := by
  exact diamondNorm_randomlyPermuted_le_stateSplittingEnvelope_add_teleportation
    N n P I ω r hr hrsum hω hsplitting hteleportation

/-- Positivity of the CKR polynomial factor. -/
theorem postSelectionFactor_pos (a : Type u) [Fintype a] (n : ℕ) :
    0 < postSelectionFactor a n := by
  unfold postSelectionFactor
  positivity

/-- The CKR polynomial factor is at least one. -/
theorem one_le_postSelectionFactor (a : Type u) [Fintype a] (n : ℕ) :
    1 ≤ postSelectionFactor a n := by
  unfold postSelectionFactor
  apply one_le_pow₀
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- The permutation-law defect is a sum of absolute values. -/
theorem permutationL1Defect_nonneg (n : ℕ)
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ) :
    0 ≤ permutationL1Defect n r := by
  unfold permutationL1Defect
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- For output dimension at least two, its base-two logarithm is positive. -/
theorem log2_card_pos_of_two_le (b : Type v) [Fintype b]
    (hb : 2 ≤ Fintype.card b) : 0 < log2 (Fintype.card b : ℝ) := by
  have hbR : (2 : ℝ) ≤ Fintype.card b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) < Fintype.card b := lt_of_lt_of_le one_lt_two hbR
  unfold log2
  exact div_pos (Real.log_pos hb1) (Real.log_pos one_lt_two)

/-- For output dimension at least two, `log₂ |b| ≥ 1`. -/
theorem one_le_log2_card_of_two_le (b : Type v) [Fintype b]
    (hb : 2 ≤ Fintype.card b) : 1 ≤ log2 (Fintype.card b : ℝ) := by
  have hbR : (2 : ℝ) ≤ Fintype.card b := by exact_mod_cast hb
  have h := log2_mono_of_pos (by norm_num : (0 : ℝ) < 2) hbR
  rwa [log2_two] at h

/-- T4 scalar schedule. With `eps = eps' = radius` and
`delta = radius / (n log₂ |b|)`, the state-splitting envelope is exactly
`3 radius + |b|^(-n/2)`. -/
theorem stateSplittingErrorEnvelope_source_schedule (b : Type v) [Fintype b]
    (n : ℕ) (radius : ℝ) (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b) :
    stateSplittingErrorEnvelope b n radius radius
        (radius / ((n : ℝ) * log2 (Fintype.card b : ℝ))) =
      3 * radius + dimensionDecay b n := by
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  have hlog0 : log2 (Fintype.card b : ℝ) ≠ 0 :=
    ne_of_gt (log2_card_pos_of_two_le b hb)
  have hcancel : radius / ((n : ℝ) * log2 (Fintype.card b : ℝ)) *
      (n : ℝ) * log2 (Fintype.card b : ℝ) = radius := by
    field_simp [hn0, hlog0]
  unfold stateSplittingErrorEnvelope
  rw [hcancel]
  ring

/-- Scalar radius allocation. The inverse polynomial is written with
`postSelectionFactor`; no positivity of `β`, `radius`, or `T` is needed for
this algebraic implication. -/
theorem postSelection_schedule_le_of_radius_budget
    (a : Type u) [Fintype a] (b : Type v) [Fintype b] (n : ℕ)
    {β radius T : ℝ}
    (hradius : radius ≤ (1 / 6 : ℝ) * β * (postSelectionFactor a n)⁻¹ -
      (1 / 3 : ℝ) * dimensionDecay b n) :
    postSelectionFactor a n * (6 * radius + 2 * dimensionDecay b n + T) ≤
      β + postSelectionFactor a n * T := by
  have hKpos : 0 < postSelectionFactor a n := postSelectionFactor_pos a n
  have hmul := mul_le_mul_of_nonneg_left hradius
    (show 0 ≤ 6 * postSelectionFactor a n by positivity)
  have hscale : 6 * postSelectionFactor a n *
      ((1 / 6 : ℝ) * β * (postSelectionFactor a n)⁻¹ -
        (1 / 3 : ℝ) * dimensionDecay b n) =
      β - 2 * postSelectionFactor a n * dimensionDecay b n := by
    field_simp [ne_of_gt hKpos]
    ring
  have hcore : 6 * postSelectionFactor a n * radius ≤
      β - 2 * postSelectionFactor a n * dimensionDecay b n := hmul.trans_eq hscale
  nlinarith

/-- T4 source-schedule corollary of the full conditional diamond bound. -/
theorem diamondNorm_randomlyPermuted_le_source_schedule
    (N : Channel a b) (n : ℕ)
    (P I : Channel (TensorPower a n) (TensorPower b n))
    (ω : SubnormalizedState
      (TensorPower b n × (TensorPower a n × ckrPurifyingRegister a n)))
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ q, 0 ≤ r q) (hrsum : ∑ q, r q = 1)
    {radius T : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hω : ω = (ckrReferenceOutput I).toSubnormalized)
    (hsplitting : ω.purifiedDistance
        (FiniteBlock.ckrIdealStateSplittingTargetMarginal N n).toSubnormalized ≤
      stateSplittingErrorEnvelope b n radius radius
        (radius / ((n : ℝ) * log2 (Fintype.card b : ℝ))))
    (hteleportation : P.diamondNorm I ≤ T) :
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P r hr hrsum) ≤
      postSelectionFactor a n * (6 * radius + 2 * dimensionDecay b n + T) +
        permutationL1Defect n r := by
  have hmain :=
    diamondNorm_randomlyPermuted_le_stateSplittingEnvelope_add_teleportation
      N n P I ω r hr hrsum hω hsplitting hteleportation
  calc
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P r hr hrsum) ≤
      postSelectionFactor a n *
          (2 * stateSplittingErrorEnvelope b n radius radius
            (radius / ((n : ℝ) * log2 (Fintype.card b : ℝ))) + T) +
        permutationL1Defect n r := hmain
    _ = postSelectionFactor a n * (6 * radius + 2 * dimensionDecay b n + T) +
        permutationL1Defect n r := by
      rw [stateSplittingErrorEnvelope_source_schedule b n radius hn hb]
      ring

/-- Budgeted T4 bound in the stronger form `β + K*T + L1`. -/
theorem diamondNorm_randomlyPermuted_le_beta_of_radius_budget
    (N : Channel a b) (n : ℕ)
    (P I : Channel (TensorPower a n) (TensorPower b n))
    (ω : SubnormalizedState
      (TensorPower b n × (TensorPower a n × ckrPurifyingRegister a n)))
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ q, 0 ≤ r q) (hrsum : ∑ q, r q = 1)
    {β radius T : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hω : ω = (ckrReferenceOutput I).toSubnormalized)
    (hsplitting : ω.purifiedDistance
        (FiniteBlock.ckrIdealStateSplittingTargetMarginal N n).toSubnormalized ≤
      stateSplittingErrorEnvelope b n radius radius
        (radius / ((n : ℝ) * log2 (Fintype.card b : ℝ))))
    (hteleportation : P.diamondNorm I ≤ T)
    (hradius : radius ≤ (1 / 6 : ℝ) * β * (postSelectionFactor a n)⁻¹ -
      (1 / 3 : ℝ) * dimensionDecay b n) :
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P r hr hrsum) ≤
      β + postSelectionFactor a n * T + permutationL1Defect n r := by
  have hschedule := diamondNorm_randomlyPermuted_le_source_schedule
    N n P I ω r hr hrsum hn hb hω hsplitting hteleportation
  have hbudget := postSelection_schedule_le_of_radius_budget a b n hradius (T := T)
  exact hschedule.trans (add_le_add hbudget (le_refl _))

/-- Requested factored form `β + K*(T + L1)`, weakening the stronger budgeted
bound using `K ≥ 1` and nonnegativity of the permutation defect. -/
theorem diamondNorm_randomlyPermuted_le_beta_add_factor_mul
    (N : Channel a b) (n : ℕ)
    (P I : Channel (TensorPower a n) (TensorPower b n))
    (ω : SubnormalizedState
      (TensorPower b n × (TensorPower a n × ckrPurifyingRegister a n)))
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ q, 0 ≤ r q) (hrsum : ∑ q, r q = 1)
    {β radius T : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b)
    (hω : ω = (ckrReferenceOutput I).toSubnormalized)
    (hsplitting : ω.purifiedDistance
        (FiniteBlock.ckrIdealStateSplittingTargetMarginal N n).toSubnormalized ≤
      stateSplittingErrorEnvelope b n radius radius
        (radius / ((n : ℝ) * log2 (Fintype.card b : ℝ))))
    (hteleportation : P.diamondNorm I ≤ T)
    (hradius : radius ≤ (1 / 6 : ℝ) * β * (postSelectionFactor a n)⁻¹ -
      (1 / 3 : ℝ) * dimensionDecay b n) :
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P r hr hrsum) ≤
      β + postSelectionFactor a n * (T + permutationL1Defect n r) := by
  have hstrong := diamondNorm_randomlyPermuted_le_beta_of_radius_budget
    N n P I ω r hr hrsum hn hb hω hsplitting hteleportation hradius
  have hK : 1 ≤ postSelectionFactor a n := one_le_postSelectionFactor a n
  have hL : 0 ≤ permutationL1Defect n r := permutationL1Defect_nonneg n r
  have hKL : 0 ≤ (postSelectionFactor a n - 1) * permutationL1Defect n r :=
    mul_nonneg (sub_nonneg.mpr hK) hL
  nlinarith

/-- Guarded base-two logarithm. The `max 1` guard makes iterated overhead
logarithms meaningful even when the unguarded inner logarithm is zero. -/
def safeLog2 (x : ℝ) : ℝ := log2 (max 1 x)

/-- Dimension-one-safe state-splitting overhead. At `|b| = 1`, the final term
is `log₂ (max 1 (log₂ 1)) = 0`; the expression `log₂ (log₂ 1)` is never used. -/
def stateSplittingChi (n : ℕ) (b : Type v) [Fintype b] (eps' : ℝ) : ℝ :=
  2 * log2 (1 / eps') + 4 + safeLog2 (n : ℝ) +
    safeLog2 (log2 (Fintype.card b : ℝ))

/-- Under the source theorem's `n ≥ 1` and `|b| ≥ 2` assumptions, the guarded
overhead equals the unguarded source expression. -/
theorem stateSplittingChi_eq_source (n : ℕ) (b : Type v) [Fintype b] (eps' : ℝ)
    (hn : 1 ≤ n) (hb : 2 ≤ Fintype.card b) :
    stateSplittingChi n b eps' =
      2 * log2 (1 / eps') + 4 + log2 (n : ℝ) +
        log2 (log2 (Fintype.card b : ℝ)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold stateSplittingChi safeLog2
  rw [max_eq_right hnR, max_eq_right (one_le_log2_card_of_two_le b hb)]

/-- Dimension-one safety of the nested logarithm. -/
theorem stateSplittingChi_card_one (n : ℕ) (b : Type v) [Fintype b] (eps' : ℝ)
    (hb : Fintype.card b = 1) :
    stateSplittingChi n b eps' =
      2 * log2 (1 / eps') + 4 + safeLog2 (n : ℝ) := by
  simp [stateSplittingChi, safeLog2, hb, log2_one]

/-- The canonical padding ceiling costs at most `log₂ |q| + 1` ebits. -/
theorem wirePaddingEbits_cast_le_log2_card_add_one
    (q : Type w) [Fintype q] [Nonempty q] :
    (wirePaddingEbits q : ℝ) ≤ log2 (Fintype.card q : ℝ) + 1 := by
  have hcardNat : 0 < Fintype.card q := Fintype.card_pos_iff.mpr inferInstance
  have hcard : (1 : ℝ) ≤ Fintype.card q := by exact_mod_cast hcardNat
  have hlog : 0 ≤ log2 (Fintype.card q : ℝ) := by
    have h := log2_mono_of_pos (by norm_num : (0 : ℝ) < 1) hcard
    rwa [log2_one] at h
  unfold wirePaddingEbits
  exact le_of_lt (Nat.ceil_lt_add_one hlog)

/-- T5: teleporting the canonical power-of-two padding of an arbitrary
nonempty quantum message register costs at most `2 log₂ |q| + 2` bits. -/
theorem teleportationClassicalCost_canonicalPadding_le
    {ea : Type z} {eb : Type s} {pa : Type t} {pb : Type t}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb)
    (q : Type w) [Fintype q] [Nonempty q] :
    teleportationClassicalCost (TensorPower pa (wirePaddingEbits q)) ≤
      2 * log2 (Fintype.card q : ℝ) + 2 := by
  rw [teleportationClassicalCost_paddedWire R]
  have h := wirePaddingEbits_cast_le_log2_card_add_one q
  linarith

/-- T5 composed with an explicit upper bound `q_n` on the unpadded quantum
wire cost. -/
theorem teleportationClassicalCost_canonicalPadding_le_two_mul
    {ea : Type z} {eb : Type s} {pa : Type t} {pb : Type t}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb)
    (q : Type w) [Fintype q] [Nonempty q] {qn : ℝ}
    (hq : log2 (Fintype.card q : ℝ) ≤ qn) :
    teleportationClassicalCost (TensorPower pa (wirePaddingEbits q)) ≤
      2 * qn + 2 := by
  have h := teleportationClassicalCost_canonicalPadding_le R q
  linarith

/-- T5 final cost form with the guarded state-splitting overhead `χ`. The
max-information and wire-size bounds remain explicit hypotheses. -/
theorem teleportationClassicalCost_canonicalPadding_le_maxInformation_add_chi
    {ea : Type z} {eb : Type s} {pa : Type t} {pb : Type t}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb)
    (q : Type w) [Fintype q] [Nonempty q]
    (n : ℕ) (b : Type v) [Fintype b] {qn Imax eps' : ℝ}
    (hq : log2 (Fintype.card q : ℝ) ≤ qn)
    (hqn : qn ≤ Imax / 2 + stateSplittingChi n b eps') :
    teleportationClassicalCost (TensorPower pa (wirePaddingEbits q)) ≤
      Imax + 2 * stateSplittingChi n b eps' + 2 := by
  have h := teleportationClassicalCost_canonicalPadding_le_two_mul R q hq
  linarith

/-- Unit-wire one-shot protocol specialization of the expanded T3 theorem.
The transcript and all circuit registers are arbitrary; only `Q.realization`
enters the error bound. -/
theorem oneShotProtocol_diamondNorm_randomlyPermuted_le_explicit_errors
    {x : Type w} {tA : Type x} {tB : Type y} {ea : Type z} {eb : Type s}
    {pa : Type t} {pb : Type p}
    [Fintype x] [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (N : Channel a b) (n : ℕ)
    (Q : ReverseShannonOneShotProtocol (N.tensorPower n)
      x PUnit tA tB ea eb pa pb)
    (I : Channel (TensorPower a n) (TensorPower b n))
    (ω : SubnormalizedState
      (TensorPower b n × (TensorPower a n × ckrPurifyingRegister a n)))
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ q, 0 ≤ r q) (hrsum : ∑ q, r q = 1)
    {eps eps' delta T : ℝ}
    (hω : ω = (ckrReferenceOutput I).toSubnormalized)
    (hsplitting : ω.purifiedDistance
        (FiniteBlock.ckrIdealStateSplittingTargetMarginal N n).toSubnormalized ≤
      eps + eps' + delta * (n : ℝ) * log2 (Fintype.card b : ℝ) +
        (Fintype.card b : ℝ) ^ (-(n : ℝ) / 2))
    (hteleportation : Q.realization.diamondNorm I ≤ T) :
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n Q.realization r hr hrsum) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
          (2 * (eps + eps' + delta * (n : ℝ) * log2 (Fintype.card b : ℝ) +
            (Fintype.card b : ℝ) ^ (-(n : ℝ) / 2)) + T) +
        ∑ q, |r q - Channel.idealPermutationWeights n q| :=
  diamondNorm_randomlyPermuted_le_explicit_errors
    N n Q.realization I ω r hr hrsum hω hsplitting hteleportation

omit [Nonempty a] in
/-- The classical cost of a one-shot protocol whose transcript is the canonical
Bell-outcome transcript is exactly the teleportation classical cost. -/
theorem oneShotProtocol_classicalCommunicationCost_teleportation
    {E : Channel a b} {wire : Type w} {tA : Type x} {tB : Type y}
    {ea : Type z} {eb : Type s} {pa : Type t} {pb : Type p}
    [Fintype wire] [DecidableEq wire]
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (Q : ReverseShannonOneShotProtocol E
      (TeleportationTranscript wire) PUnit tA tB ea eb pa pb) :
    Q.classicalCommunicationCost = teleportationClassicalCost wire := rfl

omit [Nonempty a] in
/-- Canonical-padding cost bound stated directly for a unit-wire one-shot
protocol with the corresponding Bell-outcome transcript. -/
theorem oneShotProtocol_classicalCommunicationCost_canonicalPadding_le
    {E : Channel a b} {q : Type w} {tA : Type x} {tB : Type y}
    {ea : Type z} {eb : Type s} {pa : Type t} {pb : Type t}
    [Fintype q] [Nonempty q]
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb)
    (Q : ReverseShannonOneShotProtocol E
      (TeleportationTranscript (TensorPower pa (wirePaddingEbits q)))
      PUnit tA tB ea eb pa pb) :
    Q.classicalCommunicationCost ≤ 2 * log2 (Fintype.card q : ℝ) + 2 := by
  rw [oneShotProtocol_classicalCommunicationCost_teleportation]
  exact teleportationClassicalCost_canonicalPadding_le R q

/-- Accuracy-parameter form of the library's embezzled-teleportation diamond
bound. This is a conditional numerical corollary; no circuit is constructed. -/
theorem embezzled_teleportedChannel_diamondNorm_le_of_accuracy
    {ea : Type z} {eb : Type s} {pa : Type t} {pb : Type t}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (e : ℕ)
    [Nonempty (TensorPower pa e)]
    {tA : Type x} {tB : Type y}
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    (C : ForwardQuantumMessageCircuit
      (TensorPower a n) (TensorPower b n) (TensorPower pa e) tA tB ea eb)
    (hR : C.resource = R.state) {delta : ℝ} (hdelta : R.accuracy ≤ delta) :
    (teleportedChannel C (embezzledResourceActual R e)).diamondNorm C.realization ≤
      2 * ((e : ℝ) * delta) := by
  have hbase := embezzled_teleportedChannel_diamondNorm_le R e C hR
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hmul : (e : ℝ) * R.accuracy ≤ (e : ℝ) * delta :=
    mul_le_mul_of_nonneg_left hdelta he
  linarith

/-- Bob--reference output marginal of a state-splitting protocol over the
adapted CKR source. This is only a marginal projection of the given protocol;
no circuit or achievability construction is made here. -/
def adaptedStateSplittingOutputMarginal
    (N : Channel a b) (n : ℕ) [Nonempty b]
    {q : Type w} {tA : Type x} {tB : Type y} {ea : Type z} {eb : Type s}
    {pa : Type t} {pb : Type p}
    [Fintype q] [DecidableEq q]
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (S : StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (TensorPower a n × ckrPurifyingRegister a n)
      q tA tB ea eb pa pb (FiniteBlock.ckrStateSplittingSourceVector N n) 1) :
    SubnormalizedState
      (TensorPower b n × (TensorPower a n × ckrPurifyingRegister a n)) :=
  S.outputState.applyChannel
    ((Channel.traceOutLeft (TensorPower (Prod a b) n) (TensorPower b n)).prod
      (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)))

/-- The adapted Bob--reference output marginal inherits the full protocol's
purified error. The exact ideal target is supplied by the existing finite-block
adapter theorem. -/
theorem adaptedStateSplittingOutputMarginal_purifiedDistance_le
    (N : Channel a b) (n : ℕ) [Nonempty b]
    {q : Type w} {tA : Type x} {tB : Type y} {ea : Type z} {eb : Type s}
    {pa : Type t} {pb : Type p}
    [Fintype q] [DecidableEq q]
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (S : StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (TensorPower a n × ckrPurifyingRegister a n)
      q tA tB ea eb pa pb (FiniteBlock.ckrStateSplittingSourceVector N n) 1) :
    (adaptedStateSplittingOutputMarginal N n S).purifiedDistance
        (FiniteBlock.ckrIdealStateSplittingTargetMarginal N n).toSubnormalized ≤
      S.purifiedError := by
  let cut : Channel
      ((TensorPower (Prod a b) n × TensorPower b n) ×
        (TensorPower a n × ckrPurifyingRegister a n))
      (TensorPower b n × (TensorPower a n × ckrPurifyingRegister a n)) :=
    (Channel.traceOutLeft (TensorPower (Prod a b) n) (TensorPower b n)).prod
      (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n))
  have hmono := SubnormalizedState.purifiedDistance_mono_traceNonincreasingCP
    S.outputState S.targetState cut.map cut.traceNonincreasingCP_map
  change (S.outputState.applyChannel cut).purifiedDistance
    S.targetMarginalAR ≤ S.purifiedError at hmono
  rw [FiniteBlock.ckrStateSplittingProtocol_targetMarginalAR N n S] at hmono
  exact hmono

/-- T1 specialized to a state-splitting protocol over
`FiniteBlock.ckrStateSplittingSourceVector`. The identification of its
Bob--reference output with the ideal quantum-message circuit output is an
explicit circuit-adapter hypothesis. -/
theorem ckrReferenceTraceError_le_two_mul_adaptedStateSplittingError
    (N : Channel a b) (n : ℕ) [Nonempty b]
    {q : Type w} {tA : Type x} {tB : Type y} {ea : Type z} {eb : Type s}
    {pa : Type t} {pb : Type p}
    [Fintype q] [DecidableEq q]
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (S : StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (TensorPower a n × ckrPurifyingRegister a n)
      q tA tB ea eb pa pb (FiniteBlock.ckrStateSplittingSourceVector N n) 1)
    (I : Channel (TensorPower a n) (TensorPower b n))
    (houtput : adaptedStateSplittingOutputMarginal N n S =
      (ckrReferenceOutput I).toSubnormalized) :
    ckrReferenceTraceError (N.tensorPower n) I ≤ 2 * S.purifiedError := by
  have htrace := ckrReferenceTraceNorm_le_two_mul_purifiedDistance_of_output
    N n I (adaptedStateSplittingOutputMarginal N n S) houtput
  exact htrace.trans (mul_le_mul_of_nonneg_left
    (adaptedStateSplittingOutputMarginal_purifiedDistance_le N n S)
    (by norm_num : (0 : ℝ) ≤ 2))

/-- Fully adapted conditional endpoint: the only state-splitting assumption is
an explicit bound on `S.purifiedError` for a protocol over the CKR adapted
source, together with the output-identification hypothesis. -/
theorem diamondNorm_randomlyPermuted_le_of_adaptedStateSplittingProtocol
    (N : Channel a b) (n : ℕ) [Nonempty b]
    {q : Type w} {tA : Type x} {tB : Type y} {ea : Type z} {eb : Type s}
    {pa : Type t} {pb : Type p}
    [Fintype q] [DecidableEq q]
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (S : StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (TensorPower a n × ckrPurifyingRegister a n)
      q tA tB ea eb pa pb (FiniteBlock.ckrStateSplittingSourceVector N n) 1)
    (P I : Channel (TensorPower a n) (TensorPower b n))
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ q, 0 ≤ r q) (hrsum : ∑ q, r q = 1)
    {eps eps' delta T : ℝ}
    (houtput : adaptedStateSplittingOutputMarginal N n S =
      (ckrReferenceOutput I).toSubnormalized)
    (hsplitting : S.purifiedError ≤ stateSplittingErrorEnvelope b n eps eps' delta)
    (hteleportation : P.diamondNorm I ≤ T) :
    (N.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P r hr hrsum) ≤
      postSelectionFactor a n *
          (2 * stateSplittingErrorEnvelope b n eps eps' delta + T) +
        permutationL1Defect n r := by
  exact diamondNorm_randomlyPermuted_le_stateSplittingEnvelope_add_teleportation
    N n P I (adaptedStateSplittingOutputMarginal N n S) r hr hrsum houtput
    ((adaptedStateSplittingOutputMarginal_purifiedDistance_le N n S).trans hsplitting)
    hteleportation

end
end ReverseShannonEstimates
end QIT
