/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Channels.Diamond
public import QIT.Channels.DiamondNorm
public import QIT.Channels.Stinespring
public import QIT.Coding.Quantum.StrongConverse.TensorPower
public import QIT.Core.Channel
public import QIT.Core.Map
public import QIT.Core.Pure
public import QIT.Core.State
public import QIT.Core.System
public import QIT.Protocols.ReverseShannon.DiamondAncilla
public import QIT.Protocols.ReverseShannon.Symmetrization
public import QIT.Protocols.StateSplitting.Converse
public import QIT.Protocols.StateSplitting.Core
public import QIT.Protocols.StateSplitting.MaximallyEntangled
public import QIT.States.Purification.ReferenceIsometry
public import QIT.States.Subnormalized
public import QIT.States.TraceNorm.Distance
public import QIT.States.TraceNorm.Variational
public import QIT.Symmetry.DeFinetti.RennerProjectors
public import QIT.Symmetry.SymmetricSubspace
public import QIT.Util.Matrix
public import QIT.Util.TensorPower

/-!
# Finite-block reverse Shannon adapters

The grouped canonical Kraus--Stinespring dilation puts Alice's environment
before Bob's transferred output.  Applied to the purified CKR reference, it
gives an input-independent pure source for state splitting whose Bob--reference
marginal is exactly the ideal tensor-power channel output.  These constructions
and target-marginal identities adapt the local-dilation step of
[BertaChristandlRenner2009Qrst, QRST_v18.tex:631-696]; they do not construct a
state-splitting protocol or assert finite-block achievability.

The generic perturbation and error-bookkeeping bounds charge a nearby candidate
channel through the CKR polynomial factor and the defect of the shared
permutation law, following the error-reduction route of
[BertaChristandlRenner2009Qrst, QRST_v18.tex:617-642] and the post-selection
bound [BertaChristandlRenner2009Qrst, QRST_v18.tex:1426-1433].
-/

@[expose] public section

open QIT
open scoped ComplexOrder MatrixOrder BigOperators

noncomputable section

namespace QIT
namespace FiniteBlock

universe u v w x y z s t p

section StateSplittingAdapter

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The grouped `n`-use canonical Kraus--Stinespring dilation, with the complete
environment on Alice's side and the channel output on Bob's side.  The output
lists Alice's kept environment first and Bob's transferred register second,
which is the kept-register-first order `a × A' × R` of a state-splitting
source. -/
def ckrStateSplittingDilation (N : Channel a b) (n : ℕ) :
    ReferenceIsometry (TensorPower a n)
      (Prod (TensorPower (Prod a b) n) (TensorPower b n)) :=
  (N.krausStinespring.tensorPowerBipartite n).reindexOutput
    (Equiv.prodComm (TensorPower b n) (TensorPower (Prod a b) n))

/-- Tracing Alice's grouped environment from the reindexed dilation recovers
exactly the `n`-fold channel, including on inputs entangled with a reference. -/
theorem ckrStateSplittingDilation_complementaryChannel (N : Channel a b) (n : ℕ) :
    (ckrStateSplittingDilation N n).complementaryChannel = N.tensorPower n := by
  unfold ckrStateSplittingDilation
  rw [ReferenceIsometry.complementaryChannel_reindex_swap,
    ReferenceIsometry.tensorPowerBipartite_outputChannel,
    Channel.krausStinespring_outputChannel]

/-- The pure state-splitting source obtained by applying the grouped canonical
Stinespring dilation to the fixed purified CKR post-selection reference.
Alice keeps `C = (A × B)^n`, Bob's transferred register is `B^n`, and the
reference is `A^n × R'`. -/
def ckrStateSplittingSourceVector [Nonempty a] (N : Channel a b) (n : ℕ) :
    PureVector
      (Prod (Prod (TensorPower (Prod a b) n) (TensorPower b n))
        (Prod (TensorPower a n) (ckrPurifyingRegister a n))) :=
  (ckrStateSplittingDilation N n).applyPureVector
    (ckrPostSelectionPurifiedReferenceVector (a := a) n)

/-- The ideal Bob--reference marginal against which state splitting is run. -/
def ckrIdealStateSplittingTargetMarginal [Nonempty a] (N : Channel a b) (n : ℕ) :
    State (Prod (TensorPower b n)
      (Prod (TensorPower a n) (ckrPurifyingRegister a n))) :=
  ((N.tensorPower n).prod
    (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n)))).applyState
      (ckrPostSelectionPurifiedReferenceState (a := a) n)

/-- The density state of the pure adapter source is the dilation channel acting
on the fixed CKR reference, with no input-dependent choice. -/
theorem ckrStateSplittingSourceVector_state [Nonempty a] (N : Channel a b) (n : ℕ) :
    (ckrStateSplittingSourceVector N n).state =
      (((Channel.ofReferenceIsometry (ckrStateSplittingDilation N n)).prod
        (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n)))).applyState
          (ckrPostSelectionPurifiedReferenceState (a := a) n)) := by
  unfold ckrStateSplittingSourceVector
  rw [← ckrPostSelectionPurifiedReferenceVector_state,
    Channel.ofReferenceIsometry_prod_id_applyState]

/-- Exact ideal target-marginal recovery: tracing Alice's kept environment from
the adapted source gives `(N^{⊗n} ⊗ id_{A^nR'})` applied to the CKR state. -/
theorem ckrStateSplittingSource_targetMarginal [Nonempty a] (N : Channel a b) (n : ℕ) :
    ((Channel.traceOutLeft (TensorPower (Prod a b) n) (TensorPower b n)).prod
      (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n)))).applyState
        (ckrStateSplittingSourceVector N n).state =
      ckrIdealStateSplittingTargetMarginal N n := by
  rw [ckrStateSplittingSourceVector_state,
    Channel.applyState_comp_prod_idChannel]
  change (((ckrStateSplittingDilation N n).complementaryChannel).prod
    (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n)))).applyState
      (ckrPostSelectionPurifiedReferenceState (a := a) n) = _
  rw [ckrStateSplittingDilation_complementaryChannel]
  rfl

/-- Any state-splitting circuit over the adapted normalized CKR source has the
exact ideal `B^n × (A^n × R')` target marginal.  The circuit operations,
communication wire, trash registers, and embezzling resource remain generic. -/
theorem ckrStateSplittingProtocol_targetMarginalAR
    [Nonempty a] [Nonempty b] (N : Channel a b) (n : ℕ)
    {q : Type w} {tA : Type x} {tB : Type y} {ea : Type z} {eb : Type s}
    {pa : Type t} {pb : Type p}
    [Fintype q] [DecidableEq q]
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (P : StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (Prod (TensorPower a n) (ckrPurifyingRegister a n))
      q tA tB ea eb pa pb (ckrStateSplittingSourceVector N n) 1) :
    P.targetMarginalAR = (ckrIdealStateSplittingTargetMarginal N n).toSubnormalized := by
  apply SubnormalizedState.ext
  change (((Channel.traceOutLeft (TensorPower (Prod a b) n) (TensorPower b n)).prod
    (Channel.idChannel (Prod (TensorPower a n) (ckrPurifyingRegister a n)))).map
      (1 • (ckrStateSplittingSourceVector N n).state.matrix)) = _
  rw [one_smul]
  exact congrArg State.matrix (ckrStateSplittingSource_targetMarginal N n)

/-- Reference-first form of the exact target-marginal identity, matching the
orientation used by the state-splitting smooth-max-information bound. -/
theorem ckrStateSplittingProtocol_targetMarginalRA
    [Nonempty a] [Nonempty b] (N : Channel a b) (n : ℕ)
    {q : Type w} {tA : Type x} {tB : Type y} {ea : Type z} {eb : Type s}
    {pa : Type t} {pb : Type p}
    [Fintype q] [DecidableEq q]
    [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (P : StateSplittingProtocol
      (TensorPower (Prod a b) n) (TensorPower b n)
      (Prod (TensorPower a n) (ckrPurifyingRegister a n))
      q tA tB ea eb pa pb (ckrStateSplittingSourceVector N n) 1) :
    P.targetMarginalRA =
      (ckrIdealStateSplittingTargetMarginal N n).toSubnormalized.reindex
        (Equiv.prodComm (TensorPower b n)
          (Prod (TensorPower a n) (ckrPurifyingRegister a n))) := by
  rw [StateSplittingProtocol.targetMarginalRA_eq_targetMarginalAR_reindex,
    ckrStateSplittingProtocol_targetMarginalAR]

end StateSplittingAdapter

section ErrorBookkeeping

/-- Moving a candidate channel to a nearby channel increases its error on any
fixed input-reference state by at most the uniform diamond perturbation. -/
theorem referenceTraceNorm_le_referenceTraceNorm_add_diamondNorm
    {a : Type u} {b : Type v} {r : Type w}
    [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
    (F P Q : Channel a b) (ω : State (Prod a r)) :
    traceNorm ((MatrixMap.channelDifference F P).kron
      (Channel.idChannel r).map ω.matrix) ≤
    traceNorm ((MatrixMap.channelDifference F Q).kron
      (Channel.idChannel r).map ω.matrix) + P.diamondNorm Q := by
  rw [MatrixMap.channelDifference_kron_id_apply_eq_output_sub,
    MatrixMap.channelDifference_kron_id_apply_eq_output_sub]
  change traceNormDistance ((F.prod (Channel.idChannel r)).applyState ω).matrix
      ((P.prod (Channel.idChannel r)).applyState ω).matrix ≤
    traceNormDistance ((F.prod (Channel.idChannel r)).applyState ω).matrix
      ((Q.prod (Channel.idChannel r)).applyState ω).matrix + P.diamondNorm Q
  have htriangle := normalizedTraceDistance_triangle
    ((F.prod (Channel.idChannel r)).applyState ω).matrix
    ((Q.prod (Channel.idChannel r)).applyState ω).matrix
    ((P.prod (Channel.idChannel r)).applyState ω).matrix
  have hperturbation := Channel.traceNormDistance_matrix_prod_id_le_diamondNorm P Q ω
  have hcommute := traceNormDistance_comm
    ((Q.prod (Channel.idChannel r)).applyState ω).matrix
    ((P.prod (Channel.idChannel r)).applyState ω).matrix
  simp only [normalizedTraceDistance_eq] at htriangle
  linarith

/-- Perturbing the candidate before permutation symmetrization charges the
perturbation with the CKR polynomial factor, in addition to the defect of the
shared permutation law. -/
theorem diamondNorm_tensorPower_randomlyPermutedChannel_le_of_perturbed
    {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    (n : ℕ) (E : Channel a b)
    (P Q : Channel (TensorPower a n) (TensorPower b n))
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ)
    (hr : ∀ q, 0 ≤ r q) (hrsum : ∑ q, r q = 1) {η : ℝ}
    (hperturbation : P.diamondNorm Q ≤ η) :
    (E.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P r hr hrsum) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference (E.tensorPower n) Q).kron
          (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) +
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) * η +
      ∑ q, |r q - Channel.idealPermutationWeights n q| := by
  have hbase := Channel.diamondNorm_tensorPower_randomlyPermutedChannel_le
    n E P r hr hrsum
  have href := referenceTraceNorm_le_referenceTraceNorm_add_diamondNorm
    (E.tensorPower n) P Q (ckrPostSelectionPurifiedReferenceState n)
  have hpoly : (0 : ℝ) ≤ ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) := by
    positivity
  calc
    (E.tensorPower n).diamondNorm
        (Channel.randomlyPermutedChannel n P r hr hrsum) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference (E.tensorPower n) P).kron
          (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) +
        ∑ q, |r q - Channel.idealPermutationWeights n q| := hbase
    _ ≤ ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        (traceNorm ((MatrixMap.channelDifference (E.tensorPower n) Q).kron
          (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) + P.diamondNorm Q) +
        ∑ q, |r q - Channel.idealPermutationWeights n q| :=
      add_le_add (mul_le_mul_of_nonneg_left href hpoly) (le_refl _)
    _ ≤ ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        (traceNorm ((MatrixMap.channelDifference (E.tensorPower n) Q).kron
          (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) + η) +
        ∑ q, |r q - Channel.idealPermutationWeights n q| := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add_right hperturbation _) hpoly) (le_refl _)
    _ = ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference (E.tensorPower n) Q).kron
          (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) +
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) * η +
      ∑ q, |r q - Channel.idealPermutationWeights n q| := by ring

end ErrorBookkeeping

end FiniteBlock
end QIT
