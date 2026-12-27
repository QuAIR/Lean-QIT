/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Simulation.PermutationOutput
public import QIT.Protocols.ReverseShannon.Symmetrization

/-!
# Reverse Shannon simulation — Symmetrized Protocol
-/

@[expose] public section

open QIT
open scoped ComplexOrder MatrixOrder BigOperators

noncomputable section

namespace QIT.ReverseShannonPermutation

universe u v w y z s t m o p l

/-! ### Seed collapse and sum helpers -/

section SeedCollapse

variable {L : Type l} [Fintype L] [DecidableEq L]

/-- The seed matrix entry at a common left label equals the weight when both
right labels agree with it, and vanishes otherwise. -/
theorem seedVector_state_matrix_same_left (w : L → ℝ) (hw : ∀ l, 0 ≤ w l)
    (hsum : ∑ l, w l = 1) (l l' : L) :
    (seedVector w hw hsum).state.matrix (l, l') (l, l') = if l = l' then (w l : ℂ) else 0 := by
  rw [seedVector_state_matrix_apply]
  unfold seedAmp
  by_cases h : l = l'
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw l)]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

/-- Collapsing the double seed sum: only the diagonal label survives. -/
theorem seed_double_sum_collapse_mul (w : L → ℝ) (hw : ∀ l, 0 ≤ w l)
    (hsum : ∑ l, w l = 1) (l' : L) (F : L → ℂ) :
    ∑ l, (seedVector w hw hsum).state.matrix (l, l') (l, l') * F l = (w l' : ℂ) * F l' := by
  refine Eq.trans (Finset.sum_eq_single l' ?_ ?_) ?_
  · intro b _ hb
    rw [seedVector_state_matrix_same_left w hw hsum b l', ite_eq_right hb, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ l') hnot
  · rw [seedVector_state_matrix_same_left w hw hsum l' l', ite_eq_left rfl]

/-- Entry form of distributing a real scalar through a finite sum of matrices. -/
theorem matrix_sum_real_smul_apply {α : Type u} {ι : Type w} [Fintype α] [DecidableEq α]
    [Fintype ι] (c : ι → ℝ) (F : ι → CMatrix α) (i j : α) :
    (∑ l, c l • F l) i j = ∑ l, (c l : ℂ) * F l i j := by
  refine Eq.trans (congrFun (Finset.sum_apply i Finset.univ (fun l => c l • F l)) j) ?_
  refine Eq.trans (Finset.sum_apply j Finset.univ (fun l => (c l • F l) i)) ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  show (c l) • (F l i j) = ((c l : ℂ)) * F l i j
  exact RCLike.real_smul_eq_coe_mul _ _

/-- Rotating a triple sum so that the innermost index becomes outermost. -/
theorem sum_rotate3 {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] {M : Type*}
    [AddCommMonoid M] (F : ι → κ → ν → M) :
    (∑ i, ∑ j, ∑ k, F i j k) = ∑ k, ∑ i, ∑ j, F i j k :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

end SeedCollapse

/-! ### The lifted protocol -/

section LiftProtocol

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable {n : ℕ}
variable {L : Type l} [Fintype L] [DecidableEq L]
variable {x : Type w} {q : Type y} {tA : Type z} {tB : Type s}
variable {ea : Type t} {eb : Type m} {pa : Type o} {pb : Type p}
variable [Fintype x] [Fintype q] [DecidableEq q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable {E : Channel (TensorPower a n) (TensorPower b n)}
variable (P : ReverseShannonOneShotProtocol E x q tA tB ea eb pa pb)
variable (w : L → ℝ) (hw : ∀ l, 0 ≤ w l) (hsum : ∑ l, w l = 1)
variable (actA actB : L → Equiv.Perm (Fin n))

/-- One transcript branch of the lifted realization: the seed-weighted sum of
the permuted base branches. -/
theorem liftedRealizationTerm_apply (res : x) (X : CMatrix (TensorPower a n))
    (bo bo' : TensorPower b n) :
    liftedRealizationTerm P w hw hsum actA actB res X bo bo' =
      ∑ l : L, (w l : ℂ) *
        baseRealizationTerm P res ((permutationChannel (a := a) n (actA l)).map X)
          (permEquiv (a := b) n (actB l) bo) (permEquiv (a := b) n (actB l) bo') := by
  show (∑ tbo : tB, ∑ tao : tA,
      liftedBobStep P actB res (liftedAliceStep P w hw hsum actA res X)
        ((bo, tbo), tao) ((bo', tbo), tao)) =
    ∑ l : L, (w l : ℂ) *
      (∑ tbo : tB, ∑ tao : tA,
        baseBobStep P res (baseAliceStep P res ((permutationChannel (a := a) n (actA l)).map X))
          ((permEquiv (a := b) n (actB l) bo, tbo), tao)
          ((permEquiv (a := b) n (actB l) bo', tbo), tao))
  refine Eq.trans (Finset.sum_congr rfl fun tbo _ => Finset.sum_congr rfl fun tao _ =>
    liftedBobStep_apply P actB res (liftedAliceStep P w hw hsum actA res X) bo bo' tbo tbo tao tao) ?_
  refine Eq.trans (sum_rotate3 (fun (tbo : tB) (tao : tA) (l' : L) =>
    (P.bobChannel res).map
      (fun (z : Prod q eb) (z' : Prod q eb) =>
        liftedAliceStep P w hw hsum actA res X ((z.1, tao), (z.2, l')) ((z'.1, tao), (z'.2, l')))
      (permEquiv (a := b) n (actB l') bo, tbo) (permEquiv (a := b) n (actB l') bo', tbo))) ?_
  -- The per-(label, Bob trash, Alice trash) computation.
  have hmain : ∀ (l : L) (tbo : tB) (tao : tA),
      (P.bobChannel res).map
        (fun (z : Prod q eb) (z' : Prod q eb) =>
          liftedAliceStep P w hw hsum actA res X ((z.1, tao), (z.2, l)) ((z'.1, tao), (z'.2, l)))
        (permEquiv (a := b) n (actB l) bo, tbo) (permEquiv (a := b) n (actB l) bo', tbo) =
      (w l : ℂ) * baseBobStep P res
        (baseAliceStep P res ((permutationChannel (a := a) n (actA l)).map X))
        ((permEquiv (a := b) n (actB l) bo, tbo), tao) ((permEquiv (a := b) n (actB l) bo', tbo), tao) := by
    intro l tbo tao
    -- Alice's lifted step, read by Bob at seed label `l`, as a sum over her labels.
    have hfun : (fun (z : Prod q eb) (z' : Prod q eb) =>
        liftedAliceStep P w hw hsum actA res X ((z.1, tao), (z.2, l)) ((z'.1, tao), (z'.2, l))) =
      ∑ l' : L, fun (z : Prod q eb) (z' : Prod q eb) =>
        (seedVector w hw hsum).state.matrix (l', l) (l', l) *
          baseAliceStep P res ((permutationChannel (a := a) n (actA l')).map X)
            ((z.1, tao), z.2) ((z'.1, tao), z'.2) := by
      apply Matrix.ext
      intro z z'
      refine Eq.trans (liftedAliceStep_apply P w hw hsum actA res X z.1 tao z.2 l z'.1 tao z'.2 l)
        ?_
      exact (matrix_sum_apply
        (fun l' : L => fun (z : Prod q eb) (z' : Prod q eb) =>
          (seedVector w hw hsum).state.matrix (l', l) (l', l) *
            baseAliceStep P res ((permutationChannel (a := a) n (actA l')).map X)
              ((z.1, tao), z.2) ((z'.1, tao), z'.2)) z z').symm
    refine Eq.trans (matrixMap_congr_entry (P.bobChannel res).map hfun _ _) ?_
    -- Each label term: scalar out, then the base Bob step.
    have hterm : ∀ l' : L,
        (P.bobChannel res).map
          (fun (z : Prod q eb) (z' : Prod q eb) =>
            (seedVector w hw hsum).state.matrix (l', l) (l', l) *
              baseAliceStep P res ((permutationChannel (a := a) n (actA l')).map X)
                ((z.1, tao), z.2) ((z'.1, tao), z'.2))
          (permEquiv (a := b) n (actB l) bo, tbo) (permEquiv (a := b) n (actB l) bo', tbo) =
        (seedVector w hw hsum).state.matrix (l', l) (l', l) * baseBobStep P res
          (baseAliceStep P res ((permutationChannel (a := a) n (actA l')).map X))
          ((permEquiv (a := b) n (actB l) bo, tbo), tao)
          ((permEquiv (a := b) n (actB l) bo', tbo), tao) := by
      intro l'
      have hscalar : (fun (z : Prod q eb) (z' : Prod q eb) =>
          (seedVector w hw hsum).state.matrix (l', l) (l', l) *
            baseAliceStep P res ((permutationChannel (a := a) n (actA l')).map X)
              ((z.1, tao), z.2) ((z'.1, tao), z'.2)) =
        (seedVector w hw hsum).state.matrix (l', l) (l', l) •
          (fun (z : Prod q eb) (z' : Prod q eb) =>
            baseAliceStep P res ((permutationChannel (a := a) n (actA l')).map X)
              ((z.1, tao), z.2) ((z'.1, tao), z'.2)) := by
        funext z z'
        show (seedVector w hw hsum).state.matrix (l', l) (l', l) *
            baseAliceStep P res ((permutationChannel (a := a) n (actA l')).map X)
              ((z.1, tao), z.2) ((z'.1, tao), z'.2) =
          (seedVector w hw hsum).state.matrix (l', l) (l', l) *
            baseAliceStep P res ((permutationChannel (a := a) n (actA l')).map X)
              ((z.1, tao), z.2) ((z'.1, tao), z'.2)
        rfl
      refine Eq.trans (matrixMap_congr_entry (P.bobChannel res).map hscalar _ _) ?_
      refine Eq.trans (matrixMap_apply_smul (P.bobChannel res).map
        ((seedVector w hw hsum).state.matrix (l', l) (l', l))
        (fun (z : Prod q eb) (z' : Prod q eb) =>
          baseAliceStep P res ((permutationChannel (a := a) n (actA l')).map X)
            ((z.1, tao), z.2) ((z'.1, tao), z'.2)) _ _) ?_
      rw [baseBobStep_apply P res
        (baseAliceStep P res ((permutationChannel (a := a) n (actA l')).map X))
        (permEquiv (a := b) n (actB l) bo) (permEquiv (a := b) n (actB l) bo') tbo tbo tao tao]
    -- Push Bob's channel through the label sum and collapse the seed.
    refine Eq.trans (matrixMap_apply_sum (P.bobChannel res).map
      (fun l' : L => fun (z : Prod q eb) (z' : Prod q eb) =>
        (seedVector w hw hsum).state.matrix (l', l) (l', l) *
          baseAliceStep P res ((permutationChannel (a := a) n (actA l')).map X)
            ((z.1, tao), z.2) ((z'.1, tao), z'.2)) _ _) ?_
    refine Eq.trans (Finset.sum_congr rfl fun l' _ => hterm l') ?_
    exact seed_double_sum_collapse_mul w hw hsum l
      (fun l' => baseBobStep P res
        (baseAliceStep P res ((permutationChannel (a := a) n (actA l')).map X))
        ((permEquiv (a := b) n (actB l) bo, tbo), tao) ((permEquiv (a := b) n (actB l) bo', tbo), tao))

  refine Finset.sum_congr rfl fun l _ => ?_
  refine Eq.trans (Finset.sum_congr rfl fun tbo _ => Finset.sum_congr rfl fun tao _ =>
    hmain l tbo tao) ?_
  -- Pull the common scalar back out of the two trash sums.
  refine Eq.trans (Finset.sum_congr rfl fun tbo _ =>
    (Finset.mul_sum Finset.univ
      (fun tao : tA => baseBobStep P res
        (baseAliceStep P res ((permutationChannel (a := a) n (actA l)).map X))
        ((permEquiv (a := b) n (actB l) bo, tbo), tao) ((permEquiv (a := b) n (actB l) bo', tbo), tao))
      (w l : ℂ)).symm) ?_
  exact (Finset.mul_sum Finset.univ
    (fun tbo : tB => ∑ tao : tA, baseBobStep P res
      (baseAliceStep P res ((permutationChannel (a := a) n (actA l)).map X))
      ((permEquiv (a := b) n (actB l) bo, tbo), tao) ((permEquiv (a := b) n (actB l) bo', tbo), tao))
    (w l : ℂ)).symm

/-- The transcript sum of the lifted circuit is the seed-weighted sum of the
permuted base realizations. -/
theorem liftedTranscriptSum_apply (X : CMatrix (TensorPower a n))
    (bo bo' : TensorPower b n) :
    (∑ res : x,
      partialTraceB (a := TensorPower b n) (b := tB)
        (partialTraceB (a := Prod (TensorPower b n) tB) (b := tA)
          (liftedBobStep P actB res (liftedAliceStep P w hw hsum actA res X)))) bo bo' =
      ∑ l : L, (w l : ℂ) *
        ((permutationChannel (a := b) n (actB l)).comp
          (P.realization.comp (permutationChannel (a := a) n (actA l)))).map X bo bo' := by
  refine Eq.trans (matrix_sum_apply (fun res : x =>
    partialTraceB (a := TensorPower b n) (b := tB)
      (partialTraceB (a := Prod (TensorPower b n) tB) (b := tA)
        (liftedBobStep P actB res (liftedAliceStep P w hw hsum actA res X)))) bo bo') ?_
  refine Eq.trans (Finset.sum_congr rfl fun res _ =>
    liftedRealizationTerm_apply P w hw hsum actA actB res X bo bo') ?_
  refine Eq.trans Finset.sum_comm ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Eq.trans (Finset.mul_sum Finset.univ
      (fun res : x => baseRealizationTerm P res ((permutationChannel (a := a) n (actA l)).map X)
        (permEquiv (a := b) n (actB l) bo) (permEquiv (a := b) n (actB l) bo')) (w l : ℂ)).symm ?_
  refine Eq.trans (congrArg (fun c : ℂ => (w l : ℂ) * c)
      ((matrix_sum_apply (fun res : x =>
        baseRealizationTerm P res ((permutationChannel (a := a) n (actA l)).map X))
        (permEquiv (a := b) n (actB l) bo) (permEquiv (a := b) n (actB l) bo')).symm.trans
      (congrFun (congrFun (P.realization_map ((permutationChannel (a := a) n (actA l)).map X)).symm
        (permEquiv (a := b) n (actB l) bo)) (permEquiv (a := b) n (actB l) bo')))) ?_
  show (w l : ℂ) * P.realization.map ((permutationChannel (a := a) n (actA l)).map X)
      (permEquiv (a := b) n (actB l) bo) (permEquiv (a := b) n (actB l) bo') = _
  exact congrArg (fun c : ℂ => (w l : ℂ) * c)
    (permutationChannel_map_apply (a := b) n (actB l)
      (P.realization.map ((permutationChannel (a := a) n (actA l)).map X)) bo bo').symm

/-- The lifted protocol: the seeded resource, Alice's controlled-permutation
instrument, Bob's controlled-permutation correction, and the pinned mixture. -/
def liftProtocol : ReverseShannonOneShotProtocol E x q tA tB (Prod ea L) (Prod eb L) pa pb where
  resource := liftResource P w hw hsum
  aliceInstrument := liftAliceInstrument P actA
  bobChannel := liftBobChannel P actB
  realization := liftRealization P w hw hsum actA actB
  realization_map := by
    intro X
    apply Matrix.ext
    intro bo bo'
    show (Channel.convexMixture
        (fun l : L => (permutationChannel (a := b) n (actB l)).comp
          (P.realization.comp (permutationChannel (a := a) n (actA l)))) w hw hsum).map X bo bo' = _
    rw [Channel.convexMixture_map]
    refine Eq.trans (matrix_sum_real_smul_apply w
      (fun l : L => ((permutationChannel (a := b) n (actB l)).comp
        (P.realization.comp (permutationChannel (a := a) n (actA l)))).map X) bo bo') ?_
    exact (liftedTranscriptSum_apply P w hw hsum actA actB X bo bo').symm

theorem liftProtocol_inducedChannel :
    (liftProtocol P w hw hsum actA actB).inducedChannel = liftRealization P w hw hsum actA actB :=
  rfl

theorem liftProtocol_embezzlingAccuracy :
    (liftProtocol P w hw hsum actA actB).embezzlingAccuracy = P.embezzlingAccuracy :=
  rfl

theorem liftProtocol_quantumCommunicationCost :
    (liftProtocol P w hw hsum actA actB).quantumCommunicationCost = P.quantumCommunicationCost :=
  rfl

theorem liftProtocol_classicalCommunicationCost :
    (liftProtocol P w hw hsum actA actB).classicalCommunicationCost = P.classicalCommunicationCost :=
  rfl

theorem liftProtocol_diamondError [Nonempty a] :
    (liftProtocol P w hw hsum actA actB).diamondError =
      Channel.diamondNorm (liftRealization P w hw hsum actA actB) E := rfl

/-- With the label set the pair of shared permutations, Alice applying the
first and Bob the inverse of the second, the lifted realization is exactly the
randomly permuted channel of the base realization. -/
theorem liftRealization_eq_randomlyPermutedChannel
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ) (hr : ∀ q, 0 ≤ r q)
    (hrsum : ∑ q, r q = 1) :
    liftRealization P r hr hrsum Prod.fst (fun q => q.2⁻¹) =
      Channel.randomlyPermutedChannel n P.realization r hr hrsum :=
  rfl

/-- The ideal shared-randomness law gives the symmetrized channel of the base
realization; the seed is then the maximally entangled state on the
permutation group. -/
theorem liftRealization_symmetrizedChannel :
    liftRealization P (Channel.uniformPermutationWeights n)
        (Channel.uniformPermutationWeights_nonneg n) (Channel.uniformPermutationWeights_sum n)
        id (fun σ => σ⁻¹) =
      Channel.symmetrizedChannel n P.realization :=
  rfl

omit [DecidableEq L] in
/-- If the seed labels are never acted upon, the lift is the identity on the
base realization regardless of the law: no permutation is ever applied. -/
theorem liftRealization_id (w : L → ℝ) (hw : ∀ l, 0 ≤ w l) (hsum : ∑ l, w l = 1) :
    liftRealization P w hw hsum (fun _ => 1) (fun _ => 1) = P.realization := by
  unfold liftRealization
  refine Eq.trans (Channel.convexMixture_const
    ((permutationChannel (a := b) n 1).comp
      (P.realization.comp (permutationChannel (a := a) n 1))) w hw hsum) ?_
  rw [Channel.permutationChannel_one (a := b) n, Channel.permutationChannel_one (a := a) n,
    Channel.mk.injEq]
  ext X i j
  simp [Channel.comp, Channel.idChannel, MatrixMap.ofKraus]

theorem liftResource_ideal :
    liftResource P (Channel.uniformPermutationWeights n)
        (Channel.uniformPermutationWeights_nonneg n) (Channel.uniformPermutationWeights_sum n) =
      seedAugmentedResource P.resource
        (PureVector.maximallyEntangled (Equiv.refl (Equiv.Perm (Fin n)))) := by
  unfold liftResource
  exact congrArg _ seedVector_uniform_eq_maximallyEntangled

end LiftProtocol

end QIT.ReverseShannonPermutation
