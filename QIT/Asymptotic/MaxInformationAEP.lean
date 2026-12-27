/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Asymptotic.FiniteEntropyBounds
public import QIT.Channels.DiamondNorm
public import QIT.OneShot.MaxInformation.EntropyBound
public import QIT.OneShot.SmoothNormalizedExtension
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Finite-block smooth max-information AEP

Finite-blocklength upper bound for the smooth max-information on tensor powers,
uniform over the normalized input state, with the blocklength threshold and the
error constant recorded explicitly
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1194-1209].

The bound is assembled from the entropy bound for the smooth max-information
and the finite entropy AEP at the transferred radius.  Its error constant is
the dimension-uniform constant of the library's finite entropy AEP, a
documented alternative to the printed curve: the factor
`log₂ (2 √ |A| + 1)` replaces the printed `(2 + ½ log₂ |A|)`, and the threshold
is the assembly threshold at the transferred radius instead of `2 (1 - ε²)`.

The uniform corollary specializes the radius to the inverse-polynomial
smoothing schedule `β / (6 (n + 1) ^ k)`: for every slack `μ > 0` the bound
holds with slack `μ` per block from a blocklength threshold that depends only
on the dimension, the schedule parameters and `μ`, uniformly over the input
state.  Every radius sequence that stays positive and below one and is
eventually bounded below by the schedule radius is covered as well; for
`|B| ≥ 2` the smoothing radius of the QRST direct construction is of this
form from some blocklength on.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section

/-! ## Relabeling subnormalized states -/

section Relabel

variable {α : Type u} {β : Type v} {γ : Type w}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- Relabeling a subnormalized state along the identity equivalence changes
nothing. -/
theorem SubnormalizedState.reindex_refl (ρ : SubnormalizedState α) :
    ρ.reindex (Equiv.refl α) = ρ := by
  apply SubnormalizedState.ext
  simp [SubnormalizedState.reindex]

/-- Relabeling a subnormalized state twice composes the relabelings. -/
theorem SubnormalizedState.reindex_reindex (ρ : SubnormalizedState α) (e₁ : α ≃ β)
    (e₂ : β ≃ γ) :
    (ρ.reindex e₁).reindex e₂ = ρ.reindex (e₁.trans e₂) := by
  apply SubnormalizedState.ext
  rw [SubnormalizedState.reindex_matrix, SubnormalizedState.reindex_matrix,
    SubnormalizedState.reindex_matrix, Matrix.submatrix_submatrix]
  rfl

/-- Relabeling back along the inverse equivalence recovers the state. -/
theorem SubnormalizedState.reindex_reindex_symm (ρ : SubnormalizedState α) (e : α ≃ β) :
    (ρ.reindex e).reindex e.symm = ρ := by
  have h : e.trans e.symm = Equiv.refl α := Equiv.ext fun x => e.symm_apply_apply x
  rw [SubnormalizedState.reindex_reindex, h, SubnormalizedState.reindex_refl]

/-- Relabeling along an inverse equivalence and then the equivalence recovers the
state. -/
theorem SubnormalizedState.reindex_symm_reindex (ρ : SubnormalizedState β) (e : α ≃ β) :
    (ρ.reindex e.symm).reindex e = ρ := by
  have h : e.symm.trans e = Equiv.refl β := Equiv.ext fun x => e.apply_symm_apply x
  rw [SubnormalizedState.reindex_reindex, h, SubnormalizedState.reindex_refl]

/-- Relabeling a subnormalized state is the action of the relabeling channel. -/
theorem SubnormalizedState.reindex_eq_applyTraceNonincreasingCP (ρ : SubnormalizedState α)
    (e : α ≃ β) :
    ρ.reindex e = ρ.applyTraceNonincreasingCP (Channel.reindex e).map
      (Channel.reindex e).traceNonincreasingCP_map := by
  apply SubnormalizedState.ext
  rw [SubnormalizedState.reindex_matrix, SubnormalizedState.applyTraceNonincreasingCP_matrix,
    Channel.reindex_map_submatrix]

/-- The subnormalized purified-distance ball is invariant under relabeling. -/
theorem SubnormalizedState.purifiedBall_reindex {ρ σ : SubnormalizedState α} {ε : ℝ}
    (e : α ≃ β) :
    (ρ.reindex e).purifiedBall ε (σ.reindex e) ↔ ρ.purifiedBall ε σ := by
  constructor
  · intro h
    have h' := SubnormalizedState.purifiedBall_of_traceNonincreasingCP
      (Channel.reindex e.symm).map (Channel.reindex e.symm).traceNonincreasingCP_map h
    rw [← SubnormalizedState.reindex_eq_applyTraceNonincreasingCP,
      ← SubnormalizedState.reindex_eq_applyTraceNonincreasingCP,
      SubnormalizedState.reindex_reindex_symm, SubnormalizedState.reindex_reindex_symm] at h'
    exact h'
  · intro h
    have h' := SubnormalizedState.purifiedBall_of_traceNonincreasingCP
      (Channel.reindex e).map (Channel.reindex e).traceNonincreasingCP_map h
    rw [← SubnormalizedState.reindex_eq_applyTraceNonincreasingCP,
      ← SubnormalizedState.reindex_eq_applyTraceNonincreasingCP] at h'
    exact h'

end Relabel

/-! ## Relabeling the conditioning system of the conditional max-entropy -/

section RelabelConditioning

variable {α : Type u} {β : Type v} {γ : Type w}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

omit [Fintype α] in
/-- The side-state reference matrix of the conditional max-entropy is relabeled
together with its side state. -/
theorem SubnormalizedState.identityTensorStateMatrix_reindex (σ : SubnormalizedState β)
    (e : β ≃ γ) :
    SubnormalizedState.identityTensorStateMatrix (a := α) (σ.reindex e) =
      (SubnormalizedState.identityTensorStateMatrix (a := α) σ).submatrix
        (Equiv.prodCongr (Equiv.refl α) e).symm (Equiv.prodCongr (Equiv.refl α) e).symm := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [SubnormalizedState.identityTensorStateMatrix, SubnormalizedState.reindex,
    Equiv.prodCongr]

/-- The trace-norm fidelity term of the conditional max-entropy is invariant
under relabeling the conditioning system of both the state and the side state. -/
theorem SubnormalizedState.conditionalMaxEntropyFidelityNorm_reindex
    (τ : SubnormalizedState (Prod α β)) (σ : SubnormalizedState β) (e : β ≃ γ) :
    traceNorm (psdSqrt (τ.reindex (Equiv.prodCongr (Equiv.refl α) e)).matrix *
        psdSqrt (SubnormalizedState.identityTensorStateMatrix (a := α) (σ.reindex e))) =
      traceNorm (psdSqrt τ.matrix *
        psdSqrt (SubnormalizedState.identityTensorStateMatrix (a := α) σ)) := by
  have hpsd : (SubnormalizedState.identityTensorStateMatrix (a := α) σ).PosSemidef :=
    Matrix.PosSemidef.one.kronecker σ.pos
  have hbi : Function.Bijective
      (Equiv.prodCongr (Equiv.refl α) e).symm :=
    (Equiv.prodCongr (Equiv.refl α) e).symm.bijective
  rw [SubnormalizedState.reindex_matrix,
    SubnormalizedState.identityTensorStateMatrix_reindex (α := α) σ e,
    SmoothNormalizedExtension.psdSqrt_submatrix_equiv _ τ.pos,
    SmoothNormalizedExtension.psdSqrt_submatrix_equiv _ hpsd,
    ← Matrix.submatrix_mul _ _ _ _ _ hbi]
  exact traceNorm_submatrix_equiv _ _

/-- The conditional max-entropy fidelity candidate is invariant under relabeling
the conditioning system of both the state and the side state. -/
theorem SubnormalizedState.conditionalMaxEntropyFidelityCandidate_reindex
    (τ : SubnormalizedState (Prod α β)) (σ : SubnormalizedState β) (e : β ≃ γ) :
    SubnormalizedState.conditionalMaxEntropyFidelityCandidate (a := α)
        (τ.reindex (Equiv.prodCongr (Equiv.refl α) e)) (σ.reindex e) =
      SubnormalizedState.conditionalMaxEntropyFidelityCandidate (a := α) τ σ := by
  unfold SubnormalizedState.conditionalMaxEntropyFidelityCandidate
  rw [SubnormalizedState.conditionalMaxEntropyFidelityNorm_reindex τ σ e]

/-- The raw conditional max-entropy is invariant under relabeling the
conditioning system. -/
theorem SubnormalizedState.conditionalMaxEntropyRaw_reindex
    (τ : SubnormalizedState (Prod α β)) (e : β ≃ γ) :
    (τ.reindex (Equiv.prodCongr (Equiv.refl α) e)).conditionalMaxEntropyRaw =
      τ.conditionalMaxEntropyRaw := by
  rw [SubnormalizedState.conditionalMaxEntropyRaw_eq,
    SubnormalizedState.conditionalMaxEntropyRaw_eq]
  refine congrArg sSup (Set.ext fun h => ?_)
  constructor
  · rintro ⟨σ', hpos, rfl⟩
    have hback : (σ'.reindex e.symm).reindex e = σ' :=
      SubnormalizedState.reindex_symm_reindex σ' e
    have hnorm := SubnormalizedState.conditionalMaxEntropyFidelityNorm_reindex
      τ (σ'.reindex e.symm) e
    rw [hback] at hnorm
    refine ⟨σ'.reindex e.symm, ?_, ?_⟩
    · rw [← hnorm]
      exact hpos
    · unfold SubnormalizedState.conditionalMaxEntropyFidelityCandidate
      rw [← hnorm]
  · rintro ⟨σ, hpos, rfl⟩
    refine ⟨σ.reindex e, ?_, ?_⟩
    · rw [SubnormalizedState.conditionalMaxEntropyFidelityNorm_reindex τ σ e]
      exact hpos
    · unfold SubnormalizedState.conditionalMaxEntropyFidelityCandidate
      rw [SubnormalizedState.conditionalMaxEntropyFidelityNorm_reindex τ σ e]

/-- The smooth conditional max-entropy is invariant under relabeling the
conditioning system. -/
theorem SubnormalizedState.smoothConditionalMaxEntropyRaw_reindex
    (τ : SubnormalizedState (Prod α β)) (ε : ℝ) (e : β ≃ γ) :
    (τ.reindex (Equiv.prodCongr (Equiv.refl α) e)).smoothConditionalMaxEntropyRaw ε =
      τ.smoothConditionalMaxEntropyRaw ε := by
  rw [SubnormalizedState.smoothConditionalMaxEntropyRaw_eq,
    SubnormalizedState.smoothConditionalMaxEntropyRaw_eq]
  refine congrArg sInf (Set.ext fun h => ?_)
  constructor
  · rintro ⟨τ', hball, rfl⟩
    have hb := (SubnormalizedState.purifiedBall_reindex (ρ := τ)
      (σ := τ'.reindex (Equiv.prodCongr (Equiv.refl α) e).symm)
      (Equiv.prodCongr (Equiv.refl α) e)).mp (by
        rw [SubnormalizedState.reindex_symm_reindex]
        exact hball)
    refine ⟨τ'.reindex (Equiv.prodCongr (Equiv.refl α) e).symm, hb, ?_⟩
    calc τ'.conditionalMaxEntropyRaw
        = ((τ'.reindex (Equiv.prodCongr (Equiv.refl α) e).symm).reindex
            (Equiv.prodCongr (Equiv.refl α) e)).conditionalMaxEntropyRaw :=
          congrArg SubnormalizedState.conditionalMaxEntropyRaw
            (SubnormalizedState.reindex_symm_reindex τ' (Equiv.prodCongr (Equiv.refl α) e)).symm
      _ = (τ'.reindex (Equiv.prodCongr (Equiv.refl α) e).symm).conditionalMaxEntropyRaw :=
          SubnormalizedState.conditionalMaxEntropyRaw_reindex _ e
  · rintro ⟨τ', hball, rfl⟩
    refine ⟨τ'.reindex (Equiv.prodCongr (Equiv.refl α) e),
      (SubnormalizedState.purifiedBall_reindex (ρ := τ) (σ := τ')
        (Equiv.prodCongr (Equiv.refl α) e)).mpr hball, ?_⟩
    exact (SubnormalizedState.conditionalMaxEntropyRaw_reindex τ' e).symm

/-- Embedding a relabeled state is relabeling the embedded subnormalized
state. -/
theorem State.toSubnormalized_reindex (τ : State α) (e : α ≃ β) :
    (τ.reindex e).toSubnormalized = τ.toSubnormalized.reindex e := by
  apply SubnormalizedState.ext
  rfl

/-- Relabeling the conditioning system leaves the normalized-center smooth
conditional max-entropy unchanged. -/
theorem State.smoothConditionalMaxEntropy_reindex (τ : State (Prod α β)) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (e : β ≃ γ) :
    (τ.reindex (Equiv.prodCongr (Equiv.refl α) e)).smoothConditionalMaxEntropy ε hε0 hε1 =
      τ.smoothConditionalMaxEntropy ε hε0 hε1 := by
  have hlhs : (τ.reindex (Equiv.prodCongr (Equiv.refl α) e)).smoothConditionalMaxEntropy
        ε hε0 hε1 =
      (τ.toSubnormalized.reindex (Equiv.prodCongr (Equiv.refl α) e)).smoothConditionalMaxEntropyRaw ε := by
    have h : ((τ.reindex (Equiv.prodCongr (Equiv.refl α) e)).toSubnormalized).smoothConditionalMaxEntropyRaw ε =
        (τ.toSubnormalized.reindex (Equiv.prodCongr (Equiv.refl α) e)).smoothConditionalMaxEntropyRaw ε := by
      rw [State.toSubnormalized_reindex]
    exact h
  have hrhs : τ.smoothConditionalMaxEntropy ε hε0 hε1 =
      τ.toSubnormalized.smoothConditionalMaxEntropyRaw ε := rfl
  rw [hlhs, hrhs]
  exact SubnormalizedState.smoothConditionalMaxEntropyRaw_reindex τ.toSubnormalized ε e

/-- On a one-point index type every sum has a single summand. -/
private theorem finset_sum_eq_of_subsingleton {δ : Type v} [Fintype δ] [DecidableEq δ]
    [Subsingleton δ] (g : δ → ℂ) (p : δ) : ∑ k : δ, g k = g p := by
  refine Finset.sum_eq_single p ?_ ?_
  · intro k _ hne
    exact absurd (Subsingleton.elim k p) hne
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- A state whose conditioning system is a one-point system equals its first
marginal tensored with the unit state once the conditioning system is collapsed
to a point. -/
theorem State.reindex_prodCongr_eq_marginalA_prod_unit [Subsingleton β]
    (τ : State (Prod α β)) (e : β ≃ PUnit) :
    τ.reindex (Equiv.prodCongr (Equiv.refl α) e) = τ.marginalA.prod State.unit := by
  apply State.ext
  ext ⟨i, k⟩ ⟨j, l⟩
  have hsum : τ.marginalA.matrix i j = τ.matrix (i, e.symm k) (j, e.symm l) := by
    show (∑ k' : β, τ.matrix (i, k') (j, k')) = _
    rw [finset_sum_eq_of_subsingleton _ (e.symm l), Subsingleton.elim (e.symm k) (e.symm l)]
  have hE : ∀ p : Prod α PUnit,
      (Equiv.prodCongr (Equiv.refl α) e).symm p = (p.1, e.symm p.2) := fun p => rfl
  rw [State.reindex_matrix, Matrix.submatrix_apply, hE (i, k), hE (j, l), ← hsum]
  show τ.marginalA.matrix i j =
    (Matrix.kronecker τ.marginalA.matrix (State.unit : State PUnit).matrix) (i, k) (j, l)
  simp [State.unit]

end RelabelConditioning

/-! ## One-point conditioning systems -/

section OnePoint

variable {a : Type u}
variable [Fintype a] [DecidableEq a] [Nonempty a]

/-- Every tensor power of the one-point system is a one-point system. -/
private theorem tensorPower_punit_subsingleton (n : ℕ) :
    Subsingleton (TensorPower PUnit n) := by
  induction n with
  | zero => exact inferInstanceAs (Subsingleton PUnit)
  | succ n ih =>
      refine ⟨fun p q => ?_⟩
      exact Prod.ext (Subsingleton.elim _ _) (ih.elim _ _)

/-- The canonical point of a tensor power of the one-point system. -/
private def tensorPowerPUnitPoint (n : ℕ) : TensorPower PUnit n :=
  match n with
  | 0 => PUnit.unit
  | n + 1 => (PUnit.unit, tensorPowerPUnitPoint n)

/-- Collapsing a tensor power of the one-point system to a point. -/
private def tensorPowerPUnitEquiv (n : ℕ) : TensorPower PUnit n ≃ PUnit := by
  haveI : Subsingleton (TensorPower PUnit n) := tensorPower_punit_subsingleton n
  exact ⟨fun _ => PUnit.unit, fun _ => tensorPowerPUnitPoint n,
    fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

omit [Nonempty a] in
/-- The smooth max-entropy of a tensor power equals the smooth conditional
max-entropy of the tensor power of its product with the unit state: the
conditioning system of the latter is a tensor power of the one-point system and
carries no information. -/
theorem State.smoothMaxEntropy_tensorPower_eq_smoothConditionalMaxEntropy_prod_unit
    (ρA : State a) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (n : ℕ) :
    (ρA.tensorPower n).smoothMaxEntropy δ hδ0 hδ1 =
      ((ρA.prod (State.unit : State PUnit.{u + 1})).tensorPowerBipartite n).smoothConditionalMaxEntropy
        δ hδ0 hδ1 := by
  have hb : (ρA.tensorPower n).smoothMaxEntropy δ hδ0 hδ1 =
      ((ρA.tensorPower n).prod (State.unit : State PUnit.{u + 1})).smoothConditionalMaxEntropy
        δ hδ0 hδ1 :=
    State.smoothMaxEntropy_eq_smoothConditionalMaxEntropy_prod_unit _ hδ0 hδ1
  have : Subsingleton (TensorPower PUnit.{u + 1} n) := tensorPower_punit_subsingleton n
  rw [hb]
  conv_rhs => rw [← State.smoothConditionalMaxEntropy_reindex _ hδ0 hδ1
    (tensorPowerPUnitEquiv n)]
  rw [State.reindex_prodCongr_eq_marginalA_prod_unit _ (tensorPowerPUnitEquiv n),
    State.tensorPowerBipartite_marginalA, State.marginalA_prod]

omit [Nonempty a] in
/-- The conditional entropy of a state tensored with the unit state is the
entropy of the state. -/
theorem State.conditionalEntropy_prod_unit (ρA : State a) :
    (ρA.prod (State.unit : State PUnit.{u + 1})).conditionalEntropy = ρA.vonNeumann := by
  unfold State.conditionalEntropy
  rw [State.vonNeumann_prod, State.vonNeumann_punit_eq_zero, State.vonNeumann_punit_eq_zero]
  ring

/-- For positive blocklength, `(n : ℝ) / √n = √n`. -/
private theorem div_sqrt_eq_sqrt {n : ℝ} (hn : 0 < n) : n / Real.sqrt n = Real.sqrt n := by
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  field_simp
  linarith [Real.sq_sqrt hn.le]

/-- Dimension-uniform finite-block smooth max-entropy upper bound for the tensor
powers of a normalized state: for every smoothing radius in `(0, 1)` and every
blocklength above the assembly threshold, the smooth max-entropy of the tensor
power is at most the blocklength times the entropy plus the dimension-uniform
error times the square root of the blocklength. -/
theorem State.smoothMaxEntropy_tensorPower_le (ρA : State a) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (n : ℕ) (hn : (8 / 5 : ℝ) * log2 (2 / δ ^ 2) ≤ (n : ℝ)) :
    (ρA.tensorPower n).smoothMaxEntropy δ hδ0.le hδ1 ≤
      (n : ℝ) * ρA.vonNeumann + finiteAEPDelta_uniform a δ * Real.sqrt (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have hpos : (0 : ℝ) < (8 / 5 : ℝ) * log2 (2 / δ ^ 2) := by
      have hlogpos : 0 < log2 (2 / δ ^ 2) := by
        have hsq : (1 : ℝ) < 2 / δ ^ 2 := by
          exact (one_lt_div (by positivity : (0 : ℝ) < δ ^ 2)).mpr (by nlinarith)
        have hlog : 0 < Real.log (2 / δ ^ 2) := Real.log_pos hsq
        unfold log2
        exact div_pos hlog (Real.log_pos (by norm_num))
      positivity
    by_contra hle
    simp only [not_lt] at hle
    linarith
  have hAEP := finiteNAEP_max_entropy_uniform (a := a) (b := PUnit.{u + 1})
    (ρA.prod (State.unit : State PUnit.{u + 1})) hδ0 hδ1 n hn
  rw [tensorPowerSubnormalizedSmoothConditionalMaxEntropyRate_eq,
    State.conditionalEntropy_prod_unit] at hAEP
  rw [State.smoothMaxEntropy_tensorPower_eq_smoothConditionalMaxEntropy_prod_unit ρA hδ0.le hδ1 n]
  rw [one_div] at hAEP
  have h := mul_le_mul_of_nonneg_right hAEP hnpos.le
  rw [mul_comm _ (n : ℝ), ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hnpos), one_mul] at h
  rw [add_mul] at h
  refine h.trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc, div_sqrt_eq_sqrt hnpos, mul_comm]

end OnePoint

/-! ## The finite-block max-information bound -/

section Main

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b] [Nonempty b]

omit [Nonempty b] in
/-- Dimension-uniform finite-block smooth max-information upper bound: for every
normalized input state, every smoothing radius in `(0, 1)`, and every
blocklength above the assembly threshold at the transferred radius, the smooth
max-information of the tensor power is at most the blocklength times the mutual
information plus the square root of the blocklength times twice the
dimension-uniform error at the transferred radius, minus twice the binary
logarithm penalty. -/
theorem finiteNAEP_max_information_uniform
    (ρ : State (Prod a b)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ)
    (hn : (8 / 5 : ℝ) * log2 (2 / (ε ^ 2 / 48) ^ 2) ≤ (n : ℝ)) :
    (ρ.tensorPowerBipartite n).toSubnormalized.smoothMaxInformationE ε hε0.le ≤
      ↑((n : ℝ) * mutualInformation ρ +
        Real.sqrt (n : ℝ) * (2 * finiteAEPDelta_uniform a (ε ^ 2 / 48)) -
        2 * log2 (ε ^ 2 / 24)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have hpos : (0 : ℝ) < (8 / 5 : ℝ) * log2 (2 / (ε ^ 2 / 48) ^ 2) := by
      have hlogpos : 0 < log2 (2 / (ε ^ 2 / 48) ^ 2) := by
        have hsq : (1 : ℝ) < 2 / (ε ^ 2 / 48) ^ 2 := by
          have h4 : ε ^ 4 < 1 := by
            have h2 : ε ^ 2 < 1 := by nlinarith
            have hpos : (0 : ℝ) < 1 - ε ^ 2 := by linarith
            nlinarith [mul_pos (sq_pos_of_pos hε0) hpos]
          have hden : (0 : ℝ) < 48 ^ 2 := by positivity
          have hlt : (ε ^ 2 / 48 : ℝ) ^ 2 < 2 := by
            rw [div_pow, div_lt_iff₀ hden]
            nlinarith
          exact (one_lt_div (by positivity : (0 : ℝ) < (ε ^ 2 / 48) ^ 2)).mpr hlt
        have hlog : 0 < Real.log (2 / (ε ^ 2 / 48) ^ 2) := Real.log_pos hsq
        unfold log2
        exact div_pos hlog (Real.log_pos (by norm_num))
      positivity
    by_contra hle
    simp only [not_lt] at hle
    linarith
  have hδ0 : 0 < ε ^ 2 / 48 := div_pos (sq_pos_of_pos hε0) (by norm_num)
  have hδ1 : ε ^ 2 / 48 < 1 := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 48)]
    nlinarith
  -- the entropy bound for the smooth max-information, on the tensor power
  have hhello : (ρ.tensorPowerBipartite n).toSubnormalized.smoothMaxInformationE ε hε0.le ≤
      (((ρ.tensorPowerBipartite n).marginalA.smoothMaxEntropy (ε ^ 2 / 48) hδ0.le hδ1 -
        (ρ.tensorPowerBipartite n).smoothConditionalMinEntropy (ε ^ 2 / 48) hδ0.le hδ1 -
        2 * log2 (ε ^ 2 / 24) : ℝ) : EReal) :=
    State.smoothMaxInformationE_le_smoothMaxEntropy_sub_smoothConditionalMinEntropy _ hε0 hε1
  -- the smooth max-entropy term
  have hmax : (ρ.tensorPowerBipartite n).marginalA.smoothMaxEntropy (ε ^ 2 / 48) hδ0.le hδ1 ≤
      (n : ℝ) * ρ.marginalA.vonNeumann +
        finiteAEPDelta_uniform a (ε ^ 2 / 48) * Real.sqrt (n : ℝ) := by
    rw [State.tensorPowerBipartite_marginalA]
    exact State.smoothMaxEntropy_tensorPower_le ρ.marginalA hδ0 hδ1 n hn
  -- the smooth conditional min-entropy term, unnormalized
  have hmin := finiteNAEP_min_entropy_uniform ρ hδ0 hδ1 n hn
  rw [one_div] at hmin
  have hmul := mul_le_mul_of_nonneg_right hmin hnpos.le
  rw [sub_mul, div_mul_eq_mul_div, mul_div_assoc, div_sqrt_eq_sqrt hnpos, mul_right_comm,
    inv_mul_cancel₀ (ne_of_gt hnpos), one_mul] at hmul
  have hmin' : ρ.conditionalEntropy * (n : ℝ) -
      finiteAEPDelta_uniform a (ε ^ 2 / 48) * Real.sqrt (n : ℝ) ≤
      (ρ.tensorPowerBipartite n).smoothConditionalMinEntropy (ε ^ 2 / 48) hδ0.le hδ1 := hmul
  have hI : ρ.marginalA.vonNeumann * (n : ℝ) - ρ.conditionalEntropy * (n : ℝ) =
      (n : ℝ) * mutualInformation ρ := by
    have h : ρ.marginalA.vonNeumann - ρ.conditionalEntropy = mutualInformation ρ := by
      unfold mutualInformation State.conditionalEntropy
      ring
    rw [← sub_mul, h, mul_comm]
  have hsum : finiteAEPDelta_uniform a (ε ^ 2 / 48) * Real.sqrt (n : ℝ) +
      finiteAEPDelta_uniform a (ε ^ 2 / 48) * Real.sqrt (n : ℝ) =
      Real.sqrt (n : ℝ) * (2 * finiteAEPDelta_uniform a (ε ^ 2 / 48)) := by ring
  exact hhello.trans (EReal.coe_le_coe_iff.mpr (by linarith))

end Main

/-! ## Vanishing envelopes -/

section Envelope

/-- Along the natural numbers, the shifted blocklength tends to infinity. -/
private theorem tendsto_succ_atTop :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
    (tendsto_natCast_atTop_atTop (R := ℝ))

/-- Along the natural numbers, the square root of the shifted blocklength tends
to infinity. -/
private theorem tendsto_sqrt_succ_atTop :
    Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
  tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num) |>.comp tendsto_succ_atTop

/-- Along the natural numbers, the reciprocal of the shifted blocklength tends
to zero. -/
private theorem tendsto_one_div_succ :
    Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_succ_atTop

/-- Along the natural numbers, the reciprocal of the square root of the shifted
blocklength tends to zero. -/
private theorem tendsto_one_div_sqrt_succ :
    Filter.Tendsto (fun n : ℕ => 1 / Real.sqrt ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ (1 / 2 : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_succ_atTop
  have heq : (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) =ᶠ[Filter.atTop]
      fun n : ℕ => 1 / Real.sqrt ((n : ℝ) + 1) := by
    filter_upwards [] with n
    rw [Real.sqrt_eq_rpow]
  exact h.congr' heq

/-- Along the natural numbers, the natural logarithm of the shifted blocklength
divided by its square root tends to zero. -/
private theorem tendsto_log_div_sqrt_succ :
    Filter.Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1))
      Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0) := by
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).mp
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x _ hx0
    have hpos : (0 : ℝ) < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    exact absurd hx0 hpos.ne'
  have h' := h.comp tendsto_succ_atTop
  have heq : (fun n : ℕ => Real.log ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1)) =ᶠ[Filter.atTop]
      (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) ∘ (fun n : ℕ => (n : ℝ) + 1) := by
    filter_upwards [] with n
    show Real.log ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) =
      Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (1 / 2 : ℝ)
    rw [Real.sqrt_eq_rpow]
  exact h'.congr' heq.symm

/-- Along the natural numbers, the base-two logarithm of the shifted blocklength
divided by its square root tends to zero. -/
private theorem tendsto_log2_div_sqrt_succ :
    Filter.Tendsto (fun n : ℕ => log2 ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1))
      Filter.atTop (nhds 0) := by
  have heq : (fun n : ℕ => log2 ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1)) =
      fun n : ℕ => (1 / Real.log 2) *
        (Real.log ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1)) := by
    funext n
    unfold log2
    ring
  rw [heq]
  simpa using tendsto_log_div_sqrt_succ.const_mul (1 / Real.log 2)

/-- Along the natural numbers, the base-two logarithm of the shifted blocklength
divided by the shifted blocklength tends to zero. -/
private theorem tendsto_log2_div_succ :
    Filter.Tendsto (fun n : ℕ => log2 ((n : ℝ) + 1) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
  have h := tendsto_log2_div_sqrt_succ.mul tendsto_one_div_sqrt_succ
  have heq : (fun n : ℕ => log2 ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) *
      (1 / Real.sqrt ((n : ℝ) + 1))) =ᶠ[Filter.atTop]
      fun n : ℕ => log2 ((n : ℝ) + 1) / ((n : ℝ) + 1) := by
    filter_upwards [] with n
    have hs0 : Real.sqrt ((n : ℝ) + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hsq : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    calc log2 ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) * (1 / Real.sqrt ((n : ℝ) + 1))
        = log2 ((n : ℝ) + 1) / (Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by
          field_simp [hs0]
      _ = log2 ((n : ℝ) + 1) / ((n : ℝ) + 1) := by rw [hsq]
  simpa using h.congr' heq

end Envelope

/-! ## The uniform vanishing-overhead corollary -/

section Uniform

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b] [Nonempty b]

/-- Real envelope step: when the twice-transferred error is bounded by the
envelope constant, the logarithm penalty is at least minus the envelope
constant, and the square root of the blocklength plus one is at most the
blocklength times the envelope, the unnormalized finite-block bound carries the
slack `μ` per block whenever the scaled envelope is at most `μ`. -/
private theorem le_of_envelope {I du pen La K E μ n s g : ℝ}
    (hLa : 0 ≤ La) (hKE : 0 ≤ K * E) (hs0 : 0 ≤ s) (hn0 : 0 ≤ n)
    (hdu : 2 * du ≤ 40 * La * K * E) (hpen : -(14 * K * E) ≤ pen)
    (hsg : s + 1 ≤ n * g) (hg : (40 * La + 14) * K * (E * g) ≤ μ) :
    n * I + s * (2 * du) - pen ≤ n * (I + μ) := by
  have h1 : s * (2 * du) ≤ s * (40 * La * K * E) := mul_le_mul_of_nonneg_left hdu hs0
  have hke : (0 : ℝ) ≤ 14 * K * E := by nlinarith
  have hle : (0 : ℝ) ≤ (40 * La) * (K * E) := mul_nonneg (by linarith) hKE
  have h2 : s * (40 * La * K * E) + 14 * K * E ≤ (40 * La + 14) * K * E * (s + 1) := by
    have hid : (40 * La + 14) * K * E * (s + 1) =
        (s * (40 * La * K * E) + 14 * K * E) + 14 * K * E * s + 40 * La * K * E := by ring
    have h3 : (0 : ℝ) ≤ 14 * K * E * s := mul_nonneg hke hs0
    linarith
  have hC0 : (0 : ℝ) ≤ (40 * La + 14) * K * E := by
    have hc := mul_nonneg (show (0 : ℝ) ≤ 40 * La + 14 by linarith) hKE
    linarith
  have h4 : (40 * La + 14) * K * E * (s + 1) ≤ (40 * La + 14) * K * E * (n * g) :=
    mul_le_mul_of_nonneg_left hsg hC0
  have h5 : (40 * La + 14) * K * E * (n * g) = n * ((40 * La + 14) * K * (E * g)) := by ring
  have h6 : n * ((40 * La + 14) * K * (E * g)) ≤ n * μ :=
    mul_le_mul_of_nonneg_left hg hn0
  have h7 : n * I + n * μ = n * (I + μ) := (mul_add n I μ).symm
  calc n * I + s * (2 * du) - pen
      ≤ n * I + s * (40 * La * K * E) + 14 * K * E := by linarith
    _ ≤ n * I + (40 * La + 14) * K * E * (s + 1) := by linarith
    _ ≤ n * I + (40 * La + 14) * K * E * (n * g) := by linarith
    _ = n * I + n * ((40 * La + 14) * K * (E * g)) := by rw [h5]
    _ ≤ n * I + n * μ := by linarith
    _ = n * (I + μ) := h7

/-- For positive blocklength, the square root of the blocklength plus one is at
most the blocklength times the shifted reciprocal envelope. -/
private theorem sqrt_add_one_le {n : ℝ} (hn : 1 ≤ n) :
    Real.sqrt n + 1 ≤ n * (2 / Real.sqrt (n + 1) + 2 / (n + 1)) := by
  have hn0 : 0 ≤ n := by linarith
  have hs0 : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.mpr (by linarith)
  have hA : Real.sqrt n ≤ n * (2 / Real.sqrt (n + 1)) := by
    rw [← mul_div_assoc, le_div_iff₀ hs0, ← Real.sqrt_mul hn0]
    calc Real.sqrt (n * (n + 1))
        ≤ Real.sqrt ((2 * n) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * n := Real.sqrt_sq (by linarith)
      _ = n * 2 := mul_comm _ _
  have hB : (1 : ℝ) ≤ n * (2 / (n + 1)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith : (0 : ℝ) < n + 1)]
    nlinarith
  have hd : n * (2 / Real.sqrt (n + 1) + 2 / (n + 1)) =
      n * (2 / Real.sqrt (n + 1)) + n * (2 / (n + 1)) := by ring
  linarith

/-- The assembly threshold at the schedule is met once the scaled shifted
envelope is small relative to the blocklength. -/
private theorem threshold_of_envelope {x L K E n : ℝ} (hK : 1 ≤ K) (hE : 1 ≤ E)
    (hx : x ≤ 17 * L) (hL : L ≤ K * E)
    (hB : 56 * K * (E / (n + 1)) ≤ 1) (hn : 1 ≤ n) :
    (8 / 5 : ℝ) * x ≤ n := by
  have hn0 : (0 : ℝ) ≤ n + 1 := by linarith
  have hB' : 56 * K * (E / (n + 1)) * (n + 1) ≤ 1 * (n + 1) :=
    mul_le_mul_of_nonneg_right hB hn0
  have hid : 56 * K * (E / (n + 1)) * (n + 1) = 56 * K * E := by
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  rw [hid] at hB'
  nlinarith

omit [Nonempty b] in
/-- The finite-block bound at one blocklength for any radius below one that is
not smaller than the schedule radius, in terms of the two eventual envelope
conditions. -/
private theorem schedule_block_bound (ρ : State (Prod a b))
    {β La K μ e : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (he0 : 0 < e) (he1 : e < 1)
    {k : ℕ} {n : ℕ}
    (hLa : La = log2 (2 * Real.sqrt (Fintype.card a : ℝ) + 1))
    (hK : K = 1 + log2 (6 / β) + (k : ℝ)) (hn1 : 1 ≤ n)
    (hge : β / (6 * ((n : ℝ) + 1) ^ k) ≤ e)
    (hA : (40 * La + 14) * K * ((1 + log2 ((n : ℝ) + 1)) *
      (2 / Real.sqrt ((n : ℝ) + 1) + 2 / ((n : ℝ) + 1))) ≤ μ)
    (hB : 56 * K * ((1 + log2 ((n : ℝ) + 1)) / ((n : ℝ) + 1)) ≤ 1) :
    (ρ.tensorPowerBipartite n).toSubnormalized.smoothMaxInformationE e (by positivity) ≤
      ↑((n : ℝ) * (mutualInformation ρ + μ)) := by
  classical
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hLa0 : 0 ≤ La := by
    rw [hLa]
    refine div_nonneg (Real.log_nonneg ?_) hlog2pos.le
    have hsq : (0 : ℝ) ≤ Real.sqrt (Fintype.card a : ℝ) := Real.sqrt_nonneg _
    linarith
  have h6 : (1 : ℝ) ≤ 6 / β := by
    rw [le_div_iff₀ hβ0]
    linarith
  have hKlog : (0 : ℝ) ≤ log2 (6 / β) := div_nonneg (Real.log_nonneg h6) hlog2pos.le
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hK]
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  -- the inverse radius and its logarithmic size
  have hxpos : (0 : ℝ) < 1 / e := one_div_pos.mpr he0
  have hge' : 1 / e ≤ 6 * ((n : ℝ) + 1) ^ k / β := by
    have h1 : β / e ≤ 6 * ((n : ℝ) + 1) ^ k := (div_le_iff₀ he0).mpr (by
      simpa [mul_comm] using
        (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * ((n : ℝ) + 1) ^ k)).mp hge)
    have hid : 1 / e * β = β / e := by ring
    rw [le_div_iff₀ hβ0, hid]
    exact h1
  have hlogid : log2 (6 * ((n : ℝ) + 1) ^ k / β) =
      log2 (6 / β) + (k : ℝ) * log2 ((n : ℝ) + 1) := by
    rw [div_eq_mul_inv, log2_mul (by positivity) (inv_ne_zero hβ0.ne'), log2_mul (by norm_num)
      (pow_ne_zero k (by positivity)), ← Real.rpow_natCast, log2_rpow_pos (by positivity),
      ← one_div, log2_one_div, div_eq_mul_inv, log2_mul (by norm_num) (inv_ne_zero hβ0.ne'),
      ← one_div, log2_one_div]
    ring
  have hlog_le : log2 (1 / e) ≤ log2 (6 / β) + (k : ℝ) * log2 ((n : ℝ) + 1) := by
    rw [← hlogid]
    exact log2_mono_of_pos hxpos hge'
  have hxloge : (0 : ℝ) ≤ log2 (1 / e) :=
    div_nonneg (Real.log_nonneg ((one_le_div he0).mpr he1.le)) hlog2pos.le
  have hEn : (0 : ℝ) ≤ log2 ((n : ℝ) + 1) := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact div_nonneg (Real.log_nonneg (by linarith)) hlog2pos.le
  have hE1 : (1 : ℝ) ≤ 1 + log2 ((n : ℝ) + 1) := by linarith
  have hLK : 1 + log2 (1 / e) ≤ K * (1 + log2 ((n : ℝ) + 1)) := by
    rw [hK]
    nlinarith [hlog_le, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hEn, mul_nonneg hKlog hEn,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hKlog]
  -- the numerical logarithm bounds entering the envelope constants
  have hlog4608 : log2 (4608 : ℝ) ≤ 13 := by
    refine (log2_le_iff_le_two_rpow (by norm_num : (0 : ℝ) < 4608)).mpr ?_
    norm_num
  have hlog24 : log2 (24 : ℝ) ≤ 5 := by
    refine (log2_le_iff_le_two_rpow (by norm_num : (0 : ℝ) < 24)).mpr ?_
    norm_num
  -- the assembly threshold and the error constant at the transferred radius
  have hid2 : 2 / ((e ^ 2 / 48) ^ 2) = 4608 * (1 / e) ^ 4 := by
    field_simp [ne_of_gt he0]
    norm_num
  have hδlog : log2 (2 / ((e ^ 2 / 48) ^ 2)) ≤ 17 * (1 + log2 (1 / e)) := by
    rw [hid2, log2_mul (by norm_num) (by positivity), ← Real.rpow_natCast,
      log2_rpow_pos hxpos]
    nlinarith
  have hthr : (8 / 5 : ℝ) * log2 (2 / ((e ^ 2 / 48) ^ 2)) ≤ (n : ℝ) :=
    threshold_of_envelope hK1 hE1 hδlog hLK hB hn1'
  have hdu : finiteAEPDelta_uniform a (e ^ 2 / 48) ≤
      20 * La * (1 + log2 (1 / e)) := by
    have h0 : finiteAEPDelta_uniform a (e ^ 2 / 48) =
        4 * La * Real.sqrt (log2 (2 / ((e ^ 2 / 48) ^ 2))) :=
      congrArg (fun c : ℝ => 4 * c * Real.sqrt (log2 (2 / ((e ^ 2 / 48) ^ 2)))) hLa.symm
    rw [h0]
    have hsq : Real.sqrt (log2 (2 / ((e ^ 2 / 48) ^ 2))) ≤
        Real.sqrt (17 * (1 + log2 (1 / e))) :=
      Real.sqrt_le_sqrt hδlog
    have h5 : Real.sqrt (17 * (1 + log2 (1 / e))) ≤
        5 * (1 + log2 (1 / e)) := by
      calc Real.sqrt (17 * (1 + log2 (1 / e)))
          ≤ Real.sqrt ((5 * (1 + log2 (1 / e))) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (log2 (1 / e))])
        _ = 5 * (1 + log2 (1 / e)) := Real.sqrt_sq (by linarith)
    have hm := mul_le_mul_of_nonneg_left (hsq.trans h5)
      (show (0 : ℝ) ≤ 4 * La by linarith)
    calc 4 * La * Real.sqrt (log2 (2 / ((e ^ 2 / 48) ^ 2)))
        ≤ 4 * La * (5 * (1 + log2 (1 / e))) := hm
      _ = 20 * La * (1 + log2 (1 / e)) := by ring
  -- the logarithm penalty
  have hid3 : 24 / e ^ 2 = 24 * (1 / e) ^ 2 := by
    field_simp [ne_of_gt he0]
  have hpen : 2 * log2 (24 / e ^ 2) ≤ 14 * (1 + log2 (1 / e)) := by
    rw [hid3, log2_mul (by norm_num) (by positivity), ← Real.rpow_natCast,
      log2_rpow_pos hxpos]
    nlinarith
  have hinvlog : 1 / (24 / e ^ 2) = e ^ 2 / 24 := by
    field_simp [ne_of_gt he0]
  have hlogdiv := log2_one_div (24 / e ^ 2)
  rw [hinvlog] at hlogdiv
  -- assemble against the envelope
  have hKE : (0 : ℝ) ≤ K * (1 + log2 ((n : ℝ) + 1)) := mul_nonneg hK0 (by linarith)
  have hdu' : 2 * finiteAEPDelta_uniform a (e ^ 2 / 48) ≤
      40 * La * K * (1 + log2 ((n : ℝ) + 1)) := by
    calc 2 * finiteAEPDelta_uniform a (e ^ 2 / 48)
        ≤ 2 * (20 * La * (1 + log2 (1 / e))) := by linarith
      _ = 40 * La * (1 + log2 (1 / e)) := by ring
      _ ≤ 40 * La * (K * (1 + log2 ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hLK (show (0 : ℝ) ≤ 40 * La by linarith)
      _ = 40 * La * K * (1 + log2 ((n : ℝ) + 1)) := by ring
  have hpen' : -(14 * K * (1 + log2 ((n : ℝ) + 1))) ≤
      2 * log2 (e ^ 2 / 24) := by
    rw [hlogdiv]
    calc -(14 * K * (1 + log2 ((n : ℝ) + 1)))
        ≤ -(14 * (1 + log2 (1 / e))) := by
          have hmul := mul_le_mul_of_nonneg_left hLK (show (0 : ℝ) ≤ 14 by norm_num)
          linarith
      _ ≤ 2 * -log2 (24 / e ^ 2) := by linarith
  have hg : (40 * La + 14) * K * ((1 + log2 ((n : ℝ) + 1)) *
      (2 / Real.sqrt ((n : ℝ) + 1) + 2 / ((n : ℝ) + 1))) ≤ μ := hA
  have hbound := finiteNAEP_max_information_uniform ρ he0 he1 n hthr
  refine hbound.trans (EReal.coe_le_coe_iff.mpr ?_)
  exact le_of_envelope hLa0 hKE (Real.sqrt_nonneg _) hn0 hdu' hpen'
    (sqrt_add_one_le hn1') hg

omit [Nonempty b] in
/-- The two envelope conditions of the schedule hold from some blocklength on. -/
private theorem schedule_envelope_eventually {La K μ : ℝ} (hμ : 0 < μ) :
    ∃ N : ℕ, ∀ n ≥ N,
      (40 * La + 14) * K * ((1 + log2 ((n : ℝ) + 1)) *
        (2 / Real.sqrt ((n : ℝ) + 1) + 2 / ((n : ℝ) + 1))) ≤ μ ∧
      56 * K * ((1 + log2 ((n : ℝ) + 1)) / ((n : ℝ) + 1)) ≤ 1 ∧ 1 ≤ n := by
  classical
  -- the two eventual conditions follow from the vanishing envelopes
  have hEA : Filter.Tendsto (fun n : ℕ => (40 * La + 14) * K *
      ((1 + log2 ((n : ℝ) + 1)) *
        (2 / Real.sqrt ((n : ℝ) + 1) + 2 / ((n : ℝ) + 1)))) Filter.atTop (nhds 0) := by
    have heq : (fun n : ℕ => (40 * La + 14) * K * ((1 + log2 ((n : ℝ) + 1)) *
        (2 / Real.sqrt ((n : ℝ) + 1) + 2 / ((n : ℝ) + 1)))) =
        fun n : ℕ => (40 * La + 14) * K * ((2 * (1 / Real.sqrt ((n : ℝ) + 1)) +
          2 * ((1 : ℝ) / ((n : ℝ) + 1))) +
          (2 * (log2 ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1)) +
            2 * (log2 ((n : ℝ) + 1) / ((n : ℝ) + 1)))) := by
      funext n
      ring
    rw [heq]
    simpa using (((tendsto_one_div_sqrt_succ.const_mul 2).add
      (tendsto_one_div_succ.const_mul 2)).add
      ((tendsto_log2_div_sqrt_succ.const_mul 2).add
        (tendsto_log2_div_succ.const_mul 2))).const_mul ((40 * La + 14) * K)
  have hEB : Filter.Tendsto (fun n : ℕ => 56 * K * ((1 + log2 ((n : ℝ) + 1)) / ((n : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    have heq : (fun n : ℕ => 56 * K * ((1 + log2 ((n : ℝ) + 1)) / ((n : ℝ) + 1))) =
        fun n : ℕ => (56 * K) * ((1 : ℝ) / ((n : ℝ) + 1) +
          log2 ((n : ℝ) + 1) / ((n : ℝ) + 1)) := by
      funext n
      ring
    rw [heq]
    simpa using (tendsto_one_div_succ.add tendsto_log2_div_succ).const_mul (56 * K)
  have hA := (hEA.eventually (Iio_mem_nhds hμ)).mono fun n h => (Set.mem_Iio.mp h).le
  have hB := (hEB.eventually (Iio_mem_nhds zero_lt_one)).mono fun n h =>
    (Set.mem_Iio.mp h).le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hA.and (hB.and (Filter.eventually_ge_atTop 1)))
  exact ⟨N, fun n hn => ⟨(hN n hn).1, (hN n hn).2.1, (hN n hn).2.2⟩⟩

omit [Nonempty b] in
/-- The uniform corollary holds along every radius sequence that is positive,
stays below one, and is eventually bounded below by the schedule radius.  For
`|B| ≥ 2`, the smoothing radius of the QRST direct construction,
`(1/6) β (n + 1) ^ (1 - |A| ^ 2) - (1/3) |B| ^ (-n / 2)`, is positive, below
one, and bounded below by `β / (12 (n + 1) ^ k)` with `k = |A| ^ 2 - 1` from
some blocklength on, so the bound holds along it from some blocklength on,
with `β` replaced by `β / 2`. -/
theorem finiteNAEP_max_information_uniform_o_of_ge
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {k : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {ε : ℕ → ℝ} (hε0 : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n < 1)
    (hge : ∀ᶠ n in Filter.atTop, β / (6 * (((n : ℕ) : ℝ) + 1) ^ k) ≤ ε n) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ ρ : State (Prod a b),
      (ρ.tensorPowerBipartite n).toSubnormalized.smoothMaxInformationE (ε n) (hε0 n).le ≤
        ↑((n : ℝ) * (mutualInformation ρ + μ)) := by
  obtain ⟨La, hLa⟩ : ∃ La : ℝ, La = log2 (2 * Real.sqrt (Fintype.card a : ℝ) + 1) :=
    ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + log2 (6 / β) + (k : ℝ) := ⟨_, rfl⟩
  obtain ⟨N₁, hN₁⟩ := schedule_envelope_eventually (K := K) hμ
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hge
  refine ⟨max N₁ N₂, fun n hn ρ => ?_⟩
  obtain ⟨hA, hB, hn1⟩ := hN₁ n (le_trans (le_max_left _ _) hn)
  exact schedule_block_bound ρ hβ0 hβ1 (hε0 n) (hε1 n) hLa hK hn1
    (hN₂ n (le_trans (le_max_right _ _) hn)) hA hB

omit [Nonempty b] in
/-- Uniform vanishing normalized overhead at the inverse-polynomial smoothing
schedule: for every slack `μ > 0` there is a blocklength threshold, depending
only on the dimension, the schedule parameters and `μ`, from which on the
smooth max-information at radius `β / (6 (n + 1) ^ k)` is at most the
blocklength times the mutual information plus `μ` per block, for every
normalized input state. -/
theorem finiteNAEP_max_information_uniform_o
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {k : ℕ} {μ : ℝ} (hμ : 0 < μ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ ρ : State (Prod a b),
      (ρ.tensorPowerBipartite n).toSubnormalized.smoothMaxInformationE
          (β / (6 * ((n : ℝ) + 1) ^ k)) (by positivity) ≤
        ↑((n : ℝ) * (mutualInformation ρ + μ)) := by
  have hε1 : ∀ n : ℕ, β / (6 * ((n : ℝ) + 1) ^ k) < 1 := by
    intro n
    have hspow : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ k := by
      exact_mod_cast Nat.one_le_pow k (n + 1) (by omega)
    have hle : β / (6 * ((n : ℝ) + 1) ^ k) ≤ (1 : ℝ) / 6 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 6 * ((n : ℝ) + 1) ^ k)
        (by norm_num : (0 : ℝ) < 6)]
      nlinarith
    linarith
  exact finiteNAEP_max_information_uniform_o_of_ge hβ0 hβ1 hμ
    (fun n => div_pos hβ0 (by positivity)) hε1 (Filter.Eventually.of_forall fun n => le_rfl)

end Uniform

end

end QIT
