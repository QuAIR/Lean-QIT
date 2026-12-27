/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Channels.Diamond
public import QIT.Coding.EntanglementAssisted.Renyi.Petz.Additivity
public import QIT.OneShot.MaxInformation.Mixtures
public import QIT.OneShot.MaxInformation.Registers
public import QIT.Protocols.ReverseShannon.FiniteBlock
public import QIT.Protocols.StateSplitting.MaximallyEntangled
public import QIT.Symmetry.DeFinetti.FiniteReference
public import QIT.Symmetry.DeFinetti.RennerProjectors
public import QIT.Symmetry.DeFinetti.Twirling
public import QIT.Protocols.ReverseShannon.Rate.BranchAEP
public import QIT.Protocols.ReverseShannon.Rate.Overhead
public import QIT.Protocols.ReverseShannon.Rate.Schedule

/-!
# Smooth max-information of the CKR output

Bound on the `ε_n`-smooth max-information of the ideal state-splitting target
`QIT.FiniteBlock.ckrIdealStateSplittingTargetMarginal N n` (the purified CKR reference
pushed through `N^{⊗ n} ⊗ id_{A^n R'}`), in the orientation `B^n : (A^n × R')` used by
the state-splitting cost, along the chain of [BertaChristandlRenner2009Qrst,
QRST_v18.tex:698-719]:

1. adding the purifying register `R'` costs at most `2 log₂ |R'|` (register extension);
2. the `B^n : A^n` marginal is the CKR reference state through `N^{⊗ n} ⊗ id_{A^n}`,
   a convex mixture of the branch outputs, and the mixture costs `log₂ m`;
3. each branch is bounded by the branchwise AEP;
4. `m ≤ (n+1)^{2|A|² − 2}` and `|R'| ≤ (n+1)^{|A|² − 1}` give the polynomial bounds.

-/

@[expose] public section

open Filter
open scoped ComplexOrder MatrixOrder

namespace QIT.ReverseShannonRate

noncomputable section

universe u v w s

/-! ### Marginal lemmas -/

section Marginal

variable {x : Type u} {y : Type v} {z : Type w} {x' : Type s}
variable [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y] [Fintype z] [DecidableEq z]
variable [Fintype x'] [DecidableEq x']

/-- Discarding the last factor commutes with a channel on the first factor
(right-associated layout `X × (Y × Z)`). -/
theorem applyState_id_prod_traceOutRight_prod_idChannel (D : Channel x x')
    (ρ : State (Prod x (Prod y z))) :
    ((Channel.idChannel x').prod (Channel.traceOutRight y z)).applyState
        ((D.prod (Channel.idChannel (Prod y z))).applyState ρ) =
      (D.prod (Channel.idChannel y)).applyState
        (((Channel.idChannel x).prod (Channel.traceOutRight y z)).applyState ρ) := by
  have hid (α : Type u) [Fintype α] [DecidableEq α] : (Channel.idChannel α).map.comp
      (Channel.idChannel α).map = (Channel.idChannel α).map := by
    ext X i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  have hA : (Channel.traceOutRight y z).map.comp (Channel.idChannel (Prod y z)).map =
      (Channel.traceOutRight y z).map := by
    ext X i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  have hB : (Channel.idChannel y).map.comp (Channel.traceOutRight y z).map =
      (Channel.traceOutRight y z).map := by
    ext X i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  have hD1 : (Channel.idChannel x').map.comp D.map = D.map := by
    ext X i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  have hD2 : D.map.comp (Channel.idChannel x).map = D.map := by
    ext X i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  apply State.ext
  change MatrixMap.kron (Channel.idChannel x').map (Channel.traceOutRight y z).map
      (MatrixMap.kron D.map (Channel.idChannel (Prod y z)).map ρ.matrix) =
    MatrixMap.kron D.map (Channel.idChannel y).map
      (MatrixMap.kron (Channel.idChannel x).map (Channel.traceOutRight y z).map ρ.matrix)
  calc MatrixMap.kron (Channel.idChannel x').map (Channel.traceOutRight y z).map
        (MatrixMap.kron D.map (Channel.idChannel (Prod y z)).map ρ.matrix) =
      MatrixMap.kron ((Channel.idChannel x').map.comp D.map)
        ((Channel.traceOutRight y z).map.comp (Channel.idChannel (Prod y z)).map) ρ.matrix :=
        MatrixMap.kron_comp_apply_general _ _ _ _ _
    _ = MatrixMap.kron D.map (Channel.traceOutRight y z).map ρ.matrix := by rw [hD1, hA]
    _ = MatrixMap.kron (D.map.comp (Channel.idChannel x).map)
        ((Channel.idChannel y).map.comp (Channel.traceOutRight y z).map) ρ.matrix := by
          rw [hD2, hB]
    _ = MatrixMap.kron D.map (Channel.idChannel y).map
        (MatrixMap.kron (Channel.idChannel x).map (Channel.traceOutRight y z).map ρ.matrix) :=
        (MatrixMap.kron_comp_apply_general _ _ _ _ _).symm

/-- Channel form of the left-associated `marginalAB` of a reassociated state. -/
theorem marginalAB_reindex_prodAssoc_symm (ρ : State (Prod x (Prod y z))) :
    (ρ.reindex (Equiv.prodAssoc x y z).symm).marginalAB =
      ((Channel.idChannel x).prod (Channel.traceOutRight y z)).applyState ρ := by
  apply State.ext
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  rw [show (ρ.reindex (Equiv.prodAssoc x y z).symm).marginalAB =
      (ρ.reindex (Equiv.prodAssoc x y z).symm).marginalA from rfl,
    State.marginalA_matrix, State.reindex_matrix]
  change ∑ zz : z, ρ.matrix ((Equiv.prodAssoc x y z) ((x₁, y₁), zz))
      ((Equiv.prodAssoc x y z) ((x₂, y₂), zz)) =
    MatrixMap.kron (Channel.idChannel x).map (Channel.traceOutRight y z).map ρ.matrix
      (x₁, y₁) (x₂, y₂)
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  rfl

/-- Left-associated form of the same identity. -/
theorem marginalAB_eq_id_prod_traceOutRight (ρ : State (Prod (Prod x y) z)) :
    ρ.marginalAB =
      ((Channel.idChannel x).prod (Channel.traceOutRight y z)).applyState
        (ρ.reindex (Equiv.prodAssoc x y z)) := by
  have h := marginalAB_reindex_prodAssoc_symm (x := x) (y := y) (z := z)
    (ρ.reindex (Equiv.prodAssoc x y z))
  rw [State.reindex_reindex_symm] at h
  exact h

end Marginal

/-! ### The B^n : A^n marginal of the ideal CKR target -/

section CKRBound

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b] [Nonempty b]

omit [Nonempty b] in
/-- The `B^n : A^n` marginal of the ideal state-splitting target is the
CKR reference state pushed through `N^{⊗n} ⊗ id_{A^n}` (output first): discarding
the purifying register `R'` commutes with the channel.  This is the marginal to
which the finite de Finetti mixture bound is applied. -/
theorem ckrIdealTargetMarginalAB (N : Channel a b) (n : ℕ) :
    ((QIT.FiniteBlock.ckrIdealStateSplittingTargetMarginal N n).reindex
        (Equiv.prodAssoc (TensorPower b n) (TensorPower a n)
          (ckrPurifyingRegister a n)).symm).marginalAB =
      ((N.tensorPower n).prod (Channel.idChannel (TensorPower a n))).applyState
        (ckrPostSelectionReferenceState (a := a) n) := by
  have h1 := marginalAB_eq_id_prod_traceOutRight
    (x := TensorPower b n) (y := TensorPower a n) (z := ckrPurifyingRegister a n)
    ((QIT.FiniteBlock.ckrIdealStateSplittingTargetMarginal N n).reindex
      (Equiv.prodAssoc (TensorPower b n) (TensorPower a n) (ckrPurifyingRegister a n)).symm)
  rw [State.reindex_trans, Equiv.symm_trans_self, State.reindex_refl] at h1
  rw [h1]
  unfold QIT.FiniteBlock.ckrIdealStateSplittingTargetMarginal
  rw [applyState_id_prod_traceOutRight_prod_idChannel (N.tensorPower n)]
  have h2 := marginalAB_reindex_prodAssoc_symm (x := TensorPower a n) (y := TensorPower a n)
    (z := ckrPurifyingRegister a n) (ckrPostSelectionPurifiedReferenceState (a := a) n)
  rw [show (ckrPostSelectionPurifiedReferenceState (a := a) n).reindex
        (Equiv.prodAssoc (TensorPower a n) (TensorPower a n) (ckrPurifyingRegister a n)).symm =
      ckrPostSelectionPurifiedReferenceStatePair (a := a) n by
    rw [ckrPostSelectionPurifiedReferenceState, State.reindex_reindex_symm]] at h2
  rw [show (ckrPostSelectionPurifiedReferenceStatePair (a := a) n).marginalAB =
      (ckrPostSelectionPurifiedReferenceStatePair (a := a) n).marginalA from rfl,
    ckrPostSelectionPurifiedReferenceStatePair_marginalA] at h2
  rw [h2]

/-- Real scalars act on complex matrices through the canonical coercion. -/
theorem real_smul_cmatrix_eq {ι : Type u} (r : ℝ) (X : CMatrix ι) :
    r • X = (r : ℂ) • X := by
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

omit [Nonempty b] in
/-- The CKR reference state pushed through `N^{⊗n} ⊗ id_{A^n}` is the
exact convex mixture, coefficient by coefficient, of the branch outputs
`(N^{⊗n} ⊗ id)((ω i).state.tensorPowerBipartite n)`.  The decomposition comes from
`exists_finitePureIidDecomposition_ckrPostSelectionReferenceState`, and the channel
acts linearly on the mixture. -/
theorem ckrReferenceBranchMixture (N : Channel a b) (n : ℕ) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (ω : Fin m → PureVector (Prod a a))
      (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1),
    0 < m ∧
    m ≤ (n + 1) ^ (2 * Fintype.card a * Fintype.card a - 2) ∧
    (((N.tensorPower n).prod (Channel.idChannel (TensorPower a n))).applyState
        (ckrPostSelectionReferenceState (a := a) n)).toSubnormalized =
      SubnormalizedState.convexMixture p (fun i => ((((N.tensorPower n).prod
            (Channel.idChannel (TensorPower a n))).applyState
          ((ω i).state.tensorPowerBipartite n)).toSubnormalized)) hp hsum := by
  obtain ⟨m, p, ω, hm_pos, hm_card, hp_nonneg, hp_sum, hdec⟩ :=
    exists_finitePureIidDecomposition_ckrPostSelectionReferenceState (a := a) n
  refine ⟨m, p, ω, hp_nonneg, hp_sum, hm_pos, hm_card, ?_⟩
  apply SubnormalizedState.ext
  have hsmul : ∀ (r : ℝ) (X : CMatrix (Prod (TensorPower a n) (TensorPower a n))),
      ((N.tensorPower n).prod (Channel.idChannel (TensorPower a n))).map (r • X) =
        (r : ℂ) • ((N.tensorPower n).prod (Channel.idChannel (TensorPower a n))).map X := by
    intro r X
    rw [real_smul_cmatrix_eq, map_smul]
  calc ((((N.tensorPower n).prod (Channel.idChannel (TensorPower a n))).applyState
          (ckrPostSelectionReferenceState (a := a) n)).toSubnormalized).matrix
      = ((N.tensorPower n).prod (Channel.idChannel (TensorPower a n))).map
          (ckrPostSelectionReferenceState (a := a) n).matrix := rfl
    _ = ((N.tensorPower n).prod (Channel.idChannel (TensorPower a n))).map
          (∑ i, p i • ((ω i).state.tensorPowerBipartite n).matrix) := by rw [hdec]
    _ = ∑ i, ((N.tensorPower n).prod (Channel.idChannel (TensorPower a n))).map
          (p i • ((ω i).state.tensorPowerBipartite n).matrix) := by rw [map_sum]
    _ = ∑ i, (p i : ℂ) • ((N.tensorPower n).prod (Channel.idChannel (TensorPower a n))).map
          ((ω i).state.tensorPowerBipartite n).matrix := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact hsmul _ _
    _ = (SubnormalizedState.convexMixture p (fun i => ((((N.tensorPower n).prod
              (Channel.idChannel (TensorPower a n))).applyState
            ((ω i).state.tensorPowerBipartite n)).toSubnormalized)) hp_nonneg hp_sum).matrix := by
        rw [SubnormalizedState.convexMixture_matrix]
        refine Finset.sum_congr rfl fun i _ => ?_
        rfl

/-- The explicit polynomial overhead coefficient of the CKR bound: the mixture
index bound `e_mix = 2|A|² − 2` plus twice the purifying-register exponent
`e_reg = |A|² − 1`. -/
def ckrOverheadCoeff (a : Type u) [Fintype a] : ℝ :=
  ((2 * Fintype.card a * Fintype.card a - 2 : ℕ) : ℝ) +
    2 * ((Fintype.card a ^ 2 - 1 : ℕ) : ℝ)

/-- CKR output bound.  For every `μ > 0` there is a threshold `n₀`,
depending only on `μ`, `β`, `a`, `b`, such that for all `n ≥ n₀` the
`scheduleRadius`-smooth max-information of the ideal state-splitting target
`ckrIdealStateSplittingTargetMarginal N n` in the orientation `B^n : (A^n × R')`
used by the state-splitting cost is at most `n (I(N) + μ) + c log₂(n + 1)` with
the explicit coefficient `c = ckrOverheadCoeff a`.  The chain is: register
extension (`2 log₂|R'|`), exact convex-mixture decomposition (`log₂ m`), and the
branchwise AEP. -/
theorem ckrIdealTarget_smoothMaxInformationE_le (N : Channel a b) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) {μ : ℝ} (hμ : 0 < μ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ((QIT.FiniteBlock.ckrIdealStateSplittingTargetMarginal N n).toSubnormalized.smoothMaxInformationE
          (scheduleRadius a b β n) (le_of_lt (scheduleRadius_pos a b hβ0 n))) ≤
        ↑((n : ℝ) * (N.entanglementAssistedInformation + μ) +
          ckrOverheadCoeff a * log2 ((n : ℝ) + 1)) := by
  obtain ⟨n₀, hn₀⟩ := aep_branchOutput_schedule (a := a) (b := b) hβ0 hβ1 N hμ
  refine ⟨n₀, fun n hn => ?_⟩
  have : Nonempty (TensorPower a n) := tensorPower_nonempty_of_nonempty n
  have : Nonempty (ckrPurifyingRegister a n) :=
    TensorPowerProfile.nonempty (a := Prod a a) n
  obtain ⟨m, p, ω, hp_nonneg, hp_sum, hm_pos, hm_card, hmix⟩ :=
    ckrReferenceBranchMixture N n
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  -- Register extension: keeping the first system `B^n`, adding `R'` costs `2 log₂|R'|`.
  have hreg := State.smoothMaxInformationE_registerExtension_le
    (a := TensorPower b n) (b := TensorPower a n) (c := ckrPurifyingRegister a n)
    (QIT.FiniteBlock.ckrIdealStateSplittingTargetMarginal N n)
    (le_of_lt (scheduleRadius_pos a b hβ0 n))
  rw [ckrIdealTargetMarginalAB] at hreg
  -- Mixture bound for the `B^n : A^n` marginal.
  have hbound := SubnormalizedState.smoothMaxInformationE_convexMixture_le_iSup_add_log2_card
    p (fun i => ((((N.tensorPower n).prod (Channel.idChannel (TensorPower a n))).applyState
        ((ω i).state.tensorPowerBipartite n)).toSubnormalized)) hp_nonneg hp_sum
    (le_of_lt (scheduleRadius_pos a b hβ0 n))
  rw [Fintype.card_fin, ← hmix] at hbound
  -- Branchwise AEP bounds the supremum.
  have hbranch : ∀ i : Fin m,
      ((((N.tensorPower n).prod (Channel.idChannel (TensorPower a n))).applyState
          ((ω i).state.tensorPowerBipartite n)).toSubnormalized.smoothMaxInformationE
        (scheduleRadius a b β n) (le_of_lt (scheduleRadius_pos a b hβ0 n))) ≤
      ↑((n : ℝ) * (N.entanglementAssistedInformation + μ)) :=
    fun i => hn₀ n hn (ω i)
  have hsup := iSup_le hbranch
  -- Combine the three steps.
  have hcomb := hreg.trans
    (add_le_add (hbound.trans (add_le_add hsup (le_refl _))) (le_refl _))
  rw [← EReal.coe_add, ← EReal.coe_add] at hcomb
  refine hcomb.trans ?_
  rw [EReal.coe_le_coe_iff]
  -- Polynomial bounds on the two logarithmic overheads.
  have h1 : log2 (m : ℝ) ≤
      ((2 * Fintype.card a * Fintype.card a - 2 : ℕ) : ℝ) * log2 ((n : ℝ) + 1) := by
    have hmR : (m : ℝ) ≤ ((n : ℝ) + 1) ^ (2 * Fintype.card a * Fintype.card a - 2 : ℕ) := by
      calc (m : ℝ)
          ≤ (((n + 1) ^ (2 * Fintype.card a * Fintype.card a - 2) : ℕ) : ℝ) := by
            exact_mod_cast hm_card
        _ = ((n : ℝ) + 1) ^ (2 * Fintype.card a * Fintype.card a - 2 : ℕ) := by
            push_cast; ring
    calc log2 (m : ℝ)
        ≤ log2 (((n : ℝ) + 1) ^ (2 * Fintype.card a * Fintype.card a - 2 : ℕ)) :=
          log2_mono_of_pos (by exact_mod_cast hm_pos) hmR
      _ = ((2 * Fintype.card a * Fintype.card a - 2 : ℕ) : ℝ) * log2 ((n : ℝ) + 1) :=
          log2_natCast_pow _ _
  have h2 : 2 * log2 (Fintype.card (ckrPurifyingRegister a n) : ℝ)
      ≤ 2 * ((Fintype.card a ^ 2 - 1 : ℕ) : ℝ) * log2 ((n : ℝ) + 1) := by
    have hRpos : (0 : ℝ) < (Fintype.card (ckrPurifyingRegister a n) : ℝ) := by
      have h : 0 < Fintype.card (ckrPurifyingRegister a n) := Fintype.card_pos
      exact_mod_cast h
    have hRR : (Fintype.card (ckrPurifyingRegister a n) : ℝ)
        ≤ ((n : ℝ) + 1) ^ (Fintype.card a ^ 2 - 1 : ℕ) := by
      calc (Fintype.card (ckrPurifyingRegister a n) : ℝ)
          ≤ (((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℕ) : ℝ) := by
            exact_mod_cast ckrPurifyingRegister_card_le_pow (a := a) n
        _ = ((n : ℝ) + 1) ^ (Fintype.card a ^ 2 - 1 : ℕ) := by push_cast; ring
    have hstep : log2 (Fintype.card (ckrPurifyingRegister a n) : ℝ)
        ≤ ((Fintype.card a ^ 2 - 1 : ℕ) : ℝ) * log2 ((n : ℝ) + 1) := by
      calc log2 (Fintype.card (ckrPurifyingRegister a n) : ℝ)
          ≤ log2 (((n : ℝ) + 1) ^ (Fintype.card a ^ 2 - 1 : ℕ)) :=
            log2_mono_of_pos hRpos hRR
        _ = ((Fintype.card a ^ 2 - 1 : ℕ) : ℝ) * log2 ((n : ℝ) + 1) :=
            log2_natCast_pow _ _
    calc 2 * log2 (Fintype.card (ckrPurifyingRegister a n) : ℝ)
        ≤ 2 * (((Fintype.card a ^ 2 - 1 : ℕ) : ℝ) * log2 ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ = 2 * ((Fintype.card a ^ 2 - 1 : ℕ) : ℝ) * log2 ((n : ℝ) + 1) := by rw [mul_assoc]
  have h3 : log2 (m : ℝ) + 2 * log2 (Fintype.card (ckrPurifyingRegister a n) : ℝ)
      ≤ ckrOverheadCoeff a * log2 ((n : ℝ) + 1) := by
    calc log2 (m : ℝ) + 2 * log2 (Fintype.card (ckrPurifyingRegister a n) : ℝ)
        ≤ ((2 * Fintype.card a * Fintype.card a - 2 : ℕ) : ℝ) * log2 ((n : ℝ) + 1) +
            2 * ((Fintype.card a ^ 2 - 1 : ℕ) : ℝ) * log2 ((n : ℝ) + 1) :=
          add_le_add h1 h2
      _ = ckrOverheadCoeff a * log2 ((n : ℝ) + 1) := by rw [ckrOverheadCoeff]; ring
  rw [add_assoc]
  exact add_le_add (le_refl _) h3

omit [DecidableEq a] [Nonempty a] in
/-- The CKR polynomial overhead per copy vanishes:
`c log₂(n + 1) / n → 0`, so the bound of `ckrIdealTarget_smoothMaxInformationE_le`
is `n (I(N) + μ) + o(n)` with explicitly polynomial `o`-terms. -/
theorem ckrOverhead_rate :
    Tendsto (fun n : ℕ => ckrOverheadCoeff a * log2 ((n : ℝ) + 1) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  have heq : (fun n : ℕ => ckrOverheadCoeff a * log2 ((n : ℝ) + 1) / (n : ℝ)) =
      fun n : ℕ => ckrOverheadCoeff a * (log2 ((n : ℝ) + 1) / (n : ℝ)) := by
    funext n
    rw [mul_div_assoc]
  rw [heq]
  simpa using tendsto_log2_natCast_add_one_div_natCast.const_mul (ckrOverheadCoeff a)

end CKRBound

end

end QIT.ReverseShannonRate
