/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.OneShot.MaxInformation.DataProcessing

/-!
# Max-information dimension and register-extension bounds

This file proves the finite-system dimension bound and the growth of smooth
max-information under an added quantum register.  The proofs use pinching
operator inequalities, a subnormalized Uhlmann extension, and candidate-wise
infimum arguments without optimizer attainment.
[BertaChristandlRenner2009Qrst, QRST_v18.tex:923-962]
-/

@[expose] public section

open QIT
open scoped ComplexOrder MatrixOrder

universe u v w

namespace QIT

noncomputable section

variable {κ : Type u} {a : Type v} [Fintype κ] [Fintype a] [DecidableEq a]

private theorem le_card_smul_pinching_of_hermitian
    (P : κ → CMatrix a) (hP : ∀ i, (P i).IsHermitian)
    (hsum : ∑ i, P i = 1) {X : CMatrix a} (hX : X.PosSemidef) :
    X ≤ (Fintype.card κ : ℂ) • ∑ i, P i * X * P i := by
  classical
  let D : CMatrix a := ∑ i, P i * X * P i
  let S : CMatrix a := ∑ i, ∑ j, (P i - P j) * X * (P i - P j)
  have hdiag : ∑ i, ∑ _j : κ, P i * X * P i = Fintype.card κ • D := by
    calc
      ∑ i, ∑ _j : κ, P i * X * P i = ∑ i, Fintype.card κ • (P i * X * P i) := by
        simp only [Finset.sum_const, Finset.card_univ]
      _ = Fintype.card κ • D := by rw [Finset.smul_sum]
  have hdiag' : ∑ _i : κ, ∑ j, P j * X * P j = Fintype.card κ • D := by
    rw [Finset.sum_comm]
    exact hdiag
  have hoff : ∑ i, ∑ j, P i * X * P j = X := by
    have hfactor :
        (∑ i, P i) * X * (∑ j, P j) = ∑ i, ∑ j, P i * X * P j := by
      calc
        (∑ i, P i) * X * (∑ j, P j) = (∑ i, P i * X) * (∑ j, P j) := by
          rw [Matrix.sum_mul Finset.univ P X]
        _ = ∑ i, (P i * X) * (∑ j, P j) := by
          rw [Matrix.sum_mul Finset.univ (fun i => P i * X) (∑ j, P j)]
        _ = ∑ i, ∑ j, (P i * X) * P j := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Matrix.mul_sum Finset.univ P (P i * X)]
        _ = ∑ i, ∑ j, P i * X * P j := by simp only [Matrix.mul_assoc]
    rw [← hfactor, hsum]
    simp
  have hoff' : ∑ i, ∑ j, P j * X * P i = X := by
    rw [Finset.sum_comm]
    exact hoff
  have hidentity : S = 2 • (Fintype.card κ • D - X) := by
    dsimp [S]
    simp_rw [show ∀ i j, (P i - P j) * X * (P i - P j) =
        P i * X * P i - P i * X * P j - P j * X * P i + P j * X * P j by
      intro i j
      noncomm_ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hdiag, hoff, hoff', hdiag']
    simp only [two_smul]
    abel
  have hS : S.PosSemidef := by
    dsimp [S]
    exact Matrix.posSemidef_sum Finset.univ fun i _ =>
      Matrix.posSemidef_sum Finset.univ fun j _ => by
        have hdiff : Matrix.conjTranspose (P i - P j) = P i - P j :=
          (hP i).sub (hP j)
        simpa only [hdiff] using hX.mul_mul_conjTranspose_same (P i - P j)
  have hhalf : ((1 / 2 : ℝ) • S).PosSemidef :=
    hS.smul (by norm_num)
  rw [Matrix.le_iff, Nat.cast_smul_eq_nsmul ℂ]
  have hscale : (1 / 2 : ℝ) • S = Fintype.card κ • D - X := by
    rw [hidentity, two_smul, smul_add, ← add_smul]
    norm_num
  rw [← hscale]
  exact hhalf

example (P : κ → CMatrix a) (hP : ∀ i, (P i).IsHermitian)
    (hsum : ∑ i, P i = 1) {X : CMatrix a} (hX : X.PosSemidef) :
    X ≤ (Fintype.card κ : ℂ) • ∑ i, P i * X * P i :=
  le_card_smul_pinching_of_hermitian P hP hsum hX

variable {b : Type*} [Fintype b] [DecidableEq b]

private theorem le_card_smul_one_kronecker_partialTraceA
    {X : CMatrix (Prod a b)} (hX : X.PosSemidef) :
    X ≤ (Fintype.card a : ℂ) •
      Matrix.kronecker (1 : CMatrix a) (partialTraceA X) := by
  classical
  let P : a → CMatrix (Prod a b) := fun x =>
    Matrix.kronecker (Matrix.single x x (1 : ℂ)) (1 : CMatrix b)
  let B : a → CMatrix b := fun x => Classical.block X x x
  let D : CMatrix (Prod a b) := Classical.blockDiagonal B
  have hPherm : ∀ x, (P x).IsHermitian := by
    intro x
    exact ((posSemidef_single x).kronecker Matrix.PosSemidef.one).isHermitian
  have hPsum : ∑ x, P x = 1 := by
    calc
      ∑ x, P x = Matrix.kronecker (∑ x, Matrix.single x x (1 : ℂ))
          (1 : CMatrix b) := by
        ext ⟨i, k⟩ ⟨j, l⟩
        simp [P, Matrix.kronecker, Matrix.kroneckerMap_apply,
          Matrix.sum_apply, Finset.sum_mul]
      _ = 1 := by rw [Matrix.sum_single_one]; exact Matrix.one_kronecker_one
  have hterm (x : a) : P x * X * P x =
      Matrix.kronecker (Matrix.single x x (1 : ℂ)) (B x) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases hij : i = j
    · subst j
      by_cases hi : x = i
      · subst i
        simp [P, B, Classical.block, Matrix.mul_apply, Matrix.kronecker,
          Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.single_apply,
          Matrix.one_apply]
      · simp [P, B, Classical.block, Matrix.mul_apply, Matrix.kronecker,
          Matrix.kroneckerMap_apply, Matrix.one_apply, hi]
    · by_cases hxi : x = i
      · simp [P, B, Classical.block, Matrix.mul_apply, Matrix.kronecker,
          Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.single_apply,
          Matrix.one_apply, hxi, hij]
      · simp [P, B, Classical.block, Matrix.mul_apply, Matrix.kronecker,
          Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply, hxi]
  have hD : ∑ x, P x * X * P x = D := by
    dsimp [D, Classical.blockDiagonal]
    exact Finset.sum_congr rfl fun x _ => hterm x
  have hpinch : X ≤ (Fintype.card a : ℂ) • D := by
    rw [← hD]
    exact le_card_smul_pinching_of_hermitian P hPherm hPsum hX
  have hmarg : partialTraceA X = ∑ x, B x := by
    ext i j
    simp [B, Classical.block, partialTraceA, Matrix.sum_apply]
  have hblock : ∀ x, (partialTraceA X - B x).PosSemidef := by
    intro x
    have hsum := Finset.sum_erase_add Finset.univ B (Finset.mem_univ x)
    have hdiff : partialTraceA X - B x = ∑ y ∈ Finset.univ.erase x, B y := by
      rw [hmarg, ← hsum]
      abel
    rw [hdiff]
    exact Matrix.posSemidef_sum _ fun y _ =>
      hX.submatrix (fun j : b => (y, j))
  have hDle : D ≤ Matrix.kronecker (1 : CMatrix a) (partialTraceA X) := by
    rw [Matrix.le_iff]
    have heq : Matrix.kronecker (1 : CMatrix a) (partialTraceA X) - D =
        Classical.blockDiagonal (fun x => partialTraceA X - B x) := by
      rw [Classical.identityTensor_eq_blockDiagonal,
        Classical.blockDiagonal_sub]
    rw [heq]
    exact Classical.blockDiagonal_posSemidef _ hblock
  have hscaled : (Fintype.card a : ℂ) • D ≤
      (Fintype.card a : ℂ) •
        Matrix.kronecker (1 : CMatrix a) (partialTraceA X) := by
    simpa using cMatrix_ofReal_smul_le_smul
      (c := (Fintype.card a : ℝ)) (Nat.cast_nonneg _) hDle
  exact hpinch.trans hscaled

private theorem le_card_smul_partialTraceB_kronecker_one
    {X : CMatrix (Prod a b)} (hX : X.PosSemidef) :
    X ≤ (Fintype.card b : ℂ) •
      Matrix.kronecker (partialTraceB X) (1 : CMatrix b) := by
  classical
  let e : Prod a b ≃ Prod b a := Equiv.prodComm a b
  let X' : CMatrix (Prod b a) := X.submatrix e.symm e.symm
  have hX' : X'.PosSemidef := (Matrix.posSemidef_submatrix_equiv e.symm).mpr hX
  have h := le_card_smul_one_kronecker_partialTraceA hX'
  have hmarg : partialTraceA X' = partialTraceB X := by
    rfl
  rw [hmarg] at h
  rw [Matrix.le_iff]
  have hp := (Matrix.le_iff.mp h).submatrix e
  have hsub : ((Fintype.card b : ℂ) •
        Matrix.kronecker (1 : CMatrix b) (partialTraceB X) - X').submatrix e e =
      (Fintype.card b : ℂ) • Matrix.kronecker (partialTraceB X) (1 : CMatrix b) - X := by
    simp only [Matrix.submatrix_sub, Matrix.submatrix_smul]
    · ext ⟨i, j⟩ ⟨k, l⟩
      simp [X', e, Matrix.kronecker, Matrix.kroneckerMap_apply,
        Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, mul_comm]
  rw [← hsub]
  exact hp

private theorem maxInformationE_le_two_log2_card_right
    (ρ : SubnormalizedState (Prod a b)) [Nonempty a] [Nonempty b] :
    ρ.maxInformationE ≤ ((2 * QIT.log2 (Fintype.card b : ℝ) : ℝ) : EReal) := by
  have hdpos : 0 < (Fintype.card b : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance)
  have hd2 : Real.rpow 2 (2 * QIT.log2 (Fintype.card b : ℝ)) =
      (Fintype.card b : ℝ) ^ 2 := by
    rw [show 2 * QIT.log2 (Fintype.card b : ℝ) =
        QIT.log2 ((Fintype.card b : ℝ) ^ 2) from by
      rw [QIT.log2, QIT.log2, Real.log_pow]
      push_cast
      ring]
    exact QIT.rpow_two_log2_pos (by positivity)
  have hcoefReal : Real.rpow 2 (2 * QIT.log2 (Fintype.card b : ℝ)) *
      (Fintype.card b : ℝ)⁻¹ = (Fintype.card b : ℝ) := by
    rw [hd2]
    field_simp
  have hcoef : ((Real.rpow 2 (2 * QIT.log2 (Fintype.card b : ℝ)) : ℝ) : ℂ) *
      (((Fintype.card b : ℝ)⁻¹ : ℝ) : ℂ) = (Fintype.card b : ℂ) := by
    exact_mod_cast hcoefReal
  refine (ρ.maxInformationE_le_candidate (State.maximallyMixed b)).trans ?_
  refine ρ.maxRelativeEntropyE_le_candidate _ (2 * QIT.log2 (Fintype.card b : ℝ)) ?_
  have hraw := le_card_smul_partialTraceB_kronecker_one ρ.pos
  have href : (Real.rpow 2 (2 * QIT.log2 (Fintype.card b : ℝ)) : ℂ) •
      (ρ.marginalA.prod (State.maximallyMixed b).toSubnormalized).matrix =
        (Fintype.card b : ℂ) •
          Matrix.kronecker (partialTraceB ρ.matrix) (1 : CMatrix b) := by
    simp only [SubnormalizedState.prod, State.toSubnormalized_matrix,
      State.maximallyMixed_matrix, SubnormalizedState.marginalA_matrix,
      Matrix.kronecker]
    rw [Matrix.kronecker_smul, smul_smul, hcoef]
  change ρ.matrix ≤ (Real.rpow 2 (2 * QIT.log2 (Fintype.card b : ℝ)) : ℂ) •
    (ρ.marginalA.prod (State.maximallyMixed b).toSubnormalized).matrix
  rw [href]
  exact hraw

private theorem maxInformationE_le_two_log2_card_left
    (ρ : SubnormalizedState (Prod a b)) [Nonempty a] [Nonempty b] :
    ρ.maxInformationE ≤ ((2 * QIT.log2 (Fintype.card a : ℝ) : ℝ) : EReal) := by
  by_cases hρA : ρ.marginalA.matrix = 0
  · have htr : ρ.matrix.trace = 0 := by
      rw [← partialTraceB_trace (a := a) (b := b) ρ.matrix]
      change ρ.marginalA.matrix.trace = 0
      rw [hρA]
      simp
    have hρ : ρ.matrix = 0 := (Matrix.PosSemidef.trace_eq_zero_iff ρ.pos).mp htr
    rw [ρ.maxInformationE_eq_bot_of_matrix_eq_zero hρ]
    exact bot_le
  · have hcard : 0 < Fintype.card (psdSupportIndex ρ.marginalA.matrix ρ.marginalA.pos) :=
      Fintype.card_pos_iff.mpr
        (psdSupportIndex_nonempty_of_ne_zero ρ.marginalA.pos hρA)
    have hrankNat : 0 < ρ.marginalA.matrix.rank := by
      rw [Matrix.rank_eq_card_psdSupportIndex ρ.marginalA.matrix ρ.marginalA.pos]
      exact hcard
    have hrankReal : 0 < (ρ.marginalA.matrix.rank : ℝ) := by exact_mod_cast hrankNat
    have hrankCard : (ρ.marginalA.matrix.rank : ℝ) ≤ (Fintype.card a : ℝ) := by
      exact_mod_cast Matrix.rank_le_card_height ρ.marginalA.matrix
    have hlog := QIT.log2_mono_of_pos hrankReal hrankCard
    have hdpos : 0 < (Fintype.card a : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance)
    have hfeas : State.ConditionalMinEntropyFeasible (a := a)
        (ρ.supportFilteredConditionalState hρA)
        (ρ.supportFilteredConditionalState hρA).marginalB
        (-QIT.log2 (Fintype.card a : ℝ)) := by
      change (ρ.supportFilteredConditionalState hρA).matrix ≤
        (Real.rpow 2 (-(-QIT.log2 (Fintype.card a : ℝ))) : ℂ) •
          Matrix.kronecker (1 : CMatrix a)
            (ρ.supportFilteredConditionalState hρA).marginalB.matrix
      rw [neg_neg, QIT.rpow_two_log2_pos hdpos]
      exact le_card_smul_one_kronecker_partialTraceA
        (ρ.supportFilteredConditionalState hρA).pos
    have hmin : -QIT.log2 (Fintype.card a : ℝ) ≤
        (ρ.supportFilteredConditionalState hρA).conditionalMinEntropy := by
      rw [State.conditionalMinEntropy_eq]
      exact le_csSup
        (ρ.supportFilteredConditionalState hρA).conditionalMinEntropyFeasibleExponentValueSet_bddAbove
        ⟨(ρ.supportFilteredConditionalState hρA).marginalB, hfeas⟩
    rw [ρ.maxInformationE_eq_H0_sub_conditionalMinEntropy hρA,
      SubnormalizedState.H0_eq_log2_rank_of_ne_zero hρA]
    change (QIT.log2 (ρ.marginalA.matrix.rank : ℝ) : EReal) -
      ((ρ.supportFilteredConditionalState hρA).conditionalMinEntropy : EReal) ≤
        ((2 * QIT.log2 (Fintype.card a : ℝ) : ℝ) : EReal)
    rw [← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- For a subnormalized bipartite state, max-information is at most twice the
binary logarithm of the smaller system dimension.
[BertaChristandlRenner2009Qrst, QRST_v18.tex:923-962] -/
theorem SubnormalizedState.maxInformationE_le_two_log2_min_card
    (ρ : SubnormalizedState (Prod a b)) [Nonempty a] [Nonempty b] :
    ρ.maxInformationE ≤
      ((2 * QIT.log2 (min (Fintype.card a) (Fintype.card b) : ℝ) : ℝ) : EReal) := by
  by_cases hab : Fintype.card a ≤ Fintype.card b
  · rw [min_eq_left (show (Fintype.card a : ℝ) ≤ Fintype.card b by exact_mod_cast hab)]
    exact maxInformationE_le_two_log2_card_left ρ
  · rw [min_eq_right (show (Fintype.card b : ℝ) ≤ Fintype.card a by
      exact_mod_cast Nat.le_of_not_ge hab)]
    exact maxInformationE_le_two_log2_card_right ρ

variable {c : Type*} [Fintype c] [DecidableEq c]

private theorem maxInformationCandidateE_reindex_le_add_two_log2_card
    (τAB : SubnormalizedState (Prod a b))
    (τABC : SubnormalizedState (Prod (Prod a b) c))
    (hτ : τABC.marginalA = τAB) (σB : State b) (lam : ℝ)
    (hfeas : τAB.maxRelativeEntropyFeasible
      (τAB.marginalA.prod σB.toSubnormalized).matrix lam) [Nonempty c] :
    (τABC.reindex (Equiv.prodAssoc a b c)).maxInformationCandidateE
        (σB.prod (State.maximallyMixed c)) ≤
      ((lam + 2 * QIT.log2 (Fintype.card c : ℝ) : ℝ) : EReal) := by
  let e : Prod (Prod a b) c ≃ Prod a (Prod b c) := Equiv.prodAssoc a b c
  let ρ : SubnormalizedState (Prod a (Prod b c)) := τABC.reindex e
  have hmarg : ρ.marginalA = τAB.marginalA := by
    calc
      ρ.marginalA = τABC.marginalA.marginalA := by
        apply SubnormalizedState.ext
        ext i j
        change (∑ bc : Prod b c, τABC.matrix (e.symm (i, bc)) (e.symm (j, bc))) =
          ∑ k : b, ∑ l : c, τABC.matrix ((i, k), l) ((j, k), l)
        rw [Fintype.sum_prod_type]
        rfl
      _ = τAB.marginalA := congrArg SubnormalizedState.marginalA hτ
  refine ρ.maxRelativeEntropyE_le_candidate _
    (lam + 2 * QIT.log2 (Fintype.card c : ℝ)) ?_
  have hraw := le_card_smul_partialTraceB_kronecker_one τABC.pos
  have hpartial : partialTraceB (a := Prod a b) (b := c) τABC.matrix = τAB.matrix :=
    congrArg SubnormalizedState.matrix hτ
  rw [hpartial] at hraw
  change τAB.matrix ≤ (Real.rpow 2 lam : ℂ) •
    Matrix.kronecker τAB.marginalA.matrix σB.matrix at hfeas
  have hkron : Matrix.kronecker τAB.matrix (1 : CMatrix c) ≤
      Matrix.kronecker ((Real.rpow 2 lam : ℂ) •
        Matrix.kronecker τAB.marginalA.matrix σB.matrix) (1 : CMatrix c) := by
    rw [Matrix.le_iff]
    have hp := (Matrix.le_iff.mp hfeas).kronecker
      (show (1 : CMatrix c).PosSemidef from Matrix.PosSemidef.one)
    convert hp using 1
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, sub_mul]
  have hscaled : (Fintype.card c : ℂ) • Matrix.kronecker τAB.matrix (1 : CMatrix c) ≤
      (Fintype.card c : ℂ) • Matrix.kronecker ((Real.rpow 2 lam : ℂ) •
        Matrix.kronecker τAB.marginalA.matrix σB.matrix) (1 : CMatrix c) := by
    simpa using cMatrix_ofReal_smul_le_smul
      (c := (Fintype.card c : ℝ)) (Nat.cast_nonneg _) hkron
  have horder := hraw.trans hscaled
  have hp := (Matrix.le_iff.mp horder).submatrix e.symm
  have hdpos : 0 < (Fintype.card c : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance)
  have hd2 : Real.rpow 2 (2 * QIT.log2 (Fintype.card c : ℝ)) =
      (Fintype.card c : ℝ) ^ 2 := by
    rw [show 2 * QIT.log2 (Fintype.card c : ℝ) =
        QIT.log2 ((Fintype.card c : ℝ) ^ 2) from by
      rw [QIT.log2, QIT.log2, Real.log_pow]
      push_cast
      ring]
    exact QIT.rpow_two_log2_pos (by positivity)
  have hcoefReal : Real.rpow 2 (lam + 2 * QIT.log2 (Fintype.card c : ℝ)) *
      (Fintype.card c : ℝ)⁻¹ = (Fintype.card c : ℝ) * Real.rpow 2 lam := by
    calc
      Real.rpow 2 (lam + 2 * QIT.log2 (Fintype.card c : ℝ)) *
          (Fintype.card c : ℝ)⁻¹ =
          (Real.rpow 2 lam * Real.rpow 2 (2 * QIT.log2 (Fintype.card c : ℝ))) *
            (Fintype.card c : ℝ)⁻¹ := by
        congr 1
        exact Real.rpow_add (x := (2 : ℝ)) (by norm_num) _ _
      _ = (Fintype.card c : ℝ) * Real.rpow 2 lam := by
        rw [hd2]
        field_simp
  have hcoef : ((Real.rpow 2 (lam + 2 * QIT.log2 (Fintype.card c : ℝ)) : ℝ) : ℂ) *
      (((Fintype.card c : ℝ)⁻¹ : ℝ) : ℂ) =
      (Fintype.card c : ℂ) * (Real.rpow 2 lam : ℂ) := by
    exact_mod_cast hcoefReal
  have htarget : (Real.rpow 2 (lam + 2 * QIT.log2 (Fintype.card c : ℝ)) : ℂ) •
      (ρ.marginalA.prod (σB.prod (State.maximallyMixed c)).toSubnormalized).matrix =
        ((Fintype.card c : ℂ) • Matrix.kronecker ((Real.rpow 2 lam : ℂ) •
          Matrix.kronecker τAB.marginalA.matrix σB.matrix) (1 : CMatrix c)).submatrix
            e.symm e.symm := by
    rw [hmarg]
    ext ⟨i, k, l⟩ ⟨j, k', l'⟩
    simp only [SubnormalizedState.prod, State.prod, State.toSubnormalized_matrix,
      State.maximallyMixed_matrix, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    simp only [Complex.ofReal_inv] at hcoef
    simp [e]
    split_ifs with h
    · linear_combination (partialTraceB τAB.matrix i j * σB.matrix k k') * hcoef
    · rfl
  change ρ.matrix ≤ (Real.rpow 2 (lam + 2 * QIT.log2 (Fintype.card c : ℝ)) : ℂ) •
    (ρ.marginalA.prod (σB.prod (State.maximallyMixed c)).toSubnormalized).matrix
  rw [htarget, Matrix.le_iff]
  convert hp using 1
  simp [ρ, e, Matrix.submatrix_sub, Matrix.submatrix_smul]

private theorem le_sInf_add_coe_of_forall {S : Set EReal} (hS : S.Nonempty)
    (L : EReal) (K : ℝ) (h : ∀ x ∈ S, L ≤ x + (K : EReal)) :
    L ≤ sInf S + (K : EReal) := by
  rw [← EReal.sub_le_iff_le_add (b := (K : EReal))
    (.inl (EReal.coe_ne_bot K)) (.inl (EReal.coe_ne_top K))]
  refine le_csInf hS ?_
  intro x hx
  exact EReal.sub_le_of_le_add (h x hx)

private theorem channelReindex_map_apply
    {α : Type u} {β : Type v} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M : CMatrix α) :
    (Channel.reindex e).map M = M.submatrix e.symm e.symm := by
  ext i j
  change ((Channel.reindex e).map M) i j = M (e.symm i) (e.symm j)
  simp [Channel.reindex, MatrixMap.ofReferenceIsometry_apply,
    ReferenceIsometry.ofEquiv, Matrix.mul_apply]
  rw [Finset.sum_eq_single (e.symm j)]
  · change (∑ k : α, (if i = e k then 1 else 0) * M k (e.symm j)) *
        star (if j = e (e.symm j) then 1 else 0) =
      M (e.symm i) (e.symm j)
    rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro x _ hx
      have hne : i ≠ e x := by
        intro hi
        apply hx
        simp [hi]
      simp [hne]
    · simp
  · intro x _ hx
    have hne : j ≠ e x := by
      intro hj
      apply hx
      simp [hj]
    simp only [mul_eq_zero]
    right
    show star (if j = e x then 1 else 0) = 0
    simp [hne]
  · simp

private def hatSuccessExtraction
    (z : Type u) (x : Type v) (c : Type w)
    [Fintype z] [DecidableEq z] [Fintype x] [DecidableEq x]
    [Fintype c] [DecidableEq c] :
    MatrixMap (Prod (Prod z c) (Sum PUnit.{v + 1} x)) (Prod x c) :=
  (MatrixMap.kron (MatrixMap.sumInrCompression (α := x))
      (Channel.idChannel c).map).comp
    ((Channel.reindex (Equiv.prodComm c (Sum PUnit.{v + 1} x))).map.comp
      ((MatrixMap.partialTraceA z (Prod c (Sum PUnit.{v + 1} x))).comp
        (Channel.reindex (Equiv.prodAssoc z c (Sum PUnit.{v + 1} x))).map))

private theorem hatSuccessExtraction_traceNonincreasingCP
    (z : Type u) (x : Type v) (c : Type w)
    [Fintype z] [DecidableEq z] [Fintype x] [DecidableEq x]
    [Fintype c] [DecidableEq c] :
    MatrixMap.TraceNonincreasingCP (hatSuccessExtraction z x c) := by
  exact (MatrixMap.traceNonincreasingCP_kron_id (a := c)
      (MatrixMap.sumInrCompression_traceNonincreasingCP (α := x))).comp
    ((Channel.reindex (Equiv.prodComm c (Sum PUnit.{v + 1} x))).traceNonincreasingCP_map.comp
      ((MatrixMap.partialTraceA_traceNonincreasingCP
          (a := z) (b := Prod c (Sum PUnit.{v + 1} x))).comp
        (Channel.reindex
          (Equiv.prodAssoc z c (Sum PUnit.{v + 1} x))).traceNonincreasingCP_map))

private theorem hatSuccessExtraction_apply
    (z : Type u) (x : Type v) (c : Type w)
    [Fintype z] [DecidableEq z] [Fintype x] [DecidableEq x]
    [Fintype c] [DecidableEq c]
    (M : CMatrix (Prod (Prod z c) (Sum PUnit.{v + 1} x)))
    (i j : x) (k l : c) :
    hatSuccessExtraction z x c M (i, k) (j, l) =
      ∑ q : z, M ((q, k), Sum.inr i) ((q, l), Sum.inr j) := by
  simp only [hatSuccessExtraction, LinearMap.comp_apply]
  rw [MatrixMap.kron_idChannel_apply_slice]
  rw [channelReindex_map_apply, channelReindex_map_apply]
  simp [QIT.partialTraceA]
  rfl

private theorem sumInr_applyPureVectorRight_amp
    {r : Type u} {x : Type v} [Fintype r] [DecidableEq r]
    [Fintype x] [DecidableEq x] (Ψ : PureVector (Prod r x)) (q : r) (i : x) :
    ((ReferenceIsometry.sumInr PUnit.{v + 1} x).applyPureVectorRight Ψ).amp
        (q, Sum.inr i) = Ψ.amp (q, i) := by
  simp [ReferenceIsometry.applyPureVectorRight_amp, ReferenceIsometry.applyAmpRight,
    Matrix.mulVec, dotProduct, ReferenceIsometry.sumInr]

private theorem hatPurification_state_apply
    {z : Type u} {x : Type v} {c : Type w}
    [Fintype z] [DecidableEq z] [Fintype x] [DecidableEq x]
    [Fintype c] [DecidableEq c] (Ψ : PureVector (Prod z (Prod x c)))
    (q : z) (i j : x) (k l : c) :
    ((ReferenceIsometry.sumInr PUnit.{v + 1} x).applyPureVectorRight
        (Ψ.reindex (PureVector.marginalAReferenceEquiv z x c))).state.matrix
        ((q, k), Sum.inr i) ((q, l), Sum.inr j) =
      Ψ.state.matrix (q, (i, k)) (q, (j, l)) := by
  rw [PureVector.state_matrix_apply, PureVector.state_matrix_apply,
    sumInr_applyPureVectorRight_amp, sumInr_applyPureVectorRight_amp]
  rfl

private theorem apply_hatSuccessExtraction_center_matrix
    {z : Type u} {x : Type v} {c : Type w}
    [Fintype z] [DecidableEq z] [Fintype x] [DecidableEq x]
    [Fintype c] [DecidableEq c] (Ψ : PureVector (Prod z (Prod x c))) :
    (((ReferenceIsometry.sumInr PUnit.{v + 1} x).applyPureVectorRight
        (Ψ.reindex (PureVector.marginalAReferenceEquiv z x c))).state.toSubnormalized.applyTraceNonincreasingCP
        (hatSuccessExtraction z x c) (hatSuccessExtraction_traceNonincreasingCP z x c)).matrix =
      QIT.partialTraceA (a := z) (b := Prod x c) Ψ.state.matrix := by
  ext ij ij'
  rcases ij with ⟨i, k⟩
  rcases ij' with ⟨j, l⟩
  rw [SubnormalizedState.applyTraceNonincreasingCP_matrix,
    hatSuccessExtraction_apply]
  change (∑ q : z, _ ) = ∑ q : z, Ψ.state.matrix (q, (i, k)) (q, (j, l))
  apply Finset.sum_congr rfl
  intro q _
  exact hatPurification_state_apply Ψ q i j k l

private theorem marginalA_apply_hatSuccessExtraction
    {z : Type u} {x : Type v} {c : Type w}
    [Fintype z] [DecidableEq z] [Fintype x] [DecidableEq x]
    [Fintype c] [DecidableEq c]
    (τ : State (Prod (Prod z c) (Sum PUnit.{v + 1} x))) :
    (τ.toSubnormalized.applyTraceNonincreasingCP
        (hatSuccessExtraction z x c) (hatSuccessExtraction_traceNonincreasingCP z x c)).marginalA =
      τ.marginalB.successBlockOfHatState := by
  apply SubnormalizedState.ext
  ext i j
  change (∑ k : c, hatSuccessExtraction z x c τ.matrix (i, k) (j, k)) =
    (MatrixMap.sumInrCompression (α := x))
      (QIT.partialTraceA (a := Prod z c) (b := Sum PUnit.{v + 1} x) τ.matrix) i j
  simp_rw [hatSuccessExtraction_apply]
  change (∑ k : c, ∑ q : z, τ.matrix ((q, k), Sum.inr i) ((q, k), Sum.inr j)) =
    ∑ r : Prod z c, τ.matrix (r, Sum.inr i) (r, Sum.inr j)
  rw [Fintype.sum_prod_type, Finset.sum_comm]

private theorem purifies_hatExtension_sumInr
    {r : Type u} {x : Type v} [Fintype r] [DecidableEq r]
    [Fintype x] [DecidableEq x] (Ψ : PureVector (Prod r x)) (ρ : State x)
    (hΨ : Ψ.Purifies ρ) :
    ((ReferenceIsometry.sumInr PUnit.{v + 1} x).applyPureVectorRight Ψ).Purifies
      ρ.toSubnormalized.hatExtension := by
  rw [PureVector.purifies_iff]
  rw [ReferenceIsometry.rankOne_applyPureVectorRight]
  rw [ReferenceIsometry.partialTraceA_applyMatrixRight]
  rw [show partialTraceA (a := r) (b := x) Ψ.state.matrix = ρ.matrix from hΨ]
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  rcases i with u | i <;> rcases j with v | j <;>
    simp [ReferenceIsometry.sumInr, Matrix.conjTranspose, Matrix.transpose,
      SubnormalizedState.hatFailureMass, ρ.trace_re_eq_one]

/-- A subnormalized smoothed `AB` candidate lifts to `ABC` with the same `AB`
marginal and without leaving the original purified-distance ball.
[BertaChristandlRenner2009Qrst, QRST_v18.tex:923-962] -/
theorem State.exists_subnormalized_registerExtension_of_purifiedBall
    {a : Type u} {b : Type v} {c : Type w}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c]
    (rhoABC : State (Prod (Prod a b) c)) (tauAB : SubnormalizedState (Prod a b))
    {eps : ℝ}
    (hball : rhoABC.marginalAB.toSubnormalized.purifiedBall eps tauAB) :
    ∃ tauABC : SubnormalizedState (Prod (Prod a b) c),
      tauABC.marginalA = tauAB ∧ rhoABC.toSubnormalized.purifiedBall eps tauABC := by
  let X := Prod a b
  let S := Prod X c
  let H := Sum PUnit.{max u v + 1} X
  let Z := Prod H S
  let R := Prod Z c
  let _ : Fintype X := inferInstanceAs (Fintype (Prod a b))
  let _ : DecidableEq X := inferInstanceAs (DecidableEq (Prod a b))
  let _ : Fintype S := inferInstanceAs (Fintype (Prod (Prod a b) c))
  let _ : DecidableEq S := inferInstanceAs (DecidableEq (Prod (Prod a b) c))
  let _ : Fintype H := inferInstanceAs (Fintype (Sum PUnit.{max u v + 1} (Prod a b)))
  let _ : DecidableEq H := inferInstanceAs (DecidableEq (Sum PUnit.{max u v + 1} (Prod a b)))
  let _ : Fintype Z := inferInstanceAs (Fintype (Prod H S))
  let _ : DecidableEq Z := inferInstanceAs (DecidableEq (Prod H S))
  let _ : Fintype R := inferInstanceAs (Fintype (Prod Z c))
  let _ : DecidableEq R := inferInstanceAs (DecidableEq (Prod Z c))
  let _ : Nonempty S := by simpa [S, X] using rhoABC.nonempty
  let _ : Nonempty c := ⟨(Classical.choice rhoABC.nonempty).2⟩
  let _ : Nonempty H := ⟨Sum.inl PUnit.unit⟩
  have hcardS : Fintype.card S ≤ Fintype.card Z := by
    simp only [Z, Fintype.card_prod]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  obtain ⟨Psi0, hPsi0⟩ :=
    State.exists_purification_on_reference_of_card_le (r := Z)
      (show State S from rhoABC) hcardS
  let PsiAB := Psi0.reindex (PureVector.marginalAReferenceEquiv Z X c)
  have hPsiAB : PsiAB.Purifies rhoABC.marginalAB := by
    exact PureVector.reindex_marginalAReferenceEquiv_purifies_marginalA hPsi0
  let PsiHat := (ReferenceIsometry.sumInr PUnit.{max u v + 1} X).applyPureVectorRight PsiAB
  have hPsiHat : PsiHat.Purifies
      (rhoABC.marginalAB.toSubnormalized.hatExtension : State H) := by
    exact purifies_hatExtension_sumInr PsiAB rhoABC.marginalAB hPsiAB
  have hcardHR : Fintype.card H ≤ Fintype.card R := by
    simp only [R, Z, Fintype.card_prod, Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  obtain ⟨Phi, hPhi, hoverlap⟩ :=
    PureVector.exists_purification_with_overlapSq_eq_squaredFidelity
      (Ψ := PsiHat)
      (ρ := (rhoABC.marginalAB.toSubnormalized.hatExtension : State H))
      (σ := (tauAB.hatExtension : State H)) hPsiHat hcardHR
  let E := hatSuccessExtraction Z X c
  let hE := hatSuccessExtraction_traceNonincreasingCP Z X c
  let tauABC := Phi.state.toSubnormalized.applyTraceNonincreasingCP E hE
  have htarget : Phi.state.marginalB = (tauAB.hatExtension : State H) := by
    apply State.ext
    exact hPhi
  have hmarginal : tauABC.marginalA = tauAB := by
    calc
      tauABC.marginalA = Phi.state.marginalB.successBlockOfHatState :=
        marginalA_apply_hatSuccessExtraction Phi.state
      _ = (tauAB.hatExtension : State H).successBlockOfHatState := by rw [htarget]
      _ = tauAB := SubnormalizedState.successBlockOf_hatExtension_eq tauAB
  refine ⟨tauABC, hmarginal, ?_⟩
  have hhat :
      (rhoABC.marginalAB.toSubnormalized.hatExtension : State H).purifiedBall eps
        (tauAB.hatExtension : State H) :=
    (SubnormalizedState.purifiedBall_iff_hatExtension_purifiedBall
      rhoABC.marginalAB.toSubnormalized tauAB eps).mp hball
  have hfid :
      (rhoABC.marginalAB.toSubnormalized.hatExtension : State H).squaredFidelity
          (tauAB.hatExtension : State H) ≤
        PsiHat.state.squaredFidelity Phi.state := by
    rw [← hoverlap]
    exact PureVector.overlapSq_le_state_squaredFidelity PsiHat Phi
  have hpureNorm : PsiHat.state.purifiedBall eps Phi.state :=
    State.purifiedBall_of_squaredFidelity_le hfid hhat
  have hpureSub : PsiHat.state.toSubnormalized.purifiedBall eps Phi.state.toSubnormalized :=
    (State.purifiedBall_iff_toSubnormalized_purifiedBall PsiHat.state Phi.state eps).mp
      hpureNorm
  have hout := SubnormalizedState.purifiedBall_of_traceNonincreasingCP E hE hpureSub
  have hcenter : PsiHat.state.toSubnormalized.applyTraceNonincreasingCP E hE =
      rhoABC.toSubnormalized := by
    apply SubnormalizedState.ext
    change (((ReferenceIsometry.sumInr PUnit.{max u v + 1} X).applyPureVectorRight
      (Psi0.reindex (PureVector.marginalAReferenceEquiv Z X c))).state.toSubnormalized.applyTraceNonincreasingCP
      (hatSuccessExtraction Z X c) (hatSuccessExtraction_traceNonincreasingCP Z X c)).matrix =
        rhoABC.matrix
    rw [apply_hatSuccessExtraction_center_matrix]
    exact hPsi0
  rw [hcenter] at hout
  exact hout

private theorem smoothMaxInformationE_registerExtension_le_of_extension
    (ρ : State (Prod a (Prod b c))) [Nonempty b] [Nonempty c] {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hext : ∀ τAB : SubnormalizedState (Prod a b),
      (ρ.reindex (Equiv.prodAssoc a b c).symm).marginalAB.toSubnormalized.purifiedBall ε τAB →
      ∃ τABC : SubnormalizedState (Prod (Prod a b) c),
        τABC.marginalA = τAB ∧
        (ρ.reindex (Equiv.prodAssoc a b c).symm).toSubnormalized.purifiedBall ε τABC) :
    ρ.toSubnormalized.smoothMaxInformationE ε hε0 ≤
      (ρ.reindex (Equiv.prodAssoc a b c).symm).marginalAB.toSubnormalized.smoothMaxInformationE
        ε hε0 + ((2 * QIT.log2 (Fintype.card c : ℝ) : ℝ) : EReal) := by
  classical
  let e : Prod (Prod a b) c ≃ Prod a (Prod b c) := Equiv.prodAssoc a b c
  let ρ0 : State (Prod (Prod a b) c) := ρ.reindex e.symm
  let K : ℝ := 2 * QIT.log2 (Fintype.card c : ℝ)
  have hballSet : {v : EReal | ∃ τAB,
      ρ0.marginalAB.toSubnormalized.purifiedBall ε τAB ∧
      v = τAB.maxInformationE}.Nonempty := by
    refine ⟨ρ0.marginalAB.toSubnormalized.maxInformationE, ?_⟩
    exact ⟨ρ0.marginalAB.toSubnormalized,
      ρ0.marginalAB.toSubnormalized.purifiedBall_self_of_nonneg hε0, rfl⟩
  change ρ.toSubnormalized.smoothMaxInformationE ε hε0 ≤
    sInf {v : EReal | ∃ τAB, ρ0.marginalAB.toSubnormalized.purifiedBall ε τAB ∧
      v = τAB.maxInformationE} + (K : EReal)
  refine le_sInf_add_coe_of_forall hballSet _ K ?_
  intro x hx
  rcases hx with ⟨τAB, hτball, rfl⟩
  change ρ.toSubnormalized.smoothMaxInformationE ε hε0 ≤
    sInf τAB.maxInformationValueSet + (K : EReal)
  refine le_sInf_add_coe_of_forall τAB.maxInformationValueSet_nonempty _ K ?_
  intro y hy
  rcases hy with ⟨σB, rfl⟩
  obtain ⟨τABC, hmarg, hτABCball⟩ := hext τAB hτball
  have hcenter : ρ0.toSubnormalized.applyTraceNonincreasingCP
      (Channel.reindex e).map (Channel.reindex e).traceNonincreasingCP_map =
      ρ.toSubnormalized := by
    rw [← State.toSubnormalized_reindex_eq]
    congr 1
  have hout : τABC.applyTraceNonincreasingCP
      (Channel.reindex e).map (Channel.reindex e).traceNonincreasingCP_map =
      τABC.reindex e := by
    apply SubnormalizedState.ext
    exact channelReindex_map_apply e τABC.matrix
  have houtball : ρ.toSubnormalized.purifiedBall ε (τABC.reindex e) := by
    have h := SubnormalizedState.purifiedBall_of_traceNonincreasingCP
      (Channel.reindex e).map (Channel.reindex e).traceNonincreasingCP_map hτABCball
    rw [hcenter, hout] at h
    exact h
  have hmax : ρ.toSubnormalized.smoothMaxInformationE ε hε0 ≤
      (τABC.reindex e).maxInformationCandidateE (σB.prod (State.maximallyMixed c)) := by
    refine (sInf_le (show (τABC.reindex e).maxInformationE ∈
      {v : EReal | ∃ τ, ρ.toSubnormalized.purifiedBall ε τ ∧ v = τ.maxInformationE} from
      ⟨τABC.reindex e, houtball, rfl⟩)).trans ?_
    exact (τABC.reindex e).maxInformationE_le_candidate _
  refine hmax.trans ?_
  change (τABC.reindex e).maxInformationCandidateE (σB.prod (State.maximallyMixed c)) ≤
    sInf (τAB.maxRelativeEntropyValueSet
      (τAB.marginalA.prod σB.toSubnormalized).matrix) + (K : EReal)
  have hscaleSet : (τAB.maxRelativeEntropyValueSet
      (τAB.marginalA.prod σB.toSubnormalized).matrix).Nonempty := by
    exact ⟨if τAB.maxRelativeEntropyFeasible
      (τAB.marginalA.prod σB.toSubnormalized).matrix 0 then (0 : EReal) else ⊤,
      ⟨0, rfl⟩⟩
  refine le_sInf_add_coe_of_forall hscaleSet _ K ?_
  intro z hz
  rcases hz with ⟨lam, rfl⟩
  dsimp only
  by_cases hfeas : τAB.maxRelativeEntropyFeasible
      (τAB.marginalA.prod σB.toSubnormalized).matrix lam
  · rw [ite_eq_left hfeas]
    have h := maxInformationCandidateE_reindex_le_add_two_log2_card
      τAB τABC hmarg σB lam hfeas
    simpa only [K, e, EReal.coe_add] using h
  · rw [ite_eq_right hfeas]
    simp

/-- Adding register `C` increases smooth max-information by at most
`2 log₂ dim C`, for every nonnegative smoothing radius.  The source `A : BC`
orientation is preserved and no optimizer attainment is assumed.
[BertaChristandlRenner2009Qrst, QRST_v18.tex:923-962] -/
theorem State.smoothMaxInformationE_registerExtension_le
    (ρ : State (Prod a (Prod b c))) [Nonempty b] [Nonempty c] {ε : ℝ}
    (hε0 : 0 ≤ ε) :
    ρ.toSubnormalized.smoothMaxInformationE ε hε0 ≤
      (ρ.reindex (Equiv.prodAssoc a b c).symm).marginalAB.toSubnormalized.smoothMaxInformationE
        ε hε0 + ((2 * QIT.log2 (Fintype.card c : ℝ) : ℝ) : EReal) := by
  refine smoothMaxInformationE_registerExtension_le_of_extension ρ hε0 ?_
  intro τAB hball
  exact State.exists_subnormalized_registerExtension_of_purifiedBall
    (ρ.reindex (Equiv.prodAssoc a b c).symm) τAB hball

/-- Left-associated tensor form of the register-extension bound. -/
theorem State.smoothMaxInformationE_registerExtension_reindex_le
    (ρ : State (Prod (Prod a b) c)) [Nonempty b] [Nonempty c] {ε : ℝ}
    (hε0 : 0 ≤ ε) :
    (ρ.reindex (Equiv.prodAssoc a b c)).toSubnormalized.smoothMaxInformationE ε hε0 ≤
      ρ.marginalAB.toSubnormalized.smoothMaxInformationE ε hε0 +
        ((2 * QIT.log2 (Fintype.card c : ℝ) : ℝ) : EReal) := by
  have h := State.smoothMaxInformationE_registerExtension_le
    (ρ.reindex (Equiv.prodAssoc a b c)) hε0
  have hρ : (ρ.reindex (Equiv.prodAssoc a b c)).reindex
      (Equiv.prodAssoc a b c).symm = ρ := by
    apply State.ext
    ext i j
    simp [State.reindex]
  rw [hρ] at h
  exact h

end

end QIT
