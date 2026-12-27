/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.Core
public import QIT.Protocols.StateSplitting.MaximallyEntangled
public import QIT.Channels.DiamondNorm
public import QIT.OneShot.MaxInformation.Registers
public import QIT.OneShot.MaxInformation.DataProcessing

/-!
# The one-shot state-splitting converse

For every admissible forward quantum state-splitting protocol `P` for a
subnormalized pure source `ρ_{AA'R}` with arbitrary input-independent shared
resource, and every `ε ≥ 0` with `P.purifiedError ≤ ε`, the smooth
max-information of the target marginal in the `R : A'` orientation is at most
twice the quantum communication cost:
`I_max^ε(R : A')_{ρ} ≤ 2 q`, where `q = log₂ |Q|`
[BertaChristandlRenner2009Qrst, QRST_v18.tex:545-566].

The proof tracks the reference's correlations with Bob's register: the
oriented initial state has zero max-information, Alice's local operations and
the message-only channel leave it unchanged, the received register
`Q × E_B` contributes at most register-extension growth `2 log₂ |Q|`, and
Bob's local operations and discarding his trash cannot increase it.  Tracking
states are related to the protocol's `outputMarginalRA` by the tensor-factor
swap compatibility and simultaneous relabeling invariance of purified
distance and max-information.

Orientation correction.  The source theorem states the bound with
`I_max^ε(A' : R)`.  Max-information is asymmetric in its two arguments: for
the classical state with nonzero probabilities
`p(0,0) = p(0,1) = p(1,1) = p(1,2) = 1/4`, one has
`I_max(A : B) = log₂(3/2)` whereas `I_max(B : A) = 1`, so no universal bridge
relates the two orientations.  The second-register extension inequality
used by the source proof extends the reference argument, yielding the bound
in the `R : A'` orientation; the corresponding first-register extension for
Bob's full register `Q × E_B` fails in general (for the classical state on
`(X × Y) × R` with nonzero probabilities on `(X, Y, R)` where `X = 1_{Y=R}`
and `Y`, `R` are uniform on five outcomes, the `Y R` marginal is a product
state but `I_max(XY : R) ≥ log₂ 5 > 2 log₂ |X|`).  The endpoint proved here is
therefore the `R : A'` target-marginal inequality; the `A' : R` orientation
is not asserted.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

noncomputable section

universe u v w x y z m n o p

/-! ## Non-smooth register extension for subnormalized states -/

section SubnormalizedRegisterExtension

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

/-- Relabeling a subnormalized state along an equivalence and back is the state. -/
theorem SubnormalizedState.reindex_symm_reindex' {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : SubnormalizedState β) (e : α ≃ β) :
    (ρ.reindex e.symm).reindex e = ρ := by
  apply SubnormalizedState.ext
  simp [SubnormalizedState.reindex_matrix]

/-- Non-smooth register-extension bound for arbitrary subnormalized states:
`I_max(A : BC) ≤ I_max(A : B) + 2 log₂ dim C`.
This is the candidate-level half of `Registers.lean`, exposed here for
subnormalized states without smoothing. -/
theorem SubnormalizedState.maxInformationE_registerExtension_le
    (ρ : SubnormalizedState (Prod a (Prod b c)))
    [Nonempty b] [Nonempty c] :
    ρ.maxInformationE ≤
      (ρ.reindex (Equiv.prodAssoc a b c).symm).marginalA.maxInformationE +
        ((2 * QIT.log2 (Fintype.card c : ℝ) : ℝ) : EReal) := by
  classical
  let e : Prod (Prod a b) c ≃ Prod a (Prod b c) := Equiv.prodAssoc a b c
  let ρ0 : SubnormalizedState (Prod (Prod a b) c) := ρ.reindex e.symm
  let K : ℝ := 2 * QIT.log2 (Fintype.card c : ℝ)
  change ρ.maxInformationE ≤ ρ0.marginalA.maxInformationE + (K : EReal)
  have hval : ρ0.marginalA.maxInformationValueSet.Nonempty :=
    SubnormalizedState.maxInformationValueSet_nonempty ρ0.marginalA
  refine le_sInf_add_coe_of_forall hval ρ.maxInformationE K ?_
  rintro x ⟨σB, rfl⟩
  change ρ.maxInformationE ≤
    (ρ0.marginalA).maxInformationCandidateE σB + (K : EReal)
  have hρeq : ρ0.reindex e = ρ :=
    SubnormalizedState.reindex_symm_reindex' ρ e
  have hstep : ρ.maxInformationE ≤
      (ρ0.reindex e).maxInformationCandidateE
        (σB.prod (State.maximallyMixed c)) := by
    rw [hρeq]
    exact (ρ0.reindex e).maxInformationE_le_candidate _
  refine hstep.trans ?_
  change (ρ0.reindex e).maxInformationCandidateE
      (σB.prod (State.maximallyMixed c)) ≤
    sInf (ρ0.marginalA.maxRelativeEntropyValueSet
      (ρ0.marginalA.marginalA.prod σB.toSubnormalized).matrix) + (K : EReal)
  -- Compare the two infima candidate-wise.
  have hscaleSet : (ρ0.marginalA.maxRelativeEntropyValueSet
      (ρ0.marginalA.marginalA.prod σB.toSubnormalized).matrix).Nonempty := by
    refine ⟨if ρ0.marginalA.maxRelativeEntropyFeasible
      (ρ0.marginalA.marginalA.prod σB.toSubnormalized).matrix 0 then (0 : EReal) else ⊤,
      ⟨0, rfl⟩⟩
  refine le_sInf_add_coe_of_forall hscaleSet _ K ?_
  rintro z ⟨lam, rfl⟩
  dsimp only
  by_cases hfeas : ρ0.marginalA.maxRelativeEntropyFeasible
      (ρ0.marginalA.marginalA.prod σB.toSubnormalized).matrix lam
  · rw [ite_eq_left hfeas]
    have hcand := maxInformationCandidateE_reindex_le_add_two_log2_card
      ρ0.marginalA ρ0 rfl σB lam hfeas
    simpa only [K, e, EReal.coe_add] using hcand
  · rw [ite_eq_right hfeas]
    simp

end SubnormalizedRegisterExtension

/-! ## Product states have nonpositive max-information -/

section ProductBound

variable {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b]

/-- A subnormalized state on the first factor tensored with a normalized state
on the second factor has max-information at most zero: the normalized factor
itself is an exact scale-one candidate. -/
theorem maxInformationE_prod_state_le_zero
    (ρ : SubnormalizedState a) (σ : State b) [Nonempty b] :
    (ρ.prod σ.toSubnormalized).maxInformationE ≤ (0 : EReal) := by
  refine (SubnormalizedState.maxInformationE_le_candidate
    (ρ.prod σ.toSubnormalized) σ).trans ?_
  refine SubnormalizedState.maxRelativeEntropyE_le_candidate _ _ 0 ?_
  change (ρ.prod σ.toSubnormalized).matrix ≤
    (Real.rpow 2 (0 : ℝ) : ℂ) •
      ((ρ.prod σ.toSubnormalized).marginalA.prod σ.toSubnormalized).matrix
  have hmarg : (ρ.prod σ.toSubnormalized).marginalA = ρ := by
    apply SubnormalizedState.ext
    show partialTraceB (a := a) (b := b) (ρ.prod σ.toSubnormalized).matrix = ρ.matrix
    rw [SubnormalizedState.partialTraceB_prod]
    have htr : σ.toSubnormalized.matrix.trace = (1 : ℂ) := σ.trace_eq_one
    rw [htr]
    exact matrixScale_one ρ.matrix
  rw [hmarg]
  rw [show Real.rpow 2 (0 : ℝ) = (1 : ℝ) from Real.rpow_zero 2]
  simp only [Complex.ofReal_one, one_smul]
  exact le_refl _

end ProductBound

/-! ## Reindexing and channel compatibility -/

section ChannelReindexCompat

variable {A : Type u} {B : Type v} {C : Type w} {D : Type x}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- Channel equality follows from equality of the underlying matrix maps. -/
theorem Channel.ext_map {Φ Ψ : Channel A B} (h : Φ.map = Ψ.map) : Φ = Ψ := by
  cases Φ with
  | mk m cp tp mp =>
    cases Ψ with
    | mk m' cp' tp' mp' =>
      cases h
      rfl

/-- Entry-level compatibility of swapping tensor factors with a product of
matrix maps. -/
theorem kron_prodComm_apply
    (X : CMatrix (Prod A B)) (Φ : Channel A C) (Ψ : Channel B D)
    (d : D) (c : C) (d' : D) (c' : C) :
    ((Channel.reindex (Equiv.prodComm C D)).map
        ((Φ.prod Ψ).map X)) (d, c) (d', c') =
      ((Ψ.prod Φ).map
        ((Channel.reindex (Equiv.prodComm A B)).map X)) (d, c) (d', c') := by
  simp only [Channel.prod, MatrixMap.kron,
    Channel.reindex_map_submatrix, Matrix.submatrix_apply]
  change (∑ j : B, ∑ j' : B, ∑ i : A, ∑ i' : A,
      X (i, j) (i', j') *
        Φ.map (Matrix.single i i' (1 : ℂ)) c c' *
        Ψ.map (Matrix.single j j' (1 : ℂ)) d d') =
    (∑ j : A, ∑ j' : A, ∑ i : B, ∑ i' : B,
      X (j, i) (j', i') *
        Ψ.map (Matrix.single i i' (1 : ℂ)) d d' *
        Φ.map (Matrix.single j j' (1 : ℂ)) c c')
  let g : A → B → A → B → ℂ := fun a b a' b' =>
    X (a, b) (a', b') *
      Φ.map (Matrix.single a a' (1 : ℂ)) c c' *
      Ψ.map (Matrix.single b b' (1 : ℂ)) d d'
  have hL : (∑ j : B, ∑ j' : B, ∑ i : A, ∑ i' : A,
      X (i, j) (i', j') *
        Φ.map (Matrix.single i i' (1 : ℂ)) c c' *
        Ψ.map (Matrix.single j j' (1 : ℂ)) d d') =
      ∑ j : B, ∑ j' : B, ∑ i : A, ∑ i' : A, g i j i' j' := by rfl
  have hR : (∑ j : A, ∑ j' : A, ∑ i : B, ∑ i' : B,
      X (j, i) (j', i') *
        Ψ.map (Matrix.single i i' (1 : ℂ)) d d' *
        Φ.map (Matrix.single j j' (1 : ℂ)) c c') =
      ∑ a : A, ∑ a' : A, ∑ b : B, ∑ b' : B, g a b a' b' := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    dsimp only [g]
    ring
  rw [hL, hR]
  calc
    (∑ j : B, ∑ j' : B, ∑ i : A, ∑ i' : A, g i j i' j')
        = ∑ j : B, ∑ i : A, ∑ j' : B, ∑ i' : A, g i j i' j' := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ i : A, ∑ j : B, ∑ j' : B, ∑ i' : A, g i j i' j' := by
          rw [Finset.sum_comm]
    _ = ∑ i : A, ∑ i' : A, ∑ j : B, ∑ j' : B, g i j i' j' := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc
            (∑ j : B, ∑ j' : B, ∑ i' : A, g i j i' j')
                = ∑ j : B, ∑ i' : A, ∑ j' : B, g i j i' j' := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_comm]
            _ = ∑ i' : A, ∑ j : B, ∑ j' : B, g i j i' j' := by
                  rw [Finset.sum_comm]

/-- Swapping the two factors turns a product channel into the swapped product
channel, both on states and on channels. -/
theorem applyChannel_prod_reindex_prodComm
    (ρ : SubnormalizedState (Prod A B)) (Φ : Channel A C) (Ψ : Channel B D) :
    (ρ.applyChannel (Φ.prod Ψ)).reindex (Equiv.prodComm C D) =
      (ρ.reindex (Equiv.prodComm A B)).applyChannel (Ψ.prod Φ) := by
  have hL : ((ρ.applyChannel (Φ.prod Ψ)).reindex (Equiv.prodComm C D)).matrix =
      (Channel.reindex (Equiv.prodComm C D)).map ((Φ.prod Ψ).map ρ.matrix) := by
    rw [SubnormalizedState.reindex_matrix, Channel.reindex_map_submatrix,
      SubnormalizedState.applyChannel_matrix]
  have hR : ((ρ.reindex (Equiv.prodComm A B)).applyChannel (Ψ.prod Φ)).matrix =
      (Ψ.prod Φ).map ((Channel.reindex (Equiv.prodComm A B)).map ρ.matrix) := by
    rw [SubnormalizedState.applyChannel_matrix, SubnormalizedState.reindex_matrix,
      Channel.reindex_map_submatrix]
  apply SubnormalizedState.ext
  rw [hL, hR]
  ext ⟨d, c⟩ ⟨d', c'⟩
  exact kron_prodComm_apply ρ.matrix Φ Ψ d c d' c'

/-- Channel form of the preceding swap compatibility. -/
theorem Channel.prod_reindex_prodComm (Φ : Channel A C) (Ψ : Channel B D) :
    (Channel.reindex (Equiv.prodComm C D)).comp (Φ.prod Ψ) =
      (Ψ.prod Φ).comp (Channel.reindex (Equiv.prodComm A B)) := by
  apply Channel.ext_map
  ext X ⟨d, c⟩ ⟨d', c'⟩
  exact kron_prodComm_apply X Φ Ψ d c d' c'

/-- A channel acting on the second factor composes componentwise while the
first factor is carried by the identity channel. -/
theorem Channel.id_prod_comp {A : Type u} {B : Type v} {C : Type w} {D : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (Φ : Channel B C) (Ψ : Channel C D) :
    ((Channel.idChannel A).prod Ψ).comp ((Channel.idChannel A).prod Φ) =
      (Channel.idChannel A).prod (Ψ.comp Φ) := by
  rw [Channel.mk.injEq]
  ext X i j
  have hid : ((Channel.idChannel A).map.comp (Channel.idChannel A).map) =
      (Channel.idChannel A).map := by
    ext Y i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  simp only [Channel.comp, Channel.prod, LinearMap.comp_apply,
    MatrixMap.kron_comp_apply_general, hid]

/-- Tracing the last factor from the swapped-association layout equals tracing
that factor from the second factor directly. -/
theorem SubnormalizedState.marginalA_reindex_prodComm_assoc
    {A : Type u} {B : Type v} {C : Type w}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (σ : SubnormalizedState (Prod A (Prod B C))) :
    ((σ.reindex (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm B C))).reindex
      (Equiv.prodAssoc A C B).symm).marginalA =
    σ.applyChannel ((Channel.idChannel A).prod (Channel.traceOutLeft B C)) := by
  apply SubnormalizedState.ext
  ext ⟨a, b⟩ ⟨a', b'⟩
  have hL :
      (((σ.reindex (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm B C))).reindex
        (Equiv.prodAssoc A C B).symm).marginalA.matrix) (a, b) (a', b') =
        ∑ j : B, σ.matrix (a, (j, b)) (a', (j, b')) := by
    rw [SubnormalizedState.marginalA_matrix]
    change (∑ j : B,
      (((σ.reindex (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm B C))).reindex
        (Equiv.prodAssoc A C B).symm).matrix) ((a, b), j) ((a', b'), j)) = _
    rw [SubnormalizedState.reindex_matrix, SubnormalizedState.reindex_matrix]
    simp only [Matrix.submatrix_apply]
    have hsym : ∀ (a0 : A) (b0 : C) (j : B),
        (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm B C)).symm
          ((Equiv.prodAssoc A C B).symm.symm ((a0, b0), j)) =
          (a0, (j, b0)) := by
      intro a0 b0 j
      rfl
    simp_rw [hsym]
  have hR :
      (σ.applyChannel ((Channel.idChannel A).prod (Channel.traceOutLeft B C))).matrix
        (a, b) (a', b') =
        ∑ j : B, σ.matrix (a, (j, b)) (a', (j, b')) := by
    rw [SubnormalizedState.applyChannel_matrix]
    change (MatrixMap.kron (Channel.idChannel A).map
      (Channel.traceOutLeft B C).map) σ.matrix (a, b) (a', b') = _
    rw [MatrixMap.kron_idChannel_left_apply_slice]
    change QIT.partialTraceA (a := B) (b := C)
      (fun j j' => σ.matrix (a, j) (a', j')) b b' = _
    rfl
  exact hL.trans hR.symm

/-- Relabeling the second factor of a state is applying the corresponding
product channel on that factor. -/
theorem applyChannel_id_prod_reindex_eq_reindex
    {A : Type u} {B : Type v} {C : Type w}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : SubnormalizedState (Prod A B)) (e : B ≃ C) :
    ρ.applyChannel ((Channel.idChannel A).prod (Channel.reindex e)) =
      ρ.reindex (Equiv.prodCongr (Equiv.refl A) e) := by
  apply SubnormalizedState.ext
  ext ⟨a, c⟩ ⟨a', c'⟩
  rw [SubnormalizedState.applyChannel_matrix]
  change (MatrixMap.kron (Channel.idChannel A).map (Channel.reindex e).map)
    ρ.matrix (a, c) (a', c') = _
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  change (Channel.reindex e).map (fun j j' => ρ.matrix (a, j) (a', j')) c c' =
    (ρ.reindex (Equiv.prodCongr (Equiv.refl A) e)).matrix (a, c) (a', c')
  have hsub := congrFun (congrFun (Channel.reindex_map_submatrix e
    (fun j j' => ρ.matrix (a, j) (a', j'))) c) c'
  rw [hsub, SubnormalizedState.reindex_matrix]
  rfl

/-- Relabeling the second factor preserves max-information. -/
theorem maxInformationE_reindex_second_eq
    {A : Type u} {B : Type v} {C : Type w}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : SubnormalizedState (Prod A B)) (e : B ≃ C) [Nonempty B] [Nonempty C] :
    (ρ.reindex (Equiv.prodCongr (Equiv.refl A) e)).maxInformationE =
      ρ.maxInformationE := by
  have h1 : (ρ.reindex (Equiv.prodCongr (Equiv.refl A) e)).maxInformationE ≤
      ρ.maxInformationE := by
    rw [← applyChannel_id_prod_reindex_eq_reindex ρ e]
    exact SubnormalizedState.maxInformationE_applyChannel_id_prod_le ρ (Channel.reindex e)
  have hback : (ρ.reindex (Equiv.prodCongr (Equiv.refl A) e)).reindex
      (Equiv.prodCongr (Equiv.refl A) e.symm) = ρ := by
    apply SubnormalizedState.ext
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [SubnormalizedState.reindex_matrix, Equiv.prodCongr, Equiv.refl, Matrix.submatrix_apply]
  have h2 : ρ.maxInformationE ≤
      (ρ.reindex (Equiv.prodCongr (Equiv.refl A) e)).maxInformationE := by
    have hstep := SubnormalizedState.maxInformationE_applyChannel_id_prod_le
      (ρ.reindex (Equiv.prodCongr (Equiv.refl A) e)) (Channel.reindex e.symm)
    rw [applyChannel_id_prod_reindex_eq_reindex, hback] at hstep
    exact hstep
  exact le_antisymm h1 h2

/-- Relabeling a state is the action of the relabeling channel. -/
theorem SubnormalizedState.reindex_eq_applyTrace' {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : SubnormalizedState α) (e : α ≃ β) :
    ρ.reindex e = ρ.applyTraceNonincreasingCP (Channel.reindex e).map
      (Channel.reindex e).traceNonincreasingCP_map := by
  apply SubnormalizedState.ext
  rw [SubnormalizedState.reindex_matrix, SubnormalizedState.applyTraceNonincreasingCP_matrix,
    Channel.reindex_map_submatrix]

/-- Relabeling twice along an equivalence and its inverse returns the state. -/
theorem SubnormalizedState.reindex_reindex_symm'' {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : SubnormalizedState α) (e : α ≃ β) :
    (ρ.reindex e).reindex e.symm = ρ := by
  apply SubnormalizedState.ext
  simp [SubnormalizedState.reindex_matrix]

/-- Purified distance is invariant under simultaneous relabeling. -/
theorem SubnormalizedState.purifiedDistance_reindex_eq {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ σ : SubnormalizedState α) (e : α ≃ β) :
    (ρ.reindex e).purifiedDistance (σ.reindex e) = ρ.purifiedDistance σ := by
  apply le_antisymm
  · have h := SubnormalizedState.purifiedDistance_mono_traceNonincreasingCP ρ σ
      (Channel.reindex e).map (Channel.reindex e).traceNonincreasingCP_map
    rwa [← SubnormalizedState.reindex_eq_applyTrace',
      ← SubnormalizedState.reindex_eq_applyTrace'] at h
  · have h := SubnormalizedState.purifiedDistance_mono_traceNonincreasingCP
      (ρ.reindex e) (σ.reindex e) (Channel.reindex e.symm).map
      (Channel.reindex e.symm).traceNonincreasingCP_map
    rwa [← SubnormalizedState.reindex_eq_applyTrace',
      ← SubnormalizedState.reindex_eq_applyTrace',
      SubnormalizedState.reindex_reindex_symm'',
      SubnormalizedState.reindex_reindex_symm''] at h

end ChannelReindexCompat

/-! ## Circuit decomposition and tracking states -/

section ProtocolCircuit

variable {a : Type u} {ap : Type v} {r : Type w} {q : Type x}
variable {tA : Type y} {tB : Type z} {ea : Type m} {eb : Type n}
variable {pa : Type o} {pb : Type p}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype ap] [DecidableEq ap]
variable [Fintype r] [DecidableEq r] [Fintype q] [DecidableEq q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable {ψ : PureVector (Prod (Prod a ap) r)} {weight : ℝ}
variable (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight)

/-- Alice's local channel with Bob's half of the resource attached and the
outputs regrouped into Bob's input `q × eb` and Alice's kept register `a × tA`. -/
def StateSplittingProtocol.aliceStep
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    Channel (Prod (Prod (Prod a ap) ea) eb) (Prod (Prod q eb) (Prod a tA)) :=
  (Channel.reindex (stateSplittingBobRegroupEquiv a q tA eb)).comp
    (P.aliceOperation.prod (Channel.idChannel eb))

/-- Alice's local operation followed by discarding her kept register and her
trash, leaving only the transmitted message register `q`. -/
def StateSplittingProtocol.aliceMessageChannel
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    Channel (Prod (Prod a ap) ea) q :=
  (Channel.traceOutLeft a q).comp
    ((Channel.traceOutRight (Prod a q) tA).comp P.aliceOperation)

/-- Bob's local channel with Alice's kept register as spectator. -/
def StateSplittingProtocol.bobStep
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    Channel (Prod (Prod q eb) (Prod a tA)) (Prod (Prod ap tB) (Prod a tA)) :=
  P.bobOperation.prod (Channel.idChannel (Prod a tA))

/-- Relabeling to the final layout with both trash systems grouped on the left. -/
def StateSplittingProtocol.finalReindexChannel
    (ap : Type v) (tB : Type z) (a : Type u) (tA : Type y)
    [Fintype ap] [DecidableEq ap] [Fintype tB] [DecidableEq tB]
    [Fintype a] [DecidableEq a] [Fintype tA] [DecidableEq tA] :
    Channel (Prod (Prod ap tB) (Prod a tA)) (Prod (Prod tB tA) (Prod a ap)) :=
  Channel.reindex (stateSplittingFinalEquiv ap tB a tA)

/-- The realization map decomposed into its channel form. -/
def StateSplittingProtocol.realizationStep
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    Channel (Prod (Prod (Prod a ap) ea) eb) (Prod a ap) :=
  ((Channel.traceOutLeft (Prod tB tA) (Prod a ap)).comp
    ((StateSplittingProtocol.finalReindexChannel ap tB a tA).comp
      (P.bobStep.comp P.aliceStep)))

/-- The tracking channel obtained by first tracing out Alice's kept register,
then applying Bob's operation and tracing out Bob's trash. -/
def StateSplittingProtocol.trackingChannel
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    Channel (Prod (Prod (Prod a ap) ea) eb) ap :=
  (Channel.traceOutRight ap tB).comp
    (P.bobOperation.comp
      ((Channel.traceOutRight (Prod q eb) (Prod a tA)).comp P.aliceStep))

/-- Any valid state-splitting protocol has a nonempty transmitted register:
the trace-preserving Alice channel has a nonempty domain and its codomain
contains `q`. -/
theorem StateSplittingProtocol.nonempty_q
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    Nonempty q := by
  classical
  have hsrc : Nonempty (Prod (Prod a ap) r) := ψ.state.nonempty
  have hap : Nonempty ap := ⟨(Classical.choice hsrc).1.2⟩
  have heaeb : Nonempty (Prod ea eb) := P.resource.resourceState.nonempty
  have hea : Nonempty ea := ⟨(Classical.choice heaeb).1⟩
  by_contra hq
  have : IsEmpty q := not_nonempty_iff.mp hq
  have : IsEmpty (Prod (Prod a q) tA) := inferInstance
  let X : CMatrix (Prod (Prod a ap) ea) := 1
  have htr := P.aliceOperation.tracePreserving X
  have hcod : (P.aliceOperation.map X).trace = 0 := by
    simp [Matrix.trace]
  have hdom : X.trace ≠ 0 := by
    have hcard : Fintype.card (Prod (Prod a ap) ea) ≠ 0 :=
      Nat.ne_of_gt Fintype.card_pos
    have hcardC : (Fintype.card (Prod (Prod a ap) ea) : ℂ) ≠ 0 := by
      exact_mod_cast hcard
    have hX : X.trace = (Fintype.card (Prod (Prod a ap) ea) : ℂ) := by
      simp [X, Matrix.trace]
    rw [hX]
    exact hcardC
  rw [hcod] at htr
  exact hdom htr.symm

/-- Any valid state-splitting protocol has a nonempty Bob trash register:
the trace-preserving Bob channel has a nonempty domain and its codomain
contains `tB`. -/
theorem StateSplittingProtocol.nonempty_tB
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    Nonempty tB := by
  classical
  have hsrc : Nonempty (Prod (Prod a ap) r) := ψ.state.nonempty
  have heaeb : Nonempty (Prod ea eb) := P.resource.resourceState.nonempty
  have heb : Nonempty eb := ⟨(Classical.choice heaeb).2⟩
  have hq : Nonempty q := P.nonempty_q
  have hdomNE : Nonempty (Prod q eb) := inferInstance
  by_contra htB
  have : IsEmpty tB := not_nonempty_iff.mp htB
  have : IsEmpty (Prod ap tB) := inferInstance
  let X : CMatrix (Prod q eb) := 1
  have htr := P.bobOperation.tracePreserving X
  have hcod : (P.bobOperation.map X).trace = 0 := by
    simp [Matrix.trace]
  have hdom : X.trace ≠ 0 := by
    have hcard : Fintype.card (Prod q eb) ≠ 0 :=
      Nat.ne_of_gt Fintype.card_pos
    have hcardC : (Fintype.card (Prod q eb) : ℂ) ≠ 0 := by
      exact_mod_cast hcard
    have hX : X.trace = (Fintype.card (Prod q eb) : ℂ) := by
      simp [X, Matrix.trace]
    rw [hX]
    exact hcardC
  rw [hcod] at htr
  exact hdom htr.symm

/-- The decomposed realization channel is the protocol's realization channel. -/
theorem StateSplittingProtocol.realizationStep_eq_realization
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    P.realizationStep = P.realization := by
  apply Channel.ext_map
  ext M
  rw [P.realization_map]
  simp only [StateSplittingProtocol.realizationStep,
    StateSplittingProtocol.finalReindexChannel,
    StateSplittingProtocol.bobStep, StateSplittingProtocol.aliceStep,
    Channel.comp, LinearMap.comp_apply, Channel.prod, Channel.traceOutLeft_map]

/-- The initial state with the reference moved to the first factor. -/
def StateSplittingProtocol.orientedInitial
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    SubnormalizedState (Prod r (Prod (Prod (Prod a ap) ea) eb)) :=
  P.initialState.reindex
    (Equiv.prodComm (Prod (Prod (Prod a ap) ea) eb) r)

/-- Oriented state after Alice's local operation and transmission of `q`,
before tracing Alice's kept system. -/
def StateSplittingProtocol.orientedAfterAlice
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    SubnormalizedState (Prod r (Prod (Prod q eb) (Prod a tA))) :=
  P.orientedInitial.applyChannel ((Channel.idChannel r).prod P.aliceStep)

/-- Oriented state on the reference and Bob's received register `q × eb`. -/
def StateSplittingProtocol.orientedBobInput
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    SubnormalizedState (Prod r (Prod q eb)) :=
  P.orientedAfterAlice.applyChannel
    ((Channel.idChannel r).prod (Channel.traceOutRight (Prod q eb) (Prod a tA)))

/-- Oriented state after Bob's local operation. -/
def StateSplittingProtocol.orientedAfterBob
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    SubnormalizedState (Prod r (Prod ap tB)) :=
  P.orientedBobInput.applyChannel ((Channel.idChannel r).prod P.bobOperation)

/-- Final oriented output on the reference and `A'`, after tracing Bob's trash. -/
def StateSplittingProtocol.orientedOutput
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    SubnormalizedState (Prod r ap) :=
  P.orientedAfterBob.applyChannel
    ((Channel.idChannel r).prod (Channel.traceOutRight ap tB))

/-- The tracking channel is relabeling of the realization followed by tracing
out Alice's kept system. -/
theorem StateSplittingProtocol.trackingChannel_eq
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    P.trackingChannel =
      (Channel.traceOutLeft a ap).comp P.realizationStep := by
  apply Channel.ext_map
  ext M i j
  simp only [StateSplittingProtocol.trackingChannel, StateSplittingProtocol.realizationStep,
    StateSplittingProtocol.finalReindexChannel, StateSplittingProtocol.bobStep,
    StateSplittingProtocol.aliceStep,
    Channel.comp, LinearMap.comp_apply, Channel.prod, Channel.traceOutLeft_map,
    Channel.traceOutRight, MatrixMap.partialTraceB]
  let S : CMatrix (Prod (Prod q eb) (Prod a tA)) :=
    (Channel.reindex (stateSplittingBobRegroupEquiv a q tA eb)).map
      ((P.aliceOperation.map.kron (Channel.idChannel eb).map) M)
  let T : CMatrix (Prod (Prod ap tB) (Prod a tA)) :=
    (P.bobOperation.map.kron (Channel.idChannel (Prod a tA)).map) S
  let sliceS : Prod a tA → CMatrix (Prod q eb) :=
    fun z x x' => S (x, z) (x', z)
  change QIT.partialTraceB (a := ap) (b := tB)
      (P.bobOperation.map
        (QIT.partialTraceB (a := Prod q eb) (b := Prod a tA) S)) i j =
    QIT.partialTraceA (a := a) (b := ap)
      (QIT.partialTraceA (a := Prod tB tA) (b := Prod a ap)
        ((Channel.reindex (stateSplittingFinalEquiv ap tB a tA)).map T)) i j
  have hinner : QIT.partialTraceB (a := Prod q eb) (b := Prod a tA) S =
      ∑ z : Prod a tA, sliceS z := by
    ext x x'
    show ∑ j : Prod a tA, S (x, j) (x', j) =
      (∑ z : Prod a tA, sliceS z) x x'
    rw [Matrix.sum_apply x x' Finset.univ sliceS]
  have hmap_sum : P.bobOperation.map (∑ z : Prod a tA, sliceS z) =
      ∑ z : Prod a tA, P.bobOperation.map (sliceS z) := by
    exact map_sum (P.bobOperation.map) sliceS Finset.univ
  have hL : QIT.partialTraceB (a := ap) (b := tB)
      (P.bobOperation.map
        (QIT.partialTraceB (a := Prod q eb) (b := Prod a tA) S)) i j =
      ∑ z : Prod a tA, ∑ tB0 : tB,
        P.bobOperation.map (sliceS z) (i, tB0) (j, tB0) := by
    calc
      QIT.partialTraceB (a := ap) (b := tB)
          (P.bobOperation.map
            (QIT.partialTraceB (a := Prod q eb) (b := Prod a tA) S)) i j
          = ∑ tB0 : tB,
              (P.bobOperation.map
                (QIT.partialTraceB (a := Prod q eb) (b := Prod a tA) S))
                (i, tB0) (j, tB0) := rfl
      _ = ∑ tB0 : tB,
              (P.bobOperation.map (∑ z : Prod a tA, sliceS z))
                (i, tB0) (j, tB0) := by rw [hinner]
      _ = ∑ tB0 : tB,
              (∑ z : Prod a tA, P.bobOperation.map (sliceS z))
                (i, tB0) (j, tB0) := by rw [hmap_sum]
      _ = ∑ tB0 : tB, ∑ z : Prod a tA,
              P.bobOperation.map (sliceS z) (i, tB0) (j, tB0) := by
            refine Finset.sum_congr rfl fun tB0 _ => ?_
            exact Matrix.sum_apply (i, tB0) (j, tB0) Finset.univ
              (fun z => P.bobOperation.map (sliceS z))
      _ = ∑ z : Prod a tA, ∑ tB0 : tB,
              P.bobOperation.map (sliceS z) (i, tB0) (j, tB0) := by
            rw [Finset.sum_comm]
  have hW : ∀ (tB0 : tB) (tA0 : tA) (x0 : a) (i0 j0 : ap),
      ((Channel.reindex (stateSplittingFinalEquiv ap tB a tA)).map T)
        ((tB0, tA0), (x0, i0)) ((tB0, tA0), (x0, j0)) =
      P.bobOperation.map (sliceS (x0, tA0)) (i0, tB0) (j0, tB0) := by
    intro tB0 tA0 x0 i0 j0
    rw [Channel.reindex_map_submatrix]
    change T ((stateSplittingFinalEquiv ap tB a tA).symm ((tB0, tA0), (x0, i0)))
        ((stateSplittingFinalEquiv ap tB a tA).symm ((tB0, tA0), (x0, j0))) = _
    have hsymm : ∀ (i1 : ap),
        (stateSplittingFinalEquiv ap tB a tA).symm ((tB0, tA0), (x0, i1)) =
          ((i1, tB0), (x0, tA0)) := by
      intro i1
      rfl
    rw [hsymm i0, hsymm j0]
    exact MatrixMap.kron_idChannel_apply_slice P.bobOperation.map S
      ((i0, tB0), (x0, tA0)) ((j0, tB0), (x0, tA0))
  have hR : QIT.partialTraceA (a := a) (b := ap)
      (QIT.partialTraceA (a := Prod tB tA) (b := Prod a ap)
        ((Channel.reindex (stateSplittingFinalEquiv ap tB a tA)).map T)) i j =
      ∑ z : Prod a tA, ∑ tB0 : tB,
        P.bobOperation.map (sliceS z) (i, tB0) (j, tB0) := by
    calc
      QIT.partialTraceA (a := a) (b := ap)
          (QIT.partialTraceA (a := Prod tB tA) (b := Prod a ap)
            ((Channel.reindex (stateSplittingFinalEquiv ap tB a tA)).map T)) i j
          = ∑ x0 : a,
              QIT.partialTraceA (a := Prod tB tA) (b := Prod a ap)
                ((Channel.reindex (stateSplittingFinalEquiv ap tB a tA)).map T)
                (x0, i) (x0, j) := rfl
      _ = ∑ x0 : a, ∑ tB0 : tB, ∑ tA0 : tA,
              P.bobOperation.map (sliceS (x0, tA0)) (i, tB0) (j, tB0) := by
            refine Finset.sum_congr rfl fun x0 _ => ?_
            rw [QIT.partialTraceA]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun tB0 _ => ?_
            refine Finset.sum_congr rfl fun tA0 _ => ?_
            exact hW tB0 tA0 x0 i j
      _ = ∑ x0 : a, ∑ tA0 : tA, ∑ tB0 : tB,
              P.bobOperation.map (sliceS (x0, tA0)) (i, tB0) (j, tB0) := by
            refine Finset.sum_congr rfl fun x0 _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ z : Prod a tA, ∑ tB0 : tB,
              P.bobOperation.map (sliceS z) (i, tB0) (j, tB0) := by
            rw [Fintype.sum_prod_type]
  rw [hL, hR]

/-- Tracing Alice's kept register from her circuit step is the product of the
message-only channel with Bob's idle resource half. -/
theorem StateSplittingProtocol.aliceMessageStep_eq
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    (Channel.traceOutRight (Prod q eb) (Prod a tA)).comp P.aliceStep =
      P.aliceMessageChannel.prod (Channel.idChannel eb) := by
  apply Channel.ext_map
  ext M i j
  simp only [StateSplittingProtocol.aliceStep,
    StateSplittingProtocol.aliceMessageChannel,
    Channel.comp, LinearMap.comp_apply, Channel.prod,
    Channel.traceOutRight, MatrixMap.partialTraceB]
  rcases i with ⟨q0, eb0⟩
  rcases j with ⟨q1, eb1⟩
  let N : CMatrix (Prod (Prod a ap) ea) := fun x x' => M (x, eb0) (x', eb1)
  change QIT.partialTraceB (a := Prod q eb) (b := Prod a tA)
      ((Channel.reindex (stateSplittingBobRegroupEquiv a q tA eb)).map
        ((P.aliceOperation.map.kron (Channel.idChannel eb).map) M))
      (q0, eb0) (q1, eb1) =
    (MatrixMap.kron
        ((Channel.traceOutLeft a q).map ∘ₗ
          (MatrixMap.partialTraceB (a := Prod a q) (b := tA)) ∘ₗ P.aliceOperation.map)
        (Channel.idChannel eb).map) M (q0, eb0) (q1, eb1)
  have hrhs : (MatrixMap.kron
        ((Channel.traceOutLeft a q).map ∘ₗ
          (MatrixMap.partialTraceB (a := Prod a q) (b := tA)) ∘ₗ P.aliceOperation.map)
        (Channel.idChannel eb).map) M (q0, eb0) (q1, eb1) =
      QIT.partialTraceA (a := a) (b := q)
        (QIT.partialTraceB (a := Prod a q) (b := tA)
          (P.aliceOperation.map N)) q0 q1 := by
    rw [MatrixMap.kron_idChannel_apply_slice]
    rfl
  have hlhs : QIT.partialTraceB (a := Prod q eb) (b := Prod a tA)
      ((Channel.reindex (stateSplittingBobRegroupEquiv a q tA eb)).map
        ((P.aliceOperation.map.kron (Channel.idChannel eb).map) M))
      (q0, eb0) (q1, eb1) =
      ∑ z : Prod a tA,
        P.aliceOperation.map N ((z.1, q0), z.2) ((z.1, q1), z.2) := by
    rw [QIT.partialTraceB]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Channel.reindex_map_submatrix]
    change ((P.aliceOperation.map.kron (Channel.idChannel eb).map) M)
      ((stateSplittingBobRegroupEquiv a q tA eb).symm ((q0, eb0), z))
      ((stateSplittingBobRegroupEquiv a q tA eb).symm ((q1, eb1), z)) = _
    have hsymm : ∀ (q2 : q) (eb2 : eb),
        (stateSplittingBobRegroupEquiv a q tA eb).symm ((q2, eb2), z) =
          (((z.1, q2), z.2), eb2) := by
      intro q2 eb2
      rcases z with ⟨a0, tA0⟩
      rfl
    rw [hsymm q0 eb0, hsymm q1 eb1]
    exact MatrixMap.kron_idChannel_apply_slice P.aliceOperation.map M
      (((z.1, q0), z.2), eb0) (((z.1, q1), z.2), eb1)
  have hrhs_sum : QIT.partialTraceA (a := a) (b := q)
        (QIT.partialTraceB (a := Prod a q) (b := tA)
          (P.aliceOperation.map N)) q0 q1 =
      ∑ z : Prod a tA,
        P.aliceOperation.map N ((z.1, q0), z.2) ((z.1, q1), z.2) := by
    rw [QIT.partialTraceA]
    simp only [QIT.partialTraceB]
    rw [Fintype.sum_prod_type]
  rw [hrhs, hlhs, hrhs_sum]

/-- The oriented Bob-input state is obtained by applying Alice's message-only
channel on her registers with Bob's resource half idle. -/
theorem StateSplittingProtocol.orientedBobInput_eq_message
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    P.orientedBobInput = P.orientedInitial.applyChannel
      ((Channel.idChannel r).prod
        (P.aliceMessageChannel.prod (Channel.idChannel eb))) := by
  have hstep : P.orientedBobInput = P.orientedInitial.applyChannel
      (((Channel.idChannel r).prod (Channel.traceOutRight (Prod q eb) (Prod a tA))).comp
        ((Channel.idChannel r).prod P.aliceStep)) := by
    simp only [StateSplittingProtocol.orientedBobInput,
      StateSplittingProtocol.orientedAfterAlice, SubnormalizedState.applyChannel_comp]
  rw [hstep, Channel.id_prod_comp, P.aliceMessageStep_eq]

/-- Tracing out the message from the message-only channel with Bob's idle
resource half recovers the channel that traces out all of Alice's input. -/
theorem StateSplittingProtocol.messageTraceOut_eq
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    (Channel.traceOutLeft q eb).comp
        (P.aliceMessageChannel.prod (Channel.idChannel eb)) =
      Channel.traceOutLeft (Prod (Prod a ap) ea) eb := by
  apply Channel.ext_map
  ext M eb0 eb1
  change QIT.partialTraceA (a := q) (b := eb)
      ((MatrixMap.kron P.aliceMessageChannel.map
        (Channel.idChannel eb).map) M) eb0 eb1 =
    QIT.partialTraceA (a := Prod (Prod a ap) ea) (b := eb) M eb0 eb1
  rw [QIT.partialTraceA]
  have hterm : ∀ q0 : q,
      ((MatrixMap.kron P.aliceMessageChannel.map
        (Channel.idChannel eb).map) M) (q0, eb0) (q0, eb1) =
        P.aliceMessageChannel.map
          (fun x x' => M (x, eb0) (x', eb1)) q0 q0 := by
    intro q0
    exact MatrixMap.kron_idChannel_apply_slice P.aliceMessageChannel.map M
      (q0, eb0) (q0, eb1)
  simp_rw [hterm]
  change (P.aliceMessageChannel.map
      (fun x x' => M (x, eb0) (x', eb1))).trace =
    QIT.partialTraceA (a := Prod (Prod a ap) ea) (b := eb) M eb0 eb1
  exact P.aliceMessageChannel.tracePreserving
    (fun x x' => M (x, eb0) (x', eb1))

/-- Tracing out all of Alice's input registers from the initial state yields
Bob's resource marginal tensored with the source reference marginal. -/
theorem StateSplittingProtocol.initialState_trace_eq
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    P.initialState.applyChannel
        ((Channel.traceOutLeft (Prod (Prod a ap) ea) eb).prod
          (Channel.idChannel r)) =
      P.resource.resourceState.marginalB.toSubnormalized.prod P.sourceState.marginalB := by
  apply SubnormalizedState.ext
  ext ⟨eb0, r0⟩ ⟨eb1, r1⟩
  rw [SubnormalizedState.applyChannel_matrix]
  change (MatrixMap.kron (Channel.traceOutLeft (Prod (Prod a ap) ea) eb).map
      (Channel.idChannel r).map) P.initialState.matrix (eb0, r0) (eb1, r1) = _
  rw [MatrixMap.kron_idChannel_apply_slice]
  change (∑ x0 : Prod (Prod a ap) ea,
      P.initialState.matrix ((x0, eb0), r0) ((x0, eb1), r1)) = _
  have hentry : ∀ (mA : Prod (Prod a ap) ea),
      P.initialState.matrix ((mA, eb0), r0) ((mA, eb1), r1) =
        P.sourceState.matrix (mA.1, r0) (mA.1, r1) *
          P.resource.resourceState.matrix (mA.2, eb0) (mA.2, eb1) := by
    intro mA
    have ha1 : (stateSplittingAttachReferenceEquiv a ap ea eb r).symm
        ((mA, eb0), r0) = ((mA.1, r0), (mA.2, eb0)) := by
      rcases mA with ⟨aa, ea0⟩
      rfl
    have ha2 : (stateSplittingAttachReferenceEquiv a ap ea eb r).symm
        ((mA, eb1), r1) = ((mA.1, r1), (mA.2, eb1)) := by
      rcases mA with ⟨aa, ea0⟩
      rfl
    simp only [StateSplittingProtocol.initialState, StateSplittingProtocol.sourceState,
      SubnormalizedState.reindex_matrix, Matrix.submatrix_apply, ha1, ha2,
      SubnormalizedState.prod, State.toSubnormalized_matrix,
      Matrix.kronecker, Matrix.kroneckerMap_apply,
      EmbezzlingResource.resourceState]
  simp_rw [hentry]
  rw [Fintype.sum_prod_type]
  dsimp only [Prod.fst, Prod.snd]
  rw [← Finset.sum_mul_sum]
  change (∑ aa : Prod a ap, P.sourceState.matrix (aa, r0) (aa, r1)) *
      (∑ ea0 : ea, P.resource.resourceState.matrix (ea0, eb0) (ea0, eb1)) =
    (P.resource.resourceState.marginalB.toSubnormalized.prod
      P.sourceState.marginalB).matrix (eb0, r0) (eb1, r1)
  simp [SubnormalizedState.prod, Matrix.kronecker, Matrix.kroneckerMap_apply,
    State.marginalB_matrix, SubnormalizedState.marginalB_matrix, QIT.partialTraceA,
    mul_comm]

/-- Tracing out the message register from Bob's input state recovers the
product of the source reference marginal and Bob's resource marginal. -/
theorem StateSplittingProtocol.orientedBobInput_trace_q
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    P.orientedBobInput.applyChannel
        ((Channel.idChannel r).prod (Channel.traceOutLeft q eb)) =
      P.sourceState.marginalB.prod
        (P.resource.resourceState.marginalB.toSubnormalized) := by
  let M_A := Prod (Prod a ap) ea
  let Minit := Prod M_A eb
  let Msg : Channel Minit (Prod q eb) :=
    P.aliceMessageChannel.prod (Channel.idChannel eb)
  have hreindex :
      (P.resource.resourceState.marginalB.toSubnormalized.prod
          P.sourceState.marginalB).reindex (Equiv.prodComm eb r) =
        P.sourceState.marginalB.prod
          (P.resource.resourceState.marginalB.toSubnormalized) := by
    apply SubnormalizedState.ext
    ext ⟨r0, eb0⟩ ⟨r1, eb1⟩
    simp [SubnormalizedState.reindex_matrix, SubnormalizedState.prod,
      Matrix.kronecker, Matrix.kroneckerMap_apply, Equiv.prodComm, mul_comm]
  have hswap :
      P.orientedInitial.applyChannel
          ((Channel.idChannel r).prod (Channel.traceOutLeft M_A eb)) =
        (P.initialState.applyChannel
          ((Channel.traceOutLeft M_A eb).prod (Channel.idChannel r))).reindex
            (Equiv.prodComm eb r) := by
    have h := applyChannel_prod_reindex_prodComm
      (ρ := P.initialState) (Φ := Channel.traceOutLeft M_A eb)
      (Ψ := Channel.idChannel r)
    exact h.symm
  calc
    P.orientedBobInput.applyChannel
        ((Channel.idChannel r).prod (Channel.traceOutLeft q eb))
        = (P.orientedInitial.applyChannel
            ((Channel.idChannel r).prod Msg)).applyChannel
              ((Channel.idChannel r).prod (Channel.traceOutLeft q eb)) := by
            rw [P.orientedBobInput_eq_message]
    _ = P.orientedInitial.applyChannel
          (((Channel.idChannel r).prod (Channel.traceOutLeft q eb)).comp
            ((Channel.idChannel r).prod Msg)) := by
            rw [← SubnormalizedState.applyChannel_comp]
    _ = P.orientedInitial.applyChannel
          ((Channel.idChannel r).prod
            ((Channel.traceOutLeft q eb).comp Msg)) := by
            rw [Channel.id_prod_comp]
    _ = P.orientedInitial.applyChannel
          ((Channel.idChannel r).prod (Channel.traceOutLeft M_A eb)) := by
            rw [show (Channel.traceOutLeft q eb).comp Msg =
              Channel.traceOutLeft M_A eb from P.messageTraceOut_eq]
    _ = (P.initialState.applyChannel
          ((Channel.traceOutLeft M_A eb).prod (Channel.idChannel r))).reindex
            (Equiv.prodComm eb r) := hswap
    _ = (P.resource.resourceState.marginalB.toSubnormalized.prod
          P.sourceState.marginalB).reindex (Equiv.prodComm eb r) := by
            rw [P.initialState_trace_eq]
    _ = P.sourceState.marginalB.prod
          (P.resource.resourceState.marginalB.toSubnormalized) := hreindex

/-- The oriented Bob-input state has max-information at most `2 log₂ dim q`
in the `R : Q E_B` orientation. -/
theorem StateSplittingProtocol.orientedBobInput_maxInformationE_le
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    P.orientedBobInput.maxInformationE ≤
      ((2 * QIT.log2 (Fintype.card q : ℝ) : ℝ) : EReal) := by
  classical
  have hsrc : Nonempty (Prod (Prod a ap) r) := ψ.state.nonempty
  have hap : Nonempty ap := ⟨(Classical.choice hsrc).1.2⟩
  have hr : Nonempty r := ⟨(Classical.choice hsrc).2⟩
  have heaeb : Nonempty (Prod ea eb) := P.resource.resourceState.nonempty
  have heb : Nonempty eb := ⟨(Classical.choice heaeb).2⟩
  have hq : Nonempty q := P.nonempty_q
  have : Nonempty q := hq
  have : Nonempty eb := heb
  have hebp : Nonempty (Prod q eb) := inferInstance
  have hebq : Nonempty (Prod eb q) := inferInstance
  let σ := P.orientedBobInput
  let ρ := σ.reindex (Equiv.prodCongr (Equiv.refl r) (Equiv.prodComm q eb))
  have hre : ρ.maxInformationE = σ.maxInformationE :=
    maxInformationE_reindex_second_eq σ (Equiv.prodComm q eb)
  have hext := SubnormalizedState.maxInformationE_registerExtension_le
    (a := r) (b := eb) (c := q) (ρ := ρ)
  have hmarg : (ρ.reindex (Equiv.prodAssoc r eb q).symm).marginalA =
      σ.applyChannel ((Channel.idChannel r).prod (Channel.traceOutLeft q eb)) :=
    SubnormalizedState.marginalA_reindex_prodComm_assoc σ
  have hprod : ((ρ.reindex (Equiv.prodAssoc r eb q).symm).marginalA).maxInformationE ≤
      (0 : EReal) := by
    rw [hmarg, P.orientedBobInput_trace_q]
    exact maxInformationE_prod_state_le_zero P.sourceState.marginalB
      P.resource.resourceState.marginalB
  calc
    P.orientedBobInput.maxInformationE = ρ.maxInformationE := hre.symm
    _ ≤ ((ρ.reindex (Equiv.prodAssoc r eb q).symm).marginalA).maxInformationE +
          ((2 * QIT.log2 (Fintype.card q : ℝ) : ℝ) : EReal) := hext
    _ ≤ (0 : EReal) + ((2 * QIT.log2 (Fintype.card q : ℝ) : ℝ) : EReal) :=
          add_le_add_left hprod _
    _ = ((2 * QIT.log2 (Fintype.card q : ℝ) : ℝ) : EReal) := by simp

/-- The final oriented output state has max-information at most
`2 log₂ dim q` in the `R : A'` orientation. -/
theorem StateSplittingProtocol.orientedOutput_maxInformationE_le
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    P.orientedOutput.maxInformationE ≤
      ((2 * QIT.log2 (Fintype.card q : ℝ) : ℝ) : EReal) := by
  classical
  have hsrc : Nonempty (Prod (Prod a ap) r) := ψ.state.nonempty
  have hap : Nonempty ap := ⟨(Classical.choice hsrc).1.2⟩
  have hr : Nonempty r := ⟨(Classical.choice hsrc).2⟩
  have heaeb : Nonempty (Prod ea eb) := P.resource.resourceState.nonempty
  have heb : Nonempty eb := ⟨(Classical.choice heaeb).2⟩
  have hq : Nonempty q := P.nonempty_q
  have htB : Nonempty tB := P.nonempty_tB
  have : Nonempty q := hq
  have : Nonempty tB := htB
  have hbobIn : Nonempty (Prod q eb) := inferInstance
  have houtMid : Nonempty (Prod ap tB) := inferInstance
  -- trace out Bob's trash
  have h1 : P.orientedOutput.maxInformationE ≤ P.orientedAfterBob.maxInformationE :=
    SubnormalizedState.maxInformationE_applyChannel_id_prod_le
      P.orientedAfterBob (Channel.traceOutRight ap tB)
  -- Bob's local channel
  have h2 : P.orientedAfterBob.maxInformationE ≤ P.orientedBobInput.maxInformationE :=
    SubnormalizedState.maxInformationE_applyChannel_id_prod_le
      P.orientedBobInput P.bobOperation
  exact h1.trans (h2.trans P.orientedBobInput_maxInformationE_le)

/-- The protocol output with Alice's kept system traced out and the reference
placed first. -/
def StateSplittingProtocol.outputMarginalRA
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    SubnormalizedState (Prod r ap) :=
  ((P.outputState.applyChannel
    ((Channel.traceOutLeft a ap).prod (Channel.idChannel r))).reindex
      (Equiv.prodComm ap r))

/-- The target marginal on the reference and `A'`, with the reference first. -/
def StateSplittingProtocol.targetMarginalRA
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    SubnormalizedState (Prod r ap) :=
  ((P.sourceState.applyChannel
    ((Channel.traceOutLeft a ap).prod (Channel.idChannel r))).reindex
      (Equiv.prodComm ap r))

/-- The target marginal in the source orientation `A' × R` (without the
reference-first relabeling). -/
def StateSplittingProtocol.targetMarginalAR
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    SubnormalizedState (Prod ap r) :=
  P.sourceState.applyChannel
    ((Channel.traceOutLeft a ap).prod (Channel.idChannel r))

theorem StateSplittingProtocol.targetMarginalRA_eq_targetMarginalAR_reindex
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    P.targetMarginalRA =
      P.targetMarginalAR.reindex (Equiv.prodComm ap r) := rfl

/-- The oriented tracking states are relabelings of the un-oriented circuit
states. -/
theorem StateSplittingProtocol.orientedTracking_eq
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    P.orientedOutput = P.outputMarginalRA := by
  let Minit := Prod (Prod (Prod a ap) ea) eb
  let A1 := Prod (Prod q eb) (Prod a tA)
  let A2 := Prod q eb
  let A3 := Prod ap tB
  let U0 : SubnormalizedState (Prod Minit r) := P.initialState
  let U1 : SubnormalizedState (Prod A1 r) :=
    U0.applyChannel (P.aliceStep.prod (Channel.idChannel r))
  let D1 : Channel A1 A2 := Channel.traceOutRight (Prod q eb) (Prod a tA)
  let U2 : SubnormalizedState (Prod A2 r) :=
    U1.applyChannel (D1.prod (Channel.idChannel r))
  let U3 : SubnormalizedState (Prod A3 r) :=
    U2.applyChannel (P.bobOperation.prod (Channel.idChannel r))
  let D3 : Channel A3 ap := Channel.traceOutRight ap tB
  let U4 : SubnormalizedState (Prod ap r) :=
    U3.applyChannel (D3.prod (Channel.idChannel r))
  have hInit : P.orientedInitial = U0.reindex (Equiv.prodComm Minit r) := rfl
  have hAlice : P.orientedAfterAlice =
      U1.reindex (Equiv.prodComm A1 r) := by
    have h := applyChannel_prod_reindex_prodComm
      (ρ := U0) (Φ := P.aliceStep) (Ψ := Channel.idChannel r)
    exact h.symm
  have hBobInput : P.orientedBobInput =
      U2.reindex (Equiv.prodComm A2 r) := by
    have h := applyChannel_prod_reindex_prodComm
      (ρ := U1) (Φ := D1) (Ψ := Channel.idChannel r)
    change P.orientedAfterAlice.applyChannel
        ((Channel.idChannel r).prod D1) =
      (U1.applyChannel (D1.prod (Channel.idChannel r))).reindex
        (Equiv.prodComm A2 r)
    rw [hAlice]
    exact h.symm
  have hAfterBob : P.orientedAfterBob =
      U3.reindex (Equiv.prodComm A3 r) := by
    have h := applyChannel_prod_reindex_prodComm
      (ρ := U2) (Φ := P.bobOperation) (Ψ := Channel.idChannel r)
    change P.orientedBobInput.applyChannel
        ((Channel.idChannel r).prod P.bobOperation) =
      (U2.applyChannel (P.bobOperation.prod (Channel.idChannel r))).reindex
        (Equiv.prodComm A3 r)
    rw [hBobInput]
    exact h.symm
  have hOutput : P.orientedOutput =
      U4.reindex (Equiv.prodComm ap r) := by
    have h := applyChannel_prod_reindex_prodComm
      (ρ := U3) (Φ := D3) (Ψ := Channel.idChannel r)
    change P.orientedAfterBob.applyChannel
        ((Channel.idChannel r).prod D3) =
      (U3.applyChannel (D3.prod (Channel.idChannel r))).reindex
        (Equiv.prodComm ap r)
    rw [hAfterBob]
    exact h.symm
  have hTrack : U4 = P.initialState.applyChannel
      (P.trackingChannel.prod (Channel.idChannel r)) := by
    have hcomp : P.trackingChannel.prod (Channel.idChannel r) =
        (D3.prod (Channel.idChannel r)).comp
          ((P.bobOperation.prod (Channel.idChannel r)).comp
            ((D1.prod (Channel.idChannel r)).comp
              (P.aliceStep.prod (Channel.idChannel r)))) := by
      simp only [StateSplittingProtocol.trackingChannel, D1, D3,
        Channel.comp_prod_idChannel]
    rw [hcomp]
    simp only [U4, U3, U2, U1, U0, StateSplittingProtocol.aliceStep]
    rw [SubnormalizedState.applyChannel_comp, SubnormalizedState.applyChannel_comp,
      SubnormalizedState.applyChannel_comp]
  have hOut : P.outputMarginalRA =
      U4.reindex (Equiv.prodComm ap r) := by
    have hOutChain : P.outputState.applyChannel
        ((Channel.traceOutLeft a ap).prod (Channel.idChannel r)) =
        U4 := by
      have hcomp : ((Channel.traceOutLeft a ap).prod (Channel.idChannel r)).comp
          (P.realization.prod (Channel.idChannel r)) =
          P.trackingChannel.prod (Channel.idChannel r) := by
        rw [Channel.comp_prod_idChannel, ← P.realizationStep_eq_realization]
        simp only [P.trackingChannel_eq]
      have houtdef : P.outputState =
          P.initialState.applyChannel (P.realization.prod (Channel.idChannel r)) := rfl
      rw [houtdef, ← SubnormalizedState.applyChannel_comp, hcomp, ← hTrack]
    simp only [StateSplittingProtocol.outputMarginalRA]
    rw [hOutChain]
  rw [hOutput, hOut]

/-- The marginal output state is within the protocol error of the target
marginal in the `R × A'` order. -/
theorem StateSplittingProtocol.outputMarginalRA_purifiedDistance_target_le
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight) :
    P.outputMarginalRA.purifiedDistance P.targetMarginalRA ≤ P.purifiedError := by
  let cut : Channel (Prod (Prod a ap) r) (Prod ap r) :=
    (Channel.traceOutLeft a ap).prod (Channel.idChannel r)
  have hdist :
      P.outputMarginalRA.purifiedDistance P.targetMarginalRA =
        (P.outputState.applyChannel cut).purifiedDistance
          (P.targetState.applyChannel cut) := by
    simp only [StateSplittingProtocol.outputMarginalRA,
      StateSplittingProtocol.targetMarginalRA]
    rw [SubnormalizedState.purifiedDistance_reindex_eq]
    rfl
  rw [hdist]
  exact SubnormalizedState.purifiedDistance_mono_traceNonincreasingCP
    P.outputState P.targetState cut.map cut.traceNonincreasingCP_map

/-- Smooth max-information of the target marginal in the `R : A'` orientation
is at most twice the quantum communication cost. -/
theorem StateSplittingProtocol.smoothMaxInformationE_targetMarginalRA_le
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight)
    {ε : ℝ} (hε0 : 0 ≤ ε) (herr : P.purifiedError ≤ ε) :
    P.targetMarginalRA.smoothMaxInformationE ε hε0 ≤
      ((2 * P.quantumCommunicationCost : ℝ) : EReal) := by
  have hcomm : P.quantumCommunicationCost = QIT.log2 (Fintype.card q : ℝ) := rfl

  rw [hcomm]
  have hball : P.targetMarginalRA.purifiedBall ε P.orientedOutput := by
    rw [SubnormalizedState.purifiedBall_eq]
    rw [SubnormalizedState.purifiedDistance_comm]
    rw [P.orientedTracking_eq]
    exact (P.outputMarginalRA_purifiedDistance_target_le).trans herr
  refine (sInf_le (show P.orientedOutput.maxInformationE ∈
    {v : EReal | ∃ ρ', P.targetMarginalRA.purifiedBall ε ρ' ∧
      v = ρ'.maxInformationE} from ⟨P.orientedOutput, hball, rfl⟩)).trans ?_
  exact P.orientedOutput_maxInformationE_le


end ProtocolCircuit

end

end QIT
