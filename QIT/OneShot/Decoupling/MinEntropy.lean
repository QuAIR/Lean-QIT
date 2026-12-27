/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.OneShot.Decoupling
public import QIT.Symmetry.UnitaryTwirl
public import QIT.OneShot.Smooth
public import QIT.OneShot.SmoothEndpoint.Subnormalized
public import QIT.States.TraceNorm.Spectral
public import QIT.States.TraceNorm.Variational
public import QIT.States.Purification.Conditioning
import QIT.Information.Renyi.SandwichedRenyiOptimizedUSC
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# BCR min-entropy decoupling theorem

This module states and proves the BCR decoupling theorem
[BertaChristandlRenner2009Qrst, QRST_v18.tex:245-256]: for `ε > 0` and a
subnormalized state `ρ_{A R}` with `A = A₁ A₂`, if the decoupling condition

`log₂ |A₁| ≤ (log₂ |A| + H_min(A|R)_ρ) / 2 - log₂ (1 / ε)`

holds, then the Haar average (normalized) of the trace distance between the
`A₂`-marginal of the conjugated state and the product target obeys

`∫_{U(A)} ‖σ_{A₁ R}(U) - (1_{A₁}/|A₁|) ⊗ ρ_R‖₁ dU ≤ ε`.

The accompanying appendix proof [BertaChristandlRenner2009Qrst, QRST_v18.tex:1288-1390]
proceeds through two two-copy estimates: the generalized-decoupling twirl
estimate (`lem:gen-decoup`) and the Haar second-moment trace bound
(`lem:haar-help`), followed by the weighted Hilbert--Schmidt comparison
(`lem:1`) and the conditional collision-entropy bound.

## Main definitions

* `QIT.decouplingSigma`: the decoupled marginal `Tr_{A₂}[(U ⊗ 1)ρ(U† ⊗ 1)]`.
* `QIT.decouplingTarget`: the product target `(1_{A₁}/|A₁|) ⊗ ρ_R`.
* `QIT.decouplingVarianceIntegrand`: the squared Hilbert--Schmidt deviation
  `‖σ(U) - τ‖₂²`.
* `QIT.decouplingRegisterWeight` / `QIT.decouplingSideWeight`: the `R`-side
  weights `1_A ⊗ ω` and `1_{A₁} ⊗ ω` used by the `ω`-conjugation identities.

## Implementation notes

The decoupled marginal is recorded entrywise, summing the `A₂` index of the
conjugated `((A₁ × A₂) × R)` matrix. The product target uses the `R` marginal
`Tr_{A}(ρ)`, obtained by tracing out the whole `A = A₁ × A₂` register.

## Proof status

Complete in this module:

* the definitions `decouplingSigma`, `decouplingTarget`, `decouplingRMarginal`,
  `decouplingConjugatedMatrix` and their entrywise unfolding lemmas;
* `decouplingTarget_posSemidef`;
* the degenerate case `decouplingHaarAverage_traceNorm_le_card_one`
  (`|A₁ × A₂| = 1`): the conjugation is a scalar phase, hence
  `decouplingSigma = decouplingTarget` and the average trace norm is `0`;
* the first moment `integral_decouplingConjugatedMatrix`:
  `∫_U (U ⊗ 1) ρ (U† ⊗ 1) dU = (1/|A|) • (1_A ⊗ ρ_R)`, specializing
  `haydenProjectedAE_firstMoment_eq_meanTarget` to `P = 1`, `d = |A|` (the
  `A₂` partial trace of this gives `∫_U decouplingSigma ρ U dU = decouplingTarget ρ`).

Also complete in this module (the BCR `lem:haar-help` second moment,
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1288-1390]):

* the pointwise partial-trace-square identity
  `decouplingSigma_mul_self_trace_eq_twoCopyPairing`:
  `Tr[σ(U)²]` is the two-copy pairing of the conjugated state with
  `I_{A₂A₂'} ⊗ F_{A₁A₁'} ⊗ F_{RR'}`;
* `decouplingSigma_mul_self_integral_eq_twirl`: the Haar average of
  `Tr[σ(U)²]` is the two-copy trace pairing against
  `unitaryTwirl 2 (I_{A₂A₂'} ⊗ F_{A₁A₁'})`;
* `decouplingUnitaryTwirl_two_flip`: the two-copy twirl decomposes into the
  symmetric/antisymmetric projections with coefficients
  `c₊ = (|A₁|+|A₂|)/(|A|+1)`, `c₋ = (|A₂|-|A₁|)/(|A|-1)`;
* `decouplingSecondMomentAlpha` = `|A₁|(|A₂|²-1)/(|A|²-1)` and
  `decouplingSecondMomentBeta` = `|A₂|(|A₁|²-1)/(|A|²-1)` with
  `0 ≤ α ≤ 1/|A₁|`, `0 ≤ β ≤ 1/|A₂|`;
* `integral_decouplingSigma_mul_self_trace`: the exact second-moment identity
  `∫ Tr[σ(U)²] dU = α Tr[ρ_R²] + β Tr[ρ²]`;
* `integral_decouplingSigma_mul_self_trace_le`: the real bound
  `∫ Tr[σ(U)²] dU ≤ (1/|A₁|) Tr[ρ_R²] + (1/|A₂|) Tr[ρ²]`
  (with `|A₁ × A₂| > 1`).

Also complete in this module (the `lem:1` / `lem:haar-help` assembly,
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1288-1390]):

* `decouplingConjugatedMatrix_isHermitian`, `decouplingSigma_isHermitian` and
  `decouplingTarget_isHermitian` (plus continuity/integrability of
  `U ↦ decouplingSigma ρ U`);
* `integral_decouplingSigma_eq_target`: the operator-valued first moment
  `∫_U σ(U) dU = decouplingTarget ρ`, and the cross-term
  `integral_decouplingSigma_mul_trace_re`:
  `∫_U Re Tr[σ(U) M] dU = Re Tr[(decouplingTarget ρ) M]` for every `M`;
* `decouplingTarget_mul_self_trace_re`: `Tr[τ²] = (1/|A₁|) Tr[ρ_R²]`;
* `integral_decouplingVariance_eq`: the conjugate-`ω` variance identity
  `∫ ‖σ(U) - τ‖₂² dU = ∫ Tr[σ(U)²] dU - Tr[τ²]`, and
  `integral_decouplingVariance_le`: `∫ ‖σ(U) - τ‖₂² dU ≤ (1/|A₂|) Tr[ρ²]`;
* `traceNorm_le_sqrt_trace_mul_weighted_hilbertSchmidtSq`: Renner's `lem:1`
  `‖S‖₁ ≤ √(Tr ξ) ‖ξ^{-1/4} S ξ^{-1/4}‖₂` for Hermitian `S` and `ξ` positive
  definite, with the Hilbert--Schmidt Cauchy--Schwarz inequality
  `abs_trace_mul_le_sqrt_hilbertSchmidtSq`;
* `decouplingSigma_registerWeight`, `decouplingTarget_registerWeight` and
  `decouplingRMarginal_registerWeight`: the exact `ω`-conjugation identities
  `σ_{ρ̃}(U) = (1_{A₁}⊗η) σ_ρ(U) (1_{A₁}⊗η)` and
  `τ_{ρ̃} = (1_{A₁}⊗η) τ_ρ (1_{A₁}⊗η)` for `η = ω^{-1/4}` and
  `ρ̃ = (1_A⊗η) ρ (1_A⊗η)`;
* `decouplingHaarAverage_traceNorm_le_of_collision`: the Haar-average bound
  `∫_U ‖σ_ρ(U) - τ_ρ‖₁ dU ≤ ε` from the explicit collision-form hypothesis
  `Tr[ρ̃²] ≤ (|A₂|/|A₁|) ε²`, and the deterministic corollary
  `decoupling_exists_unitary_traceNorm_le_of_collision`.

Also complete in this module (the min-entropy bridge and the full BCR theorem,
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1288-1390]):

* the matrix-level decoupling quantities `decouplingConjugatedMatrixM`,
  `decouplingSigmaM`, `decouplingRMarginalM`, `decouplingTargetM`,
  `decouplingVarianceIntegrandM`, with `_state` lemmas identifying them with the
  state-level objects at `M = ρ.matrix`, real-scalar homogeneity, continuity,
  Hermiticity, and the `ω`-conjugation identities
  `decouplingSigmaM_registerWeight` / `decouplingTargetM_registerWeight`;
* `integral_decouplingVarianceM_le`: the raw-matrix variance bound
  `∫ ‖σ_M(U) - τ_M‖₂² dU ≤ (1/|A₂|) Tr[M²]` for positive semidefinite `M`
  (proved by rescaling `M` to a subnormalized state);
* `decouplingConjugatedMatrixM_mul_self_trace_le`: the collision estimate
  `Tr[((1_A⊗ω^{-1/4}) M (1_A⊗ω^{-1/4}))²] ≤ D Tr M` for
  `M ≤ D · (1_A ⊗ ω)` and positive-definite `ω`;
* `decouplingHaarAverage_traceNorm_le_of_collision_matrix`, the collision-form
  bound for a raw (not necessarily subnormalized) `ω`-conjugated matrix;
* `decoupling_conditionalMinEntropyScale_le_of_log2`, converting the log-form
  condition into `2^{-H_min(A|R)} = conditionalMinEntropyScale ≤ |A₂| ε²/|A₁|`;
* `decouplingHaarAverage_traceNorm_le_minEntropy`: the BCR min-entropy
  decoupling theorem
  `∫_U ‖σ_{A₁R}(U) - (1_{A₁}/|A₁|) ⊗ ρ_R‖₁ dU ≤ ε` under
  `log₂|A₁| ≤ (log₂|A| + H_min(A|R)_ρ)/2 - log₂(1/ε)`, and the deterministic
  corollary `decoupling_exists_unitary_traceNorm_le_minEntropy`.

The bridge follows the source's route through the conditional collision
entropy, realized at the level of the raw conditional min-entropy scale: the
feasible side operator is regularized to a full-rank density
`ω = (T + η·1)/Tr(T + η·1)`, the collision estimate bounds
`Tr[ρ̃²] ≤ Tr(T + η·1)`, and the infimum in the regularization slack is taken
at the end, so the final bound keeps the exact constant `ε`.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal
open MeasureTheory

namespace QIT

universe u v w

noncomputable section

local instance minEntropyCMatrixContinuousENorm {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ContinuousENorm (CMatrix ι) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

variable {a1 : Type u} {a2 : Type v} {r : Type w}
variable [Fintype a1] [DecidableEq a1] [Fintype a2] [DecidableEq a2]
variable [Fintype r] [DecidableEq r]

/-- The `A`-side unitary conjugation `(U ⊗ 1_R) ρ (U† ⊗ 1_R)` of a state on
`(A₁ × A₂) × R`. -/
def decouplingConjugatedMatrix
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) : CMatrix (Prod (Prod a1 a2) r) :=
  Matrix.kronecker (U : CMatrix (Prod a1 a2)) (1 : CMatrix r) * ρ.matrix *
    Matrix.kronecker (star (U : CMatrix (Prod a1 a2))) (1 : CMatrix r)

/-- The decoupled marginal
`σ_{A₁ R}(U) = Tr_{A₂}[(U ⊗ 1_R) ρ (U† ⊗ 1_R)]`
[BertaChristandlRenner2009Qrst, QRST_v18.tex:245-256].

The `A₂` index of the conjugated `((A₁ × A₂) × R)` matrix is traced out,
leaving a matrix on `A₁ × R`. -/
def decouplingSigma (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) : CMatrix (Prod a1 r) :=
  fun j j' =>
    Finset.univ.sum fun m : a2 =>
      decouplingConjugatedMatrix ρ U ((j.1, m), j.2) ((j'.1, m), j'.2)

/-- The `R` marginal `ρ_R = Tr_{A₁ A₂}(ρ)`. -/
def decouplingRMarginal (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    CMatrix r :=
  partialTraceA (a := Prod a1 a2) (b := r) ρ.matrix

/-- The decoupling target `(1_{A₁}/|A₁|) ⊗ ρ_R`
[BertaChristandlRenner2009Qrst, QRST_v18.tex:245-256]. -/
def decouplingTarget (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    CMatrix (Prod a1 r) :=
  ((1 / (Fintype.card a1 : ℝ) : ℝ) : ℂ) •
    Matrix.kronecker (1 : CMatrix a1) (decouplingRMarginal ρ)

@[simp]
theorem decouplingSigma_apply (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) (j j' : Prod a1 r) :
    decouplingSigma ρ U j j' =
      Finset.univ.sum fun m : a2 =>
        decouplingConjugatedMatrix ρ U ((j.1, m), j.2) ((j'.1, m), j'.2) :=
  rfl

@[simp]
theorem decouplingRMarginal_apply
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) (j j' : r) :
    decouplingRMarginal ρ j j' =
      Finset.univ.sum fun x : Prod a1 a2 => ρ.matrix (x, j) (x, j') :=
  rfl

@[simp]
theorem decouplingTarget_apply
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) (j j' : Prod a1 r) :
    decouplingTarget ρ j j' =
      ((1 / (Fintype.card a1 : ℝ) : ℝ) : ℂ) *
        (Matrix.kronecker (1 : CMatrix a1) (decouplingRMarginal ρ)) j j' :=
  rfl

@[simp]
theorem decouplingConjugatedMatrix_apply
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ)
    (x y : Prod (Prod a1 a2) r) :
    decouplingConjugatedMatrix ρ U x y =
      (Matrix.kronecker (U : CMatrix (Prod a1 a2)) (1 : CMatrix r) * ρ.matrix *
        Matrix.kronecker (star (U : CMatrix (Prod a1 a2))) (1 : CMatrix r)) x y :=
  rfl

/-- The decoupling target is positive semidefinite. -/
theorem decouplingTarget_posSemidef [Nonempty a1]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    (decouplingTarget ρ).PosSemidef := by
  have hR : (decouplingRMarginal ρ).PosSemidef :=
    partialTraceA_posSemidef (a := Prod a1 a2) (b := r) ρ.pos
  have hkron : (Matrix.kronecker (1 : CMatrix a1) (decouplingRMarginal ρ)).PosSemidef :=
    Matrix.PosSemidef.kronecker Matrix.PosSemidef.one hR
  have hcoef : (0 : ℂ) ≤ (((1 / (Fintype.card a1 : ℝ) : ℝ)) : ℂ) := by
    rw [Complex.zero_le_real]
    positivity
  exact hkron.smul hcoef

/-- The decoupling target sits on the same `A₁ × R` matrix space as the
decoupled marginal and represents `(1_{A₁}/|A₁|) ⊗ ρ_R`. -/
theorem decouplingTarget_eq_smul_kronecker_one
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    decouplingTarget ρ =
      ((1 / (Fintype.card a1 : ℝ) : ℝ) : ℂ) •
        Matrix.kronecker (1 : CMatrix a1) (decouplingRMarginal ρ) :=
  rfl

/-- First moment of the conjugated matrix: the Haar average of
`(U ⊗ 1) ρ (U† ⊗ 1)` is `(1/|A|) • (1_A ⊗ ρ_R)`
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1288-1390].

This is the `P = 1`, `d = |A|` specialization of
`haydenProjectedAE_firstMoment_eq_meanTarget`. -/
theorem integral_decouplingConjugatedMatrix
    [Nonempty a1] [Nonempty a2]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        decouplingConjugatedMatrix ρ U ∂unitaryHaarMeasure (a := Prod a1 a2)) =
      ((1 / (Fintype.card (Prod a1 a2) : ℝ) : ℝ) : ℂ) •
        Matrix.kronecker (1 : CMatrix (Prod a1 a2)) (decouplingRMarginal ρ) := by
  have hcard : (Fintype.card (Prod a1 a2) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h := haydenProjectedAE_firstMoment_eq_meanTarget
    (a := Prod a1 a2) (e := r) (1 : CMatrix (Prod a1 a2))
    (Fintype.card (Prod a1 a2) : ℝ) ρ.matrix (by simp) hcard
  simpa [decouplingConjugatedMatrix, decouplingRMarginal, haydenProjectedAE,
    haydenProjectedAE_meanTarget, Matrix.one_mul, Matrix.mul_one, hcard]
    using h

/-! ## Degenerate case: `|A₁ × A₂| = 1`

When the controlled register `A = A₁ × A₂` is a singleton, the unitary group
acts only through a global phase, so the conjugating operator `U ⊗ 1` is a
scalar multiple of the identity.  Hence the conjugated state equals `ρ` and the
decoupled marginal equals the decoupling target. -/

/-- A Kronecker product with an identity right factor collapses to a scalar
multiple of the identity when the left index type is a subsingleton. -/
private theorem kronecker_eq_smul_one_of_subsingleton
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Subsingleton ι]
    {r : Type*} [Fintype r] [DecidableEq r]
    (M : CMatrix ι) (x0 : ι) :
    Matrix.kronecker M (1 : CMatrix r) =
      (M x0 x0) • (1 : CMatrix (Prod ι r)) := by
  ext x y
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [Subsingleton.elim x.1 x0, Subsingleton.elim y.1 x0]
  have hiff : (x = y) ↔ (x.2 = y.2) := by
    constructor
    · intro h
      rw [h]
    · intro h
      exact Prod.ext (Subsingleton.elim x.1 y.1) h
  simp only [hiff]

/-- Sums over a subsingleton index type collapse to a single term. -/
private theorem finset_sum_of_subsingleton
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hsub : Subsingleton ι)
    {β : Type*} [AddCommMonoid β] (f : ι → β) (x : ι) :
    (∑ i, f i) = f x := by
  rw [Finset.sum_eq_single x]
  · intro b _ hb
    exact absurd (hsub.allEq b x) hb
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- When `A₁ × A₂` is a subsingleton, the conjugation by `U ⊗ 1` leaves the
state matrix unchanged. -/
private theorem decouplingConjugatedMatrix_eq_of_subsingleton
    [Subsingleton (Prod a1 a2)]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) (x0 : Prod a1 a2) :
    decouplingConjugatedMatrix ρ U = ρ.matrix := by
  have hU := kronecker_eq_smul_one_of_subsingleton
    (r := r) (U : CMatrix (Prod a1 a2)) x0
  have hUstar := kronecker_eq_smul_one_of_subsingleton
    (r := r) (star (U : CMatrix (Prod a1 a2))) x0
  have hunit : star (U : CMatrix (Prod a1 a2)) * (U : CMatrix (Prod a1 a2)) = 1 :=
    Matrix.UnitaryGroup.star_mul_self U
  have hphase : (star (U : CMatrix (Prod a1 a2))) x0 x0 *
      (U : CMatrix (Prod a1 a2)) x0 x0 = 1 := by
    have hentry := congrFun (congrFun hunit x0) x0
    rw [Matrix.mul_apply] at hentry
    rw [finset_sum_of_subsingleton (inferInstance : Subsingleton (Prod a1 a2))
      (fun z : Prod a1 a2 =>
        (star (U : CMatrix (Prod a1 a2))) x0 z *
          (U : CMatrix (Prod a1 a2)) z x0) x0] at hentry
    simpa [Matrix.star_apply] using hentry
  unfold decouplingConjugatedMatrix
  rw [hU, hUstar, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, hphase, one_smul]

/-- Equality of the decoupled marginal and the decoupling target when
`|A₁ × A₂| = 1`. -/
theorem decouplingSigma_eq_target_of_card_prod_eq_one
    [Nonempty a1] [Nonempty a2]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (hcard : Fintype.card (Prod a1 a2) = 1)
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    decouplingSigma ρ U = decouplingTarget ρ := by
  have hsub : Subsingleton (Prod a1 a2) :=
    Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
  have hsubA2 : Subsingleton a2 := ⟨fun m n => by
    have h := hsub.allEq
      ((Classical.arbitrary a1, m) : Prod a1 a2) (Classical.arbitrary a1, n)
    exact congrArg Prod.snd h⟩
  have hsubA1 : Subsingleton a1 := ⟨fun i j => by
    have h := hsub.allEq
      ((i, Classical.arbitrary a2) : Prod a1 a2) (j, Classical.arbitrary a2)
    exact congrArg Prod.fst h⟩
  have hcardA1 : Fintype.card a1 = 1 := by
    have hle : Fintype.card a1 ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr hsubA1
    have hpos : 0 < Fintype.card a1 := Fintype.card_pos_iff.mpr inferInstance
    omega
  let x0 : Prod a1 a2 := Classical.arbitrary (Prod a1 a2)
  have hconj := decouplingConjugatedMatrix_eq_of_subsingleton ρ U x0
  ext j j'
  rw [decouplingSigma_apply, decouplingTarget_apply, hconj]
  have hL : (∑ m : a2,
      ρ.matrix ((j.1, m), j.2) ((j'.1, m), j'.2)) =
      ρ.matrix (x0, j.2) (x0, j'.2) := by
    rw [finset_sum_of_subsingleton hsubA2 (fun m : a2 =>
      ρ.matrix ((j.1, m), j.2) ((j'.1, m), j'.2)) (Classical.arbitrary a2)]
    rw [hsub.allEq ((j.1, Classical.arbitrary a2) : Prod a1 a2) x0,
      hsub.allEq ((j'.1, Classical.arbitrary a2) : Prod a1 a2) x0]
  have hR : (∑ x : Prod a1 a2, ρ.matrix (x, j.2) (x, j'.2)) =
      ρ.matrix (x0, j.2) (x0, j'.2) := by
    rw [finset_sum_of_subsingleton hsub (fun x : Prod a1 a2 =>
      ρ.matrix (x, j.2) (x, j'.2)) x0]
  rw [hL]
  have hcoef : ((1 / (Fintype.card a1 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [hcardA1]
    norm_num
  rw [hcoef, one_mul]
  have hkron : (Matrix.kronecker (1 : CMatrix a1) (decouplingRMarginal ρ)) j j' =
      decouplingRMarginal ρ j.2 j'.2 := by
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [hsubA1.allEq j.1 j'.1]
    simp
  rw [hkron, decouplingRMarginal_apply]
  rw [finset_sum_of_subsingleton hsub (fun x : Prod a1 a2 =>
    ρ.matrix (x, j.2) (x, j'.2)) x0]

/-- Degenerate-case Haar-average bound: for `|A₁ × A₂| = 1` the integrand is
identically zero, so the average trace norm is `0 ≤ ε`
[BertaChristandlRenner2009Qrst, QRST_v18.tex:245-256]. -/
theorem decouplingHaarAverage_traceNorm_le_card_one
    [Nonempty a1] [Nonempty a2] [Nonempty r]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) {ε : ℝ} (hε : 0 < ε)
    (hcard : Fintype.card (Prod a1 a2) = 1) :
    (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        traceNorm (decouplingSigma ρ U - decouplingTarget ρ)
      ∂unitaryHaarMeasure (a := Prod a1 a2)) ≤ ε := by
  have hzero : ∀ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
      traceNorm (decouplingSigma ρ U - decouplingTarget ρ) = 0 := by
    intro U
    rw [decouplingSigma_eq_target_of_card_prod_eq_one ρ hcard U, sub_self, traceNorm_zero]
  simp only [hzero]
  rw [MeasureTheory.integral_zero]
  exact le_of_lt hε

/-! ## The second-moment two-copy pairing

The BCR appendix [`lem:haar-help`] evaluates the Haar average of the squared
trace of the decoupled marginal by realising `Tr[σ(U)²]` as a two-copy trace
pairing (`partial trace square` identity) and then averaging the two-copy twirl
of the partial-swap operator `I_{A₂A₂'} ⊗ F_{A₁A₁'}`.

This section proves the pointwise identity; the averaging and the twirl
decomposition live in the following section. -/

/-- Enumerate a two-copy tensor power by its first and second tensor words. -/
private theorem sum_decouplingTwoCopyTensorWord {α : Type*} [Fintype α]
    {β : Type*} [AddCommMonoid β] (f : TensorPower α 2 → β) :
    (∑ x : TensorPower α 2, f x) = ∑ i : α, ∑ j : α, f (twoCopyTensorWord (a := α) i j) := by
  let e : (α × α) ≃ TensorPower α 2 :=
  { toFun p := twoCopyTensorWord (a := α) p.1 p.2
    invFun x := (tensorPowerEquiv (a := α) 2 x 0, tensorPowerEquiv (a := α) 2 x 1)
    left_inv := by intro p; ext <;> simp
    right_inv := by intro x; exact (twoCopyTensorWord_coords (a := α) x).symm }
  calc
    (∑ x : TensorPower α 2, f x) = ∑ p : α × α, f (e p) := by
      exact (Fintype.sum_equiv e (fun p => f (e p)) (fun x => f x) (fun _ => rfl)).symm
    _ = ∑ i : α, ∑ j : α, f (twoCopyTensorWord (a := α) i j) := by
      rw [Fintype.sum_prod_type]; rfl

/-- The two-copy partial swap `I_{A₂A₂'} ⊗ F_{A₁A₁'}` in recursive
`TensorPower` coordinates [`lem:haar-help`]. -/
private def decouplingTwoCopyFlip : CMatrix (TensorPower (Prod a1 a2) 2) :=
  twoCopySideOperator (a := a1) (e := a2)
    (tensorPowerSwapMatrix_two (a := a1)) (1 : CMatrix (TensorPower a2 2))

/-- Entry-level contraction of the two-copy pairing against the partial swap:
summing the second copy of `X ⊗ X` against
`I_{A₂A₂'} ⊗ F_{A₁A₁'} ⊗ F_{RR'}` produces the indicator product displayed
on the right. -/
private theorem decouplingTwoCopy_entry_contract
    (X : CMatrix (Prod (Prod a1 a2) r))
    (i : a1) (m : a2) (k : r) (j : a1) (n : a2) (l : r) :
    (∑ y : TensorPower (Prod (Prod a1 a2) r) 2,
      tensorPowerKroneckerTwo (a := Prod (Prod a1 a2) r) X
          (twoCopyTensorWord (((i, m), k)) (((j, n), l))) y *
        twoCopySideOperator (a := Prod a1 a2) (e := r)
          (decouplingTwoCopyFlip (a1 := a1) (a2 := a2))
          (tensorPowerSwapMatrix_two (a := r)) y
          (twoCopyTensorWord (((i, m), k)) (((j, n), l)))) =
    ∑ i' : a1, ∑ m' : a2, ∑ k' : r, ∑ j' : a1, ∑ n' : a2, ∑ l' : r,
      X ((i, m), k) ((i', m'), k') * X ((j, n), l) ((j', n'), l') *
        (if j' = i then (if i' = j then (1 : ℂ) else 0) else 0) *
        (if m' = m then (if n' = n then (1 : ℂ) else 0) else 0) *
        (if l' = k then (if k' = l then (1 : ℂ) else 0) else 0) := by
  rw [sum_decouplingTwoCopyTensorWord (α := Prod (Prod a1 a2) r) (β := ℂ)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ => ?_
  refine Finset.sum_congr rfl fun m' _ => ?_
  refine Finset.sum_congr rfl fun k' _ => ?_
  refine Finset.sum_congr rfl fun j' _ => ?_
  refine Finset.sum_congr rfl fun n' _ => ?_
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [tensorPowerKroneckerTwo_apply_twoCopyTensorWord]
  rw [twoCopySideOperator_apply_twoCopyTensorWord]
  simp only [decouplingTwoCopyFlip]
  rw [twoCopySideOperator_apply_twoCopyTensorWord]
  simp only [tensorPowerSwapMatrix_two_apply_twoCopyTensorWord,
    one_apply_twoCopyTensorWord]
  ring

/-- The six delta sums from `decouplingTwoCopy_entry_contract` collapse to the
single surviving pairing term. -/
private theorem decouplingTwoCopy_delta_eliminate
    (X : CMatrix (Prod (Prod a1 a2) r))
    (i : a1) (m : a2) (k : r) (j : a1) (n : a2) (l : r) :
    (∑ i' : a1, ∑ m' : a2, ∑ k' : r, ∑ j' : a1, ∑ n' : a2, ∑ l' : r,
      X ((i, m), k) ((i', m'), k') * X ((j, n), l) ((j', n'), l') *
        (if j' = i then (if i' = j then (1 : ℂ) else 0) else 0) *
        (if m' = m then (if n' = n then (1 : ℂ) else 0) else 0) *
        (if l' = k then (if k' = l then (1 : ℂ) else 0) else 0)) =
    X ((i, m), k) ((j, m), l) * X ((j, n), l) ((i, n), k) := by
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single l]
      · rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single n]
          · rw [Finset.sum_eq_single k]
            · simp
            · intro b _ hb
              simp [hb]
            · intro h
              exact absurd (Finset.mem_univ k) h
          · intro b _ hb
            simp [hb]
          · intro h
            exact absurd (Finset.mem_univ n) h
        · intro b _ hb
          simp [hb]
        · intro h
          exact absurd (Finset.mem_univ i) h
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd (Finset.mem_univ l) h
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ m) h
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Two-copy expansion of the partial-trace square trace: pairing
`ρ^⊗2` against `I_{A₂A₂'} ⊗ F_{A₁A₁'} ⊗ F_{RR'}` gives the six-index sum
that is also obtained by expanding `Tr[σ²]` entrywise. -/
private theorem decouplingTwoCopyPairing_expansion
    (X : CMatrix (Prod (Prod a1 a2) r)) :
    (tensorPowerKroneckerTwo (a := Prod (Prod a1 a2) r) X *
      twoCopySideOperator (a := Prod a1 a2) (e := r)
        (decouplingTwoCopyFlip (a1 := a1) (a2 := a2))
        (tensorPowerSwapMatrix_two (a := r))).trace =
      ∑ i : a1, ∑ m : a2, ∑ k : r, ∑ j : a1, ∑ n : a2, ∑ l : r,
        X ((i, m), k) ((j, m), l) * X ((j, n), l) ((i, n), k) := by
  rw [Matrix.trace, sum_decouplingTwoCopyTensorWord (β := ℂ)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  change (tensorPowerKroneckerTwo (a := Prod (Prod a1 a2) r) X *
      twoCopySideOperator (a := Prod a1 a2) (e := r)
        (decouplingTwoCopyFlip (a1 := a1) (a2 := a2))
        (tensorPowerSwapMatrix_two (a := r)))
      (twoCopyTensorWord (((i, m), k)) (((j, n), l)))
      (twoCopyTensorWord (((i, m), k)) (((j, n), l))) =
    X ((i, m), k) ((j, m), l) * X ((j, n), l) ((i, n), k)
  rw [Matrix.mul_apply]
  rw [decouplingTwoCopy_entry_contract]
  rw [decouplingTwoCopy_delta_eliminate]

/-- The `A₂` partial trace of an ambient `((A₁ × A₂) × R)` matrix, written as
a matrix on `A₁ × R`. -/
private def decouplingPartialTraceA2 (X : CMatrix (Prod (Prod a1 a2) r)) :
    CMatrix (Prod a1 r) :=
  fun j j' => ∑ m : a2, X ((j.1, m), j.2) ((j'.1, m), j'.2)

/-- The decoupled marginal is the `A₂` partial trace of the conjugated
matrix. -/
private theorem decouplingSigma_eq_partialTraceA2
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    decouplingSigma ρ U = decouplingPartialTraceA2 (decouplingConjugatedMatrix ρ U) :=
  rfl

omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
/-- Entrywise expansion of `Tr[(Tr_{A₂} X)²]` into a six-index sum. -/
private theorem decouplingPartialTraceA2_mul_self_trace
    (X : CMatrix (Prod (Prod a1 a2) r)) :
    (decouplingPartialTraceA2 (a1 := a1) (a2 := a2) (r := r) X *
        decouplingPartialTraceA2 (a1 := a1) (a2 := a2) (r := r) X).trace =
      ∑ i : a1, ∑ k : r, ∑ j : a1, ∑ l : r, ∑ m : a2, ∑ n : a2,
        X ((i, m), k) ((j, m), l) * X ((j, n), l) ((i, n), k) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  change (∑ m : a2, X ((i, m), k) ((j, m), l)) *
      (∑ n : a2, X ((j, n), l) ((i, n), k)) =
    ∑ m : a2, ∑ n : a2, X ((i, m), k) ((j, m), l) * X ((j, n), l) ((i, n), k)
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
/-- Reordering of the six-index sums between the `Tr[σ²]` expansion and the
two-copy pairing expansion. -/
private theorem decouplingTwoCopy_pairing_sixSum_bridge
    {M : Type*} [AddCommMonoid M]
    (f : a1 → a2 → r → a1 → a2 → r → M) :
    (∑ i : a1, ∑ m : a2, ∑ k : r, ∑ j : a1, ∑ n : a2, ∑ l : r, f i m k j n l) =
      (∑ i : a1, ∑ k : r, ∑ j : a1, ∑ l : r, ∑ m : a2, ∑ n : a2,
        f i m k j n l) := by
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, k]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, k, 2, j]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, k, 2, j, 2, n]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, k, 2, j]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, k, 2, j, 2, l]; rw [Finset.sum_comm]

/-- Pointwise squared-trace identity: `Tr[σ(U)²]` is the two-copy pairing of
the conjugated state with `I_{A₂A₂'} ⊗ F_{A₁A₁'} ⊗ F_{RR'}`
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1288-1390]. -/
private theorem decouplingSigma_mul_self_trace_eq_twoCopyPairing
    (X : CMatrix (Prod (Prod a1 a2) r)) :
    (decouplingPartialTraceA2 (a1 := a1) (a2 := a2) (r := r) X *
        decouplingPartialTraceA2 (a1 := a1) (a2 := a2) (r := r) X).trace =
      (tensorPowerKroneckerTwo (a := Prod (Prod a1 a2) r) X *
        twoCopySideOperator (a := Prod a1 a2) (e := r)
          (decouplingTwoCopyFlip (a1 := a1) (a2 := a2))
          (tensorPowerSwapMatrix_two (a := r))).trace := by
  rw [decouplingPartialTraceA2_mul_self_trace]
  rw [decouplingTwoCopyPairing_expansion]
  exact (decouplingTwoCopy_pairing_sixSum_bridge
    (fun i m k j n l => X ((i, m), k) ((j, m), l) * X ((j, n), l) ((i, n), k))).symm

/-! ## Two-copy trace evaluations

The pointwise identity is averaged over `U`, which requires moving the
conjugating unitaries onto the partial-swap operator, turning the average into
the two-copy unitary twirl. This section collects the structural lemmas for
that move (multiplicativity of the two-copy Kronecker symbol `tPK`) and the
trace evaluations that produce the BCR coefficients. -/

/-- The two-copy Kronecker symbol `tPK` of the identity is the identity. -/
private theorem decouplingTPK_one {α : Type*} [Fintype α] [DecidableEq α] :
    tensorPowerKroneckerTwo (a := α) (1 : CMatrix α) = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [tensorPowerKroneckerTwo]
  · have hcoord :
        tensorPowerEquiv (a := α) 2 x 0 ≠ tensorPowerEquiv (a := α) 2 y 0 ∨
          tensorPowerEquiv (a := α) 2 x 1 ≠ tensorPowerEquiv (a := α) 2 y 1 := by
      by_contra h
      push Not at h
      apply hxy
      apply (tensorPowerEquiv (a := α) 2).injective
      funext i
      fin_cases i <;> simp [h]
    rcases hcoord with h0 | h1
    · simp [tensorPowerKroneckerTwo, Matrix.one_apply, h0, hxy]
    · by_cases h0 : tensorPowerEquiv (a := α) 2 x 0 = tensorPowerEquiv (a := α) 2 y 0
      · simp [tensorPowerKroneckerTwo, Matrix.one_apply, h0, h1, hxy]
      · simp [tensorPowerKroneckerTwo, Matrix.one_apply, h0, hxy]

omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
/-- The two-copy Kronecker symbol `tPK` commutes with the star. -/
private theorem decouplingTPK_star {α : Type*} [Fintype α] [DecidableEq α]
    (M : CMatrix α) :
    tensorPowerKroneckerTwo (a := α) (star M) =
      star (tensorPowerKroneckerTwo (a := α) M) := by
  ext x y
  simp [tensorPowerKroneckerTwo, Matrix.star_apply]

omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
private theorem decouplingTensorPowerProdEquiv_fst_apply {α : Type*} {ε : Type w}
    [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε]
    (n : ℕ) (z : TensorPower (Prod α ε) n) (i : Fin n) :
    tensorPowerEquiv n ((tensorPowerProdEquiv α ε n z).1) i =
      (tensorPowerEquiv n z i).1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      cases z with
      | mk _ tail =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
            simp [tensorPowerProdEquiv, tensorPowerEquiv]
            exact ih tail i

omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
private theorem decouplingTensorPowerProdEquiv_snd_apply {α : Type*} {ε : Type w}
    [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε]
    (n : ℕ) (z : TensorPower (Prod α ε) n) (i : Fin n) :
    tensorPowerEquiv n ((tensorPowerProdEquiv α ε n z).2) i =
      (tensorPowerEquiv n z i).2 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      cases z with
      | mk _ tail =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
            simp [tensorPowerProdEquiv, tensorPowerEquiv]
            exact ih tail i

omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
/-- A Kronecker product with an identity factor splits under `tPK`. -/
private theorem decouplingTPK_kronecker_one {α : Type*} {ε : Type*}
    [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε] (A : CMatrix α) :
    tensorPowerKroneckerTwo (a := Prod α ε) (Matrix.kronecker A (1 : CMatrix ε)) =
      twoCopySideOperator (a := α) (e := ε) (tensorPowerKroneckerTwo (a := α) A)
        (1 : CMatrix (TensorPower ε 2)) := by
  rw [show tensorPowerKroneckerTwo (a := Prod α ε) (Matrix.kronecker A (1 : CMatrix ε)) =
      twoCopySideOperator (a := α) (e := ε) (tensorPowerKroneckerTwo (a := α) A)
        (tensorPowerKroneckerTwo (a := ε) (1 : CMatrix ε)) from ?_]
  · rw [decouplingTPK_one]
  · ext x y
    simp [twoCopySideOperator, twoCopyProdReindex, Matrix.kronecker,
      tensorPowerKroneckerTwo, decouplingTensorPowerProdEquiv_fst_apply]
    rw [decouplingTensorPowerProdEquiv_snd_apply (α := α) (ε := ε) 2 x 0,
      decouplingTensorPowerProdEquiv_snd_apply (α := α) (ε := ε) 2 y 0,
      decouplingTensorPowerProdEquiv_snd_apply (α := α) (ε := ε) 2 x 1,
      decouplingTensorPowerProdEquiv_snd_apply (α := α) (ε := ε) 2 y 1]
    ring

omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
/-- On two copies, the unitary tensor-power matrix is the two-copy Kronecker
symbol of the defining matrix. -/
private theorem decouplingTPK_unitaryTensorPowerMatrix_two {α : Type*}
    [Fintype α] [DecidableEq α] (U : Matrix.unitaryGroup α ℂ) :
    tensorPowerKroneckerTwo (a := α) (U : CMatrix α) =
      (unitaryTensorPowerMatrix U 2 : CMatrix (TensorPower α 2)) := by
  ext x y
  rw [unitaryTensorPowerMatrix_apply_eq_fin_prod]
  simp [tensorPowerKroneckerTwo, Fin.prod_univ_two]

omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
/-- The star of a Kronecker product with an identity factor. -/
private theorem decouplingStar_kronecker_one {α : Type*} {ε : Type*}
    [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε] (A : CMatrix α) :
    star (Matrix.kronecker A (1 : CMatrix ε)) =
      Matrix.kronecker (star A) (1 : CMatrix ε) := by
  ext x y
  simp only [Matrix.star_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  split_ifs with h <;> simp_all [eq_comm]

omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
/-- The trace is invariant under reindexing by an equivalence. -/
private theorem decouplingTrace_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (M : Matrix n n ℂ) :
    (M.submatrix e e).trace = M.trace := by
  rw [Matrix.trace, Matrix.trace]
  exact Fintype.sum_equiv e (fun i => M (e i) (e i)) (fun j => M j j) (fun _ => rfl)


omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
/-- The two-copy side operator is multiplicative in both factors. -/
private theorem decouplingTwoCopySideOperator_mul {α : Type*} {ε : Type*}
    [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε]
    (G G' : CMatrix (TensorPower α 2)) (H H' : CMatrix (TensorPower ε 2)) :
    twoCopySideOperator (a := α) (e := ε) G H *
        twoCopySideOperator (a := α) (e := ε) G' H' =
      twoCopySideOperator (a := α) (e := ε) (G * G') (H * H') := by
  ext x y
  rw [← twoCopyTensorWord_coords (a := Prod α ε) x,
    ← twoCopyTensorWord_coords (a := Prod α ε) y]
  simp [twoCopySideOperator, twoCopyProdReindex, Matrix.mul_apply, Matrix.kronecker,
    Finset.mul_sum, Finset.sum_mul]
  let X := tensorPowerProdEquiv α ε 2 x
  let Y := tensorPowerProdEquiv α ε 2 y
  calc
    (∑ z : TensorPower (Prod α ε) 2,
      G X.1 ((tensorPowerProdEquiv α ε 2 z).1) *
          H X.2 ((tensorPowerProdEquiv α ε 2 z).2) *
        (G' ((tensorPowerProdEquiv α ε 2 z).1) Y.1 *
          H' ((tensorPowerProdEquiv α ε 2 z).2) Y.2)) =
      ∑ p : TensorPower α 2 × TensorPower ε 2,
        G X.1 p.1 * H X.2 p.2 * (G' p.1 Y.1 * H' p.2 Y.2) := by
        exact Fintype.sum_equiv (tensorPowerProdEquiv α ε 2)
          (fun z : TensorPower (Prod α ε) 2 =>
            G X.1 ((tensorPowerProdEquiv α ε 2 z).1) *
                H X.2 ((tensorPowerProdEquiv α ε 2 z).2) *
              (G' ((tensorPowerProdEquiv α ε 2 z).1) Y.1 *
                H' ((tensorPowerProdEquiv α ε 2 z).2) Y.2))
          (fun p : TensorPower α 2 × TensorPower ε 2 =>
            G X.1 p.1 * H X.2 p.2 * (G' p.1 Y.1 * H' p.2 Y.2))
          (fun _ => rfl)
    _ = ∑ j : TensorPower ε 2, ∑ i : TensorPower α 2,
        G X.1 i * G' i Y.1 * (H X.2 j * H' j Y.2) := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        simp [mul_comm, mul_left_comm]

omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
/-- The trace of a two-copy side operator factors over the two registers. -/
private theorem decouplingTwoCopySideOperator_trace {α : Type*} {ε : Type*}
    [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε]
    (G : CMatrix (TensorPower α 2)) (H : CMatrix (TensorPower ε 2)) :
    (twoCopySideOperator (a := α) (e := ε) G H).trace = G.trace * H.trace := by
  rw [twoCopySideOperator, twoCopyProdReindex, decouplingTrace_submatrix_equiv]
  exact Matrix.trace_kronecker G H

omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
/-- The two-copy swap matrix has trace equal to the dimension. -/
private theorem decouplingTensorPowerSwapMatrix_two_trace {α : Type*}
    [Fintype α] [DecidableEq α] :
    (tensorPowerSwapMatrix_two (a := α)).trace = (Fintype.card α : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [sum_decouplingTwoCopyTensorWord (β := ℂ)]
  simp only [tensorPowerSwapMatrix_two_apply_twoCopyTensorWord]
  simp

omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
private theorem decouplingTensorPowerSwapMatrix_two_mul_self {α : Type*}
    [Fintype α] [DecidableEq α] :
    tensorPowerSwapMatrix_two (a := α) * tensorPowerSwapMatrix_two (a := α) = 1 :=
  tensorPowerSwapMatrix_two_sq (a := α)

/-- Trace of the two-copy partial swap `I_{A₂A₂'} ⊗ F_{A₁A₁'}`. -/
private theorem decouplingTwoCopyFlip_trace :
    (decouplingTwoCopyFlip (a1 := a1) (a2 := a2)).trace =
      (Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) ^ 2 := by
  rw [decouplingTwoCopyFlip, decouplingTwoCopySideOperator_trace,
    decouplingTensorPowerSwapMatrix_two_trace, Matrix.trace_one, tensorPower_card]
  push_cast
  ring

/-- Trace of the full two-copy swap against the partial swap:
`Tr[F_A · (I_{A₂A₂'} ⊗ F_{A₁A₁'})] = |A₁|² |A₂|`. -/
private theorem decouplingFullSwap_mul_twoCopyFlip_trace :
    (tensorPowerSwapMatrix_two (a := Prod a1 a2) *
        decouplingTwoCopyFlip (a1 := a1) (a2 := a2)).trace =
      (Fintype.card a1 : ℂ) ^ 2 * (Fintype.card a2 : ℂ) := by
  rw [tensorPowerSwapMatrix_two_prod_eq_twoCopySideOperator]
  rw [show twoCopySideOperator (a := a1) (e := a2)
        (tensorPowerSwapMatrix_two (a := a1)) (tensorPowerSwapMatrix_two (a := a2)) *
        decouplingTwoCopyFlip (a1 := a1) (a2 := a2) =
      twoCopySideOperator (a := a1) (e := a2)
        (tensorPowerSwapMatrix_two (a := a1) * tensorPowerSwapMatrix_two (a := a1))
        (tensorPowerSwapMatrix_two (a := a2) * 1) from by
    rw [decouplingTwoCopyFlip, decouplingTwoCopySideOperator_mul]]
  rw [decouplingTensorPowerSwapMatrix_two_mul_self, Matrix.mul_one,
    decouplingTwoCopySideOperator_trace, Matrix.trace_one,
    decouplingTensorPowerSwapMatrix_two_trace, tensorPower_card]
  push_cast
  ring

/-- Trace of the symmetric two-copy projection against the partial swap. -/
private theorem decouplingSymmetric_mul_twoCopyFlip_trace :
    (symmetricProjectionMatrix (a := Prod a1 a2) 2 *
        decouplingTwoCopyFlip (a1 := a1) (a2 := a2)).trace =
      (1 / 2 : ℂ) * ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) ^ 2 +
        (Fintype.card a1 : ℂ) ^ 2 * (Fintype.card a2 : ℂ)) := by
  rw [symmetricProjectionMatrix_two_eq_half_one_add_swap]
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_add, decouplingTwoCopyFlip_trace,
    decouplingFullSwap_mul_twoCopyFlip_trace]
  ring

/-- Trace of the antisymmetric two-copy projection against the partial swap. -/
private theorem decouplingAntisymmetric_mul_twoCopyFlip_trace :
    (antisymmetricProjectionMatrix_two (a := Prod a1 a2) *
        decouplingTwoCopyFlip (a1 := a1) (a2 := a2)).trace =
      (1 / 2 : ℂ) * ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) ^ 2 -
        (Fintype.card a1 : ℂ) ^ 2 * (Fintype.card a2 : ℂ)) := by
  rw [antisymmetricProjectionMatrix_two_eq_half_one_sub_swap]
  rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_sub, decouplingTwoCopyFlip_trace,
    decouplingFullSwap_mul_twoCopyFlip_trace]
  ring

/-! ## Averaging the pointwise pairing

The pointwise pairing of the previous sections is averaged by moving the
conjugating unitaries onto the partial-swap operator, which turns the Haar
average into the two-copy unitary twirl. -/

/-- Left factor `U ⊗ 1_R` of the `A`-side conjugation on the full `(A × R)`
register. -/
private def decouplingConjugationLeft (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    CMatrix (Prod (Prod a1 a2) r) :=
  Matrix.kronecker (U : CMatrix (Prod a1 a2)) (1 : CMatrix r)

/-- The conjugated matrix is the left-right sandwich by `U ⊗ 1_R`. -/
private theorem decouplingConjugatedMatrix_eq_left
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    decouplingConjugatedMatrix ρ U =
      decouplingConjugationLeft U * ρ.matrix * star (decouplingConjugationLeft U) := by
  unfold decouplingConjugatedMatrix decouplingConjugationLeft
  rw [decouplingStar_kronecker_one]

/-- The two-copy Kronecker symbol of the conjugated state factors through the
two-copy unitary tensor power. -/
private theorem decouplingTwoCopy_tPK_conjugated
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    tensorPowerKroneckerTwo (a := Prod (Prod a1 a2) r) (decouplingConjugatedMatrix ρ U) =
      twoCopySideOperator (a := Prod a1 a2) (e := r)
          ((unitaryTensorPowerMatrix U 2 : CMatrix (TensorPower (Prod a1 a2) 2)))
          (1 : CMatrix (TensorPower r 2)) *
        tensorPowerKroneckerTwo (a := Prod (Prod a1 a2) r) ρ.matrix *
        twoCopySideOperator (a := Prod a1 a2) (e := r)
          (star (unitaryTensorPowerMatrix U 2 : CMatrix (TensorPower (Prod a1 a2) 2)))
          (1 : CMatrix (TensorPower r 2)) := by
  rw [decouplingConjugatedMatrix_eq_left, ← tensorPowerKroneckerTwo_mul,
    ← tensorPowerKroneckerTwo_mul]
  rw [decouplingConjugationLeft, decouplingTPK_kronecker_one]
  rw [decouplingStar_kronecker_one, decouplingTPK_kronecker_one,
    decouplingTPK_star, decouplingTPK_unitaryTensorPowerMatrix_two]

/-- Two-copy side operators multiply with identity side factors. -/
private theorem decouplingTwoCopySideOperator_three_mul {α : Type*} {ε : Type*}
    [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε]
    (X Y Z : CMatrix (TensorPower α 2)) (H : CMatrix (TensorPower ε 2)) :
    twoCopySideOperator (a := α) (e := ε) X (1 : CMatrix (TensorPower ε 2)) *
        (twoCopySideOperator (a := α) (e := ε) Y H *
          twoCopySideOperator (a := α) (e := ε) Z (1 : CMatrix (TensorPower ε 2))) =
      twoCopySideOperator (a := α) (e := ε) (X * Y * Z) H := by
  rw [decouplingTwoCopySideOperator_mul, decouplingTwoCopySideOperator_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

/-- The pointwise pairing after moving the conjugating unitaries across the
trace cycle, written as the two-copy twirl integrand at `U⁻¹`. -/
private theorem decouplingSigma_mul_self_trace_eq_twirlIntegrand
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    (decouplingSigma ρ U * decouplingSigma ρ U).trace =
      (tensorPowerKroneckerTwo (a := Prod (Prod a1 a2) r) ρ.matrix *
        twoCopySideOperator (a := Prod a1 a2) (e := r)
          (unitaryTwirlIntegrand (a := Prod a1 a2) 2
            (decouplingTwoCopyFlip (a1 := a1) (a2 := a2)) U⁻¹)
          (tensorPowerSwapMatrix_two (a := r))).trace := by
  rw [decouplingSigma_eq_partialTraceA2,
    decouplingSigma_mul_self_trace_eq_twoCopyPairing (X := decouplingConjugatedMatrix ρ U),
    decouplingTwoCopy_tPK_conjugated]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm
    (twoCopySideOperator (a := Prod a1 a2) (e := r)
      ((unitaryTensorPowerMatrix U 2 : CMatrix (TensorPower (Prod a1 a2) 2)))
      (1 : CMatrix (TensorPower r 2)))
    (tensorPowerKroneckerTwo (a := Prod (Prod a1 a2) r) ρ.matrix *
      (twoCopySideOperator (a := Prod a1 a2) (e := r)
        (star (unitaryTensorPowerMatrix U 2 : CMatrix (TensorPower (Prod a1 a2) 2)))
        (1 : CMatrix (TensorPower r 2)) *
        twoCopySideOperator (a := Prod a1 a2) (e := r)
          (decouplingTwoCopyFlip (a1 := a1) (a2 := a2))
          (tensorPowerSwapMatrix_two (a := r))))]
  simp only [Matrix.mul_assoc]
  rw [decouplingTwoCopySideOperator_three_mul]
  have hstar : star (unitaryTensorPowerMatrix U 2 : CMatrix (TensorPower (Prod a1 a2) 2)) =
      (unitaryTensorPowerMatrix U⁻¹ 2 : CMatrix (TensorPower (Prod a1 a2) 2)) := by
    rw [Matrix.star_eq_conjTranspose, unitaryTensorPowerMatrix_conjTranspose]
  rw [hstar]
  congr 1
  rw [unitaryTwirlIntegrand]
  have hstar' : star (unitaryTensorPowerMatrix U⁻¹ 2 : CMatrix (TensorPower (Prod a1 a2) 2)) =
      (unitaryTensorPowerMatrix U 2 : CMatrix (TensorPower (Prod a1 a2) 2)) := by
    rw [Matrix.star_eq_conjTranspose, unitaryTensorPowerMatrix_conjTranspose]
    simp
  rw [hstar']



/-- The unitary group of a finite-dimensional complex matrix algebra is second
countable. -/
private instance decouplingUnitaryGroupSecondCountableTopology {ι : Type u}
    [Fintype ι] [DecidableEq ι] :
    SecondCountableTopology (Matrix.unitaryGroup ι ℂ) := by
  have : SecondCountableTopology (Matrix ι ι ℂ) := by
    change SecondCountableTopology (ι → ι → ℂ)
    infer_instance
  change SecondCountableTopology ({x // x ∈ (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))})
  infer_instance

/-- The unitary Haar measure is invariant under right multiplication. -/
private instance decouplingUnitaryHaarMeasure_isMulRightInvariant {ι : Type u}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Measure.IsMulRightInvariant (unitaryHaarMeasure (a := ι)) := by
  refine ⟨?_⟩
  intro g
  let K0 : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup ι ℂ) := ⊤
  have hmass : (Measure.map (fun U : Matrix.unitaryGroup ι ℂ => U * g)
        (unitaryHaarMeasure (a := ι))) K0 = 1 := by
    rw [Measure.map_apply]
    · change (unitaryHaarMeasure (a := ι)) Set.univ = 1
      exact unitaryHaarMeasure_univ (a := ι)
    · exact continuous_mul_const g |>.measurable
    · exact K0.isCompact.measurableSet
  have hhaar := (Measure.haarMeasure_eq_iff K0
    (Measure.map (fun U : Matrix.unitaryGroup ι ℂ => U * g)
      (unitaryHaarMeasure (a := ι)))).2 hmass
  simpa [unitaryHaarMeasure, K0] using hhaar.symm

/-- The unitary Haar measure is invariant under inversion. -/
private instance decouplingUnitaryHaarMeasure_isInvInvariant {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Measure.IsInvInvariant (unitaryHaarMeasure (a := ι)) := by
  refine ⟨?_⟩
  let K0 : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup ι ℂ) := ⊤
  have hmass : (unitaryHaarMeasure (a := ι)).inv K0 = 1 := by
    rw [Measure.inv_def, Measure.map_apply]
    · change (unitaryHaarMeasure (a := ι)) Set.univ = 1
      exact unitaryHaarMeasure_univ (a := ι)
    · exact measurable_inv
    · exact K0.isCompact.measurableSet
  have hhaar := (Measure.haarMeasure_eq_iff K0 (unitaryHaarMeasure (a := ι)).inv).2 hmass
  simpa [unitaryHaarMeasure, K0] using hhaar.symm

/-- Continuous linear functional pairing a two-copy operator with the state and
the `R`-side swap. -/
private noncomputable def decouplingTwoCopyTraceCLM
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    CMatrix (TensorPower (Prod a1 a2) 2) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun G =>
        (tensorPowerKroneckerTwo (a := Prod (Prod a1 a2) r) ρ.matrix *
          twoCopySideOperator (a := Prod a1 a2) (e := r) G
            (tensorPowerSwapMatrix_two (a := r))).trace
       map_add' := by
        intro G G'
        rw [twoCopySideOperator_add_left, Matrix.mul_add, Matrix.trace_add]
       map_smul' := by
        intro c G
        change (tensorPowerKroneckerTwo (a := Prod (Prod a1 a2) r) ρ.matrix *
            twoCopySideOperator (a := Prod a1 a2) (e := r) ((c : ℂ) • G)
              (tensorPowerSwapMatrix_two (a := r))).trace =
          c • (tensorPowerKroneckerTwo (a := Prod (Prod a1 a2) r) ρ.matrix *
            twoCopySideOperator (a := Prod a1 a2) (e := r) G
              (tensorPowerSwapMatrix_two (a := r))).trace
        rw [twoCopySideOperator_smul_left, Matrix.mul_smul, Matrix.trace_smul]
        rfl } :
      CMatrix (TensorPower (Prod a1 a2) 2) →ₗ[ℝ] ℂ)

/-- The Haar average of the squared decoupled marginal equals the two-copy
trace pairing against the two-copy unitary twirl of the partial swap
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1288-1390]. -/
private theorem decouplingSigma_mul_self_integral_eq_twirl
    [Nonempty a1] [Nonempty a2]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        (decouplingSigma ρ U * decouplingSigma ρ U).trace
      ∂unitaryHaarMeasure (a := Prod a1 a2)) =
      (tensorPowerKroneckerTwo (a := Prod (Prod a1 a2) r) ρ.matrix *
        twoCopySideOperator (a := Prod a1 a2) (e := r)
          (unitaryTwirl (a := Prod a1 a2) 2 (decouplingTwoCopyFlip (a1 := a1) (a2 := a2)))
          (tensorPowerSwapMatrix_two (a := r))).trace := by
  let L := decouplingTwoCopyTraceCLM (a1 := a1) (a2 := a2) (r := r) ρ
  have hcont : Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      unitaryTwirlIntegrand (a := Prod a1 a2) 2
        (decouplingTwoCopyFlip (a1 := a1) (a2 := a2)) U⁻¹ := by
    refine (unitaryTwirl_integrand_continuous (a := Prod a1 a2) 2
      (decouplingTwoCopyFlip (a1 := a1) (a2 := a2))).comp ?_
    exact continuous_inv
  have hint : Integrable (fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      unitaryTwirlIntegrand (a := Prod a1 a2) 2
        (decouplingTwoCopyFlip (a1 := a1) (a2 := a2)) U⁻¹)
      (unitaryHaarMeasure (a := Prod a1 a2)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        (decouplingSigma ρ U * decouplingSigma ρ U).trace
        ∂unitaryHaarMeasure (a := Prod a1 a2)) =
      ∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        L (unitaryTwirlIntegrand (a := Prod a1 a2) 2
          (decouplingTwoCopyFlip (a1 := a1) (a2 := a2)) U⁻¹)
        ∂unitaryHaarMeasure (a := Prod a1 a2) := by
        apply integral_congr_ae
        filter_upwards with U
        exact decouplingSigma_mul_self_trace_eq_twirlIntegrand ρ U
    _ = L (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        unitaryTwirlIntegrand (a := Prod a1 a2) 2
          (decouplingTwoCopyFlip (a1 := a1) (a2 := a2)) U⁻¹
        ∂unitaryHaarMeasure (a := Prod a1 a2)) :=
        L.integral_comp_comm hint
    _ = L (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        unitaryTwirlIntegrand (a := Prod a1 a2) 2
          (decouplingTwoCopyFlip (a1 := a1) (a2 := a2)) U
        ∂unitaryHaarMeasure (a := Prod a1 a2)) := by
        rw [MeasureTheory.integral_inv_eq_self]
    _ = L (unitaryTwirl (a := Prod a1 a2) 2
          (decouplingTwoCopyFlip (a1 := a1) (a2 := a2))) := by
        rw [unitaryTwirl]
    _ = (tensorPowerKroneckerTwo (a := Prod (Prod a1 a2) r) ρ.matrix *
        twoCopySideOperator (a := Prod a1 a2) (e := r)
          (unitaryTwirl (a := Prod a1 a2) 2 (decouplingTwoCopyFlip (a1 := a1) (a2 := a2)))
          (tensorPowerSwapMatrix_two (a := r))).trace := rfl


/-- The two-copy twirl of the partial swap, decomposed into the symmetric and
antisymmetric projections with the `lem:haar-help` coefficients. -/
private theorem decouplingUnitaryTwirl_two_flip [Nontrivial (Prod a1 a2)] :
    unitaryTwirl (a := Prod a1 a2) 2 (decouplingTwoCopyFlip (a1 := a1) (a2 := a2)) =
      (((Fintype.card a1 : ℂ) + (Fintype.card a2 : ℂ)) /
          ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) + 1)) •
        symmetricProjectionMatrix (a := Prod a1 a2) 2 +
      (((Fintype.card a2 : ℂ) - (Fintype.card a1 : ℂ)) /
          ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) - 1)) •
        antisymmetricProjectionMatrix_two (a := Prod a1 a2) := by
  rw [unitaryTwirl_two_eq_symmetric_antisymmetric_trace_decomposition]
  rw [decouplingSymmetric_mul_twoCopyFlip_trace,
    decouplingAntisymmetric_mul_twoCopyFlip_trace,
    symmetricProjectionMatrix_two_trace, antisymmetricProjectionMatrix_two_trace,
    Fintype.card_prod]
  have h1 : (Fintype.card a1 : ℂ) ≠ 0 := by
    have hpos : 0 < Fintype.card a1 :=
      Fintype.card_pos_iff.mpr ⟨(Classical.arbitrary (Prod a1 a2)).1⟩
    exact_mod_cast Nat.pos_iff_ne_zero.mp hpos
  have h2 : (Fintype.card a2 : ℂ) ≠ 0 := by
    have hpos : 0 < Fintype.card a2 :=
      Fintype.card_pos_iff.mpr ⟨(Classical.arbitrary (Prod a1 a2)).2⟩
    exact_mod_cast Nat.pos_iff_ne_zero.mp hpos
  push_cast
  congr 1
  · congr 1
    field_simp
    ring
  · congr 1
    field_simp

/-! ## The `lem:haar-help` second-moment coefficients

The two-copy trace estimates combine into the BCR second-moment coefficients
`α = |A₁|(|A₂|² - 1)/(|A|² - 1)` for `Tr[ρ_R²]` and
`β = |A₂|(|A₁|² - 1)/(|A|² - 1)` for `Tr[ρ²]`. -/

/-- The BCR `lem:haar-help` coefficient of `Tr[ρ_R²]`. -/
noncomputable def decouplingSecondMomentAlpha : ℝ :=
  (Fintype.card a1 : ℝ) * ((Fintype.card a2 : ℝ) ^ 2 - 1) /
    (((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ)) ^ 2 - 1)

/-- The BCR `lem:haar-help` coefficient of `Tr[ρ²]`. -/
noncomputable def decouplingSecondMomentBeta : ℝ :=
  (Fintype.card a2 : ℝ) * ((Fintype.card a1 : ℝ) ^ 2 - 1) /
    (((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ)) ^ 2 - 1)

omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
/-- The two-copy side operator respects subtraction in its first argument. -/
private theorem decouplingTwoCopySideOperator_sub_left {α : Type*} {ε : Type*}
    [Fintype α] [DecidableEq α] [Fintype ε] [DecidableEq ε]
    (G G' : CMatrix (TensorPower α 2)) (H : CMatrix (TensorPower ε 2)) :
    twoCopySideOperator (a := α) (e := ε) (G - G') H =
      twoCopySideOperator (a := α) (e := ε) G H -
        twoCopySideOperator (a := α) (e := ε) G' H := by
  ext x y
  simp [twoCopySideOperator, twoCopyProdReindex, Matrix.kronecker]
  ring

/-- Trace pairing against the symmetric two-copy projection. -/
private theorem decouplingPairing_symmetric
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    (tensorPowerKroneckerTwo (a := Prod (Prod a1 a2) r) ρ.matrix *
      twoCopySideOperator (a := Prod a1 a2) (e := r)
        (symmetricProjectionMatrix (a := Prod a1 a2) 2)
        (tensorPowerSwapMatrix_two (a := r))).trace =
      (1 / 2 : ℂ) * ((decouplingRMarginal ρ * decouplingRMarginal ρ).trace +
        (ρ.matrix * ρ.matrix).trace) := by
  rw [symmetricProjectionMatrix_two_eq_half_one_add_swap]
  rw [twoCopySideOperator_smul_left, Matrix.mul_smul, Matrix.trace_smul]
  rw [twoCopySideOperator_add_left, Matrix.mul_add, Matrix.trace_add]
  rw [tensorPowerKroneckerTwo_prod_mul_one_swap_trace,
    tensorPowerKroneckerTwo_prod_mul_full_swap_trace]
  simp [decouplingRMarginal, smul_eq_mul]

/-- Trace pairing against the antisymmetric two-copy projection. -/
private theorem decouplingPairing_antisymmetric
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    (tensorPowerKroneckerTwo (a := Prod (Prod a1 a2) r) ρ.matrix *
      twoCopySideOperator (a := Prod a1 a2) (e := r)
        (antisymmetricProjectionMatrix_two (a := Prod a1 a2))
        (tensorPowerSwapMatrix_two (a := r))).trace =
      (1 / 2 : ℂ) * ((decouplingRMarginal ρ * decouplingRMarginal ρ).trace -
        (ρ.matrix * ρ.matrix).trace) := by
  rw [antisymmetricProjectionMatrix_two_eq_half_one_sub_swap]
  rw [twoCopySideOperator_smul_left, Matrix.mul_smul, Matrix.trace_smul]
  rw [decouplingTwoCopySideOperator_sub_left, Matrix.mul_sub, Matrix.trace_sub]
  rw [tensorPowerKroneckerTwo_prod_mul_one_swap_trace,
    tensorPowerKroneckerTwo_prod_mul_full_swap_trace]
  simp [decouplingRMarginal, smul_eq_mul]



omit [DecidableEq a1] [DecidableEq a2] in
/-- The scalar bookkeeping of `lem:haar-help`: the symmetric coefficient
`(c₊ + c₋)/2` is `α`. -/
private theorem decouplingSecondMomentAlpha_eq
    (h3 : ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) + 1) ≠ 0)
    (h4 : ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) - 1) ≠ 0)
    (h5 : ((Fintype.card a1 : ℂ) ^ 2 * (Fintype.card a2 : ℂ) ^ 2 - 1) ≠ 0) :
    ((((Fintype.card a1 : ℂ) + (Fintype.card a2 : ℂ)) /
          ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) + 1) +
        (((Fintype.card a2 : ℂ) - (Fintype.card a1 : ℂ)) /
          ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) - 1))) / 2) =
      ((decouplingSecondMomentAlpha (a1 := a1) (a2 := a2) : ℝ) : ℂ) := by
  rw [decouplingSecondMomentAlpha]
  push_cast
  field_simp [h3, h4, h5]
  ring

omit [DecidableEq a1] [DecidableEq a2] in
/-- The scalar bookkeeping of `lem:haar-help`: the antisymmetric coefficient
`(c₊ - c₋)/2` is `β`. -/
private theorem decouplingSecondMomentBeta_eq
    (h3 : ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) + 1) ≠ 0)
    (h4 : ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) - 1) ≠ 0)
    (h5 : ((Fintype.card a1 : ℂ) ^ 2 * (Fintype.card a2 : ℂ) ^ 2 - 1) ≠ 0) :
    ((((Fintype.card a1 : ℂ) + (Fintype.card a2 : ℂ)) /
          ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) + 1) -
        (((Fintype.card a2 : ℂ) - (Fintype.card a1 : ℂ)) /
          ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) - 1))) / 2) =
      ((decouplingSecondMomentBeta (a1 := a1) (a2 := a2) : ℝ) : ℂ) := by
  rw [decouplingSecondMomentBeta]
  push_cast
  field_simp [h3, h4, h5]
  ring

omit [DecidableEq a1] [DecidableEq a2] in
/-- The scalar bookkeeping of `lem:haar-help`: the twirl coefficients combine
into `α` and `β`. -/
private theorem decouplingSecondMoment_scalar (X Y : ℂ)
    (h3 : ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) + 1) ≠ 0)
    (h4 : ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) - 1) ≠ 0)
    (h5 : ((Fintype.card a1 : ℂ) ^ 2 * (Fintype.card a2 : ℂ) ^ 2 - 1) ≠ 0) :
    (((Fintype.card a1 : ℂ) + (Fintype.card a2 : ℂ)) /
          ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) + 1)) *
        ((1 / 2 : ℂ) * (X + Y)) +
      (((Fintype.card a2 : ℂ) - (Fintype.card a1 : ℂ)) /
          ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) - 1)) *
        ((1 / 2 : ℂ) * (X - Y)) =
      ((decouplingSecondMomentAlpha (a1 := a1) (a2 := a2) : ℝ) : ℂ) * X +
      ((decouplingSecondMomentBeta (a1 := a1) (a2 := a2) : ℝ) : ℂ) * Y := by
  rw [← decouplingSecondMomentAlpha_eq h3 h4 h5,
    ← decouplingSecondMomentBeta_eq h3 h4 h5]
  ring

/-- The BCR `lem:haar-help` second-moment identity: the Haar average of the
squared trace of the decoupled marginal is `α Tr[ρ_R²] + β Tr[ρ²]`
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1288-1390]. -/
theorem integral_decouplingSigma_mul_self_trace
    [Nonempty a1] [Nonempty a2] [Nontrivial (Prod a1 a2)]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        (decouplingSigma ρ U * decouplingSigma ρ U).trace
      ∂unitaryHaarMeasure (a := Prod a1 a2)) =
      ((decouplingSecondMomentAlpha (a1 := a1) (a2 := a2) : ℝ) : ℂ) *
        (decouplingRMarginal ρ * decouplingRMarginal ρ).trace +
      ((decouplingSecondMomentBeta (a1 := a1) (a2 := a2) : ℝ) : ℂ) *
        (ρ.matrix * ρ.matrix).trace := by
  rw [decouplingSigma_mul_self_integral_eq_twirl, decouplingUnitaryTwirl_two_flip]
  simp only [twoCopySideOperator_add_left, twoCopySideOperator_smul_left,
    Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul]
  rw [decouplingPairing_symmetric, decouplingPairing_antisymmetric]
  have h1 : ((Fintype.card a1 : ℂ)) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := a1)
  have h2 : ((Fintype.card a2 : ℂ)) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := a2)
  have hpos1 : (0 : ℝ) < (Fintype.card a1 : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpos2 : (0 : ℝ) < (Fintype.card a2 : ℝ) := by exact_mod_cast Fintype.card_pos
  have hprod : (0 : ℝ) < (Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ) :=
    mul_pos hpos1 hpos2
  have hreal3 : ((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ) + 1) ≠ 0 := by
    nlinarith
  have hreal4 : ((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ) - 1) ≠ 0 := by
    have hgt : 1 < Fintype.card a1 * Fintype.card a2 := by
      rw [← Fintype.card_prod]
      exact Fintype.one_lt_card
    have hgt' : (1 : ℝ) < (Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ) := by
      exact_mod_cast hgt
    linarith
  have hreal5 : (((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ)) ^ 2 - 1) ≠ 0 := by
    have hfac : ((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ)) ^ 2 - 1 =
        ((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ) - 1) *
          ((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ) + 1) := by ring
    rw [hfac]
    exact mul_ne_zero hreal4 hreal3
  have h3 : ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) + 1) ≠ 0 := by
    have hcast : ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) + 1) =
        (((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast; ring
    intro h
    rw [hcast] at h
    exact hreal3 (Complex.ofReal_eq_zero.mp h)
  have h4 : ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) - 1) ≠ 0 := by
    have hcast : ((Fintype.card a1 : ℂ) * (Fintype.card a2 : ℂ) - 1) =
        (((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ) - 1 : ℝ) : ℂ) := by
      push_cast; ring
    intro h
    rw [hcast] at h
    exact hreal4 (Complex.ofReal_eq_zero.mp h)
  have h5 : ((Fintype.card a1 : ℂ) ^ 2 * (Fintype.card a2 : ℂ) ^ 2 - 1) ≠ 0 := by
    have hcast : ((Fintype.card a1 : ℂ) ^ 2 * (Fintype.card a2 : ℂ) ^ 2 - 1) =
        ((((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ)) ^ 2 - 1 : ℝ) : ℂ) := by
      push_cast; ring
    intro h
    rw [hcast] at h
    exact hreal5 (Complex.ofReal_eq_zero.mp h)
  exact decouplingSecondMoment_scalar _ _ h3 h4 h5

omit [DecidableEq a1] [DecidableEq a2] in
/-- The `lem:haar-help` coefficient `α` is bounded by `1/|A₁|`. -/
private theorem decouplingSecondMomentAlpha_le [Nontrivial (Prod a1 a2)] :
    decouplingSecondMomentAlpha (a1 := a1) (a2 := a2) ≤
      1 / (Fintype.card a1 : ℝ) := by
  have hnat1 : 0 < Fintype.card a1 :=
    Fintype.card_pos_iff.mpr ⟨(Classical.arbitrary (Prod a1 a2)).1⟩
  have hnat2 : 0 < Fintype.card a2 :=
    Fintype.card_pos_iff.mpr ⟨(Classical.arbitrary (Prod a1 a2)).2⟩
  have hpos1 : (0 : ℝ) < (Fintype.card a1 : ℝ) := by exact_mod_cast hnat1
  have hpos2 : (0 : ℝ) < (Fintype.card a2 : ℝ) := by exact_mod_cast hnat2
  have hge1 : (1 : ℝ) ≤ (Fintype.card a1 : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hnat1
  have hge2 : (1 : ℝ) ≤ (Fintype.card a2 : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hnat2
  have hgt : (1 : ℝ) < (Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ) := by
    have hnat : 1 < Fintype.card (Prod a1 a2) := Fintype.one_lt_card
    rw [Fintype.card_prod] at hnat
    exact_mod_cast hnat
  rw [decouplingSecondMomentAlpha]
  have hden : (0 : ℝ) < ((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ)) ^ 2 - 1 := by
    nlinarith
  have hprodpos : (0 : ℝ) < (Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ) := by linarith
  rw [div_le_iff₀ hden]
  rw [show (1 / (Fintype.card a1 : ℝ)) *
      (((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ)) ^ 2 - 1) =
      (((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ)) ^ 2 - 1) /
        (Fintype.card a1 : ℝ) from by ring]
  rw [le_div_iff₀ hpos1]
  nlinarith

omit [DecidableEq a1] [DecidableEq a2] in
/-- The `lem:haar-help` coefficient `β` is bounded by `1/|A₂|`. -/
private theorem decouplingSecondMomentBeta_le [Nontrivial (Prod a1 a2)] :
    decouplingSecondMomentBeta (a1 := a1) (a2 := a2) ≤
      1 / (Fintype.card a2 : ℝ) := by
  have hnat1 : 0 < Fintype.card a1 :=
    Fintype.card_pos_iff.mpr ⟨(Classical.arbitrary (Prod a1 a2)).1⟩
  have hnat2 : 0 < Fintype.card a2 :=
    Fintype.card_pos_iff.mpr ⟨(Classical.arbitrary (Prod a1 a2)).2⟩
  have hpos1 : (0 : ℝ) < (Fintype.card a1 : ℝ) := by exact_mod_cast hnat1
  have hpos2 : (0 : ℝ) < (Fintype.card a2 : ℝ) := by exact_mod_cast hnat2
  have hge1 : (1 : ℝ) ≤ (Fintype.card a1 : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hnat1
  have hge2 : (1 : ℝ) ≤ (Fintype.card a2 : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hnat2
  have hgt : (1 : ℝ) < (Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ) := by
    have hnat : 1 < Fintype.card (Prod a1 a2) := Fintype.one_lt_card
    rw [Fintype.card_prod] at hnat
    exact_mod_cast hnat
  rw [decouplingSecondMomentBeta]
  have hden : (0 : ℝ) < ((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ)) ^ 2 - 1 := by
    nlinarith
  have hprodpos : (0 : ℝ) < (Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ) := by linarith
  rw [div_le_iff₀ hden]
  rw [show (1 / (Fintype.card a2 : ℝ)) *
      (((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ)) ^ 2 - 1) =
      (((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ)) ^ 2 - 1) /
        (Fintype.card a2 : ℝ) from by ring]
  rw [le_div_iff₀ hpos2]
  nlinarith

omit [DecidableEq a1] [DecidableEq a2] in
/-- The `lem:haar-help` coefficient `α` is nonnegative. -/
theorem decouplingSecondMomentAlpha_nonneg [Nontrivial (Prod a1 a2)] :
    0 ≤ decouplingSecondMomentAlpha (a1 := a1) (a2 := a2) := by
  have hnat1 : 0 < Fintype.card a1 :=
    Fintype.card_pos_iff.mpr ⟨(Classical.arbitrary (Prod a1 a2)).1⟩
  have hnat2 : 0 < Fintype.card a2 :=
    Fintype.card_pos_iff.mpr ⟨(Classical.arbitrary (Prod a1 a2)).2⟩
  have hpos1 : (0 : ℝ) < (Fintype.card a1 : ℝ) := by exact_mod_cast hnat1
  have hge2 : (1 : ℝ) ≤ (Fintype.card a2 : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hnat2
  have hgt : (1 : ℝ) < (Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ) := by
    have hnat : 1 < Fintype.card (Prod a1 a2) := Fintype.one_lt_card
    rw [Fintype.card_prod] at hnat
    exact_mod_cast hnat
  rw [decouplingSecondMomentAlpha]
  have hden : (0 : ℝ) < ((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ)) ^ 2 - 1 := by
    nlinarith
  exact div_nonneg (mul_nonneg (le_of_lt hpos1)
    (by nlinarith : (0 : ℝ) ≤ (Fintype.card a2 : ℝ) ^ 2 - 1)) (by nlinarith)

omit [DecidableEq a1] [DecidableEq a2] in
/-- The `lem:haar-help` coefficient `β` is nonnegative. -/
theorem decouplingSecondMomentBeta_nonneg [Nontrivial (Prod a1 a2)] :
    0 ≤ decouplingSecondMomentBeta (a1 := a1) (a2 := a2) := by
  have hnat1 : 0 < Fintype.card a1 :=
    Fintype.card_pos_iff.mpr ⟨(Classical.arbitrary (Prod a1 a2)).1⟩
  have hnat2 : 0 < Fintype.card a2 :=
    Fintype.card_pos_iff.mpr ⟨(Classical.arbitrary (Prod a1 a2)).2⟩
  have hpos2 : (0 : ℝ) < (Fintype.card a2 : ℝ) := by exact_mod_cast hnat2
  have hge1 : (1 : ℝ) ≤ (Fintype.card a1 : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hnat1
  have hgt : (1 : ℝ) < (Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ) := by
    have hnat : 1 < Fintype.card (Prod a1 a2) := Fintype.one_lt_card
    rw [Fintype.card_prod] at hnat
    exact_mod_cast hnat
  rw [decouplingSecondMomentBeta]
  have hden : (0 : ℝ) < ((Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ)) ^ 2 - 1 := by
    nlinarith
  exact div_nonneg (mul_nonneg (le_of_lt hpos2)
    (by nlinarith : (0 : ℝ) ≤ (Fintype.card a1 : ℝ) ^ 2 - 1)) (by nlinarith)

/-- The BCR `lem:haar-help` second-moment bound: the Haar average of the
squared decoupled-marginal trace is at most
`(1/|A₁|) Tr[ρ_R²] + (1/|A₂|) Tr[ρ²]`
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1288-1390]. -/
theorem integral_decouplingSigma_mul_self_trace_le
    [Nonempty a1] [Nonempty a2] [Nontrivial (Prod a1 a2)]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        (decouplingSigma ρ U * decouplingSigma ρ U).trace
      ∂unitaryHaarMeasure (a := Prod a1 a2)).re ≤
      (1 / (Fintype.card a1 : ℝ)) *
          ((decouplingRMarginal ρ * decouplingRMarginal ρ).trace).re +
        (1 / (Fintype.card a2 : ℝ)) * ((ρ.matrix * ρ.matrix).trace).re := by
  rw [integral_decouplingSigma_mul_self_trace]
  have hR : (decouplingRMarginal ρ).PosSemidef :=
    partialTraceA_posSemidef (a := Prod a1 a2) (b := r) ρ.pos
  have hX : 0 ≤ ((decouplingRMarginal ρ * decouplingRMarginal ρ).trace).re := by
    rw [← hilbertSchmidtSq_eq_trace_mul_self_of_isHermitian hR.isHermitian]
    exact hilbertSchmidtSq_nonneg _
  have hY : 0 ≤ ((ρ.matrix * ρ.matrix).trace).re := by
    rw [← hilbertSchmidtSq_eq_trace_mul_self_of_isHermitian ρ.pos.isHermitian]
    exact hilbertSchmidtSq_nonneg _
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact add_le_add
    (mul_le_mul_of_nonneg_right
      (decouplingSecondMomentAlpha_le (a1 := a1) (a2 := a2)) hX)
    (mul_le_mul_of_nonneg_right
      (decouplingSecondMomentBeta_le (a1 := a1) (a2 := a2)) hY)

/-! ## Hermiticity, first moment and cross-term of the decoupled marginal

The conjugated state `(U ⊗ 1) ρ (U† ⊗ 1)` is Hermitian, hence so is its `A₂`
partial trace `decouplingSigma ρ U`.  This section upgrades the operator-valued
first moment `integral_decouplingConjugatedMatrix` to the marginal statement
`∫_U σ(U) dU = decouplingTarget ρ` and to the trace pairing
`∫_U Re Tr[σ(U) M] dU = Re Tr[(decouplingTarget ρ) M]`, valid for every `M`.
-/

omit [Fintype r] in
private theorem decouplingConjugationLeft_continuous :
    Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      decouplingConjugationLeft (a1 := a1) (a2 := a2) (r := r) U := by
  have hcoe : Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      (U : CMatrix (Prod a1 a2)) := continuous_subtypeVal
  refine continuous_pi ?_
  intro i
  refine continuous_pi ?_
  intro j
  simp only [decouplingConjugationLeft, Matrix.kronecker, Matrix.kroneckerMap_apply]
  exact ((continuous_apply j.1).comp ((continuous_apply i.1).comp hcoe)).mul continuous_const

/-- The conjugated matrix depends continuously on the conjugating unitary. -/
theorem decouplingConjugatedMatrix_continuous
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      decouplingConjugatedMatrix ρ U := by
  have hL := decouplingConjugationLeft_continuous (a1 := a1) (a2 := a2) (r := r)
  have hmain : Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      decouplingConjugationLeft (a1 := a1) (a2 := a2) (r := r) U * ρ.matrix *
        star (decouplingConjugationLeft (a1 := a1) (a2 := a2) (r := r) U) :=
    (hL.matrix_mul continuous_const).matrix_mul (Continuous.star hL)
  exact hmain.congr fun U => (decouplingConjugatedMatrix_eq_left ρ U).symm

private theorem decouplingConjugatedMatrix_integrable
    [Nonempty a1] [Nonempty a2]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    Integrable (fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      decouplingConjugatedMatrix ρ U) (unitaryHaarMeasure (a := Prod a1 a2)) :=
  (decouplingConjugatedMatrix_continuous (a1 := a1) (a2 := a2) (r := r) ρ)
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The conjugated matrix is Hermitian: it is the sandwich of the positive
semidefinite state matrix by `U ⊗ 1` and its adjoint. -/
theorem decouplingConjugatedMatrix_isHermitian
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    (decouplingConjugatedMatrix ρ U).IsHermitian := by
  rw [decouplingConjugatedMatrix_eq_left]
  rw [Matrix.IsHermitian]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ρ.pos.isHermitian.eq, Matrix.mul_assoc]

omit [Fintype a1] [DecidableEq a1] [DecidableEq a2] [Fintype r] [DecidableEq r] in
/-- The `A₂` partial trace of a Hermitian matrix is Hermitian. -/
private theorem decouplingPartialTraceA2_isHermitian
    {X : CMatrix (Prod (Prod a1 a2) r)} (hX : X.IsHermitian) :
    (decouplingPartialTraceA2 (a1 := a1) (a2 := a2) (r := r) X).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext j j'
  simp only [Matrix.conjTranspose_apply, decouplingPartialTraceA2, star_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact hX.apply ((j.1, m), j.2) ((j'.1, m), j'.2)

/-- The decoupled marginal `σ_{A₁ R}(U)` is Hermitian. -/
theorem decouplingSigma_isHermitian
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    (decouplingSigma ρ U).IsHermitian := by
  rw [decouplingSigma_eq_partialTraceA2]
  exact decouplingPartialTraceA2_isHermitian (decouplingConjugatedMatrix_isHermitian ρ U)

/-- The decoupling target is Hermitian. -/
theorem decouplingTarget_isHermitian [Nonempty a1]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    (decouplingTarget ρ).IsHermitian :=
  (decouplingTarget_posSemidef ρ).isHermitian

/-- The decoupled marginal depends continuously on the conjugating unitary. -/
theorem decouplingSigma_continuous
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ => decouplingSigma ρ U := by
  have h := decouplingConjugatedMatrix_continuous (a1 := a1) (a2 := a2) (r := r) ρ
  refine continuous_pi fun j => continuous_pi fun j' => ?_
  simp only [decouplingSigma_apply]
  refine continuous_finsetSum _ fun m _ => ?_
  have h1 : Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      decouplingConjugatedMatrix ρ U ((j.1, m), j.2) :=
    (continuous_apply ((j.1, m), j.2)).comp h
  exact (continuous_apply ((j'.1, m), j'.2)).comp h1

private theorem decouplingSigma_integrable
    [Nonempty a1] [Nonempty a2]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    Integrable (fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ => decouplingSigma ρ U)
      (unitaryHaarMeasure (a := Prod a1 a2)) :=
  (decouplingSigma_continuous (a1 := a1) (a2 := a2) (r := r) ρ)
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Extract a matrix entry as a real-linear functional. -/
private noncomputable def decouplingCMatrixEntryCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) : CMatrix ι →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun A => A i j
       map_add' := by
        intro A B
        rfl
       map_smul' := by
        intro c A
        simp [Matrix.smul_apply] } :
      CMatrix ι →ₗ[ℝ] ℂ)

private theorem decoupling_integral_apply_apply {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : α → CMatrix ι} (hf : Integrable f μ) (i j : ι) :
    (∫ x, f x ∂μ) i j = ∫ x, f x i j ∂μ :=
  ((decouplingCMatrixEntryCLM (ι := ι) i j).integral_comp_comm hf).symm

private theorem decoupling_integrable_apply_apply {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : α → CMatrix ι} (hf : Integrable f μ) (i j : ι) :
    Integrable (fun x => f x i j) μ :=
  (decouplingCMatrixEntryCLM (ι := ι) i j).integrable_comp hf

/-- The Haar average of the decoupled marginal is the decoupling target
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1288-1390]. -/
theorem integral_decouplingSigma_eq_target [Nonempty a1] [Nonempty a2]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        decouplingSigma ρ U ∂unitaryHaarMeasure (a := Prod a1 a2)) =
      decouplingTarget ρ := by
  classical
  ext j j'
  rw [decoupling_integral_apply_apply (hf := decouplingSigma_integrable ρ) j j']
  simp only [decouplingSigma_apply]
  rw [MeasureTheory.integral_finsetSum]
  · rw [decouplingTarget_apply]
    have hterm : ∀ m : a2,
        (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
          decouplingConjugatedMatrix ρ U ((j.1, m), j.2) ((j'.1, m), j'.2)
          ∂unitaryHaarMeasure (a := Prod a1 a2)) =
        (((1 / (Fintype.card (Prod a1 a2) : ℝ) : ℝ) : ℂ) *
          (Matrix.kronecker (1 : CMatrix (Prod a1 a2)) (decouplingRMarginal ρ))
            ((j.1, m), j.2) ((j'.1, m), j'.2)) := by
      intro m
      rw [← decoupling_integral_apply_apply
        (hf := decouplingConjugatedMatrix_integrable ρ) ((j.1, m), j.2) ((j'.1, m), j'.2)]
      rw [integral_decouplingConjugatedMatrix]
      simp only [Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun m _ => hterm m]
    have hkron1 : ∀ m : a2,
        (Matrix.kronecker (1 : CMatrix (Prod a1 a2)) (decouplingRMarginal ρ))
            ((j.1, m), j.2) ((j'.1, m), j'.2) =
          (if j.1 = j'.1 then (1 : ℂ) else 0) * decouplingRMarginal ρ j.2 j'.2 := by
      intro m
      simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases h : j.1 = j'.1
      · simp [h]
      · have h2 : ((j.1, m) : Prod a1 a2) ≠ (j'.1, m) := by
          intro hh
          exact h (Prod.mk.inj hh).1
        simp [h, h2]
    have hkron2 :
        (Matrix.kronecker (1 : CMatrix a1) (decouplingRMarginal ρ)) j j' =
          (if j.1 = j'.1 then (1 : ℂ) else 0) * decouplingRMarginal ρ j.2 j'.2 := by
      simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [hkron2]
    simp only [hkron1]
    rw [← Finset.mul_sum]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcoef : (((1 / (Fintype.card (Prod a1 a2) : ℝ) : ℝ) : ℂ) *
        (Fintype.card a2 : ℂ)) = ((1 / (Fintype.card a1 : ℝ) : ℝ) : ℂ) := by
      have hcard : Fintype.card (Prod a1 a2) = Fintype.card a1 * Fintype.card a2 :=
        Fintype.card_prod a1 a2
      have h1 : ((Fintype.card a1 : ℝ)) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero (α := a1)
      have h2 : ((Fintype.card a2 : ℝ)) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero (α := a2)
      rw [hcard]
      push_cast
      field_simp
    rw [← hcoef]
    ring
  · intro m _
    exact decoupling_integrable_apply_apply (hf := decouplingConjugatedMatrix_integrable ρ) _ _

/-- The real-linear functional `X ↦ Re Tr[X M]` on `A₁ × R` matrices. -/
private noncomputable def decouplingTraceRightRealCLM (M : CMatrix (Prod a1 r)) :
    CMatrix (Prod a1 r) →L[ℝ] ℝ :=
  Complex.reCLM.comp (LinearMap.toContinuousLinearMap
    ({ toFun := fun X => (X * M).trace
       map_add' := by
        intro X Y
        simp [Matrix.add_mul, Matrix.trace_add]
       map_smul' := by
        intro c X
        simp [Matrix.trace_smul] } :
      CMatrix (Prod a1 r) →ₗ[ℝ] ℂ))

private theorem decouplingTraceRightRealCLM_apply (M X : CMatrix (Prod a1 r)) :
    decouplingTraceRightRealCLM (a1 := a1) (r := r) M X = ((X * M).trace).re :=
  rfl

/-- Cross-term first moment: for every `M`, the Haar average of
`Re Tr[σ_{A₁R}(U) M]` equals `Re Tr[(decouplingTarget ρ) M]`
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1288-1390]. -/
theorem integral_decouplingSigma_mul_trace_re [Nonempty a1] [Nonempty a2]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (M : CMatrix (Prod a1 r)) :
    (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        ((decouplingSigma ρ U * M).trace).re ∂unitaryHaarMeasure (a := Prod a1 a2)) =
      ((decouplingTarget ρ * M).trace).re := by
  have hint := decouplingSigma_integrable (a1 := a1) (a2 := a2) (r := r) ρ
  have h := (decouplingTraceRightRealCLM (a1 := a1) (r := r) M).integral_comp_comm hint
  calc
    (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        ((decouplingSigma ρ U * M).trace).re ∂unitaryHaarMeasure (a := Prod a1 a2)) =
      ∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        decouplingTraceRightRealCLM (a1 := a1) (r := r) M (decouplingSigma ρ U)
        ∂unitaryHaarMeasure (a := Prod a1 a2) := by
        apply integral_congr_ae
        filter_upwards with U
        exact (decouplingTraceRightRealCLM_apply M (decouplingSigma ρ U)).symm
    _ = decouplingTraceRightRealCLM (a1 := a1) (r := r) M
          (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
            decouplingSigma ρ U ∂unitaryHaarMeasure (a := Prod a1 a2)) := h
    _ = ((decouplingTarget ρ * M).trace).re := by
        rw [integral_decouplingSigma_eq_target]
        exact decouplingTraceRightRealCLM_apply M (decouplingTarget ρ)

/-! ## The conjugate-`ω` variance identity

`decouplingVarianceIntegrand ρ U` is the squared Hilbert--Schmidt distance
between the decoupled marginal `σ_{A₁R}(U)` and the target
`τ_{A₁} ⊗ ρ_R`.  Because both matrices are Hermitian, expanding the square and
using the cross-term first moment gives the BCR identity
`∫ ‖σ - τ‖₂² dU = ∫ Tr[σ²] dU - Tr[τ²]`
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1288-1390]. -/

/-- Expanding the squared Hilbert--Schmidt distance of Hermitian matrices. -/
private theorem hilbertSchmidtSq_sub_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X M : CMatrix ι) (hX : X.IsHermitian) (hM : M.IsHermitian) :
    hilbertSchmidtSq (X - M) =
      (X * X).trace.re - (2 : ℝ) * (X * M).trace.re + hilbertSchmidtSq M := by
  unfold hilbertSchmidtSq
  simp only [Matrix.star_eq_conjTranspose]
  rw [Matrix.conjTranspose_sub]
  rw [hX.eq, hM.eq]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  rw [Matrix.trace_sub]
  rw [Matrix.trace_sub]
  rw [Matrix.trace_sub]
  have hcomm : (M * X).trace = (X * M).trace := Matrix.trace_mul_comm M X
  rw [hcomm]
  simp [Complex.sub_re]
  ring

/-- The squared Hilbert--Schmidt deviation of the decoupled marginal from the
decoupling target. -/
noncomputable def decouplingVarianceIntegrand
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) : ℝ :=
  hilbertSchmidtSq (decouplingSigma ρ U - decouplingTarget ρ)

private theorem decouplingSecondMoment_trace_re_integrable
    [Nonempty a1] [Nonempty a2]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    Integrable (fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      ((decouplingSigma ρ U * decouplingSigma ρ U).trace).re)
      (unitaryHaarMeasure (a := Prod a1 a2)) := by
  have hσ := decouplingSigma_continuous (a1 := a1) (a2 := a2) (r := r) ρ
  have hcont : Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      ((decouplingSigma ρ U * decouplingSigma ρ U).trace).re :=
    Complex.reCLM.continuous.comp (Continuous.matrix_trace (hσ.matrix_mul hσ))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem decouplingSecondMoment_trace_integrable
    [Nonempty a1] [Nonempty a2]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    Integrable (fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      (decouplingSigma ρ U * decouplingSigma ρ U).trace)
      (unitaryHaarMeasure (a := Prod a1 a2)) := by
  have hσ := decouplingSigma_continuous (a1 := a1) (a2 := a2) (r := r) ρ
  exact (Continuous.matrix_trace (hσ.matrix_mul hσ)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem decouplingSecondMoment_trace_integral_re
    [Nonempty a1] [Nonempty a2]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        ((decouplingSigma ρ U * decouplingSigma ρ U).trace).re
        ∂unitaryHaarMeasure (a := Prod a1 a2)) =
      (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        (decouplingSigma ρ U * decouplingSigma ρ U).trace
        ∂unitaryHaarMeasure (a := Prod a1 a2)).re :=
  Complex.reCLM.integral_comp_comm
    (decouplingSecondMoment_trace_integrable (a1 := a1) (a2 := a2) (r := r) ρ)

private theorem decouplingCross_trace_re_integrable
    [Nonempty a1] [Nonempty a2]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (M : CMatrix (Prod a1 r)) :
    Integrable (fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      ((decouplingSigma ρ U * M).trace).re)
      (unitaryHaarMeasure (a := Prod a1 a2)) := by
  have hσ := decouplingSigma_continuous (a1 := a1) (a2 := a2) (r := r) ρ
  have hcont : Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      ((decouplingSigma ρ U * M).trace).re :=
    Complex.reCLM.continuous.comp
      (Continuous.matrix_trace (hσ.matrix_mul continuous_const))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The second moment of the decoupling target: `Tr[τ²] = (1/|A₁|) Tr[ρ_R²]`. -/
theorem decouplingTarget_mul_self_trace_re [Nonempty a1]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    ((decouplingTarget ρ * decouplingTarget ρ).trace).re =
      (1 / (Fintype.card a1 : ℝ)) *
        ((decouplingRMarginal ρ * decouplingRMarginal ρ).trace).re := by
  have hsq : Matrix.kronecker (1 : CMatrix a1) (decouplingRMarginal ρ) *
        Matrix.kronecker (1 : CMatrix a1) (decouplingRMarginal ρ) =
      Matrix.kronecker (1 : CMatrix a1)
        (decouplingRMarginal ρ * decouplingRMarginal ρ) := by
    simp only [Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have htr : (Matrix.kronecker (1 : CMatrix a1)
        (decouplingRMarginal ρ * decouplingRMarginal ρ)).trace =
      (Fintype.card a1 : ℂ) *
        (decouplingRMarginal ρ * decouplingRMarginal ρ).trace := by
    simp only [Matrix.kronecker]
    rw [Matrix.trace_kronecker, Matrix.trace_one]
  have hmain : (decouplingTarget ρ * decouplingTarget ρ).trace =
      ((1 / (Fintype.card a1 : ℝ) : ℝ) : ℂ) *
        (decouplingRMarginal ρ * decouplingRMarginal ρ).trace := by
    unfold decouplingTarget
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, Matrix.trace_smul, htr]
    have hN : ((Fintype.card a1 : ℝ)) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero (α := a1)
    have hcN : (((1 / (Fintype.card a1 : ℝ) : ℝ) : ℂ) * (Fintype.card a1 : ℂ)) = 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      congr 1
      field_simp
    calc (((1 / (Fintype.card a1 : ℝ) : ℝ) : ℂ) * ((1 / (Fintype.card a1 : ℝ) : ℝ) : ℂ)) *
          ((Fintype.card a1 : ℂ) *
            (decouplingRMarginal ρ * decouplingRMarginal ρ).trace)
        = ((1 / (Fintype.card a1 : ℝ) : ℝ) : ℂ) *
            ((((1 / (Fintype.card a1 : ℝ) : ℝ) : ℂ) * (Fintype.card a1 : ℂ)) *
              (decouplingRMarginal ρ * decouplingRMarginal ρ).trace) := by ring
      _ = ((1 / (Fintype.card a1 : ℝ) : ℝ) : ℂ) *
            (decouplingRMarginal ρ * decouplingRMarginal ρ).trace := by
            rw [hcN, one_mul]
  rw [hmain, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The conjugate-`ω` variance identity: the Haar average of the squared
Hilbert--Schmidt deviation equals the Haar average of `Tr[σ(U)²]` minus
`Tr[τ²]` [BertaChristandlRenner2009Qrst, QRST_v18.tex:1288-1390]. -/
theorem integral_decouplingVariance_eq [Nonempty a1] [Nonempty a2]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        decouplingVarianceIntegrand ρ U ∂unitaryHaarMeasure (a := Prod a1 a2)) =
      (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        ((decouplingSigma ρ U * decouplingSigma ρ U).trace).re
        ∂unitaryHaarMeasure (a := Prod a1 a2)) -
      ((decouplingTarget ρ * decouplingTarget ρ).trace).re := by
  have hσ : ∀ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
      (decouplingSigma ρ U).IsHermitian := fun U =>
    decouplingSigma_isHermitian (a1 := a1) (a2 := a2) (r := r) ρ U
  have hτ : (decouplingTarget ρ).IsHermitian := decouplingTarget_isHermitian ρ
  have hsecond := decouplingSecondMoment_trace_re_integrable (a1 := a1) (a2 := a2)
    (r := r) ρ
  have hcross := decouplingCross_trace_re_integrable (a1 := a1) (a2 := a2) (r := r) ρ
    (decouplingTarget ρ)
  have hτsq : hilbertSchmidtSq (decouplingTarget ρ) =
      ((decouplingTarget ρ * decouplingTarget ρ).trace).re :=
    hilbertSchmidtSq_eq_trace_mul_self_of_isHermitian hτ
  calc
    (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        decouplingVarianceIntegrand ρ U ∂unitaryHaarMeasure (a := Prod a1 a2)) =
      ∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        (((decouplingSigma ρ U * decouplingSigma ρ U).trace).re -
          (2 : ℝ) * ((decouplingSigma ρ U * decouplingTarget ρ).trace).re +
          hilbertSchmidtSq (decouplingTarget ρ)) ∂unitaryHaarMeasure (a := Prod a1 a2) := by
        apply integral_congr_ae
        filter_upwards with U
        exact hilbertSchmidtSq_sub_of_isHermitian _ _ (hσ U) hτ
    _ = (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
          ((decouplingSigma ρ U * decouplingSigma ρ U).trace).re
          ∂unitaryHaarMeasure (a := Prod a1 a2)) -
        (2 : ℝ) * (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
          ((decouplingSigma ρ U * decouplingTarget ρ).trace).re
          ∂unitaryHaarMeasure (a := Prod a1 a2)) +
        hilbertSchmidtSq (decouplingTarget ρ) := by
        rw [integral_add]
        · rw [integral_sub]
          · rw [integral_const_mul, integral_const]
            simp [measureReal_def]
          · exact hsecond
          · exact hcross.const_mul (2 : ℝ)
        · exact hsecond.sub (hcross.const_mul (2 : ℝ))
        · exact integrable_const (hilbertSchmidtSq (decouplingTarget ρ))
    _ = (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
          ((decouplingSigma ρ U * decouplingSigma ρ U).trace).re
          ∂unitaryHaarMeasure (a := Prod a1 a2)) -
        ((decouplingTarget ρ * decouplingTarget ρ).trace).re := by
        rw [integral_decouplingSigma_mul_trace_re ρ (decouplingTarget ρ), hτsq]
        ring

/-- The BCR variance bound: the Haar average of the squared Hilbert--Schmidt
deviation is at most `(1/|A₂|) Tr[ρ²]`
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1288-1390]. -/
theorem integral_decouplingVariance_le
    [Nonempty a1] [Nonempty a2] [Nontrivial (Prod a1 a2)]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        decouplingVarianceIntegrand ρ U ∂unitaryHaarMeasure (a := Prod a1 a2)) ≤
      (1 / (Fintype.card a2 : ℝ)) * ((ρ.matrix * ρ.matrix).trace).re := by
  rw [integral_decouplingVariance_eq,
    decouplingTarget_mul_self_trace_re, decouplingSecondMoment_trace_integral_re]
  have hsecond := integral_decouplingSigma_mul_self_trace_le (a1 := a1) (a2 := a2)
    (r := r) ρ
  linarith

/-! ## Renner's weighted Hilbert--Schmidt comparison

Renner's lemma `lem:1` compares the trace norm of a Hermitian operator with the
Hilbert--Schmidt norm of its `ξ^{-1/4}`-weighted version.  The weighted norms
need the continuous functional calculus on finite complex matrices, whose
C⋆-algebra structure is supplied locally. -/

noncomputable local instance minEntropyCMatrixCStarAlgebra {ι : Type u}
    [Fintype ι] [DecidableEq ι] : CStarAlgebra (Matrix ι ι ℂ) where

noncomputable local instance minEntropyCMatrixNormalCFC {ι : Type u}
    [Fintype ι] [DecidableEq ι] :
    ContinuousFunctionalCalculus ℂ (Matrix ι ι ℂ) IsStarNormal :=
  IsStarNormal.instContinuousFunctionalCalculus

noncomputable local instance minEntropyCMatrixNormalIsometricCFC {ι : Type u}
    [Fintype ι] [DecidableEq ι] :
    IsometricContinuousFunctionalCalculus ℂ (Matrix ι ι ℂ) IsStarNormal :=
  IsStarNormal.instIsometricContinuousFunctionalCalculus

noncomputable local instance minEntropyCMatrixSelfAdjointCFC {ι : Type u}
    [Fintype ι] [DecidableEq ι] :
    ContinuousFunctionalCalculus ℝ (Matrix ι ι ℂ) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

noncomputable local instance minEntropyCMatrixSelfAdjointIsometricCFC {ι : Type u}
    [Fintype ι] [DecidableEq ι] :
    IsometricContinuousFunctionalCalculus ℝ (Matrix ι ι ℂ) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus

omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
/-- `z̄ z` has real part `‖z‖ ^ 2`. -/
private theorem complex_star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm]
  have h : z * star z = ((Complex.normSq z : ℝ) : ℂ) := by
    show z * starRingEnd ℂ z = _
    rw [Complex.mul_conj]
  rw [h, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
/-- The Hilbert--Schmidt square is the sum of the squared entry norms. -/
private theorem hilbertSchmidtSq_eq_sum_abs_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : CMatrix ι) :
    hilbertSchmidtSq X = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  unfold hilbertSchmidtSq
  rw [Matrix.trace, Complex.re_sum]
  have hterm : ∀ i, (Matrix.diag (star X * X) i).re = ∑ j, ‖X j i‖ ^ 2 := by
    intro i
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.star_apply]
    exact complex_star_mul_self_re _
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  conv_lhs => rw [Finset.sum_comm]

omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
private theorem sum_abs_sq_prod_eq_hilbertSchmidtSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : CMatrix ι) :
    (∑ p : ι × ι, ‖X p.1 p.2‖ ^ 2) = hilbertSchmidtSq X := by
  rw [Fintype.sum_prod_type, hilbertSchmidtSq_eq_sum_abs_sq]

omit [DecidableEq a1] [DecidableEq a2] [DecidableEq r] in
private theorem sum_abs_sq_prod_swap_eq_hilbertSchmidtSq {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Y : CMatrix ι) :
    (∑ p : ι × ι, ‖Y p.2 p.1‖ ^ 2) = hilbertSchmidtSq Y := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, hilbertSchmidtSq_eq_sum_abs_sq]

/-- Hilbert--Schmidt Cauchy--Schwarz: `|Tr[XY]| ≤ ‖X‖₂ ‖Y‖₂`. -/
private theorem abs_trace_mul_le_sqrt_hilbertSchmidtSq {ι : Type*}
    [Fintype ι] [DecidableEq ι] (X Y : CMatrix ι) :
    Complex.abs ((X * Y).trace) ≤
      Real.sqrt (hilbertSchmidtSq X) * Real.sqrt (hilbertSchmidtSq Y) := by
  have htrace : (X * Y).trace = ∑ p : ι × ι, X p.1 p.2 * Y p.2 p.1 := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => rfl
  have h1 : Complex.abs (∑ p : ι × ι, X p.1 p.2 * Y p.2 p.1) ≤
      ∑ p : ι × ι, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ := by
    calc Complex.abs (∑ p : ι × ι, X p.1 p.2 * Y p.2 p.1) ≤
          ∑ p : ι × ι, ‖X p.1 p.2 * Y p.2 p.1‖ := norm_sum_le _ _
      _ = ∑ p : ι × ι, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [norm_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ)
    (s := (Finset.univ : Finset (ι × ι)))
    (f := fun p : ι × ι => ‖X p.1 p.2‖)
    (g := fun p : ι × ι => ‖Y p.2 p.1‖)
  have hnn : 0 ≤ ∑ p : ι × ι, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ :=
    Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [htrace]
  calc Complex.abs (∑ p : ι × ι, X p.1 p.2 * Y p.2 p.1)
      ≤ ∑ p : ι × ι, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ := h1
    _ = Real.sqrt ((∑ p : ι × ι,
          ‖X p.1 p.2‖ * ‖Y p.2 p.1‖) ^ 2) :=
        (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((∑ p : ι × ι, ‖X p.1 p.2‖ ^ 2) *
          (∑ p : ι × ι, ‖Y p.2 p.1‖ ^ 2)) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (hilbertSchmidtSq X) * Real.sqrt (hilbertSchmidtSq Y) := by
        rw [Real.sqrt_mul (Finset.sum_nonneg fun p _ => sq_nonneg _),
          sum_abs_sq_prod_eq_hilbertSchmidtSq, sum_abs_sq_prod_swap_eq_hilbertSchmidtSq]

/-- Renner's weighted Hilbert--Schmidt comparison (`lem:1`): for a Hermitian
`S` and a full-rank positive semidefinite `ξ`,
`‖S‖₁ ≤ √(Tr ξ) ‖ξ^{-1/4} S ξ^{-1/4}‖₂`
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1288-1390]. -/
theorem traceNorm_le_sqrt_trace_mul_weighted_hilbertSchmidtSq {ι : Type*}
    [Fintype ι] [DecidableEq ι] (S ξ : CMatrix ι) (_hS : S.IsHermitian) (hξ : ξ.PosDef) :
    traceNorm S ≤
      Real.sqrt (ξ.trace).re *
        Real.sqrt (hilbertSchmidtSq (ξ ^ (-(1 / 4) : ℝ) * S * ξ ^ (-(1 / 4) : ℝ))) := by
  classical
  obtain ⟨V, hV⟩ := traceNorm_variational_exists_unitary_abs_trace S
  set V' : CMatrix ι := (V : CMatrix ι) with hV'
  set θ : CMatrix ι := ξ ^ ((1 / 4 : ℝ)) with hθ
  set η : CMatrix ι := ξ ^ (-(1 / 4) : ℝ) with hη
  have hstrict : IsStrictlyPositive ξ := Matrix.PosDef.isStrictlyPositive hξ
  have hθη : θ * η = 1 := by
    rw [hθ, hη]
    simpa using CFC.rpow_mul_rpow_neg (a := ξ) (1 / 4 : ℝ) hstrict
  have hηθ : η * θ = 1 := by
    rw [hθ, hη]
    simpa using CFC.rpow_neg_mul_rpow (a := ξ) (1 / 4 : ℝ) hstrict
  have hθherm : θ.IsHermitian := by
    rw [hθ]
    exact (Matrix.nonneg_iff_posSemidef.mp
      (CFC.rpow_nonneg (a := ξ) (y := (1 / 4 : ℝ)))).isHermitian
  set A : CMatrix ι := θ * θ with hA
  have hAherm : A.IsHermitian := by
    rw [hA, Matrix.IsHermitian]
    simp only [Matrix.conjTranspose_mul, hθherm.eq]
  have hAsq : A = ξ ^ ((1 / 2 : ℝ)) := by
    rw [hA, hθ, ← CFC.rpow_add hstrict.isUnit]
    norm_num
  have hA2 : A * A = ξ := by
    rw [hAsq, ← CFC.rpow_add hstrict.isUnit]
    norm_num
    exact CFC.rpow_one ξ (Matrix.nonneg_iff_posSemidef.mpr hξ.posSemidef)
  have hVunit : star V' * V' = 1 := by
    rw [hV']
    exact Unitary.coe_star_mul_self V
  have hVunit' : V' * star V' = 1 := by
    rw [hV']
    exact Unitary.coe_mul_star_self V
  set W : CMatrix ι := θ * V' * θ with hW
  have hstarW : star W = θ * star V' * θ := by
    rw [Matrix.star_eq_conjTranspose, hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hθherm.eq, ← Matrix.star_eq_conjTranspose]
    noncomm_ring
  -- `Tr[(θVθ)(ηSη)] = Tr[SV]`
  have hassoc1 : (θ * V' * θ) * (η * S * η) = θ * V' * (θ * η) * S * η := by
    noncomm_ring
  have htr1 : (θ * V' * S * η).trace = (V' * S).trace := by
    rw [show θ * V' * S * η = (θ * V' * S) * η from by noncomm_ring]
    rw [Matrix.trace_mul_comm (θ * V' * S) η]
    rw [show η * (θ * V' * S) = (η * θ) * (V' * S) from by noncomm_ring,
      hηθ, Matrix.one_mul]
  have hstep : ((θ * V' * θ) * (η * S * η)).trace = (S * V').trace := by
    rw [hassoc1, hθη, Matrix.mul_one, htr1, Matrix.trace_mul_comm]
  -- the weighted Hilbert--Schmidt norm of `θVθ` is at most `Tr ξ`
  have e2 : star W * W = θ * star V' * (θ * θ) * V' * θ := by
    rw [hstarW, hW]
    noncomm_ring
  have htrAC : (star W * W).trace = (A * (V' * A * star V')).trace := by
    rw [e2]
    rw [show θ * star V' * (θ * θ) * V' * θ = θ * star V' * A * V' * θ from by rw [← hA]]
    rw [show θ * star V' * A * V' * θ = (θ * (star V' * A * V')) * θ from by noncomm_ring]
    rw [Matrix.trace_mul_comm (θ * (star V' * A * V')) θ]
    rw [show θ * (θ * (star V' * A * V')) = (θ * θ) * (star V' * A * V') from by noncomm_ring,
      ← hA]
    rw [Matrix.trace_mul_comm A (star V' * A * V')]
    rw [show (star V' * A * V') * A = (star V' * A) * (V' * A) from by noncomm_ring]
    rw [Matrix.trace_mul_comm (star V' * A) (V' * A)]
    rw [show (V' * A) * (star V' * A) = (V' * A * star V') * A from by noncomm_ring]
    rw [Matrix.trace_mul_comm (V' * A * star V') A]
  have hWW : hilbertSchmidtSq W = (A * (V' * A * star V')).trace.re := by
    unfold hilbertSchmidtSq
    rw [← htrAC]
  have hCherm : (V' * A * star V').IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hAherm.eq,
      ← Matrix.star_eq_conjTranspose]
    noncomm_ring
  have hAHS : hilbertSchmidtSq A = (ξ.trace).re := by
    rw [hilbertSchmidtSq_eq_trace_mul_self_of_isHermitian hAherm, hA2]
  have hCC : (V' * A * star V') * (V' * A * star V') = V' * ξ * star V' := by
    rw [show (V' * A * star V') * (V' * A * star V') =
        V' * A * (star V' * V') * A * star V' from by noncomm_ring, hVunit, Matrix.mul_one]
    rw [show V' * A * A * star V' = V' * (A * A) * star V' from by noncomm_ring, hA2]
  have hCHS : hilbertSchmidtSq (V' * A * star V') = (ξ.trace).re := by
    rw [hilbertSchmidtSq_eq_trace_mul_self_of_isHermitian hCherm, hCC]
    rw [Matrix.trace_mul_comm (V' * ξ) (star V')]
    rw [show star V' * (V' * ξ) = ξ from by
      rw [← Matrix.mul_assoc, hVunit, Matrix.one_mul]]
  have htrace_nonneg : 0 ≤ (ξ.trace).re := hξ.posSemidef.trace_nonneg.1
  have hWbound : hilbertSchmidtSq W ≤ (ξ.trace).re := by
    have hCS2 := abs_trace_mul_le_sqrt_hilbertSchmidtSq A (V' * A * star V')
    rw [hWW]
    calc (A * (V' * A * star V')).trace.re
        ≤ ‖(A * (V' * A * star V')).trace‖ := Complex.re_le_norm _
      _ = Complex.abs ((A * (V' * A * star V')).trace) := rfl
      _ ≤ Real.sqrt (hilbertSchmidtSq A) *
            Real.sqrt (hilbertSchmidtSq (V' * A * star V')) := hCS2
      _ = Real.sqrt (ξ.trace).re * Real.sqrt (ξ.trace).re := by rw [hAHS, hCHS]
      _ = (ξ.trace).re := Real.mul_self_sqrt htrace_nonneg
  calc traceNorm S = Complex.abs ((S * V').trace) := by rw [hV']; exact hV.symm
    _ = Complex.abs (((θ * V' * θ) * (η * S * η)).trace) := by rw [hstep]
    _ ≤ Real.sqrt (hilbertSchmidtSq (θ * V' * θ)) *
          Real.sqrt (hilbertSchmidtSq (η * S * η)) :=
        abs_trace_mul_le_sqrt_hilbertSchmidtSq _ _
    _ ≤ Real.sqrt (ξ.trace).re * Real.sqrt (hilbertSchmidtSq (η * S * η)) := by
        refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
        simpa [hW] using hWbound
    _ = Real.sqrt (ξ.trace).re *
          Real.sqrt (hilbertSchmidtSq (ξ ^ (-(1 / 4) : ℝ) * S * ξ ^ (-(1 / 4) : ℝ))) := by
        rw [hη]

/-! ## The `ω`-conjugation identities

Weighting the `R` register by `1_A ⊗ ω` before conjugating commutes with the
`A₂` partial trace: the decoupled marginal of the weighted state is the
`1_{A₁} ⊗ ω` sandwich of the decoupled marginal of the original state, and
likewise for the decoupling target. -/

/-- The `R`-side register weight `1_A ⊗ ω` on the full `(A₁ × A₂) × R`
register. -/
noncomputable def decouplingRegisterWeight (ω : CMatrix r) :
    CMatrix (Prod (Prod a1 a2) r) :=
  Matrix.kronecker (1 : CMatrix (Prod a1 a2)) ω

/-- The `R`-side output weight `1_{A₁} ⊗ ω` on the `A₁ × R` register. -/
noncomputable def decouplingSideWeight (ω : CMatrix r) : CMatrix (Prod a1 r) :=
  Matrix.kronecker (1 : CMatrix a1) ω

omit [Fintype a1] [Fintype a2] [Fintype r] [DecidableEq r] in
@[simp]
private theorem decouplingRegisterWeight_apply (η : CMatrix r)
    (x y : Prod (Prod a1 a2) r) :
    decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) η x y =
      (if x.1 = y.1 then (1 : ℂ) else 0) * η x.2 y.2 := by
  simp only [decouplingRegisterWeight, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply]

omit [Fintype a1] [Fintype r] [DecidableEq r] in
@[simp]
private theorem decouplingSideWeight_apply (η : CMatrix r) (x y : Prod a1 r) :
    decouplingSideWeight (a1 := a1) (r := r) η x y =
      (if x.1 = y.1 then (1 : ℂ) else 0) * η x.2 y.2 := by
  simp only [decouplingSideWeight, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply]

/-- Collapsing a product-index sum against a Kronecker indicator. -/
private theorem sum_prod_ite_mul_left {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (c : ι) (g : Prod ι κ → ℂ) :
    (∑ x : Prod ι κ, (if x.1 = c then (1 : ℂ) else 0) * g x) = ∑ b, g (c, b) := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c]
  · simp
  · intro a _ ha
    have hca : a ≠ c := ha
    simp [hca]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- Collapsing a product-index sum against a Kronecker indicator. -/
private theorem sum_prod_ite_mul_right {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (c : ι) (g : Prod ι κ → ℂ) :
    (∑ x : Prod ι κ, (if c = x.1 then (1 : ℂ) else 0) * g x) = ∑ b, g (c, b) := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c]
  · simp
  · intro a _ ha
    have hca : c ≠ a := fun h => ha h.symm
    simp [hca]
  · intro h
    exact absurd (Finset.mem_univ c) h

omit [DecidableEq r] in
/-- Sandwiched `A₂` partial trace: the register weights pass through the
partial trace as `1_{A₁} ⊗ ω` sandwiches. -/
private theorem decouplingPartialTraceA2_registerWeight_sandwich (η : CMatrix r)
    (X : CMatrix (Prod (Prod a1 a2) r)) :
    decouplingPartialTraceA2 (a1 := a1) (a2 := a2) (r := r)
        (decouplingRegisterWeight η * X * decouplingRegisterWeight η) =
      decouplingSideWeight η * decouplingPartialTraceA2 X * decouplingSideWeight η := by
  ext j j'
  simp only [decouplingPartialTraceA2, Matrix.mul_apply, decouplingRegisterWeight_apply,
    decouplingSideWeight_apply]
  have hL : (∑ m : a2, ∑ x : Prod (Prod a1 a2) r,
      (∑ x_1 : Prod (Prod a1 a2) r,
          (if (j.1, m) = x_1.1 then (1 : ℂ) else 0) * η j.2 x_1.2 * X x_1 x) *
        ((if x.1 = (j'.1, m) then (1 : ℂ) else 0) * η x.2 j'.2))
      = ∑ m : a2, ∑ l' : r,
          (∑ l : r, η j.2 l * X ((j.1, m), l) ((j'.1, m), l')) * η l' j'.2 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (∑ x : Prod (Prod a1 a2) r,
        (∑ x_1 : Prod (Prod a1 a2) r,
            (if (j.1, m) = x_1.1 then (1 : ℂ) else 0) * η j.2 x_1.2 * X x_1 x) *
          ((if x.1 = (j'.1, m) then (1 : ℂ) else 0) * η x.2 j'.2))
        = ∑ x : Prod (Prod a1 a2) r,
          (if x.1 = (j'.1, m) then (1 : ℂ) else 0) *
            ((∑ x_1 : Prod (Prod a1 a2) r,
              (if (j.1, m) = x_1.1 then (1 : ℂ) else 0) * η j.2 x_1.2 * X x_1 x) *
              η x.2 j'.2) from by
      refine Finset.sum_congr rfl fun x _ => by ring]
    rw [sum_prod_ite_mul_left]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [show (∑ x_1 : Prod (Prod a1 a2) r,
        (if (j.1, m) = x_1.1 then (1 : ℂ) else 0) * η j.2 x_1.2 *
          X x_1 ((j'.1, m), l'))
        = ∑ x_1 : Prod (Prod a1 a2) r,
          (if (j.1, m) = x_1.1 then (1 : ℂ) else 0) *
            (η j.2 x_1.2 * X x_1 ((j'.1, m), l')) from by
      refine Finset.sum_congr rfl fun x _ => by ring]
    rw [sum_prod_ite_mul_right]
  have hR : (∑ x : Prod a1 r,
      (∑ j_1 : Prod a1 r, (if j.1 = j_1.1 then (1 : ℂ) else 0) * η j.2 j_1.2 *
          ∑ m : a2, X ((j_1.1, m), j_1.2) ((x.1, m), x.2)) *
        ((if x.1 = j'.1 then (1 : ℂ) else 0) * η x.2 j'.2))
      = ∑ l' : r,
          (∑ l : r, η j.2 l * ∑ m : a2, X ((j.1, m), l) ((j'.1, m), l')) * η l' j'.2 := by
    rw [show (∑ x : Prod a1 r,
        (∑ j_1 : Prod a1 r, (if j.1 = j_1.1 then (1 : ℂ) else 0) * η j.2 j_1.2 *
            ∑ m : a2, X ((j_1.1, m), j_1.2) ((x.1, m), x.2)) *
          ((if x.1 = j'.1 then (1 : ℂ) else 0) * η x.2 j'.2))
        = ∑ x : Prod a1 r,
          (if x.1 = j'.1 then (1 : ℂ) else 0) *
            ((∑ j_1 : Prod a1 r, (if j.1 = j_1.1 then (1 : ℂ) else 0) * η j.2 j_1.2 *
              ∑ m : a2, X ((j_1.1, m), j_1.2) ((x.1, m), x.2)) * η x.2 j'.2) from by
      refine Finset.sum_congr rfl fun x _ => by ring]
    rw [sum_prod_ite_mul_left]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [show (∑ j_1 : Prod a1 r, (if j.1 = j_1.1 then (1 : ℂ) else 0) * η j.2 j_1.2 *
        ∑ m : a2, X ((j_1.1, m), j_1.2) ((j'.1, m), l'))
        = ∑ j_1 : Prod a1 r, (if j.1 = j_1.1 then (1 : ℂ) else 0) *
            (η j.2 j_1.2 * ∑ m : a2, X ((j_1.1, m), j_1.2) ((j'.1, m), l')) from by
      refine Finset.sum_congr rfl fun x _ => by ring]
    rw [sum_prod_ite_mul_right]
  rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum]

omit [DecidableEq r] in
/-- Left multiplication by `1_{a₁} ⊗ η` under the `a₁` partial trace. -/
private theorem partialTraceA_kronecker_one_mul_left (η : CMatrix r)
    (Y : CMatrix (Prod a1 r)) :
    partialTraceA (a := a1) (b := r) (Matrix.kronecker (1 : CMatrix a1) η * Y) =
      η * partialTraceA (a := a1) (b := r) Y := by
  have h := partialTraceA_mul_kronecker_one_right (a := a1) (b := r)
    (Matrix.conjTranspose Y) (Matrix.conjTranspose η)
  have h2 := congrArg Matrix.conjTranspose h
  simp only [Matrix.kronecker] at h2
  simp only [partialTraceA_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] at h2
  simp only [Matrix.kronecker]
  exact h2

omit [DecidableEq r] in
/-- Sandwiched `a₁` partial trace against a Kronecker identity weight. -/
private theorem partialTraceA_kronecker_one_sandwich (η : CMatrix r)
    (Y : CMatrix (Prod a1 r)) :
    partialTraceA (a := a1) (b := r) (Matrix.kronecker (1 : CMatrix a1) η * Y *
        Matrix.kronecker (1 : CMatrix a1) η) =
      η * partialTraceA (a := a1) (b := r) Y * η := by
  rw [partialTraceA_mul_kronecker_one_right, partialTraceA_kronecker_one_mul_left]

omit [DecidableEq a1] [DecidableEq a2] [Fintype r] [DecidableEq r] in
/-- Regrouping: the `A₁ A₂` partial trace is the `A₁` partial trace of the
`A₂` partial trace. -/
private theorem partialTraceA_prod_eq_partialTraceA_decouplingPartialTraceA2
    (X : CMatrix (Prod (Prod a1 a2) r)) :
    partialTraceA (a := Prod a1 a2) (b := r) X =
      partialTraceA (a := a1) (b := r)
        (decouplingPartialTraceA2 (a1 := a1) (a2 := a2) (r := r) X) := by
  ext k k'
  simp only [partialTraceA, decouplingPartialTraceA2, Fintype.sum_prod_type]

omit [DecidableEq r] in
/-- Sandwiched `A` partial trace: the register weights pass through the
partial trace as `η ρ_R η`. -/
theorem partialTraceA_registerWeight_sandwich (η : CMatrix r)
    (X : CMatrix (Prod (Prod a1 a2) r)) :
    partialTraceA (a := Prod a1 a2) (b := r)
        (decouplingRegisterWeight η * X * decouplingRegisterWeight η) =
      η * partialTraceA (a := Prod a1 a2) (b := r) X * η := by
  rw [partialTraceA_prod_eq_partialTraceA_decouplingPartialTraceA2,
    decouplingPartialTraceA2_registerWeight_sandwich]
  simp only [decouplingSideWeight]
  rw [partialTraceA_kronecker_one_sandwich,
    ← partialTraceA_prod_eq_partialTraceA_decouplingPartialTraceA2]

/-- The `R` marginal of the `ω`-weighted state is `η ρ_R η`. -/
theorem decouplingRMarginal_registerWeight
    (ρ ρtilde : SubnormalizedState (Prod (Prod a1 a2) r)) (η : CMatrix r)
    (hconj : ρtilde.matrix =
      decouplingRegisterWeight η * ρ.matrix * decouplingRegisterWeight η) :
    decouplingRMarginal ρtilde = η * decouplingRMarginal ρ * η := by
  rw [decouplingRMarginal, decouplingRMarginal, hconj]
  exact partialTraceA_registerWeight_sandwich η ρ.matrix

/-- The decoupled marginal of the `ω`-weighted state is the `1_{A₁} ⊗ η`
sandwich of the decoupled marginal of the original state. -/
theorem decouplingSigma_registerWeight
    (ρ ρtilde : SubnormalizedState (Prod (Prod a1 a2) r)) (η : CMatrix r)
    (hconj : ρtilde.matrix =
      decouplingRegisterWeight η * ρ.matrix * decouplingRegisterWeight η)
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    decouplingSigma ρtilde U =
      decouplingSideWeight η * decouplingSigma ρ U * decouplingSideWeight η := by
  have hLW : decouplingConjugationLeft (a1 := a1) (a2 := a2) (r := r) U *
        decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) η =
      decouplingRegisterWeight η * decouplingConjugationLeft U := by
    simp only [decouplingConjugationLeft, decouplingRegisterWeight, Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  have hWsL : decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) η *
        star (decouplingConjugationLeft (a1 := a1) (a2 := a2) (r := r) U) =
      star (decouplingConjugationLeft (a1 := a1) (a2 := a2) (r := r) U) *
        decouplingRegisterWeight η := by
    simp only [decouplingConjugationLeft, decouplingRegisterWeight]
    rw [decouplingStar_kronecker_one]
    simp only [Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  have hL : decouplingConjugatedMatrix ρtilde U =
      decouplingRegisterWeight η * decouplingConjugatedMatrix ρ U *
        decouplingRegisterWeight η := by
    rw [decouplingConjugatedMatrix_eq_left, decouplingConjugatedMatrix_eq_left, hconj]
    calc decouplingConjugationLeft U * (decouplingRegisterWeight η * ρ.matrix *
            decouplingRegisterWeight η) * star (decouplingConjugationLeft U)
        = (decouplingConjugationLeft U * decouplingRegisterWeight η) * ρ.matrix *
            (decouplingRegisterWeight η * star (decouplingConjugationLeft U)) := by
          noncomm_ring
      _ = (decouplingRegisterWeight η * decouplingConjugationLeft U) * ρ.matrix *
            (star (decouplingConjugationLeft U) * decouplingRegisterWeight η) := by
          rw [hLW, hWsL]
      _ = decouplingRegisterWeight η *
            (decouplingConjugationLeft U * ρ.matrix * star (decouplingConjugationLeft U)) *
            decouplingRegisterWeight η := by
          noncomm_ring
  rw [decouplingSigma_eq_partialTraceA2, decouplingSigma_eq_partialTraceA2, hL,
    decouplingPartialTraceA2_registerWeight_sandwich]

/-- The decoupling target of the `ω`-weighted state is the `1_{A₁} ⊗ η`
sandwich of the decoupling target of the original state. -/
theorem decouplingTarget_registerWeight [Nonempty a1]
    (ρ ρtilde : SubnormalizedState (Prod (Prod a1 a2) r)) (η : CMatrix r)
    (hconj : ρtilde.matrix =
      decouplingRegisterWeight η * ρ.matrix * decouplingRegisterWeight η) :
    decouplingTarget ρtilde =
      decouplingSideWeight η * decouplingTarget ρ * decouplingSideWeight η := by
  have hR := decouplingRMarginal_registerWeight ρ ρtilde η hconj
  have hkey : decouplingSideWeight (a1 := a1) (r := r) η *
        Matrix.kronecker (1 : CMatrix a1) (decouplingRMarginal ρ) *
        decouplingSideWeight η =
      Matrix.kronecker (1 : CMatrix a1) (η * decouplingRMarginal ρ * η) := by
    simp only [decouplingSideWeight, Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  unfold decouplingTarget
  rw [hR, Matrix.mul_smul, Matrix.smul_mul, hkey]

/-- Kronecker products commute with the continuous functional calculus for
positive semidefinite weights. -/
private theorem decouplingSideWeight_rpow (ω : CMatrix r) (hω : ω.PosSemidef) (s : ℝ) :
    (decouplingSideWeight (a1 := a1) (r := r) ω) ^ s = decouplingSideWeight (a1 := a1) (r := r) (ω ^ s) := by
  simp only [decouplingSideWeight, ← CFC.rpow_eq_pow]
  rw [cMatrix_rpow_kronecker_psd (A := (1 : CMatrix a1)) (B := ω) Matrix.PosSemidef.one hω s]
  simp

omit [DecidableEq r] in
/-- The trace of the side weight `1_{A₁} ⊗ ω` is `|A₁| Tr ω`. -/
private theorem decouplingSideWeight_trace_re (ω : CMatrix r) :
    ((decouplingSideWeight (a1 := a1) (r := r) ω).trace).re =
      (Fintype.card a1 : ℝ) * (ω.trace).re := by
  simp only [decouplingSideWeight, Matrix.kronecker]
  rw [Matrix.trace_kronecker, Matrix.trace_one]
  simp [Complex.mul_re]

/-- BCR decoupling bound in collision form
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1288-1390].

`ρtilde` is the `ω`-conjugated state
`(1_A ⊗ ω^{-1/4}) ρ (1_A ⊗ ω^{-1/4})`; the hypothesis `hcoll` is the collision
form of the decoupling condition, which the min-entropy bridge supplies
separately.  The conclusion is the Haar-average trace-distance bound for the
original state `ρ`. -/
theorem decouplingHaarAverage_traceNorm_le_of_collision
    [Nonempty a1] [Nonempty a2] [Nonempty r] [Nontrivial (Prod a1 a2)]
    (ρ ρtilde : SubnormalizedState (Prod (Prod a1 a2) r))
    (ω : CMatrix r) (hω : ω.PosDef) (hωtr : (ω.trace).re = 1)
    (hconj : ρtilde.matrix = decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) (ω ^ (-(1 / 4) : ℝ)) * ρ.matrix *
      decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) (ω ^ (-(1 / 4) : ℝ)))
    {ε : ℝ} (hε : 0 < ε)
    (hcoll : (ρtilde.matrix * ρtilde.matrix).trace.re ≤
      (Fintype.card a2 : ℝ) * ε ^ 2 / (Fintype.card a1 : ℝ)) :
    (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        traceNorm (decouplingSigma ρ U - decouplingTarget ρ)
      ∂unitaryHaarMeasure (a := Prod a1 a2)) ≤ ε := by
  classical
  set η : CMatrix r := ω ^ (-(1 / 4) : ℝ) with hηdef
  set ξ : CMatrix (Prod a1 r) := decouplingSideWeight ω with hξdef
  set N : CMatrix (Prod a1 r) := decouplingSideWeight η with hNdef
  have hξpd : ξ.PosDef := by
    rw [hξdef]
    exact Matrix.PosDef.one.kronecker hω
  have hηeq : ξ ^ (-(1 / 4) : ℝ) = N := by
    rw [hξdef, hNdef, hηdef]
    rw [decouplingSideWeight_rpow ω hω.posSemidef]
  have hξtr : (ξ.trace).re = (Fintype.card a1 : ℝ) := by
    rw [hξdef, decouplingSideWeight_trace_re, hωtr, mul_one]
  have hpair : ∀ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
      traceNorm (decouplingSigma ρ U - decouplingTarget ρ) ≤
        Real.sqrt (Fintype.card a1 : ℝ) *
          Real.sqrt (hilbertSchmidtSq (decouplingSigma ρtilde U - decouplingTarget ρtilde)) := by
    intro U
    have hS : (decouplingSigma ρ U - decouplingTarget ρ).IsHermitian :=
      (decouplingSigma_isHermitian ρ U).sub (decouplingTarget_isHermitian ρ)
    have hren := traceNorm_le_sqrt_trace_mul_weighted_hilbertSchmidtSq
      (decouplingSigma ρ U - decouplingTarget ρ) ξ hS hξpd
    rw [hξtr, hηeq] at hren
    have hNsand : N * (decouplingSigma ρ U - decouplingTarget ρ) * N =
        decouplingSigma ρtilde U - decouplingTarget ρtilde := by
      rw [hNdef]
      rw [show decouplingSideWeight η * (decouplingSigma ρ U - decouplingTarget ρ) *
            decouplingSideWeight η =
          decouplingSideWeight η * decouplingSigma ρ U * decouplingSideWeight η -
            decouplingSideWeight η * decouplingTarget ρ * decouplingSideWeight η from by
        noncomm_ring]
      rw [← decouplingSigma_registerWeight ρ ρtilde η hconj U,
        ← decouplingTarget_registerWeight ρ ρtilde η hconj]
    rw [hNsand] at hren
    exact hren
  have hcont_tn : Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      traceNorm (decouplingSigma ρ U - decouplingTarget ρ) :=
    traceNorm_continuous.comp ((decouplingSigma_continuous ρ).sub continuous_const)
  have hint_tn : Integrable (fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      traceNorm (decouplingSigma ρ U - decouplingTarget ρ))
      (unitaryHaarMeasure (a := Prod a1 a2)) :=
    hcont_tn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcont_var : Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      decouplingVarianceIntegrand ρtilde U := by
    have hdiff : Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
        decouplingSigma ρtilde U - decouplingTarget ρtilde :=
      (decouplingSigma_continuous ρtilde).sub continuous_const
    exact Complex.reCLM.continuous.comp (Continuous.matrix_trace
      ((Continuous.star hdiff).matrix_mul hdiff))
  have hint_var : Integrable (fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      decouplingVarianceIntegrand ρtilde U) (unitaryHaarMeasure (a := Prod a1 a2)) :=
    hcont_var.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_sqrt : Integrable (fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      Real.sqrt (decouplingVarianceIntegrand ρtilde U))
      (unitaryHaarMeasure (a := Prod a1 a2)) :=
    (Real.continuous_sqrt.comp hcont_var).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hvar_le : (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        decouplingVarianceIntegrand ρtilde U ∂unitaryHaarMeasure (a := Prod a1 a2)) ≤
      (1 / (Fintype.card a2 : ℝ)) *
        ((ρtilde.matrix * ρtilde.matrix).trace).re :=
    integral_decouplingVariance_le (a1 := a1) (a2 := a2) (r := r) ρtilde
  have hfinal : Real.sqrt (Fintype.card a1 : ℝ) *
      Real.sqrt ((1 / (Fintype.card a2 : ℝ)) *
        ((ρtilde.matrix * ρtilde.matrix).trace).re) ≤ ε := by
    have hpos1 : (0 : ℝ) < (Fintype.card a1 : ℝ) := by exact_mod_cast Fintype.card_pos
    have hpos2 : (0 : ℝ) < (Fintype.card a2 : ℝ) := by exact_mod_cast Fintype.card_pos
    have hmono : (1 / (Fintype.card a2 : ℝ)) *
        ((ρtilde.matrix * ρtilde.matrix).trace).re ≤ ε ^ 2 / (Fintype.card a1 : ℝ) := by
      calc (1 / (Fintype.card a2 : ℝ)) * ((ρtilde.matrix * ρtilde.matrix).trace).re
          ≤ (1 / (Fintype.card a2 : ℝ)) *
              ((Fintype.card a2 : ℝ) * ε ^ 2 / (Fintype.card a1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hcoll (by positivity)
        _ = ε ^ 2 / (Fintype.card a1 : ℝ) := by
            field_simp
    calc Real.sqrt (Fintype.card a1 : ℝ) *
          Real.sqrt ((1 / (Fintype.card a2 : ℝ)) * ((ρtilde.matrix * ρtilde.matrix).trace).re)
        ≤ Real.sqrt (Fintype.card a1 : ℝ) *
            Real.sqrt (ε ^ 2 / (Fintype.card a1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmono) (Real.sqrt_nonneg _)
      _ = ε := by
          rw [← Real.sqrt_mul (by positivity)]
          rw [show (Fintype.card a1 : ℝ) * (ε ^ 2 / (Fintype.card a1 : ℝ)) = ε ^ 2 from by
            field_simp]
          exact Real.sqrt_sq hε.le
  calc (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        traceNorm (decouplingSigma ρ U - decouplingTarget ρ)
        ∂unitaryHaarMeasure (a := Prod a1 a2))
      ≤ ∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
          Real.sqrt (Fintype.card a1 : ℝ) *
            Real.sqrt (decouplingVarianceIntegrand ρtilde U)
          ∂unitaryHaarMeasure (a := Prod a1 a2) := by
        apply integral_mono_ae hint_tn (hint_sqrt.const_mul _)
        filter_upwards with U
        exact hpair U
    _ = Real.sqrt (Fintype.card a1 : ℝ) *
          (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
            Real.sqrt (decouplingVarianceIntegrand ρtilde U)
            ∂unitaryHaarMeasure (a := Prod a1 a2)) := by
        rw [integral_const_mul]
    _ ≤ Real.sqrt (Fintype.card a1 : ℝ) *
          Real.sqrt (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
            (Real.sqrt (decouplingVarianceIntegrand ρtilde U)) ^ 2
            ∂unitaryHaarMeasure (a := Prod a1 a2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        refine integral_le_sqrt_integral_sq_of_nonneg
          (Filter.Eventually.of_forall fun U => Real.sqrt_nonneg _) hint_sqrt ?_
        refine hint_var.congr ?_
        filter_upwards with U
        exact (Real.sq_sqrt (hilbertSchmidtSq_nonneg _)).symm
    _ = Real.sqrt (Fintype.card a1 : ℝ) *
          Real.sqrt (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
            decouplingVarianceIntegrand ρtilde U ∂unitaryHaarMeasure (a := Prod a1 a2)) := by
        congr 2
        exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
          Real.sq_sqrt (hilbertSchmidtSq_nonneg _))
    _ ≤ Real.sqrt (Fintype.card a1 : ℝ) *
          Real.sqrt ((1 / (Fintype.card a2 : ℝ)) *
            ((ρtilde.matrix * ρtilde.matrix).trace).re) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvar_le) (Real.sqrt_nonneg _)
    _ ≤ ε := hfinal

/-- Deterministic corollary of `decouplingHaarAverage_traceNorm_le_of_collision`:
some unitary attains the averaged bound. -/
theorem decoupling_exists_unitary_traceNorm_le_of_collision
    [Nonempty a1] [Nonempty a2] [Nonempty r] [Nontrivial (Prod a1 a2)]
    (ρ ρtilde : SubnormalizedState (Prod (Prod a1 a2) r))
    (ω : CMatrix r) (hω : ω.PosDef) (hωtr : (ω.trace).re = 1)
    (hconj : ρtilde.matrix = decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) (ω ^ (-(1 / 4) : ℝ)) * ρ.matrix *
      decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) (ω ^ (-(1 / 4) : ℝ)))
    {ε : ℝ} (hε : 0 < ε)
    (hcoll : (ρtilde.matrix * ρtilde.matrix).trace.re ≤
      (Fintype.card a2 : ℝ) * ε ^ 2 / (Fintype.card a1 : ℝ)) :
    ∃ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
      traceNorm (decouplingSigma ρ U - decouplingTarget ρ) ≤ ε := by
  have hcont_tn : Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      traceNorm (decouplingSigma ρ U - decouplingTarget ρ) :=
    traceNorm_continuous.comp ((decouplingSigma_continuous ρ).sub continuous_const)
  exact unitaryHaar_exists_le_of_integral_le
    (f := fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      traceNorm (decouplingSigma ρ U - decouplingTarget ρ))
    (hcont_tn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (decouplingHaarAverage_traceNorm_le_of_collision ρ ρtilde ω hω hωtr hconj hε hcoll)

/-! ## Matrix-level decoupling quantities

The min-entropy bridge applies the collision-form bound to the raw
`ω`-conjugated matrix `(1_A ⊗ ω^{-1/4}) ρ (1_A ⊗ ω^{-1/4})`, whose trace can
exceed one, so it is not a `SubnormalizedState`.  The definitions and estimates
below therefore accept an arbitrary matrix `M` on `(A₁ × A₂) × R`; the
state-level objects are recovered at `M = ρ.matrix` by the `_state` lemmas. -/

/-- The `A`-side unitary conjugation `(U ⊗ 1_R) M (U† ⊗ 1_R)` of an arbitrary
matrix on `(A₁ × A₂) × R`. -/
def decouplingConjugatedMatrixM (M : CMatrix (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) : CMatrix (Prod (Prod a1 a2) r) :=
  Matrix.kronecker (U : CMatrix (Prod a1 a2)) (1 : CMatrix r) * M *
    Matrix.kronecker (star (U : CMatrix (Prod a1 a2))) (1 : CMatrix r)

@[simp]
theorem decouplingConjugatedMatrixM_state
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    decouplingConjugatedMatrixM ρ.matrix U = decouplingConjugatedMatrix ρ U :=
  rfl

/-- The `A₂`-partial trace of the conjugated matrix `M`, i.e. the decoupled
marginal of the raw matrix `M`. -/
def decouplingSigmaM (M : CMatrix (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) : CMatrix (Prod a1 r) :=
  fun j j' =>
    Finset.univ.sum fun m : a2 =>
      decouplingConjugatedMatrixM M U ((j.1, m), j.2) ((j'.1, m), j'.2)

@[simp]
theorem decouplingSigmaM_apply (M : CMatrix (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) (j j' : Prod a1 r) :
    decouplingSigmaM M U j j' =
      Finset.univ.sum fun m : a2 =>
        decouplingConjugatedMatrixM M U ((j.1, m), j.2) ((j'.1, m), j'.2) :=
  rfl

@[simp]
theorem decouplingSigmaM_state
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    decouplingSigmaM ρ.matrix U = decouplingSigma ρ U :=
  rfl

/-- The `R` marginal of a raw matrix on `(A₁ × A₂) × R`. -/
def decouplingRMarginalM (M : CMatrix (Prod (Prod a1 a2) r)) : CMatrix r :=
  partialTraceA (a := Prod a1 a2) (b := r) M

@[simp]
theorem decouplingRMarginalM_state
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    decouplingRMarginalM ρ.matrix = decouplingRMarginal ρ :=
  rfl

/-- The product target `(1_{A₁}/|A₁|) ⊗ Tr_A M` of a raw matrix `M`. -/
def decouplingTargetM (M : CMatrix (Prod (Prod a1 a2) r)) :
    CMatrix (Prod a1 r) :=
  ((1 / (Fintype.card a1 : ℝ) : ℝ) : ℂ) •
    Matrix.kronecker (1 : CMatrix a1) (decouplingRMarginalM M)

@[simp]
theorem decouplingTargetM_state
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) :
    decouplingTargetM ρ.matrix = decouplingTarget ρ :=
  rfl

/-- The squared Hilbert--Schmidt deviation of the raw matrix `M` from its
product target. -/
noncomputable def decouplingVarianceIntegrandM
    (M : CMatrix (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) : ℝ :=
  hilbertSchmidtSq (decouplingSigmaM M U - decouplingTargetM M)

@[simp]
theorem decouplingVarianceIntegrandM_state
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    decouplingVarianceIntegrandM ρ.matrix U = decouplingVarianceIntegrand ρ U :=
  rfl

/-- The raw conjugated matrix scales linearly in real scalars. -/
theorem decouplingConjugatedMatrixM_smul (c : ℝ)
    (M : CMatrix (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    decouplingConjugatedMatrixM ((c : ℂ) • M) U =
      (c : ℂ) • decouplingConjugatedMatrixM M U := by
  unfold decouplingConjugatedMatrixM
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- The raw decoupled marginal scales linearly in real scalars. -/
theorem decouplingSigmaM_smul (c : ℝ) (M : CMatrix (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    decouplingSigmaM ((c : ℂ) • M) U = (c : ℂ) • decouplingSigmaM M U := by
  ext j j'
  simp only [decouplingSigmaM_apply, decouplingConjugatedMatrixM_smul,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]

omit [DecidableEq a1] [DecidableEq a2] [Fintype r] [DecidableEq r] in
/-- The raw `R` marginal scales linearly in real scalars. -/
theorem decouplingRMarginalM_smul (c : ℝ) (M : CMatrix (Prod (Prod a1 a2) r)) :
    decouplingRMarginalM ((c : ℂ) • M) = (c : ℂ) • decouplingRMarginalM M := by
  unfold decouplingRMarginalM partialTraceA
  ext k k'
  change (∑ x : Prod a1 a2, (c : ℂ) * M (x, k) (x, k')) =
    (c : ℂ) * ∑ x : Prod a1 a2, M (x, k) (x, k')
  rw [Finset.mul_sum]

omit [DecidableEq a2] [Fintype r] [DecidableEq r] in
/-- The raw product target scales linearly in real scalars. -/
theorem decouplingTargetM_smul [Nonempty a1] (c : ℝ)
    (M : CMatrix (Prod (Prod a1 a2) r)) :
    decouplingTargetM ((c : ℂ) • M) = (c : ℂ) • decouplingTargetM M := by
  unfold decouplingTargetM
  rw [decouplingRMarginalM_smul]
  have hkr : Matrix.kronecker (1 : CMatrix a1) ((c : ℂ) • decouplingRMarginalM M) =
      (c : ℂ) • Matrix.kronecker (1 : CMatrix a1) (decouplingRMarginalM M) :=
    Matrix.kronecker_smul (c : ℂ) (1 : CMatrix a1) (decouplingRMarginalM M)
  rw [hkr, smul_smul, smul_smul]
  congr 1
  ring

/-- Real scalar multiplication factors out of the Hilbert--Schmidt square. -/
theorem hilbertSchmidtSq_smul_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (X : CMatrix ι) :
    hilbertSchmidtSq ((c : ℂ) • X) = c ^ 2 * hilbertSchmidtSq X := by
  unfold hilbertSchmidtSq
  have hstar : star ((c : ℂ) • X) = (c : ℂ) • star X := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
    ext i j
    simp [Matrix.conjTranspose_apply, Complex.conj_ofReal]
  rw [hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul]
  have hcc : (((c : ℂ) * (c : ℂ)).re) = c ^ 2 := by
    rw [Complex.mul_re]
    simp
    ring
  have hci : (((c : ℂ) * (c : ℂ)).im) = 0 := by
    rw [Complex.mul_im]
    simp
  rw [Complex.mul_re, hcc, hci]
  ring

/-- The raw variance integrand is quadratic in real scalars. -/
theorem decouplingVarianceIntegrandM_smul [Nonempty a1] (c : ℝ)
    (M : CMatrix (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    decouplingVarianceIntegrandM ((c : ℂ) • M) U =
      c ^ 2 * decouplingVarianceIntegrandM M U := by
  unfold decouplingVarianceIntegrandM
  rw [decouplingSigmaM_smul, decouplingTargetM_smul, ← smul_sub,
    hilbertSchmidtSq_smul_real]

omit [Fintype a1] [Fintype a2] [Fintype r] [DecidableEq r] in
/-- The register weight `1_A ⊗ η` is Hermitian whenever `η` is. -/
theorem decouplingRegisterWeight_isHermitian (η : CMatrix r) (hη : η.IsHermitian) :
    (decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) η).IsHermitian := by
  unfold decouplingRegisterWeight
  rw [Matrix.IsHermitian]
  simp only [Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hη.eq]

omit [DecidableEq r] in
/-- The register weights multiply: `(1_A ⊗ η)(1_A ⊗ θ) = 1_A ⊗ (ηθ)`. -/
theorem decouplingRegisterWeight_mul (η θ : CMatrix r) :
    decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) (η * θ) =
      decouplingRegisterWeight η * decouplingRegisterWeight θ := by
  unfold decouplingRegisterWeight
  simp only [Matrix.kronecker]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [Fintype a1] [Fintype a2] [Fintype r] in
/-- The unit register weight is the identity. -/
theorem decouplingRegisterWeight_one :
    decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) (1 : CMatrix r) = 1 := by
  unfold decouplingRegisterWeight
  simp only [Matrix.kronecker]
  rw [Matrix.one_kronecker_one]

omit [Fintype a1] [Fintype a2] [Fintype r] [DecidableEq r] in
/-- The register weight is additive in the `R` factor. -/
theorem decouplingRegisterWeight_add (η θ : CMatrix r) :
    decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) (η + θ) =
      decouplingRegisterWeight η + decouplingRegisterWeight θ := by
  unfold decouplingRegisterWeight
  simp only [Matrix.kronecker]
  rw [Matrix.kronecker_add]

omit [Fintype a1] [Fintype a2] [Fintype r] [DecidableEq r] in
/-- The register weight is homogeneous in the `R` factor. -/
theorem decouplingRegisterWeight_smul (c : ℂ) (η : CMatrix r) :
    decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) (c • η) =
      c • decouplingRegisterWeight η := by
  unfold decouplingRegisterWeight
  simp only [Matrix.kronecker]
  rw [Matrix.kronecker_smul]

omit [DecidableEq r] in
/-- The side weights multiply: `(1_{A₁} ⊗ η)(1_{A₁} ⊗ θ) = 1_{A₁} ⊗ (ηθ)`. -/
theorem decouplingSideWeight_mul (η θ : CMatrix r) :
    decouplingSideWeight (a1 := a1) (r := r) (η * θ) =
      decouplingSideWeight η * decouplingSideWeight θ := by
  unfold decouplingSideWeight
  simp only [Matrix.kronecker]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem decouplingSigmaM_eq_partialTraceA2
    (M : CMatrix (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    decouplingSigmaM M U = decouplingPartialTraceA2 (decouplingConjugatedMatrixM M U) :=
  rfl

private theorem decouplingConjugatedMatrixM_eq_left
    (M : CMatrix (Prod (Prod a1 a2) r))
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    decouplingConjugatedMatrixM M U =
      decouplingConjugationLeft U * M * star (decouplingConjugationLeft U) := by
  unfold decouplingConjugatedMatrixM decouplingConjugationLeft
  rw [decouplingStar_kronecker_one]

/-- The conjugated raw matrix depends continuously on the conjugating
unitary. -/
theorem decouplingConjugatedMatrixM_continuous
    (M : CMatrix (Prod (Prod a1 a2) r)) :
    Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      decouplingConjugatedMatrixM M U := by
  have hL := decouplingConjugationLeft_continuous (a1 := a1) (a2 := a2) (r := r)
  have hmain : Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      decouplingConjugationLeft (a1 := a1) (a2 := a2) (r := r) U * M *
        star (decouplingConjugationLeft (a1 := a1) (a2 := a2) (r := r) U) :=
    (hL.matrix_mul continuous_const).matrix_mul (Continuous.star hL)
  exact hmain.congr fun U => (decouplingConjugatedMatrixM_eq_left M U).symm

/-- The raw decoupled marginal depends continuously on the conjugating
unitary. -/
theorem decouplingSigmaM_continuous (M : CMatrix (Prod (Prod a1 a2) r)) :
    Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ => decouplingSigmaM M U := by
  have h := decouplingConjugatedMatrixM_continuous (a1 := a1) (a2 := a2) (r := r) M
  refine continuous_pi fun j => continuous_pi fun j' => ?_
  simp only [decouplingSigmaM_apply]
  refine continuous_finsetSum _ fun m _ => ?_
  have h1 : Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      decouplingConjugatedMatrixM M U ((j.1, m), j.2) :=
    (continuous_apply ((j.1, m), j.2)).comp h
  exact (continuous_apply ((j'.1, m), j'.2)).comp h1

/-- The decoupled marginal of the `ω`-weighted raw matrix is the
`1_{A₁} ⊗ η` sandwich of the decoupled marginal of the raw matrix. -/
theorem decouplingSigmaM_registerWeight
    (M : CMatrix (Prod (Prod a1 a2) r)) (η : CMatrix r)
    (U : Matrix.unitaryGroup (Prod a1 a2) ℂ) :
    decouplingSigmaM (decouplingRegisterWeight η * M * decouplingRegisterWeight η) U =
      decouplingSideWeight η * decouplingSigmaM M U * decouplingSideWeight η := by
  have hLW : decouplingConjugationLeft (a1 := a1) (a2 := a2) (r := r) U *
        decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) η =
      decouplingRegisterWeight η * decouplingConjugationLeft U := by
    simp only [decouplingConjugationLeft, decouplingRegisterWeight, Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  have hWsL : decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) η *
        star (decouplingConjugationLeft (a1 := a1) (a2 := a2) (r := r) U) =
      star (decouplingConjugationLeft (a1 := a1) (a2 := a2) (r := r) U) *
        decouplingRegisterWeight η := by
    simp only [decouplingConjugationLeft, decouplingRegisterWeight]
    rw [decouplingStar_kronecker_one]
    simp only [Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  have hL : decouplingConjugatedMatrixM
        (decouplingRegisterWeight η * M * decouplingRegisterWeight η) U =
      decouplingRegisterWeight η * decouplingConjugatedMatrixM M U *
        decouplingRegisterWeight η := by
    rw [decouplingConjugatedMatrixM_eq_left, decouplingConjugatedMatrixM_eq_left]
    calc decouplingConjugationLeft U *
            (decouplingRegisterWeight η * M * decouplingRegisterWeight η) *
            star (decouplingConjugationLeft U)
        = (decouplingConjugationLeft U * decouplingRegisterWeight η) * M *
            (decouplingRegisterWeight η * star (decouplingConjugationLeft U)) := by
          noncomm_ring
      _ = (decouplingRegisterWeight η * decouplingConjugationLeft U) * M *
            (star (decouplingConjugationLeft U) * decouplingRegisterWeight η) := by
          rw [hLW, hWsL]
      _ = decouplingRegisterWeight η *
            (decouplingConjugationLeft U * M * star (decouplingConjugationLeft U)) *
            decouplingRegisterWeight η := by
          noncomm_ring
  rw [decouplingSigmaM_eq_partialTraceA2, decouplingSigmaM_eq_partialTraceA2, hL,
    decouplingPartialTraceA2_registerWeight_sandwich]

omit [DecidableEq r] in
/-- The product target of the `ω`-weighted raw matrix is the `1_{A₁} ⊗ η`
sandwich of the product target of the raw matrix. -/
theorem decouplingTargetM_registerWeight [Nonempty a1]
    (M : CMatrix (Prod (Prod a1 a2) r)) (η : CMatrix r) :
    decouplingTargetM (decouplingRegisterWeight η * M * decouplingRegisterWeight η) =
      decouplingSideWeight η * decouplingTargetM M * decouplingSideWeight η := by
  have hR : decouplingRMarginalM
        (decouplingRegisterWeight η * M * decouplingRegisterWeight η) =
      η * decouplingRMarginalM M * η := by
    unfold decouplingRMarginalM
    exact partialTraceA_registerWeight_sandwich η M
  have hkey : decouplingSideWeight (a1 := a1) (r := r) η *
        Matrix.kronecker (1 : CMatrix a1) (decouplingRMarginalM M) *
        decouplingSideWeight η =
      Matrix.kronecker (1 : CMatrix a1) (η * decouplingRMarginalM M * η) := by
    simp only [decouplingSideWeight, Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  unfold decouplingTargetM
  rw [hR, Matrix.mul_smul, Matrix.smul_mul, hkey]

/-- The raw variance bound: for any positive semidefinite `M`, the Haar average
of the squared Hilbert--Schmidt deviation of its decoupled marginal from the
product target is at most `(1/|A₂|) Tr[M²]`.  This is the `lem:haar-help` bound
applied to the normalized matrix `M / Tr M`. -/
theorem integral_decouplingVarianceM_le
    [Nonempty a1] [Nonempty a2] [Nontrivial (Prod a1 a2)]
    (M : CMatrix (Prod (Prod a1 a2) r)) (hM : M.PosSemidef) :
    (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        decouplingVarianceIntegrandM M U ∂unitaryHaarMeasure (a := Prod a1 a2)) ≤
      (1 / (Fintype.card a2 : ℝ)) * ((M * M).trace).re := by
  by_cases hM0 : M = 0
  · subst hM0
    have hzero : ∀ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        decouplingVarianceIntegrandM (0 : CMatrix (Prod (Prod a1 a2) r)) U = 0 := by
      intro U
      have hs : decouplingSigmaM (0 : CMatrix (Prod (Prod a1 a2) r)) U = 0 := by
        ext j j'
        simp [decouplingSigmaM_apply, decouplingConjugatedMatrixM]
      have hrm : decouplingRMarginalM (0 : CMatrix (Prod (Prod a1 a2) r)) = 0 := by
        unfold decouplingRMarginalM partialTraceA
        ext k k'
        simp
      have ht : decouplingTargetM (0 : CMatrix (Prod (Prod a1 a2) r)) = 0 := by
        unfold decouplingTargetM
        rw [hrm]
        simp only [Matrix.kronecker]
        rw [Matrix.kronecker_zero, smul_zero]
      unfold decouplingVarianceIntegrandM
      rw [hs, ht, sub_zero]
      unfold hilbertSchmidtSq
      simp
    simp [hzero]
  · have hcpos : 0 < M.trace.re := by
      have hnonneg := (Matrix.PosSemidef.trace_nonneg hM).1
      have hne : M.trace.re ≠ 0 := by
        intro h
        apply hM0
        apply (Matrix.PosSemidef.trace_eq_zero_iff hM).mp
        apply Complex.ext
        · exact h
        · exact (Matrix.PosSemidef.trace_nonneg hM).2.symm
      exact lt_of_le_of_ne hnonneg hne.symm
    let c : ℝ := M.trace.re
    have hc : 0 < c := hcpos
    let ρhat : SubnormalizedState (Prod (Prod a1 a2) r) :=
      { matrix := ((c⁻¹ : ℝ) : ℂ) • M
        pos := hM.smul (by
          rw [Complex.zero_le_real]
          positivity)
        trace_le_one := by
          rw [Matrix.trace_smul]
          have him : M.trace.im = 0 :=
            (Matrix.PosSemidef.trace_nonneg hM).2.symm
          have hre : ((((c⁻¹ : ℝ) : ℂ) * M.trace).re) = 1 := by
            rw [Complex.mul_re]
            simp only [Complex.ofReal_re, Complex.ofReal_im, him, mul_zero, sub_zero]
            rw [show M.trace.re = c from rfl]
            field_simp [hc.ne']
          rw [smul_eq_mul, hre] }
    have hstate := integral_decouplingVariance_le (a1 := a1) (a2 := a2) (r := r) ρhat
    have hvar : ∀ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        decouplingVarianceIntegrandM M U =
          c ^ 2 * decouplingVarianceIntegrand ρhat U := by
      intro U
      have h := decouplingVarianceIntegrandM_smul (a1 := a1) (a2 := a2) (r := r) c⁻¹ M U
      have hval : decouplingVarianceIntegrand ρhat U =
          decouplingVarianceIntegrandM (((c⁻¹ : ℝ) : ℂ) • M) U := rfl
      rw [hval, h]
      have hcc : c ^ 2 * (c⁻¹) ^ 2 = 1 := by field_simp
      rw [← mul_assoc, hcc, one_mul]
    have hInt : (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
          decouplingVarianceIntegrandM M U ∂unitaryHaarMeasure (a := Prod a1 a2)) =
        c ^ 2 * (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
          decouplingVarianceIntegrand ρhat U ∂unitaryHaarMeasure (a := Prod a1 a2)) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U => hvar U)
    have hsqρ : ((ρhat.matrix * ρhat.matrix).trace).re = hilbertSchmidtSq ρhat.matrix :=
      (hilbertSchmidtSq_eq_trace_mul_self_of_isHermitian ρhat.pos.isHermitian).symm
    have hsqM : ((M * M).trace).re = hilbertSchmidtSq M :=
      (hilbertSchmidtSq_eq_trace_mul_self_of_isHermitian hM.isHermitian).symm
    calc (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
          decouplingVarianceIntegrandM M U ∂unitaryHaarMeasure (a := Prod a1 a2))
        = c ^ 2 * (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
            decouplingVarianceIntegrand ρhat U ∂unitaryHaarMeasure (a := Prod a1 a2)) := hInt
      _ ≤ c ^ 2 * ((1 / (Fintype.card a2 : ℝ)) *
            ((ρhat.matrix * ρhat.matrix).trace).re) :=
          mul_le_mul_of_nonneg_left hstate (by positivity)
      _ = (1 / (Fintype.card a2 : ℝ)) * ((M * M).trace).re := by
          rw [hsqρ, show ρhat.matrix = ((c⁻¹ : ℝ) : ℂ) • M from rfl,
            hilbertSchmidtSq_smul_real, hsqM]
          field_simp [hc.ne']

/-! ## The collision bound for the `ω`-conjugated matrix

If a positive semidefinite `M` is dominated by `D · (1_A ⊗ ω)` for a full-rank
density `ω`, then the `ω^{-1/4}`-conjugated matrix has squared trace at most
`D · Tr M`.  Together with `Tr M ≤ 1` this is the source's collision estimate
(ii) for the min-entropy bridge. -/

/-- The collision estimate for the `ω`-conjugated matrix
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1288-1390]: if
`M ≤ D · (1_A ⊗ ω)` and `ω` is positive definite, then
`Tr[((1_A ⊗ ω^{-1/4}) M (1_A ⊗ ω^{-1/4}))²] ≤ D · Tr M`. -/
theorem decouplingConjugatedMatrixM_mul_self_trace_le
    (M : CMatrix (Prod (Prod a1 a2) r)) (hM : M.PosSemidef)
    (ω : CMatrix r) (hω : ω.PosDef) (D : ℝ)
    (hle : M ≤ (D : ℂ) • decouplingRegisterWeight ω) :
    (((decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r)
          (ω ^ (-(1 / 4) : ℝ)) * M *
        decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) (ω ^ (-(1 / 4) : ℝ))) *
      (decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) (ω ^ (-(1 / 4) : ℝ)) * M *
        decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) (ω ^ (-(1 / 4) : ℝ)))).trace).re ≤
      D * M.trace.re := by
  classical
  set η : CMatrix r := ω ^ (-(1 / 4) : ℝ) with hηdef
  set W : CMatrix (Prod (Prod a1 a2) r) :=
    decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) η with hWdef
  have hstrict : IsStrictlyPositive ω := Matrix.PosDef.isStrictlyPositive hω
  have hηherm : η.IsHermitian := by
    rw [hηdef]
    exact (Matrix.nonneg_iff_posSemidef.mp
      (CFC.rpow_nonneg (a := ω) (y := (-(1 / 4) : ℝ)))).isHermitian
  have hWherm : W.IsHermitian := by
    rw [hWdef]
    exact decouplingRegisterWeight_isHermitian η hηherm
  -- `ω^{-1/4} · ω · ω^{-1/4} = ω^{1/2}`
  have hω1 : ω ^ (1 : ℝ) = ω := CFC.rpow_one ω hstrict.nonneg
  have hprod1 : ω ^ (-(1 / 4) : ℝ) * ω = ω ^ (3 / 4 : ℝ) := by
    have h : ω ^ (-(1 / 4) : ℝ) * ω ^ (1 : ℝ) = ω ^ (-(1 / 4) + 1 : ℝ) :=
      (CFC.rpow_add (a := ω) (x := -(1 / 4)) (y := (1 : ℝ)) hstrict.isUnit).symm
    rw [hω1] at h
    rwa [show (-(1 / 4 : ℝ) + 1) = (3 / 4 : ℝ) by norm_num] at h
  have hprod2 : ω ^ (3 / 4 : ℝ) * ω ^ (-(1 / 4) : ℝ) = ω ^ (1 / 2 : ℝ) := by
    have h : ω ^ (3 / 4 : ℝ) * ω ^ (-(1 / 4) : ℝ) = ω ^ ((3 / 4 : ℝ) + -(1 / 4)) :=
      (CFC.rpow_add (a := ω) (x := (3 / 4 : ℝ)) (y := -(1 / 4)) hstrict.isUnit).symm
    rwa [show ((3 / 4 : ℝ) + -(1 / 4)) = (1 / 2 : ℝ) by norm_num] at h
  have hωsplit : ω ^ (-(1 / 4) : ℝ) * ω * ω ^ (-(1 / 4) : ℝ) = ω ^ (1 / 2 : ℝ) := by
    rw [hprod1, hprod2]
  have hWmulW : W * decouplingRegisterWeight ω * W =
      decouplingRegisterWeight (ω ^ (1 / 2 : ℝ)) := by
    calc W * decouplingRegisterWeight ω * W
        = decouplingRegisterWeight η * decouplingRegisterWeight ω *
            decouplingRegisterWeight η := by rw [hWdef]
      _ = decouplingRegisterWeight (η * ω * η) := by
            rw [← decouplingRegisterWeight_mul, ← decouplingRegisterWeight_mul]
      _ = decouplingRegisterWeight (ω ^ (1 / 2 : ℝ)) := by rw [hηdef, hωsplit]
  -- the sandwich of `M` by `W`
  have hMtilde_psd : (W * M * W).PosSemidef := by
    have h := hM.mul_mul_conjTranspose_same W
    rwa [hWherm.eq] at h
  -- the domination passes through the sandwich
  have hdiff : ((D : ℂ) • decouplingRegisterWeight ω - M).PosSemidef :=
    Matrix.le_iff.mp hle
  have hcong : (W * ((D : ℂ) • decouplingRegisterWeight ω - M) * W).PosSemidef := by
    have h := hdiff.mul_mul_conjTranspose_same W
    rwa [hWherm.eq] at h
  have hcong_eq : W * ((D : ℂ) • decouplingRegisterWeight ω - M) * W =
      (D : ℂ) • decouplingRegisterWeight (ω ^ (1 / 2 : ℝ)) - W * M * W := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hWmulW]
  have hpsd : ((D : ℂ) • decouplingRegisterWeight (ω ^ (1 / 2 : ℝ)) -
      W * M * W).PosSemidef := by
    rwa [← hcong_eq]
  -- trace inequality from `0 ≤ Tr[(WM W)(D 1⊗ω^{1/2} - WMW)]`
  have hmain := cMatrix_trace_mul_posSemidef_re_nonneg hMtilde_psd hpsd
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul] at hmain
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hmain
  -- `Tr[(WMW)(1⊗ω^{1/2})] = Tr M`
  have htraceM : ((W * M * W * decouplingRegisterWeight (ω ^ (1 / 2 : ℝ))).trace).re =
      M.trace.re := by
    have hWRmul : W * decouplingRegisterWeight (ω ^ (1 / 2 : ℝ)) =
        decouplingRegisterWeight (ω ^ (1 / 4 : ℝ)) := by
      rw [hWdef, ← decouplingRegisterWeight_mul]
      congr 1
      rw [hηdef, ← CFC.rpow_add (x := -(1 / 4)) (y := (1 / 2 : ℝ)) hstrict.isUnit,
        show (-(1 / 4 : ℝ) + 1 / 2) = (1 / 4 : ℝ) by norm_num]
    have hWR : decouplingRegisterWeight (ω ^ (1 / 4 : ℝ)) * W = 1 := by
      rw [hWdef, ← decouplingRegisterWeight_mul, hηdef,
        show ω ^ (1 / 4 : ℝ) * ω ^ (-(1 / 4) : ℝ) = 1 from
          CFC.rpow_mul_rpow_neg (1 / 4) hstrict,
        decouplingRegisterWeight_one]
    rw [Matrix.mul_assoc, hWRmul]
    rw [Matrix.trace_mul_comm (W * M) (decouplingRegisterWeight (ω ^ (1 / 4 : ℝ)))]
    rw [← Matrix.mul_assoc, hWR, Matrix.one_mul]
  have hineq : ((W * M * W) * (W * M * W)).trace.re ≤ D * M.trace.re := by
    have hfin : ((W * M * W) * (W * M * W)).trace.re ≤
        D * ((W * M * W * decouplingRegisterWeight (ω ^ (1 / 2 : ℝ))).trace).re := by
      linarith
    rwa [htraceM] at hfin
  exact hineq

/-- BCR decoupling bound in collision form, for a raw (not necessarily
subnormalized) `ω`-conjugated matrix [BertaChristandlRenner2009Qrst,
QRST_v18.tex:1288-1390].

The conclusion concerns the subnormalized state `ρ`; the collision hypothesis is
stated for the raw matrix `Mtilde`, which need not be subnormalized. -/
theorem decouplingHaarAverage_traceNorm_le_of_collision_matrix
    [Nonempty a1] [Nonempty a2] [Nonempty r] [Nontrivial (Prod a1 a2)]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r))
    (Mtilde : CMatrix (Prod (Prod a1 a2) r)) (hMtilde : Mtilde.PosSemidef)
    (ω : CMatrix r) (hω : ω.PosDef) (hωtr : (ω.trace).re = 1)
    (hconj : Mtilde =
      decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) (ω ^ (-(1 / 4) : ℝ)) *
        ρ.matrix *
        decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) (ω ^ (-(1 / 4) : ℝ)))
    {ε : ℝ} (hε : 0 < ε)
    (hcoll : (Mtilde * Mtilde).trace.re ≤
      (Fintype.card a2 : ℝ) * ε ^ 2 / (Fintype.card a1 : ℝ)) :
    (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        traceNorm (decouplingSigma ρ U - decouplingTarget ρ)
      ∂unitaryHaarMeasure (a := Prod a1 a2)) ≤ ε := by
  classical
  set η : CMatrix r := ω ^ (-(1 / 4) : ℝ) with hηdef
  set ξ : CMatrix (Prod a1 r) := decouplingSideWeight (a1 := a1) (r := r) ω with hξdef
  set N : CMatrix (Prod a1 r) := decouplingSideWeight (a1 := a1) (r := r) η with hNdef
  have hξpd : ξ.PosDef := by
    rw [hξdef]
    exact Matrix.PosDef.one.kronecker hω
  have hηeq : ξ ^ (-(1 / 4) : ℝ) = N := by
    rw [hξdef, hNdef, hηdef]
    rw [decouplingSideWeight_rpow ω hω.posSemidef]
  have hξtr : (ξ.trace).re = (Fintype.card a1 : ℝ) := by
    rw [hξdef, decouplingSideWeight_trace_re, hωtr, mul_one]
  have hpair : ∀ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
      traceNorm (decouplingSigma ρ U - decouplingTarget ρ) ≤
        Real.sqrt (Fintype.card a1 : ℝ) *
          Real.sqrt (decouplingVarianceIntegrandM Mtilde U) := by
    intro U
    have hS : (decouplingSigma ρ U - decouplingTarget ρ).IsHermitian :=
      (decouplingSigma_isHermitian ρ U).sub (decouplingTarget_isHermitian ρ)
    have hren := traceNorm_le_sqrt_trace_mul_weighted_hilbertSchmidtSq
      (decouplingSigma ρ U - decouplingTarget ρ) ξ hS hξpd
    rw [hξtr, hηeq] at hren
    have hNsand : N * (decouplingSigma ρ U - decouplingTarget ρ) * N =
        decouplingSigmaM Mtilde U - decouplingTargetM Mtilde := by
      rw [hNdef, hconj, decouplingSigmaM_registerWeight,
        decouplingTargetM_registerWeight, decouplingSigmaM_state,
        decouplingTargetM_state]
      noncomm_ring
    rw [hNsand] at hren
    exact hren
  have hcont_tn : Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      traceNorm (decouplingSigma ρ U - decouplingTarget ρ) :=
    traceNorm_continuous.comp ((decouplingSigma_continuous ρ).sub continuous_const)
  have hint_tn : Integrable (fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      traceNorm (decouplingSigma ρ U - decouplingTarget ρ))
      (unitaryHaarMeasure (a := Prod a1 a2)) :=
    hcont_tn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcont_var : Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      decouplingVarianceIntegrandM Mtilde U := by
    have hdiff : Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
        decouplingSigmaM Mtilde U - decouplingTargetM Mtilde :=
      (decouplingSigmaM_continuous Mtilde).sub continuous_const
    exact Complex.reCLM.continuous.comp (Continuous.matrix_trace
      ((Continuous.star hdiff).matrix_mul hdiff))
  have hint_var : Integrable (fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      decouplingVarianceIntegrandM Mtilde U) (unitaryHaarMeasure (a := Prod a1 a2)) :=
    hcont_var.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_sqrt : Integrable (fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      Real.sqrt (decouplingVarianceIntegrandM Mtilde U))
      (unitaryHaarMeasure (a := Prod a1 a2)) :=
    (Real.continuous_sqrt.comp hcont_var).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hvar_le : (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        decouplingVarianceIntegrandM Mtilde U ∂unitaryHaarMeasure (a := Prod a1 a2)) ≤
      (1 / (Fintype.card a2 : ℝ)) * ((Mtilde * Mtilde).trace).re :=
    integral_decouplingVarianceM_le (a1 := a1) (a2 := a2) (r := r) Mtilde hMtilde
  have hfinal : Real.sqrt (Fintype.card a1 : ℝ) *
      Real.sqrt ((1 / (Fintype.card a2 : ℝ)) *
        ((Mtilde * Mtilde).trace).re) ≤ ε := by
    have hpos1 : (0 : ℝ) < (Fintype.card a1 : ℝ) := by exact_mod_cast Fintype.card_pos
    have hpos2 : (0 : ℝ) < (Fintype.card a2 : ℝ) := by exact_mod_cast Fintype.card_pos
    have hmono : (1 / (Fintype.card a2 : ℝ)) *
        ((Mtilde * Mtilde).trace).re ≤ ε ^ 2 / (Fintype.card a1 : ℝ) := by
      calc (1 / (Fintype.card a2 : ℝ)) * ((Mtilde * Mtilde).trace).re
          ≤ (1 / (Fintype.card a2 : ℝ)) *
              ((Fintype.card a2 : ℝ) * ε ^ 2 / (Fintype.card a1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hcoll (by positivity)
        _ = ε ^ 2 / (Fintype.card a1 : ℝ) := by
            field_simp
    calc Real.sqrt (Fintype.card a1 : ℝ) *
          Real.sqrt ((1 / (Fintype.card a2 : ℝ)) * ((Mtilde * Mtilde).trace).re)
        ≤ Real.sqrt (Fintype.card a1 : ℝ) *
            Real.sqrt (ε ^ 2 / (Fintype.card a1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmono) (Real.sqrt_nonneg _)
      _ = ε := by
          rw [← Real.sqrt_mul (by positivity)]
          rw [show (Fintype.card a1 : ℝ) * (ε ^ 2 / (Fintype.card a1 : ℝ)) = ε ^ 2 from by
            field_simp]
          exact Real.sqrt_sq hε.le
  calc (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        traceNorm (decouplingSigma ρ U - decouplingTarget ρ)
        ∂unitaryHaarMeasure (a := Prod a1 a2))
      ≤ ∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
          Real.sqrt (Fintype.card a1 : ℝ) *
            Real.sqrt (decouplingVarianceIntegrandM Mtilde U)
          ∂unitaryHaarMeasure (a := Prod a1 a2) := by
        apply integral_mono_ae hint_tn (hint_sqrt.const_mul _)
        filter_upwards with U
        exact hpair U
    _ = Real.sqrt (Fintype.card a1 : ℝ) *
          (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
            Real.sqrt (decouplingVarianceIntegrandM Mtilde U)
            ∂unitaryHaarMeasure (a := Prod a1 a2)) := by
        rw [integral_const_mul]
    _ ≤ Real.sqrt (Fintype.card a1 : ℝ) *
          Real.sqrt (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
            (Real.sqrt (decouplingVarianceIntegrandM Mtilde U)) ^ 2
            ∂unitaryHaarMeasure (a := Prod a1 a2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        refine integral_le_sqrt_integral_sq_of_nonneg
          (Filter.Eventually.of_forall fun U => Real.sqrt_nonneg _) hint_sqrt ?_
        refine hint_var.congr ?_
        filter_upwards with U
        exact (Real.sq_sqrt (hilbertSchmidtSq_nonneg _)).symm
    _ = Real.sqrt (Fintype.card a1 : ℝ) *
          Real.sqrt (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
            decouplingVarianceIntegrandM Mtilde U ∂unitaryHaarMeasure (a := Prod a1 a2)) := by
        congr 2
        exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
          Real.sq_sqrt (hilbertSchmidtSq_nonneg _))
    _ ≤ Real.sqrt (Fintype.card a1 : ℝ) *
          Real.sqrt ((1 / (Fintype.card a2 : ℝ)) *
            ((Mtilde * Mtilde).trace).re) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvar_le) (Real.sqrt_nonneg _)
    _ ≤ ε := hfinal

/-! ## The min-entropy bridge

The source's condition `log₂|A₁| ≤ (log₂|A| + H_min(A|R))/2 - log₂(1/ε)` is
equivalent to `2^{-H_min(A|R)} ≤ |A₂| ε²/|A₁|`, i.e. to a bound on the raw
conditional min-entropy scale.  The collision estimate is then obtained by
regularizing the scale optimizer and taking the infimum in the trace slack, so
the final bound keeps the exact constant `ε`. -/

/-- The log-form min-entropy condition implies the collision-scale bound
`2^{-H_min(A|R)} = conditionalMinEntropyScale ≤ |A₂| ε²/|A₁|`. -/
private theorem decoupling_conditionalMinEntropyScale_le_of_log2
    [Nonempty a1] [Nonempty a2] [Nonempty r]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) {ε : ℝ} (hε : 0 < ε)
    (hρ : ρ.matrix ≠ 0)
    (hmin : log2 (Fintype.card a1 : ℝ) ≤
      (log2 (Fintype.card (Prod a1 a2) : ℝ) + ρ.conditionalMinEntropyFinite hρ) / 2 -
        log2 (1 / ε)) :
    ρ.conditionalMinEntropyScale (a := Prod a1 a2) ≤
      (Fintype.card a2 : ℝ) * ε ^ 2 / (Fintype.card a1 : ℝ) := by
  classical
  have hρtrace : 0 < ρ.matrix.trace.re := by
    have hnn := ρ.trace_nonneg
    have hne : ρ.matrix.trace.re ≠ 0 := by
      intro h
      apply hρ
      apply (Matrix.PosSemidef.trace_eq_zero_iff ρ.pos).mp
      exact Complex.ext (by simpa using h) (by simpa using ρ.trace_im_zero)
    exact lt_of_le_of_ne hnn hne.symm
  have hscalepos : 0 < ρ.conditionalMinEntropyScale (a := Prod a1 a2) :=
    ρ.conditionalMinEntropyScale_pos_of_trace_pos (a := Prod a1 a2) hρtrace
  have hH : ρ.conditionalMinEntropyFinite hρ =
      -log2 (ρ.conditionalMinEntropyScale (a := Prod a1 a2)) := by
    rw [SubnormalizedState.conditionalMinEntropyFinite]
    exact ρ.conditionalMinEntropy_eq_neg_log2_scale_of_trace_pos (a := Prod a1 a2) hρtrace
  have hn1pos : (0 : ℝ) < (Fintype.card a1 : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn2pos : (0 : ℝ) < (Fintype.card a2 : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn1 : (Fintype.card a1 : ℝ) ≠ 0 := hn1pos.ne'
  have hn2 : (Fintype.card a2 : ℝ) ≠ 0 := hn2pos.ne'
  have hcardA : (Fintype.card (Prod a1 a2) : ℝ) =
      (Fintype.card a1 : ℝ) * (Fintype.card a2 : ℝ) := by
    rw [Fintype.card_prod]
    push_cast
    ring
  have hmin' : log2 (Fintype.card a1 : ℝ) ≤
      (log2 (Fintype.card a1 : ℝ) + log2 (Fintype.card a2 : ℝ) -
        log2 (ρ.conditionalMinEntropyScale (a := Prod a1 a2))) / 2 + log2 ε := by
    have hlogdiv : log2 (1 / ε) = -log2 ε := log2_one_div ε
    rw [hH, hcardA, log2_mul hn1 hn2, hlogdiv] at hmin
    linarith
  have hstep : log2 (ρ.conditionalMinEntropyScale (a := Prod a1 a2)) ≤
      log2 (Fintype.card a2 : ℝ) - log2 (Fintype.card a1 : ℝ) + 2 * log2 ε := by
    linarith
  have hYpos : 0 < (Fintype.card a2 : ℝ) * ε ^ 2 / (Fintype.card a1 : ℝ) := by
    positivity
  have hlogY : log2 ((Fintype.card a2 : ℝ) * ε ^ 2 / (Fintype.card a1 : ℝ)) =
      log2 (Fintype.card a2 : ℝ) - log2 (Fintype.card a1 : ℝ) + 2 * log2 ε := by
    rw [show (Fintype.card a2 : ℝ) * ε ^ 2 / (Fintype.card a1 : ℝ) =
        ((Fintype.card a2 : ℝ) * ε ^ 2) * (1 / (Fintype.card a1 : ℝ)) from by ring]
    rw [log2_mul (mul_ne_zero hn2 (pow_ne_zero 2 hε.ne')) (one_div_ne_zero hn1),
      log2_one_div, log2_mul hn2 (pow_ne_zero 2 hε.ne')]
    have he2 : log2 (ε ^ 2) = 2 * log2 ε := by
      rw [pow_two, log2_mul hε.ne' hε.ne']
      ring
    rw [he2]
    ring
  have hlogineq : log2 (ρ.conditionalMinEntropyScale (a := Prod a1 a2)) ≤
      log2 ((Fintype.card a2 : ℝ) * ε ^ 2 / (Fintype.card a1 : ℝ)) := by
    rw [hlogY]
    exact hstep
  have hlogNat : Real.log (ρ.conditionalMinEntropyScale (a := Prod a1 a2)) ≤
      Real.log ((Fintype.card a2 : ℝ) * ε ^ 2 / (Fintype.card a1 : ℝ)) := by
    have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    unfold log2 at hlogineq
    have hmul := mul_le_mul_of_nonneg_right hlogineq hlog2pos.le
    rwa [div_mul_cancel₀ _ hlog2pos.ne', div_mul_cancel₀ _ hlog2pos.ne'] at hmul
  exact (Real.log_le_log_iff hscalepos hYpos).mp hlogNat

/-- BCR min-entropy decoupling theorem [BertaChristandlRenner2009Qrst,
QRST_v18.tex:245-256].

If `log₂|A₁| ≤ (log₂|A| + H_min(A|R)_ρ)/2 - log₂(1/ε)`, then the Haar average
of the trace distance between the decoupled marginal `σ_{A₁R}(U)` and the
product target `(1_{A₁}/|A₁|) ⊗ ρ_R` is at most `ε`. -/
theorem decouplingHaarAverage_traceNorm_le_minEntropy
    [Nonempty a1] [Nonempty a2] [Nonempty r] [Nontrivial (Prod a1 a2)]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) {ε : ℝ} (hε : 0 < ε)
    (hρ : ρ.matrix ≠ 0)
    (hmin : log2 (Fintype.card a1 : ℝ) ≤
      (log2 (Fintype.card (Prod a1 a2) : ℝ) + ρ.conditionalMinEntropyFinite hρ) / 2 -
        log2 (1 / ε)) :
    (∫ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
        traceNorm (decouplingSigma ρ U - decouplingTarget ρ)
      ∂unitaryHaarMeasure (a := Prod a1 a2)) ≤ ε := by
  classical
  have hscale := decoupling_conditionalMinEntropyScale_le_of_log2
    (a1 := a1) (a2 := a2) (r := r) ρ hε hρ hmin
  refine le_of_forall_pos_le_add ?_
  intro δ hδ
  have hn1pos : (0 : ℝ) < (Fintype.card a1 : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn2pos : (0 : ℝ) < (Fintype.card a2 : ℝ) := by exact_mod_cast Fintype.card_pos
  have hnRpos : (0 : ℝ) < (Fintype.card r : ℝ) := by exact_mod_cast Fintype.card_pos
  set Δ : ℝ := (ε + δ) ^ 2 - ε ^ 2 with hΔdef
  have hΔpos : 0 < Δ := by rw [hΔdef]; nlinarith
  set δ1 : ℝ := Δ * (Fintype.card a2 : ℝ) / (4 * (Fintype.card a1 : ℝ)) with hδ1def
  have hδ1pos : 0 < δ1 := by rw [hδ1def]; positivity
  set η : ℝ := Δ * (Fintype.card a2 : ℝ) /
    (4 * (Fintype.card a1 : ℝ) * (Fintype.card r : ℝ)) with hηdef
  have hηpos : 0 < η := by rw [hηdef]; positivity
  have hsum : δ1 + η * (Fintype.card r : ℝ) =
      Δ * (Fintype.card a2 : ℝ) / (2 * (Fintype.card a1 : ℝ)) := by
    rw [hδ1def, hηdef]
    field_simp
    ring
  -- choose a feasible side operator with trace close to the scale
  have hne := ρ.conditionalMinEntropyScaleValueSet_nonempty (a := Prod a1 a2)
  have hbdd := ρ.conditionalMinEntropyScaleValueSet_bddBelow (a := Prod a1 a2)
  have hlt : sInf (ρ.conditionalMinEntropyScaleValueSet (a := Prod a1 a2)) <
      ρ.conditionalMinEntropyScale (a := Prod a1 a2) + δ1 := by
    rw [SubnormalizedState.conditionalMinEntropyScale_eq_sInf_scaleValueSet]
    linarith
  obtain ⟨t, htmem, htlt⟩ := (csInf_lt_iff hbdd hne).mp hlt
  have htmem' : ∃ T : CMatrix r,
      SubnormalizedState.ConditionalMinEntropyScaleFeasible (a := Prod a1 a2) ρ T ∧
        t = T.trace.re := by
    simpa [SubnormalizedState.conditionalMinEntropyScaleValueSet_eq] using htmem
  obtain ⟨T, hTfeas, htT⟩ := htmem'
  have hTle : T.trace.re < ρ.conditionalMinEntropyScale (a := Prod a1 a2) + δ1 := by
    rw [← htT]
    exact htlt
  -- regularized side operator and its normalized version
  set S : CMatrix r := T + (η : ℂ) • (1 : CMatrix r) with hSdef
  have hSposdef : S.PosDef := by
    rw [hSdef]
    exact Matrix.PosDef.posSemidef_add hTfeas.1
      (Matrix.PosDef.smul Matrix.PosDef.one ((Complex.zero_lt_real).mpr hηpos))
  have htrS : S.trace.re = T.trace.re + η * (Fintype.card r : ℝ) := by
    rw [hSdef, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  set D : ℝ := S.trace.re with hDdef
  have hDpos : 0 < D := by
    rw [htrS]
    have hTtr : 0 ≤ T.trace.re := (Matrix.PosSemidef.trace_nonneg hTfeas.1).1
    linarith [hTtr, mul_pos hηpos hnRpos]
  set ω : CMatrix r := ((D⁻¹ : ℝ) : ℂ) • S with hωdef
  have hωposdef : ω.PosDef := by
    rw [hωdef]
    exact hSposdef.smul ((Complex.zero_lt_real).mpr (inv_pos.mpr hDpos))
  have hωtr : (ω.trace).re = 1 := by
    rw [hωdef, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
    have hSim : S.trace.im = 0 :=
      (Matrix.PosSemidef.trace_nonneg hSposdef.posSemidef).2.symm
    simp only [Complex.ofReal_re, Complex.ofReal_im, hSim, mul_zero, sub_zero]
    rw [← hDdef]
    exact inv_mul_cancel₀ hDpos.ne'
  -- the domination `ρ ≤ D · (1_A ⊗ ω)`
  have hRT : ρ.matrix ≤ decouplingRegisterWeight T := hTfeas.2
  have hRS : decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) T ≤
      decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) S := by
    rw [hSdef, decouplingRegisterWeight_add (a1 := a1) (a2 := a2) (r := r),
      decouplingRegisterWeight_smul (a1 := a1) (a2 := a2) (r := r),
      decouplingRegisterWeight_one (a1 := a1) (a2 := a2) (r := r)]
    rw [Matrix.le_iff]
    have heq : decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) T +
        (η : ℂ) • (1 : CMatrix (Prod (Prod a1 a2) r)) -
        decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) T =
        (η : ℂ) • (1 : CMatrix (Prod (Prod a1 a2) r)) := by abel
    rw [heq]
    have hone : ((1 : CMatrix (Prod (Prod a1 a2) r))).PosSemidef :=
      Matrix.PosSemidef.one
    exact Matrix.PosSemidef.smul hone (le_of_lt ((Complex.zero_lt_real).mpr hηpos))
  have hDω : (D : ℂ) • decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) ω =
      decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) S := by
    rw [hωdef, decouplingRegisterWeight_smul (a1 := a1) (a2 := a2) (r := r), smul_smul]
    have hsc : (D : ℂ) * ((D⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hDpos.ne', Complex.ofReal_one]
    rw [hsc, one_smul]
  have hleh : ρ.matrix ≤ (D : ℂ) • decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) ω := by
    rw [hDω]
    exact le_trans hRT hRS
  -- the raw `ω`-conjugated matrix
  set Mtilde : CMatrix (Prod (Prod a1 a2) r) :=
    decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) (ω ^ (-(1 / 4) : ℝ)) * ρ.matrix *
      decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) (ω ^ (-(1 / 4) : ℝ)) with hMdef
  have hηherm : (ω ^ (-(1 / 4) : ℝ)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp
      (CFC.rpow_nonneg (a := ω) (y := (-(1 / 4) : ℝ)))).isHermitian
  have hWherm : (decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) (ω ^ (-(1 / 4) : ℝ))).IsHermitian :=
    decouplingRegisterWeight_isHermitian _ hηherm
  have hMtilde_psd : Mtilde.PosSemidef := by
    rw [hMdef]
    have h := ρ.pos.mul_mul_conjTranspose_same (decouplingRegisterWeight (a1 := a1) (a2 := a2) (r := r) (ω ^ (-(1 / 4) : ℝ)))
    rwa [hWherm.eq] at h
  -- the collision estimate
  have hsharp := decouplingConjugatedMatrixM_mul_self_trace_le
    (a1 := a1) (a2 := a2) (r := r) ρ.matrix ρ.pos ω hωposdef D hleh
  have hcollD : (Mtilde * Mtilde).trace.re ≤ D := by
    have h2 : D * ρ.matrix.trace.re ≤ D := by
      have htr1 : ρ.matrix.trace.re ≤ 1 := ρ.trace_le_one
      nlinarith [hDpos]
    rw [hMdef]
    linarith [hsharp, h2]
  -- assemble the arithmetic threshold for `ε'`
  have hDle : D ≤ (Fintype.card a2 : ℝ) * ε ^ 2 / (Fintype.card a1 : ℝ) +
      Δ * (Fintype.card a2 : ℝ) / (2 * (Fintype.card a1 : ℝ)) := by
    rw [htrS]
    linarith
  set ε' : ℝ := Real.sqrt ((Fintype.card a1 : ℝ) * D / (Fintype.card a2 : ℝ)) with hε'def
  have harg : 0 ≤ (Fintype.card a1 : ℝ) * D / (Fintype.card a2 : ℝ) := by positivity
  have hε'pos : 0 < ε' := by
    rw [hε'def]
    exact Real.sqrt_pos.mpr (by positivity)
  have hε'sq : ε' ^ 2 = (Fintype.card a1 : ℝ) * D / (Fintype.card a2 : ℝ) := by
    rw [hε'def]
    exact Real.sq_sqrt harg
  have hcoll : (Mtilde * Mtilde).trace.re ≤
      (Fintype.card a2 : ℝ) * ε' ^ 2 / (Fintype.card a1 : ℝ) := by
    rw [hε'sq]
    have hnn1 : (Fintype.card a1 : ℝ) ≠ 0 := hn1pos.ne'
    have hnn2 : (Fintype.card a2 : ℝ) ≠ 0 := hn2pos.ne'
    have heq : (Fintype.card a2 : ℝ) *
        ((Fintype.card a1 : ℝ) * D / (Fintype.card a2 : ℝ)) /
        (Fintype.card a1 : ℝ) = D := by
      field_simp
    rw [heq]
    exact hcollD
  have hmain := decouplingHaarAverage_traceNorm_le_of_collision_matrix
    (a1 := a1) (a2 := a2) (r := r) ρ Mtilde hMtilde_psd ω hωposdef hωtr hMdef hε'pos hcoll
  -- `ε' ≤ ε + δ`
  have hε'le : ε' ≤ ε + δ := by
    have hsq : ε' ^ 2 ≤ (ε + δ) ^ 2 := by
      rw [hε'sq]
      have hKey : (Fintype.card a1 : ℝ) * D / (Fintype.card a2 : ℝ) ≤ ε ^ 2 + Δ / 2 := by
        rw [div_le_iff₀ hn2pos]
        have hmul := mul_le_mul_of_nonneg_left hDle hn1pos.le
        have hE : (Fintype.card a1 : ℝ) *
            ((Fintype.card a2 : ℝ) * ε ^ 2 / (Fintype.card a1 : ℝ) +
              Δ * (Fintype.card a2 : ℝ) / (2 * (Fintype.card a1 : ℝ))) =
            (ε ^ 2 + Δ / 2) * (Fintype.card a2 : ℝ) := by
          field_simp
        linarith
      have hKey2 : ε ^ 2 + Δ / 2 ≤ (ε + δ) ^ 2 := by
        rw [hΔdef]
        nlinarith
      linarith
    calc ε' = Real.sqrt (ε' ^ 2) := (Real.sqrt_sq hε'pos.le).symm
      _ ≤ Real.sqrt ((ε + δ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ε + δ := Real.sqrt_sq (by linarith [hε.le])
  exact le_trans hmain hε'le

/-- Deterministic corollary of `decouplingHaarAverage_traceNorm_le_minEntropy`:
some unitary attains the averaged min-entropy bound. -/
theorem decoupling_exists_unitary_traceNorm_le_minEntropy
    [Nonempty a1] [Nonempty a2] [Nonempty r] [Nontrivial (Prod a1 a2)]
    (ρ : SubnormalizedState (Prod (Prod a1 a2) r)) {ε : ℝ} (hε : 0 < ε)
    (hρ : ρ.matrix ≠ 0)
    (hmin : log2 (Fintype.card a1 : ℝ) ≤
      (log2 (Fintype.card (Prod a1 a2) : ℝ) + ρ.conditionalMinEntropyFinite hρ) / 2 -
        log2 (1 / ε)) :
    ∃ U : Matrix.unitaryGroup (Prod a1 a2) ℂ,
      traceNorm (decouplingSigma ρ U - decouplingTarget ρ) ≤ ε := by
  have hcont_tn : Continuous fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      traceNorm (decouplingSigma ρ U - decouplingTarget ρ) :=
    traceNorm_continuous.comp ((decouplingSigma_continuous ρ).sub continuous_const)
  exact unitaryHaar_exists_le_of_integral_le
    (f := fun U : Matrix.unitaryGroup (Prod a1 a2) ℂ =>
      traceNorm (decouplingSigma ρ U - decouplingTarget ρ))
    (hcont_tn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (decouplingHaarAverage_traceNorm_le_minEntropy ρ hε hρ hmin)

end

end QIT
