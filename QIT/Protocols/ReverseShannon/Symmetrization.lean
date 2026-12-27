/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Channels.Diamond
public import QIT.Channels.DiamondNorm
public import QIT.Coding.Classical.HSWDirect.TensorPower
public import QIT.Core.Channel
public import QIT.Core.Map
public import QIT.Core.Pure
public import QIT.Core.State
public import QIT.Core.System
public import QIT.Protocols.ReverseShannon.ConverseGadget
public import QIT.Protocols.ReverseShannon.DiamondAncilla
public import QIT.States.Purification.ReferenceIsometry
public import QIT.States.TraceNorm.Distance
public import QIT.States.TraceNorm.Variational
public import QIT.Symmetry.DeFinetti.FiniteReference
public import QIT.Symmetry.DeFinetti.Postselection
public import QIT.Symmetry.DeFinetti.RennerProjectors
public import QIT.Symmetry.DeFinetti.Twirling
public import QIT.Symmetry.SymmetricSubspace
public import QIT.Util.Matrix
public import QIT.Util.TensorPower

/-!
# Permutation symmetrization and the post-selection error reduction

A candidate simulator `P` of the `n`-fold tensor power of a channel is made
permutation symmetric with shared randomness: Alice and Bob agree on a uniformly
random permutation `σ` of the `n` tensor factors, Alice applies `σ` to the
input of `P`, and Bob applies `σ⁻¹` to its output.  The symmetrized simulator
is the convex combination of these conjugated simulators.

For a target `F` that commutes with the permutation channels, the difference
between `F` and the symmetrized simulator is again permutation covariant, and
its action on the purified post-selection reference has trace norm at most that
of the original difference `F - P`: a permutation of the input register of the
reference is the same as the inverse permutation of the reference register,
which leaves the trace norm unchanged.  The post-selection bound then bounds
the diamond value between `F` and the symmetrized simulator by the polynomial
factor `(n + 1) ^ (|a| ^ 2 - 1)` times the reference error of the original
simulator.  A simulator driven by imperfect shared randomness is a perturbation
of the symmetrized simulator, with a defect measured by the sum of the absolute
differences between its joint law of the two permutations and the ideal one.

The purified reference state is fixed by a simultaneous tensor-factor
permutation of its input register and its reference register.  A permutation of
only one of the two registers does not preserve it; it can be exchanged for the
inverse permutation of the other register.
-/

@[expose] public section

open scoped BigOperators ComplexOrder MatrixOrder

namespace QIT

universe u v w x y

noncomputable section

/-! ### Tensor-power channels and permutation channels -/

section TensorPowerPermutation

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

namespace Channel

/-- Two channels with the same underlying matrix map coincide; the remaining
channel fields are propositions. -/
private theorem ext_of_map_eq {Phi Psi : Channel a b} (h : Phi.map = Psi.map) : Phi = Psi := by
  cases Phi
  cases Psi
  cases h
  rfl

omit [DecidableEq a] in
/-- Reindexing a double sum over a tensor-power system by a label
self-equivalence on both summation variables. -/
private theorem sum_sum_equiv_apply {n : ℕ} {M : Type*} [AddCommMonoid M]
    (e : QIT.TensorPower a n ≃ QIT.TensorPower a n)
    (G : QIT.TensorPower a n → QIT.TensorPower a n → M) :
    ∑ x, ∑ x', G (e x) (e x') = ∑ u, ∑ u', G u u' := by
  calc
    (∑ x, ∑ x', G (e x) (e x')) = ∑ x, ∑ v, G (e x) v :=
        Finset.sum_congr rfl fun x _ => Equiv.sum_comp e (G (e x))
    _ = ∑ u, ∑ v, G u v := Equiv.sum_comp e (fun u => ∑ v, G u v)

/-- An `n`-fold tensor power of a channel commutes with every permutation
channel on the `n` tensor factors: permuting the input factors and then
applying the tensor power is the same channel as applying the tensor power and
then permuting the output factors. -/
theorem tensorPower_comp_permutationChannel (E : Channel a b) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (E.tensorPower n).comp (permutationChannel n σ) =
      (permutationChannel n σ).comp (E.tensorPower n) := by
  apply ext_of_map_eq
  ext X y y'
  simp only [Channel.comp, LinearMap.comp_apply]
  rw [permutationChannel_map_apply, MatrixMap.map_eq_sum_single (E.tensorPower n).map
    ((permutationChannel n σ).map X), MatrixMap.map_eq_sum_single (E.tensorPower n).map X]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, permutationChannel_map_apply,
    E.tensorPower_map_single_apply, tensorPowerEquiv_permEquiv]
  rw [← sum_sum_equiv_apply (permEquiv n σ) (fun u u' =>
    X u u' * ∏ i, E.map (Matrix.single (tensorPowerEquiv n u i) (tensorPowerEquiv n u' i) 1)
      (tensorPowerEquiv n y (σ⁻¹ i)) (tensorPowerEquiv n y' (σ⁻¹ i)))]
  simp only [tensorPowerEquiv_permEquiv]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  refine congrArg (X (permEquiv n σ x) (permEquiv n σ x') * ·) ?_
  exact (Equiv.prod_comp (σ⁻¹) (fun j =>
    E.map (Matrix.single (tensorPowerEquiv n x j) (tensorPowerEquiv n x' j) 1)
      (tensorPowerEquiv n y j) (tensorPowerEquiv n y' j))).symm

/-- Mirror form of `Channel.tensorPower_comp_permutationChannel`. -/
theorem permutationChannel_comp_tensorPower (E : Channel a b) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (permutationChannel n σ).comp (E.tensorPower n) =
      (E.tensorPower n).comp (permutationChannel n σ) :=
  (E.tensorPower_comp_permutationChannel n σ).symm

/-- Matrix-level form of `Channel.tensorPower_comp_permutationChannel`: applying
the tensor power of a channel to a permuted matrix permutes the tensor-power
image of the matrix. -/
theorem tensorPower_map_comp_permutationChannel (E : Channel a b) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (X : CMatrix (QIT.TensorPower a n)) :
    (E.tensorPower n).map ((permutationChannel n σ).map X) =
      (permutationChannel n σ).map ((E.tensorPower n).map X) := by
  show ((E.tensorPower n).comp (permutationChannel n σ)).map X =
    ((permutationChannel n σ).comp (E.tensorPower n)).map X
  rw [E.tensorPower_comp_permutationChannel n σ]

/-- State-level form of `Channel.tensorPower_comp_permutationChannel`. -/
theorem tensorPower_applyState_permutationChannel (E : Channel a b) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (ρ : State (QIT.TensorPower a n)) :
    (E.tensorPower n).applyState ((permutationChannel n σ).applyState ρ) =
      (permutationChannel n σ).applyState ((E.tensorPower n).applyState ρ) := by
  rw [← Channel.applyState_comp, ← Channel.applyState_comp,
    E.tensorPower_comp_permutationChannel n σ]

end Channel

end TensorPowerPermutation

/-! ### Convex mixtures of channels -/

section ConvexMixture

variable {ι : Type w}
variable [Fintype ι]
variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

namespace Channel

/-- The Choi matrix of a finite weighted sum of matrix maps is the same
weighted sum of the Choi matrices. -/
private theorem choi_sum_smul (f : ι → MatrixMap a b) (c : ι → ℝ) :
    MatrixMap.choi (∑ i, c i • f i) = ∑ i, c i • MatrixMap.choi (f i) := by
  ext ij kl
  simp [MatrixMap.choi, Matrix.sum_apply, Finset.sum_apply]

/-- A finite convex combination of channels: the weights are nonnegative real
numbers summing to one, and the mixture acts on each input matrix as the same
convex combination of the component outputs. -/
def convexMixture (P : ι → Channel a b) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : Channel a b where
  map := ∑ i, p i • (P i).map
  completelyPositive := by
    rw [MatrixMap.IsCompletelyPositive, choi_sum_smul]
    refine Matrix.posSemidef_sum Finset.univ fun i _ => ?_
    exact (show (MatrixMap.choi (P i).map).PosSemidef from (P i).completelyPositive).smul
      (hp i)
  tracePreserving := by
    intro X
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.trace_sum, Matrix.trace_smul]
    calc
      (∑ i, p i • ((P i).map X).trace) = ∑ i, p i • X.trace := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(P i).tracePreserving X]
      _ = (∑ i, p i) • X.trace := (Finset.sum_smul (f := fun i => p i) (x := X.trace)).symm
      _ = X.trace := by rw [hsum, one_smul]
  mapsPositive := by
    intro X hX
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    refine Matrix.posSemidef_sum Finset.univ fun i _ => ?_
    exact ((P i).mapsPositive X hX).smul (hp i)

/-- A convex mixture of channels acts on a matrix as the convex combination of
the component outputs. -/
@[simp]
theorem convexMixture_map (P : ι → Channel a b) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (X : CMatrix a) :
    (convexMixture P p hp hsum).map X = ∑ i, p i • (P i).map X := by
  simp [convexMixture]

/-- A convex mixture of channels sends a state to the convex combination of the
component output states. -/
theorem convexMixture_applyState (P : ι → Channel a b) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (ρ : State a) :
    ((convexMixture P p hp hsum).applyState ρ).matrix =
      ∑ i, p i • ((P i).applyState ρ).matrix := by
  show (convexMixture P p hp hsum).map ρ.matrix = _
  rw [convexMixture_map]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- Composing a channel after a convex mixture is the convex mixture of the
composed channels. -/
theorem convexMixture_comp {c : Type x} [Fintype c] [DecidableEq c]
    (P : ι → Channel a b) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (Φ : Channel b c) :
    Φ.comp (convexMixture P p hp hsum) =
      convexMixture (fun i => Φ.comp (P i)) p hp hsum := by
  apply ext_of_map_eq
  show Φ.map.comp (∑ i, p i • (P i).map) = ∑ i, p i • Φ.map.comp (P i).map
  ext X
  simp

/-- Composing a channel before a convex mixture is the convex mixture of the
composed channels. -/
theorem convexMixture_comp_left {d : Type y} [Fintype d] [DecidableEq d]
    (P : ι → Channel a b) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (Ψ : Channel d a) :
    (convexMixture P p hp hsum).comp Ψ =
      convexMixture (fun i => (P i).comp Ψ) p hp hsum := by
  apply ext_of_map_eq
  show (∑ i, p i • (P i).map).comp Ψ.map = ∑ i, p i • (P i).map.comp Ψ.map
  ext X
  simp

/-- The difference between a channel and a convex mixture is the same convex
combination of the component differences. -/
theorem channelDifference_convexMixture (F : Channel a b) (P : ι → Channel a b)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    MatrixMap.channelDifference F (convexMixture P p hp hsum) =
      ∑ i, p i • MatrixMap.channelDifference F (P i) := by
  show F.map - ∑ i, p i • (P i).map = ∑ i, p i • (F.map - (P i).map)
  calc
    F.map - ∑ i, p i • (P i).map = (∑ i, p i) • F.map - ∑ i, p i • (P i).map := by
      rw [hsum, one_smul]
    _ = (∑ i, p i • F.map) - ∑ i, p i • (P i).map := by rw [Finset.sum_smul]
    _ = ∑ i, (p i • F.map - p i • (P i).map) := by rw [Finset.sum_sub_distrib]
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (smul_sub (p i) F.map (P i).map).symm

end Channel

/-- The trace norm of a finite real weighted sum of matrices is at most the sum
of the weighted trace norms. -/
theorem traceNorm_sum_smul_le {ι : Type w} [Fintype ι] {a : Type u} [Fintype a]
    [DecidableEq a] (c : ι → ℝ) (Y : ι → CMatrix a) :
    traceNorm (∑ i, c i • Y i) ≤ ∑ i, |c i| * traceNorm (Y i) := by
  calc
    traceNorm (∑ i, c i • Y i) ≤ ∑ i, traceNorm (c i • Y i) :=
      traceNorm_sum_le_sum_traceNorm Finset.univ _
    _ = ∑ i, |c i| * traceNorm (Y i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hc : 0 ≤ c i
      · show traceNorm ((c i : ℂ) • Y i) = _
        rw [traceNorm_real_smul_eq hc, abs_of_nonneg hc]
      · have hneg : c i • Y i = -((-c i) • Y i) := by
          rw [neg_smul, neg_neg]
        rw [hneg, traceNorm_neg]
        show traceNorm (((-c i : ℝ) : ℂ) • Y i) = _
        rw [traceNorm_real_smul_eq (neg_nonneg.mpr (le_of_not_ge hc)),
          abs_of_nonpos (le_of_not_ge hc)]


namespace Channel

/-- The difference of two convex mixtures of the same channels, as a matrix map,
is the signed combination of the component maps with the weight differences. -/
private theorem channelDifference_convexMixture_convexMixture (P : ι → Channel a b)
    (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i)
    (hqsum : ∑ i, q i = 1) :
    MatrixMap.channelDifference (convexMixture P p hp hpsum) (convexMixture P q hq hqsum) =
      ∑ i, (p i - q i) • (P i).map := by
  show (∑ i, p i • (P i).map) - (∑ i, q i • (P i).map) = _
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (sub_smul (p i) (q i) ((P i).map)).symm

/-- A channel does not increase the trace norm of any input matrix: the Kraus
operators of a trace-preserving map are contractions. -/
private theorem traceNorm_map_le (Φ : Channel a b) (X : CMatrix a) :
    traceNorm (Φ.map X) ≤ traceNorm X := by
  classical
  obtain ⟨K, hK⟩ := MatrixMap.exists_kraus_of_choi_psd Φ.map Φ.completelyPositive
  have hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K) := by
    rw [← hK]
    exact Φ.tracePreserving
  rw [hK]
  obtain ⟨U, hU⟩ := traceNorm_variational_exists_unitary_abs_trace ((MatrixMap.ofKraus K) X)
  rw [← hU]
  have hdual := MatrixMap.ofKraus_trace_duality K X (U : CMatrix b)
  rw [hdual]
  refine traceNorm_variational_contraction_abs_trace_le X
    (MatrixMap.krausAdjoint K (U : CMatrix b)) ?_
  have hUstarU :
      Matrix.conjTranspose (U : CMatrix b) * (U : CMatrix b) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Unitary.coe_star_mul_self U : star (U : CMatrix b) * (U : CMatrix b) = 1)
  have hKS :=
    MatrixMap.krausAdjoint_conjTranspose_mul_self_le_of_tracePreserving K hTP (U : CMatrix b)
  have hone : MatrixMap.krausAdjoint K (1 : CMatrix b) = (1 : CMatrix a) :=
    MatrixMap.krausAdjoint_one_of_tracePreserving K hTP
  simpa [hUstarU, hone] using hKS

/-- The difference of two convex mixtures of the same channels, evaluated on a
matrix, is the signed combination of the component outputs with the weight
differences. -/
private theorem map_sub_convexMixture_apply (P : ι → Channel a b) (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1)
    (X : CMatrix a) :
    (convexMixture P p hp hpsum).map X - (convexMixture P q hq hqsum).map X =
      ∑ i, (p i - q i) • (P i).map X := by
  simp only [convexMixture_map, ← Finset.sum_sub_distrib, sub_smul]

/-- Two convex mixtures of the same channels with weights `p` and `q` differ on
any input matrix by at most twice the total variation of the weights times the
trace norm of the input. -/
theorem traceNorm_convexMixture_sub_le (P : ι → Channel a b) (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1)
    (X : CMatrix a) :
    traceNorm ((convexMixture P p hp hpsum).map X - (convexMixture P q hq hqsum).map X) ≤
      (∑ i, |p i - q i|) * traceNorm X := by
  rw [map_sub_convexMixture_apply P p q hp hpsum hq hqsum X]
  calc
    traceNorm (∑ i, (p i - q i) • (P i).map X) ≤
        ∑ i, |p i - q i| * traceNorm ((P i).map X) :=
      traceNorm_sum_smul_le _ _
    _ ≤ ∑ i, |p i - q i| * traceNorm X := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_left (traceNorm_map_le (P i) X) (abs_nonneg _)
    _ = (∑ i, |p i - q i|) * traceNorm X := by rw [Finset.sum_mul]

/-- The Kronecker product of matrix maps commutes with finite sums in the left
factor. -/
private theorem kron_sum_left {c : Type x} {d : Type y} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (f : ι → MatrixMap a b) (Γ : MatrixMap c d) :
    MatrixMap.kron (∑ i, f i) Γ = ∑ i, MatrixMap.kron (f i) Γ :=
  LinearMap.ext fun X => by
    simpa only [LinearMap.sum_apply] using MatrixMap.kron_sum_left_apply f Γ X

/-- The Kronecker product of matrix maps is homogeneous in the left factor. -/
private theorem kron_smul_left {c : Type x} {d : Type y} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (Φ : MatrixMap a b) (r : ℝ) (Γ : MatrixMap c d) :
    MatrixMap.kron (r • Φ) Γ = r • MatrixMap.kron Φ Γ := by
  show MatrixMap.kron ((r : ℂ) • Φ) Γ = (r : ℂ) • MatrixMap.kron Φ Γ
  apply LinearMap.ext
  intro X
  ext bd bd'
  show (∑ j : c, ∑ j' : c, ∑ i : a, ∑ i' : a,
      X (i, j) (i', j') * ((r : ℂ) • Φ) (Matrix.single i i' (1 : ℂ)) bd.1 bd'.1 *
        Γ (Matrix.single j j' (1 : ℂ)) bd.2 bd'.2) =
    (r : ℂ) * (∑ j : c, ∑ j' : c, ∑ i : a, ∑ i' : a,
      X (i, j) (i', j') * Φ (Matrix.single i i' (1 : ℂ)) bd.1 bd'.1 *
        Γ (Matrix.single j j' (1 : ℂ)) bd.2 bd'.2)
  simp only [LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro j' _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro i' _
  ring

/-- The Kronecker product of matrix maps is linear in the left factor. -/
private theorem kron_sum_smul_left {c : Type x} {d : Type y} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (f : ι → MatrixMap a b) (w : ι → ℝ) (Γ : MatrixMap c d) :
    MatrixMap.kron (∑ i, w i • f i) Γ = ∑ i, w i • MatrixMap.kron (f i) Γ := by
  show MatrixMap.kron (∑ i, (w i : ℂ) • f i) Γ = ∑ i, (w i : ℂ) • MatrixMap.kron (f i) Γ
  rw [kron_sum_left]
  exact Finset.sum_congr rfl fun i _ => kron_smul_left _ _ _

/-- Evaluating a finite weighted sum of matrix maps is the weighted sum of the
evaluations. -/
private theorem sum_smul_apply (f : ι → MatrixMap a b) (c : ι → ℝ) (X : CMatrix a) :
    (∑ i, c i • f i) X = ∑ i, c i • (f i) X := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]

/-- The unhalved diamond value between two convex mixtures of the same channels
is at most the sum of the absolute weight differences, i.e. twice the total
variation distance between the weights. -/
theorem diamondNorm_convexMixture_le [Nonempty a] (P : ι → Channel a b) (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1) :
    diamondNorm (convexMixture P p hp hpsum) (convexMixture P q hq hqsum) ≤
      ∑ i, |p i - q i| := by
  refine diamondNorm_le_of_inputReferenceBound ?_
  intro ω
  calc
    traceNormDistance
        (((convexMixture P p hp hpsum).prod (idChannel a)).applyState ω).matrix
        (((convexMixture P q hq hqsum).prod (idChannel a)).applyState ω).matrix =
        traceNorm ((∑ i, (p i - q i) •
          MatrixMap.kron (P i).map (idChannel a).map) ω.matrix) := by
      rw [traceNormDistance_eq_traceNorm_sub,
        ← MatrixMap.channelDifference_kron_id_apply_eq_output_sub,
        channelDifference_convexMixture_convexMixture P p q hp hpsum hq hqsum,
        kron_sum_smul_left]
    _ = traceNorm (∑ i, (p i - q i) •
          (MatrixMap.kron (P i).map (idChannel a).map) ω.matrix) := by
      rw [sum_smul_apply]
    _ ≤ ∑ i, |p i - q i| *
        traceNorm ((MatrixMap.kron (P i).map (idChannel a).map) ω.matrix) :=
      traceNorm_sum_smul_le _ _
    _ = ∑ i, |p i - q i| := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hstate : (MatrixMap.kron (P i).map (idChannel a).map) ω.matrix =
          (((P i).prod (idChannel a)).applyState ω).matrix := rfl
      rw [hstate, traceNorm_posSemidef_eq_trace_re _ (((P i).prod (idChannel a)).applyState ω).pos,
        State.trace_re_eq_one, mul_one]

end Channel

end ConvexMixture

/-! ### Permutation invariance of the purified reference -/

section ProfileUnitVector

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- A tensor-factor permutation preserves the type profile of every word, so the
normalized indicator vectors of the profile classes are permutation invariant. -/
theorem tensorPowerProfileUnitVector_permEquiv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : TensorPowerProfile α n) (z : TensorPower α n) :
    tensorPowerProfileUnitVector (a := α) p (permEquiv (a := α) n σ z) =
      tensorPowerProfileUnitVector (a := α) p z := by
  simp only [tensorPowerProfileUnitVector_apply, mem_tensorPowerProfileClass,
    tensorPowerTypeProfile_eq_of_permEquiv]

/-- Composed form of `tensorPowerProfileUnitVector_permEquiv`. -/
theorem tensorPowerProfileUnitVector_comp_permEquiv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : TensorPowerProfile α n) :
    tensorPowerProfileUnitVector (a := α) p ∘ permEquiv (a := α) n σ =
      tensorPowerProfileUnitVector (a := α) p := by
  funext z
  exact tensorPowerProfileUnitVector_permEquiv σ p z

end ProfileUnitVector

section ProdEquiv

variable {a : Type u} {b : Type v} [DecidableEq a] [DecidableEq b]

omit [DecidableEq a] [DecidableEq b] in
/-- Permuting the tensor factors of a word over a product alphabet permutes both
component words by the same tensor-factor permutation. -/
theorem tensorPowerProdEquiv_permEquiv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (z : TensorPower (Prod a b) n) :
    tensorPowerProdEquiv a b n (permEquiv (a := Prod a b) n σ z) =
      (permEquiv (a := a) n σ (tensorPowerProdEquiv a b n z).1,
        permEquiv (a := b) n σ (tensorPowerProdEquiv a b n z).2) := by
  apply Prod.ext
  · apply (tensorPowerEquiv n).injective
    funext i
    simp only [tensorPowerEquiv_permEquiv]
    rw [TensorPower.tensorPowerProdEquiv_fst, TensorPower.tensorPowerProdEquiv_fst,
      tensorPowerEquiv_permEquiv]
  · apply (tensorPowerEquiv n).injective
    funext i
    simp only [tensorPowerEquiv_permEquiv]
    rw [TensorPower.tensorPowerProdEquiv_snd, TensorPower.tensorPowerProdEquiv_snd,
      tensorPowerEquiv_permEquiv]

omit [DecidableEq a] [DecidableEq b] in
/-- Inverse form of `tensorPowerProdEquiv_permEquiv`: permuting both component
words and joining them is the tensor-factor permutation of the joined word. -/
theorem tensorPowerProdEquiv_symm_permEquiv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : TensorPower a n) (y : TensorPower b n) :
    (tensorPowerProdEquiv a b n).symm (permEquiv (a := a) n σ x, permEquiv (a := b) n σ y) =
      permEquiv (a := Prod a b) n σ ((tensorPowerProdEquiv a b n).symm (x, y)) := by
  apply (tensorPowerProdEquiv a b n).injective
  rw [Equiv.apply_symm_apply, tensorPowerProdEquiv_permEquiv, Equiv.apply_symm_apply]

omit [DecidableEq a] [DecidableEq b] in
/-- Permuting the first component word and joining it with an unpermuted second
component word is the simultaneous permutation of the joined word of the first
component with the inversely permuted second component. -/
theorem tensorPowerProdEquiv_symm_permEquiv_fst {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : TensorPower a n) (y : TensorPower b n) :
    (tensorPowerProdEquiv a b n).symm (permEquiv (a := a) n σ x, y) =
      permEquiv (a := Prod a b) n σ
        ((tensorPowerProdEquiv a b n).symm (x, permEquiv (a := b) n σ⁻¹ y)) := by
  have h := tensorPowerProdEquiv_symm_permEquiv (a := a) (b := b) σ x
    (permEquiv (a := b) n σ⁻¹ y)
  rw [permEquiv_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
  rw [permEquiv_inv, Equiv.Perm.inv_def]
  exact h

end ProdEquiv

section PermutationChannel

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- The tensor-factor permutation matrix is the basis-permutation isometry matrix
of the inverse tensor-factor permutation. -/
theorem permutationMatrix_eq_ofEquiv_matrix (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permutationMatrix (a := a) n σ =
      (ReferenceIsometry.ofEquiv (permEquiv (a := a) n σ⁻¹)).matrix := by
  ext x y
  simp [permutationMatrix, Equiv.Perm.permMatrix, ReferenceIsometry.ofEquiv_matrix_apply,
    Equiv.Perm.inv_def, ← Equiv.eq_symm_apply]

/-- The matrix map of the tensor-factor permutation channel is the reference
isometry map of the inverse tensor-factor permutation. -/
theorem permutationChannel_map_eq_ofReferenceIsometry (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permutationChannel (a := a) n σ).map =
      MatrixMap.ofReferenceIsometry (ReferenceIsometry.ofEquiv (permEquiv (a := a) n σ⁻¹)) := by
  ext X
  rw [MatrixMap.ofReferenceIsometry_apply, permutationChannel_map,
    permutationMatrix_eq_ofEquiv_matrix]

end PermutationChannel

section Kronecker

variable {α : Type u} [Fintype α] [DecidableEq α]
variable {r₁ : Type v} {r₂ : Type w}
variable [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]

/-- Applying a reference isometry to the reference factor of a bipartite matrix
is conjugation by the Kronecker product of the isometry with the identity. -/
private theorem permRef_applyMatrix_eq_kronecker_one_conj
    (V : ReferenceIsometry r₁ r₂) (X : CMatrix (Prod r₁ α)) :
    V.applyMatrix X =
      (Matrix.kronecker V.matrix (1 : CMatrix α)) * X *
        Matrix.conjTranspose (Matrix.kronecker V.matrix (1 : CMatrix α)) := by
  ext x y
  simp [ReferenceIsometry.applyMatrix, ReferenceIsometry.targetBlock,
    Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.one_apply,
    Finset.sum_mul, mul_assoc]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single y.2]
  · simp only [reduceIte]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x₁ _
    rw [Finset.sum_eq_single x.2]
    · simp
    · intro y₁ _ hy
      simp [hy.symm]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · intro y₁ _ hy
    simp [hy]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Applying a square reference isometry to the right factor of a bipartite
matrix is conjugation by the Kronecker product of the identity with the
isometry. -/
private theorem permRef_applyMatrixRight_eq_kronecker_one_conj
    (V : ReferenceIsometry r₁ r₁) (X : CMatrix (Prod α r₁)) :
    V.applyMatrixRight X =
      (Matrix.kronecker (1 : CMatrix α) V.matrix) * X *
        Matrix.conjTranspose (Matrix.kronecker (1 : CMatrix α) V.matrix) := by
  ext x y
  simp only [ReferenceIsometry.applyMatrixRight, ReferenceIsometry.rightBlock,
    Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, one_mul]
  have hinner : ∀ z : α, ∀ t : r₁,
      (∑ z' : α, ∑ u : r₁,
          (if x.1 = z' then V.matrix x.2 u * X (z', u) (z, t) else 0)) =
        ∑ u : r₁, V.matrix x.2 u * X (x.1, u) (z, t) := by
    intro z t
    rw [Finset.sum_eq_single x.1]
    · simp
    · intro z' _ hz'
      have hne : x.1 ≠ z' := hz'.symm
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ x.1))
  simp_rw [hinner]
  let L : ℂ := ∑ t : r₁,
    (∑ u : r₁, V.matrix x.2 u * X (x.1, u) (y.1, t)) * star (V.matrix y.2 t)
  have hcollapse :
      (∑ z : α,
        ∑ t : r₁,
          (∑ u : r₁, V.matrix x.2 u * X (x.1, u) (z, t)) *
            star (if y.1 = z then V.matrix y.2 t else 0)) = L := by
    rw [Finset.sum_eq_single y.1]
    · simp [L]
    · intro z _ hz
      have hne : y.1 ≠ z := hz.symm
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ y.1))
  rw [hcollapse]

/-- Membership helper: a Kronecker product of two unitary matrices is unitary. -/
private theorem permRef_kronecker_mem_unitaryGroup {κ : Type u} [Fintype κ] [DecidableEq κ]
    {ρ : Type v} [Fintype ρ] [DecidableEq ρ] (P : CMatrix κ) (W : CMatrix ρ)
    (hP : P * P.conjTranspose = 1) (hW : W * W.conjTranspose = 1) :
    Matrix.kronecker P W ∈ Matrix.unitaryGroup (Prod κ ρ) ℂ := by
  apply Matrix.kronecker_mem_unitary
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact hP
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact hW

/-- The trace norm is invariant under conjugation by a unitary matrix. -/
theorem traceNorm_unitary_conj {α : Type u} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (M : CMatrix α) :
    traceNorm ((U : CMatrix α) * M * (U : CMatrix α).conjTranspose) = traceNorm M := by
  classical
  have hUU : (U : CMatrix α).conjTranspose * (U : CMatrix α) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Unitary.coe_star_mul_self U)
  obtain ⟨W, hW⟩ := traceNorm_variational_exists_unitary_abs_trace
    ((U : CMatrix α) * M * (U : CMatrix α).conjTranspose)
  obtain ⟨W', hW'⟩ := traceNorm_variational_exists_unitary_abs_trace M
  have hcoe : ((U⁻¹ * W * U : Matrix.unitaryGroup α ℂ) : CMatrix α) =
      (U : CMatrix α).conjTranspose * (W : CMatrix α) * (U : CMatrix α) := by
    simp [Matrix.star_eq_conjTranspose]
  have hcoe' : ((U * W' * U⁻¹ : Matrix.unitaryGroup α ℂ) : CMatrix α) =
      (U : CMatrix α) * (W' : CMatrix α) * (U : CMatrix α).conjTranspose := by
    simp [Matrix.star_eq_conjTranspose]
  have htrace : (((U : CMatrix α) * M * (U : CMatrix α).conjTranspose) *
      (W : CMatrix α)).trace =
      (M * ((U : CMatrix α).conjTranspose * (W : CMatrix α) * (U : CMatrix α))).trace := by
    calc
      (((U : CMatrix α) * M * (U : CMatrix α).conjTranspose) * (W : CMatrix α)).trace =
          ((U : CMatrix α) * M * ((U : CMatrix α).conjTranspose * (W : CMatrix α))).trace := by
        rw [← Matrix.mul_assoc]
      _ = (((U : CMatrix α).conjTranspose * (W : CMatrix α)) * (U : CMatrix α) * M).trace :=
        Matrix.trace_mul_cycle _ _ _
      _ = (M * ((U : CMatrix α).conjTranspose * (W : CMatrix α) * (U : CMatrix α))).trace := by
        rw [Matrix.trace_mul_comm]
  have htrace' : (M * (W' : CMatrix α)).trace =
      (((U : CMatrix α) * M * (U : CMatrix α).conjTranspose) *
        ((U : CMatrix α) * (W' : CMatrix α) * (U : CMatrix α).conjTranspose)).trace := by
    have hprod : ((U : CMatrix α) * M * (U : CMatrix α).conjTranspose) *
        ((U : CMatrix α) * (W' : CMatrix α) * (U : CMatrix α).conjTranspose) =
        (U : CMatrix α) * (M * (W' : CMatrix α)) * (U : CMatrix α).conjTranspose := by
      calc
        _ = (U : CMatrix α) * M * ((U : CMatrix α).conjTranspose * (U : CMatrix α)) *
            (W' : CMatrix α) * (U : CMatrix α).conjTranspose := by
          simp only [Matrix.mul_assoc]
        _ = (U : CMatrix α) * (M * (W' : CMatrix α)) * (U : CMatrix α).conjTranspose := by
            rw [hUU, Matrix.mul_one, ← Matrix.mul_assoc]
    calc
      (M * (W' : CMatrix α)).trace =
          ((U : CMatrix α).conjTranspose * (U : CMatrix α) * (M * (W' : CMatrix α))).trace := by
        rw [hUU, Matrix.one_mul]
      _ = ((U : CMatrix α) * (M * (W' : CMatrix α)) * (U : CMatrix α).conjTranspose).trace :=
        (Matrix.trace_mul_cycle _ _ _).symm
      _ = (((U : CMatrix α) * M * (U : CMatrix α).conjTranspose) *
          ((U : CMatrix α) * (W' : CMatrix α) * (U : CMatrix α).conjTranspose)).trace := by
        rw [hprod]
  apply le_antisymm
  · calc
      traceNorm ((U : CMatrix α) * M * (U : CMatrix α).conjTranspose) =
          Complex.abs ((((U : CMatrix α) * M * (U : CMatrix α).conjTranspose) *
            (W : CMatrix α)).trace) := hW.symm
      _ = Complex.abs ((M * ((U : CMatrix α).conjTranspose * (W : CMatrix α) *
          (U : CMatrix α))).trace) := by
        rw [htrace]
      _ ≤ traceNorm M := by
        rw [← hcoe]
        exact traceNorm_variational_unitary_abs_trace_le M (U⁻¹ * W * U)
  · calc
      traceNorm M = Complex.abs ((M * (W' : CMatrix α)).trace) := hW'.symm
      _ = Complex.abs ((((U : CMatrix α) * M * (U : CMatrix α).conjTranspose) *
          ((U : CMatrix α) * (W' : CMatrix α) * (U : CMatrix α).conjTranspose)).trace) := by
        rw [htrace']
      _ ≤ traceNorm ((U : CMatrix α) * M * (U : CMatrix α).conjTranspose) := by
        rw [← hcoe']
        exact traceNorm_variational_unitary_abs_trace_le _ (U * W' * U⁻¹)

/-- A tensor-factor permutation on the first factor of a bipartite matrix is
conjugation by the Kronecker product of the permutation matrix with the identity. -/
theorem MatrixMap.kron_permutationChannel_idChannel_apply {α : Type u} [Fintype α]
    [DecidableEq α] {n : ℕ} {r : Type v} [Fintype r] [DecidableEq r]
    (σ : Equiv.Perm (Fin n)) (X : CMatrix (QIT.TensorPower α n × r)) :
    ((permutationChannel n σ).map.kron (Channel.idChannel r).map) X =
      (permutationMatrix (a := α) n σ).kronecker 1 * X *
        ((permutationMatrix (a := α) n σ).kronecker 1).conjTranspose := by
  rw [permutationChannel_map_eq_ofReferenceIsometry,
    MatrixMap.kron_ofReferenceIsometry_idChannel_apply_eq_applyMatrixLeft,
    permRef_applyMatrix_eq_kronecker_one_conj, permutationMatrix_eq_ofEquiv_matrix]

/-- The trace norm is invariant under a tensor-factor permutation of the first
factor of a bipartite matrix. -/
theorem traceNorm_kron_permutationChannel_idChannel {α : Type u} [Fintype α]
    [DecidableEq α] {n : ℕ} {r : Type v} [Fintype r] [DecidableEq r]
    (σ : Equiv.Perm (Fin n)) (Y : CMatrix (QIT.TensorPower α n × r)) :
    traceNorm (((permutationChannel n σ).map.kron (Channel.idChannel r).map) Y) =
      traceNorm Y := by
  rw [MatrixMap.kron_permutationChannel_idChannel_apply]
  have hI : (1 : CMatrix r) * (1 : CMatrix r).conjTranspose = 1 := by
    simp
  let U : Matrix.unitaryGroup (QIT.TensorPower α n × r) ℂ :=
    ⟨(permutationMatrix (a := α) n σ).kronecker (1 : CMatrix r),
      permRef_kronecker_mem_unitaryGroup _ _ (permutationMatrix_mul_conjTranspose_self n σ) hI⟩
  have hU : ((U : Matrix.unitaryGroup (QIT.TensorPower α n × r) ℂ) :
      CMatrix (QIT.TensorPower α n × r)) =
      (permutationMatrix (a := α) n σ).kronecker (1 : CMatrix r) := rfl
  rw [← hU]
  exact traceNorm_unitary_conj U Y

/-- The trace norm is invariant under a unitary reference isometry acting on the
right factor of a bipartite matrix. -/
theorem traceNorm_applyMatrixRight_eq_of_isUnitary {α : Type u} [Fintype α] [DecidableEq α]
    {r : Type v} [Fintype r] [DecidableEq r] (V : ReferenceIsometry r r)
    (hV : V.matrix * V.matrix.conjTranspose = 1) (X : CMatrix (α × r)) :
    traceNorm (V.applyMatrixRight X) = traceNorm X := by
  rw [permRef_applyMatrixRight_eq_kronecker_one_conj]
  have hI : (1 : CMatrix α) * (1 : CMatrix α).conjTranspose = 1 := by
    simp
  let U : Matrix.unitaryGroup (α × r) ℂ :=
    ⟨Matrix.kronecker (1 : CMatrix α) V.matrix,
      permRef_kronecker_mem_unitaryGroup _ _ hI hV⟩
  have hU : ((U : Matrix.unitaryGroup (α × r) ℂ) : CMatrix (α × r)) =
      Matrix.kronecker (1 : CMatrix α) V.matrix := rfl
  rw [← hU]
  exact traceNorm_unitary_conj U X

/-- The trace norm is invariant under a unitary reference isometry acting on the
left factor of a bipartite matrix. -/
theorem traceNorm_applyMatrix_eq_of_isUnitary {α : Type u} [Fintype α] [DecidableEq α]
    {r : Type v} [Fintype r] [DecidableEq r] (V : ReferenceIsometry r r)
    (hV : V.matrix * V.matrix.conjTranspose = 1) (X : CMatrix (r × α)) :
    traceNorm (V.applyMatrix X) = traceNorm X := by
  rw [permRef_applyMatrix_eq_kronecker_one_conj]
  have hI : (1 : CMatrix α) * (1 : CMatrix α).conjTranspose = 1 := by
    simp
  let U : Matrix.unitaryGroup (r × α) ℂ :=
    ⟨Matrix.kronecker V.matrix (1 : CMatrix α),
      permRef_kronecker_mem_unitaryGroup _ _ hV hI⟩
  have hU : ((U : Matrix.unitaryGroup (r × α) ℂ) : CMatrix (r × α)) =
      Matrix.kronecker V.matrix (1 : CMatrix α) := rfl
  rw [← hU]
  exact traceNorm_unitary_conj U X

end Kronecker

section Reference

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- The identity channel acts trivially on matrices. -/
private theorem permRef_idChannel_map_apply {κ : Type x} [Fintype κ] [DecidableEq κ]
    (X : CMatrix κ) : (Channel.idChannel κ).map X = X := by
  ext i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- The matrix map of the identity channel is the identity linear map. -/
private theorem permRef_idChannel_map_eq_id {κ : Type x} [Fintype κ] [DecidableEq κ] :
    (Channel.idChannel κ).map = LinearMap.id :=
  LinearMap.ext permRef_idChannel_map_apply

/-- Entrywise action of the identity channel as a relabeling by the identity. -/
private theorem permRef_idChannel_map_apply' {κ : Type x} [Fintype κ] [DecidableEq κ]
    (X : CMatrix κ) (s t : κ) : (Channel.idChannel κ).map X s t = X s t :=
  congrFun (congrFun (permRef_idChannel_map_apply X) s) t

/-- Entrywise action of a product of two channels acting entrywise as
relabelings on the state of a pure vector. -/
private theorem permRef_applyState_prod_matrix_apply
    {κ r : Type u} [Fintype κ] [DecidableEq κ] [Fintype r] [DecidableEq r]
    (Φ : Channel κ κ) (Ψ : Channel r r) (e : κ → κ) (f : r → r)
    (hΦ : ∀ (X : CMatrix κ) (x y : κ), Φ.map X x y = X (e x) (e y))
    (hΨ : ∀ (X : CMatrix r) (s t : r), Ψ.map X s t = X (f s) (f t))
    (ψ : PureVector (Prod κ r)) (x y : κ × r) :
    ((Φ.prod Ψ).applyState ψ.state).matrix x y =
      ψ.state.matrix (e x.1, f x.2) (e y.1, f y.2) := by
  show ((Φ.prod Ψ).map ψ.state.matrix) x y = ψ.state.matrix (e x.1, f x.2) (e y.1, f y.2)
  have hcomp : ((Φ.prod Ψ).map ψ.state.matrix) x y =
      (MatrixMap.kron Φ.map (Channel.idChannel r).map)
        ((MatrixMap.kron (Channel.idChannel κ).map Ψ.map) ψ.state.matrix) x y := by
    have hca : Φ.map ∘ₗ (Channel.idChannel κ).map = Φ.map := by
      rw [permRef_idChannel_map_eq_id, LinearMap.comp_id]
    have hcb : (Channel.idChannel r).map ∘ₗ Ψ.map = Ψ.map := by
      rw [permRef_idChannel_map_eq_id, LinearMap.id_comp]
    have h := MatrixMap.kron_comp_apply (Φ₁ := Φ.map) (Ψ₁ := (Channel.idChannel r).map)
      (Φ₂ := (Channel.idChannel κ).map) (Ψ₂ := Ψ.map) ψ.state.matrix
    rw [hca, hcb] at h
    exact congrFun (congrFun h.symm x) y
  have hA := MatrixMap.kron_idChannel_apply_slice Φ.map
    (MatrixMap.kron (Channel.idChannel κ).map Ψ.map ψ.state.matrix) x y
  have hB : ∀ i i' : κ,
      MatrixMap.kron (Channel.idChannel κ).map Ψ.map ψ.state.matrix (i, x.2) (i', y.2) =
        Ψ.map (fun j j' => ψ.state.matrix (i, j) (i', j')) x.2 y.2 :=
    fun i i' => MatrixMap.kron_idChannel_left_apply_slice Ψ.map ψ.state.matrix (i, x.2) (i', y.2)
  have hC : ∀ i i' : κ,
      Ψ.map (fun j j' => ψ.state.matrix (i, j) (i', j')) x.2 y.2 =
        ψ.state.matrix (i, f x.2) (i', f y.2) :=
    fun i i' => hΨ _ x.2 y.2
  have hF : (fun i i' : κ =>
        (MatrixMap.kron (Channel.idChannel κ).map Ψ.map ψ.state.matrix) (i, x.2) (i', y.2)) =
      fun i i' : κ => ψ.state.matrix (i, f x.2) (i', f y.2) :=
    funext fun i => funext fun i' => (hB i i').trans (hC i i')
  calc
    ((Φ.prod Ψ).map ψ.state.matrix) x y =
        (MatrixMap.kron Φ.map (Channel.idChannel r).map)
          ((MatrixMap.kron (Channel.idChannel κ).map Ψ.map) ψ.state.matrix) x y := hcomp
    _ = Φ.map (fun i i' : κ =>
          (MatrixMap.kron (Channel.idChannel κ).map Ψ.map ψ.state.matrix) (i, x.2) (i', y.2))
          x.1 y.1 := hA
    _ = Φ.map (fun i i' : κ => ψ.state.matrix (i, f x.2) (i', f y.2)) x.1 y.1 :=
        congrArg (fun Z => Φ.map Z x.1 y.1) hF
    _ = ψ.state.matrix (e x.1, f x.2) (e y.1, f y.2) := hΦ _ x.1 y.1

/-- A product of two channels, both acting entrywise as relabelings, fixes the
state of a pure vector whose amplitude is invariant under the induced relabeling
of both factors. -/
private theorem permRef_applyState_prod_of_map_apply
    {κ r : Type u} [Fintype κ] [DecidableEq κ] [Fintype r] [DecidableEq r]
    (Φ : Channel κ κ) (Ψ : Channel r r) (e : κ → κ) (f : r → r)
    (hΦ : ∀ (X : CMatrix κ) (x y : κ), Φ.map X x y = X (e x) (e y))
    (hΨ : ∀ (X : CMatrix r) (s t : r), Ψ.map X s t = X (f s) (f t))
    (ψ : PureVector (Prod κ r))
    (hψ : ∀ (x : κ) (s : r), ψ.amp (e x, f s) = ψ.amp (x, s)) :
    (Φ.prod Ψ).applyState ψ.state = ψ.state := by
  apply State.ext
  ext x y
  rw [permRef_applyState_prod_matrix_apply Φ Ψ e f hΦ hΨ ψ x y]
  show ψ.amp (e x.1, f x.2) * star (ψ.amp (e y.1, f y.2)) = ψ.amp x * star (ψ.amp y)
  rw [hψ x.1 x.2, hψ y.1 y.2]

/-- Entrywise action of the product of two tensor-factor permutation channels on
a system `H^n × H^n`: both tensor powers are permuted. -/
private theorem permRef_prod_permutationChannel_map_apply (n : ℕ) (σ : Equiv.Perm (Fin n))
    (Y : CMatrix (Prod (TensorPower a n) (TensorPower a n)))
    (p q : Prod (TensorPower a n) (TensorPower a n)) :
    ((permutationChannel (a := a) n σ).prod (permutationChannel (a := a) n σ)).map Y p q =
      Y (permEquiv (a := a) n σ p.1, permEquiv (a := a) n σ p.2)
        (permEquiv (a := a) n σ q.1, permEquiv (a := a) n σ q.2) := by
  have hcomp : ((permutationChannel (a := a) n σ).prod (permutationChannel (a := a) n σ)).map
      Y p q =
      (MatrixMap.kron (permutationChannel (a := a) n σ).map
          (Channel.idChannel (TensorPower a n)).map)
        ((MatrixMap.kron (Channel.idChannel (TensorPower a n)).map
          (permutationChannel (a := a) n σ).map) Y) p q := by
    have hca : (permutationChannel (a := a) n σ).map ∘ₗ
        (Channel.idChannel (TensorPower a n)).map = (permutationChannel (a := a) n σ).map := by
      rw [permRef_idChannel_map_eq_id, LinearMap.comp_id]
    have hcb : (Channel.idChannel (TensorPower a n)).map ∘ₗ
        (permutationChannel (a := a) n σ).map = (permutationChannel (a := a) n σ).map := by
      rw [permRef_idChannel_map_eq_id, LinearMap.id_comp]
    have h := MatrixMap.kron_comp_apply
      (Φ₁ := (permutationChannel (a := a) n σ).map)
      (Ψ₁ := (Channel.idChannel (TensorPower a n)).map)
      (Φ₂ := (Channel.idChannel (TensorPower a n)).map)
      (Ψ₂ := (permutationChannel (a := a) n σ).map) Y
    rw [hca, hcb] at h
    exact congrFun (congrFun h.symm p) q
  have hA := MatrixMap.kron_idChannel_apply_slice (permutationChannel (a := a) n σ).map
    (MatrixMap.kron (Channel.idChannel (TensorPower a n)).map
      (permutationChannel (a := a) n σ).map Y) p q
  have hB : ∀ i i' : TensorPower a n,
      (MatrixMap.kron (Channel.idChannel (TensorPower a n)).map
        (permutationChannel (a := a) n σ).map Y) (i, p.2) (i', q.2) =
        (permutationChannel (a := a) n σ).map (fun j j' => Y (i, j) (i', j')) p.2 q.2 :=
    fun i i' => MatrixMap.kron_idChannel_left_apply_slice
      (permutationChannel (a := a) n σ).map Y (i, p.2) (i', q.2)
  have hC : ∀ i i' : TensorPower a n,
      (permutationChannel (a := a) n σ).map (fun j j' => Y (i, j) (i', j')) p.2 q.2 =
        Y (i, permEquiv (a := a) n σ p.2) (i', permEquiv (a := a) n σ q.2) :=
    fun i i' => permutationChannel_map_apply (a := a) n σ _ p.2 q.2
  have hF : (fun i i' : TensorPower a n =>
        (MatrixMap.kron (Channel.idChannel (TensorPower a n)).map
          (permutationChannel (a := a) n σ).map Y) (i, p.2) (i', q.2)) =
      fun i i' => Y (i, permEquiv (a := a) n σ p.2) (i', permEquiv (a := a) n σ q.2) :=
    funext fun i => funext fun i' => (hB i i').trans (hC i i')
  calc
    ((permutationChannel (a := a) n σ).prod (permutationChannel (a := a) n σ)).map Y p q =
        (MatrixMap.kron (permutationChannel (a := a) n σ).map
            (Channel.idChannel (TensorPower a n)).map)
          ((MatrixMap.kron (Channel.idChannel (TensorPower a n)).map
            (permutationChannel (a := a) n σ).map) Y) p q := hcomp
    _ = (permutationChannel (a := a) n σ).map
          (fun i i' : TensorPower a n =>
            (MatrixMap.kron (Channel.idChannel (TensorPower a n)).map
              (permutationChannel (a := a) n σ).map Y) (i, p.2) (i', q.2)) p.1 q.1 := hA
    _ = (permutationChannel (a := a) n σ).map
          (fun i i' => Y (i, permEquiv (a := a) n σ p.2) (i', permEquiv (a := a) n σ q.2))
          p.1 q.1 :=
        congrArg
          (fun Z => (permutationChannel (a := a) n σ).map Z p.1 q.1) hF
    _ = Y (permEquiv (a := a) n σ p.1, permEquiv (a := a) n σ p.2)
          (permEquiv (a := a) n σ q.1, permEquiv (a := a) n σ q.2) :=
        permutationChannel_map_apply (a := a) n σ _ p.1 q.1

/-- Purified CKR post-selection reference vector on the pair layout
`(H^n × H^n) × N`. -/
def ckrPostSelectionPurifiedReferencePairVector [Nonempty a] (n : ℕ) :
    PureVector (Prod (TensorPower a n × TensorPower a n) (ckrPurifyingRegister a n)) :=
  (ckrPurifiedReferenceVector (a := a) n).reindex
    (Equiv.prodCongr (tensorPowerProdEquiv a a n) (Equiv.refl (ckrPurifyingRegister a n)))

/-- The state of the pair-layout purified CKR reference vector is the purified
CKR post-selection reference state on the pair layout. -/
theorem ckrPostSelectionPurifiedReferencePairVector_state [Nonempty a] (n : ℕ) :
    (ckrPostSelectionPurifiedReferencePairVector (a := a) n).state =
      ckrPostSelectionPurifiedReferenceStatePair (a := a) n := by
  rw [ckrPostSelectionPurifiedReferencePairVector, PureVector.reindex_state]
  rfl

/-- Amplitude of the pair-layout purified CKR reference vector: a constant times
the normalized indicator of the profile class evaluated at the joined word. -/
theorem ckrPostSelectionPurifiedReferencePairVector_amp [Nonempty a] (n : ℕ)
    (x y : TensorPower a n) (p : ckrPurifyingRegister a n) :
    (ckrPostSelectionPurifiedReferencePairVector (a := a) n).amp ((x, y), p) =
      ((Real.sqrt ((Fintype.card (ckrPurifyingRegister a n) : ℝ)) : ℂ)⁻¹) *
        tensorPowerProfileUnitVector (a := Prod a a) p
          ((tensorPowerProdEquiv a a n).symm (x, y)) := rfl

/-- The amplitude of the pair-layout purified CKR reference vector is invariant
under a simultaneous tensor-factor permutation of the two tensor powers. -/
theorem ckrPostSelectionPurifiedReferencePairVector_permEquiv [Nonempty a] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (x y : TensorPower a n) (p : ckrPurifyingRegister a n) :
    (ckrPostSelectionPurifiedReferencePairVector (a := a) n).amp
        ((permEquiv (a := a) n σ x, permEquiv (a := a) n σ y), p) =
      (ckrPostSelectionPurifiedReferencePairVector (a := a) n).amp ((x, y), p) := by
  simp only [ckrPostSelectionPurifiedReferencePairVector_amp]
  rw [tensorPowerProdEquiv_symm_permEquiv, tensorPowerProfileUnitVector_permEquiv]

/-- The purified CKR post-selection reference state on the pair layout is
invariant under a simultaneous tensor-factor permutation of both tensor powers. -/
theorem ckrPostSelectionPurifiedReferenceStatePair_permutationChannel [Nonempty a] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (((permutationChannel (a := a) n σ).prod (permutationChannel (a := a) n σ)).prod
        (Channel.idChannel (ckrPurifyingRegister a n))).applyState
          (ckrPostSelectionPurifiedReferenceStatePair (a := a) n) =
        ckrPostSelectionPurifiedReferenceStatePair (a := a) n := by
  rw [← ckrPostSelectionPurifiedReferencePairVector_state]
  exact permRef_applyState_prod_of_map_apply
    ((permutationChannel (a := a) n σ).prod (permutationChannel (a := a) n σ))
    (Channel.idChannel (ckrPurifyingRegister a n))
    (fun p : TensorPower a n × TensorPower a n =>
      (permEquiv (a := a) n σ p.1, permEquiv (a := a) n σ p.2)) id
    (permRef_prod_permutationChannel_map_apply (a := a) n σ)
    (permRef_idChannel_map_apply' (κ := ckrPurifyingRegister a n))
    (ckrPostSelectionPurifiedReferencePairVector (a := a) n)
    (fun p s => ckrPostSelectionPurifiedReferencePairVector_permEquiv n σ p.1 p.2 s)

/-- Purified CKR post-selection reference vector in channel-input layout
`H^n × (H^n × N)`. -/
def ckrPostSelectionPurifiedReferenceVector [Nonempty a] (n : ℕ) :
    PureVector (TensorPower a n × (TensorPower a n × ckrPurifyingRegister a n)) :=
  (ckrPostSelectionPurifiedReferencePairVector (a := a) n).reindex
    (Equiv.prodAssoc (TensorPower a n) (TensorPower a n) (ckrPurifyingRegister a n))

/-- The state of the channel-input-layout purified CKR reference vector is the
purified CKR post-selection reference state. -/
theorem ckrPostSelectionPurifiedReferenceVector_state [Nonempty a] (n : ℕ) :
    (ckrPostSelectionPurifiedReferenceVector (a := a) n).state =
      ckrPostSelectionPurifiedReferenceState (a := a) n := by
  rw [ckrPostSelectionPurifiedReferenceVector, PureVector.reindex_state,
    ckrPostSelectionPurifiedReferencePairVector_state]
  rfl

/-- Amplitude of the channel-input-layout purified CKR reference vector. -/
theorem ckrPostSelectionPurifiedReferenceVector_amp [Nonempty a] (n : ℕ)
    (x y : TensorPower a n) (p : ckrPurifyingRegister a n) :
    (ckrPostSelectionPurifiedReferenceVector (a := a) n).amp (x, (y, p)) =
      ((Real.sqrt ((Fintype.card (ckrPurifyingRegister a n) : ℝ)) : ℂ)⁻¹) *
        tensorPowerProfileUnitVector (a := Prod a a) p
          ((tensorPowerProdEquiv a a n).symm (x, y)) := rfl

/-- The amplitude of the channel-input-layout purified CKR reference vector is
invariant under a simultaneous tensor-factor permutation of the input register
and the reference tensor power. -/
theorem ckrPostSelectionPurifiedReferenceVector_permEquiv [Nonempty a] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (x y : TensorPower a n) (p : ckrPurifyingRegister a n) :
    (ckrPostSelectionPurifiedReferenceVector (a := a) n).amp
        (permEquiv (a := a) n σ x, (permEquiv (a := a) n σ y, p)) =
      (ckrPostSelectionPurifiedReferenceVector (a := a) n).amp (x, (y, p)) :=
  ckrPostSelectionPurifiedReferencePairVector_permEquiv n σ x y p

/-- Permuting the input tensor factors of the channel-input-layout purified CKR
reference vector has the same effect on the amplitude as permuting the reference
tensor factors by the inverse permutation. -/
theorem ckrPostSelectionPurifiedReferenceVector_permEquiv_input_eq_reference [Nonempty a]
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (x y : TensorPower a n)
    (p : ckrPurifyingRegister a n) :
    (ckrPostSelectionPurifiedReferenceVector (a := a) n).amp
        (permEquiv (a := a) n σ x, (y, p)) =
      (ckrPostSelectionPurifiedReferenceVector (a := a) n).amp
        (x, (permEquiv (a := a) n σ⁻¹ y, p)) := by
  simp only [ckrPostSelectionPurifiedReferenceVector_amp]
  rw [tensorPowerProdEquiv_symm_permEquiv_fst, tensorPowerProfileUnitVector_permEquiv]

/-- The purified CKR post-selection reference state in channel-input layout is
invariant under a simultaneous tensor-factor permutation of the input register
and the reference tensor power. -/
theorem ckrPostSelectionPurifiedReferenceState_simultaneousPermutationChannel [Nonempty a]
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((permutationChannel (a := a) n σ).prod
        ((permutationChannel (a := a) n σ).prod
          (Channel.idChannel (ckrPurifyingRegister a n)))).applyState
            (ckrPostSelectionPurifiedReferenceState (a := a) n) =
        ckrPostSelectionPurifiedReferenceState (a := a) n := by
  rw [← ckrPostSelectionPurifiedReferenceVector_state]
  exact permRef_applyState_prod_of_map_apply
    (permutationChannel (a := a) n σ)
    ((permutationChannel (a := a) n σ).prod (Channel.idChannel (ckrPurifyingRegister a n)))
    (permEquiv (a := a) n σ)
    (fun s : TensorPower a n × ckrPurifyingRegister a n => (permEquiv (a := a) n σ s.1, s.2))
    (permutationChannel_map_apply (a := a) n σ)
    (permutationChannel_prod_id_map_apply (a := a) (r := ckrPurifyingRegister a n) σ)
    (ckrPostSelectionPurifiedReferenceVector (a := a) n)
    (fun x s =>
      ckrPostSelectionPurifiedReferenceVector_permEquiv n σ x s.1 s.2)

/-- Permuting the input tensor factors of the purified CKR post-selection
reference state in channel-input layout is the same as permuting the reference
tensor power by the inverse permutation, leaving the input register alone. -/
theorem ckrPostSelectionPurifiedReferenceState_inputPermutationChannel_eq [Nonempty a]
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((permutationChannel (a := a) n σ).prod
        (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n))).applyState
          (ckrPostSelectionPurifiedReferenceState (a := a) n) =
      ((Channel.idChannel (TensorPower a n)).prod
        ((permutationChannel (a := a) n σ⁻¹).prod
          (Channel.idChannel (ckrPurifyingRegister a n)))).applyState
            (ckrPostSelectionPurifiedReferenceState (a := a) n) := by
  rw [← ckrPostSelectionPurifiedReferenceVector_state]
  apply State.ext
  ext x y
  have hL := permRef_applyState_prod_matrix_apply
    (permutationChannel (a := a) n σ)
    (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n))
    (permEquiv (a := a) n σ) id
    (permutationChannel_map_apply (a := a) n σ)
    (permRef_idChannel_map_apply' (κ := TensorPower a n × ckrPurifyingRegister a n))
    (ckrPostSelectionPurifiedReferenceVector (a := a) n) x y
  have hR := permRef_applyState_prod_matrix_apply
    (Channel.idChannel (TensorPower a n))
    ((permutationChannel (a := a) n σ⁻¹).prod (Channel.idChannel (ckrPurifyingRegister a n)))
    id
    (fun s : TensorPower a n × ckrPurifyingRegister a n => (permEquiv (a := a) n σ⁻¹ s.1, s.2))
    (permRef_idChannel_map_apply' (κ := TensorPower a n))
    (permutationChannel_prod_id_map_apply (a := a) (r := ckrPurifyingRegister a n) σ⁻¹)
    (ckrPostSelectionPurifiedReferenceVector (a := a) n) x y
  rw [hL, hR]
  show (ckrPostSelectionPurifiedReferenceVector (a := a) n).amp
      (permEquiv (a := a) n σ x.1, x.2) *
      star ((ckrPostSelectionPurifiedReferenceVector (a := a) n).amp
        (permEquiv (a := a) n σ y.1, y.2)) =
    (ckrPostSelectionPurifiedReferenceVector (a := a) n).amp
      (x.1, (permEquiv (a := a) n σ⁻¹ x.2.1, x.2.2)) *
      star ((ckrPostSelectionPurifiedReferenceVector (a := a) n).amp
        (y.1, (permEquiv (a := a) n σ⁻¹ y.2.1, y.2.2)))
  rw [ckrPostSelectionPurifiedReferenceVector_permEquiv_input_eq_reference n σ x.1 x.2.1 x.2.2,
    ckrPostSelectionPurifiedReferenceVector_permEquiv_input_eq_reference n σ y.1 y.2.1 y.2.2]

/-- Mirror form of
`ckrPostSelectionPurifiedReferenceState_inputPermutationChannel_eq`: permuting
the reference tensor power of the purified CKR post-selection reference state is
the same as permuting the input register by the inverse permutation. -/
theorem ckrPostSelectionPurifiedReferenceState_referencePermutationChannel_eq [Nonempty a]
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((Channel.idChannel (TensorPower a n)).prod
        ((permutationChannel (a := a) n σ).prod
          (Channel.idChannel (ckrPurifyingRegister a n)))).applyState
            (ckrPostSelectionPurifiedReferenceState (a := a) n) =
      ((permutationChannel (a := a) n σ⁻¹).prod
        (Channel.idChannel (TensorPower a n × ckrPurifyingRegister a n))).applyState
          (ckrPostSelectionPurifiedReferenceState (a := a) n) := by
  have h := ckrPostSelectionPurifiedReferenceState_inputPermutationChannel_eq (a := a) n σ⁻¹
  rw [inv_inv] at h
  exact h.symm

end Reference


/-! ### The symmetrized simulator -/

section Symmetrization

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

namespace Channel

/-- On matrices, two permutation channels applied in sequence (first `τ`, then
`σ`) form the permutation channel of the product `τ * σ`. -/
theorem permutationChannel_map_comp (n : ℕ) (σ τ : Equiv.Perm (Fin n))
    (X : CMatrix (QIT.TensorPower a n)) :
    (permutationChannel n σ).map ((permutationChannel n τ).map X) =
      (permutationChannel n (τ * σ)).map X := by
  ext x y
  simp only [permutationChannel_map_apply]
  have h : ∀ z : QIT.TensorPower a n,
      permEquiv n τ (permEquiv n σ z) = permEquiv n (τ * σ) z :=
    fun z => ((tensorPowerMulAction (a := a) n).mul_smul τ σ z).symm
  rw [h x, h y]

/-- Composition of two permutation channels: applying `τ` first and `σ` second
is the permutation channel of the product `τ * σ`. -/
theorem permutationChannel_comp (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    (permutationChannel (a := a) n σ).comp (permutationChannel (a := a) n τ) =
      permutationChannel (a := a) n (τ * σ) := by
  apply ext_of_map_eq (a := QIT.TensorPower a n) (b := QIT.TensorPower a n)
  apply LinearMap.ext
  intro X
  exact permutationChannel_map_comp n σ τ X

/-- The permutation channel of the identity permutation is the identity
channel. -/
theorem permutationChannel_one (n : ℕ) :
    (permutationChannel (a := a) n 1) = Channel.idChannel (QIT.TensorPower a n) := by
  apply ext_of_map_eq (a := QIT.TensorPower a n) (b := QIT.TensorPower a n)
  rw [permRef_idChannel_map_eq_id]
  apply LinearMap.ext
  intro X
  show (permutationChannel (a := a) n 1).map X = X
  ext x y
  simp [permutationChannel_map_apply]

/-- A permutation channel followed by its inverse is the identity channel. -/
theorem permutationChannel_comp_inv (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permutationChannel (a := a) n σ).comp (permutationChannel (a := a) n σ⁻¹) =
      Channel.idChannel (QIT.TensorPower a n) := by
  rw [permutationChannel_comp, inv_mul_cancel, permutationChannel_one]

/-- The inverse of a permutation channel followed by that permutation channel
is the identity channel. -/
theorem permutationChannel_inv_comp (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permutationChannel (a := a) n σ⁻¹).comp (permutationChannel (a := a) n σ) =
      Channel.idChannel (QIT.TensorPower a n) := by
  rw [permutationChannel_comp, mul_inv_cancel, permutationChannel_one]

/-- The uniform probability weights on the permutations of `Fin n`. -/
def uniformPermutationWeights (n : ℕ) : Equiv.Perm (Fin n) → ℝ :=
  fun _ => (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹

/-- The uniform permutation weights are nonnegative. -/
theorem uniformPermutationWeights_nonneg (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    0 ≤ uniformPermutationWeights n σ :=
  (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The uniform permutation weights sum to one. -/
theorem uniformPermutationWeights_sum (n : ℕ) :
    ∑ σ, uniformPermutationWeights n σ = 1 := by
  have hpos : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos_iff.mpr ⟨1⟩
  simp only [uniformPermutationWeights, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt hpos))

/-- The simulator `P` with the permutation `σ` applied to the input tensor
factors and the inverse of the permutation `τ` applied to the output tensor
factors. -/
def permutedChannel (n : ℕ) (P : Channel (QIT.TensorPower a n) (QIT.TensorPower b n))
    (σ τ : Equiv.Perm (Fin n)) : Channel (QIT.TensorPower a n) (QIT.TensorPower b n) :=
  (permutationChannel n τ⁻¹).comp (P.comp (permutationChannel n σ))

/-- The symmetrized simulator: the uniform average over `σ` of the simulator
run with `σ` on the input and `σ⁻¹` on the output. -/
def symmetrizedChannel (n : ℕ) (P : Channel (QIT.TensorPower a n) (QIT.TensorPower b n)) :
    Channel (QIT.TensorPower a n) (QIT.TensorPower b n) :=
  Channel.convexMixture (fun σ => Channel.permutedChannel n P σ σ)
    (Channel.uniformPermutationWeights n) (Channel.uniformPermutationWeights_nonneg n)
    (Channel.uniformPermutationWeights_sum n)

/-- The ideal joint law of the two shared permutations: they agree, and their
common value is uniform. -/
def idealPermutationWeights (n : ℕ) : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ :=
  fun q => Channel.uniformPermutationWeights n q.1 * if q.1 = q.2 then 1 else 0

/-- The ideal shared-randomness weights are nonnegative. -/
theorem idealPermutationWeights_nonneg (n : ℕ) :
    ∀ q, 0 ≤ Channel.idealPermutationWeights n q := by
  intro q
  exact mul_nonneg (uniformPermutationWeights_nonneg n q.1) (by split <;> norm_num)

/-- The ideal shared-randomness weights sum to one. -/
theorem idealPermutationWeights_sum (n : ℕ) :
    ∑ q, Channel.idealPermutationWeights n q = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [idealPermutationWeights, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  exact uniformPermutationWeights_sum n

/-- The simulator run with an arbitrary joint law `r` on the pair of shared
permutations: the average over `q = (σ, τ)` of the simulator with `σ` applied
to the input and the inverse of `τ` applied to the output. -/
def randomlyPermutedChannel (n : ℕ) (P : Channel (QIT.TensorPower a n) (QIT.TensorPower b n))
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ) (hr : ∀ q, 0 ≤ r q)
    (hrsum : ∑ q, r q = 1) : Channel (QIT.TensorPower a n) (QIT.TensorPower b n) :=
  Channel.convexMixture (fun q => Channel.permutedChannel n P q.1 q.2) r hr hrsum

/-- With the ideal shared randomness the randomly permuted simulator is the
symmetrized simulator. -/
theorem randomlyPermutedChannel_ideal (n : ℕ) (P : Channel (QIT.TensorPower a n)
    (QIT.TensorPower b n)) :
    Channel.randomlyPermutedChannel n P (Channel.idealPermutationWeights n)
        (Channel.idealPermutationWeights_nonneg n) (Channel.idealPermutationWeights_sum n) =
      Channel.symmetrizedChannel n P := by
  apply ext_of_map_eq
  show (∑ q, idealPermutationWeights n q • (permutedChannel n P q.1 q.2).map) =
    ∑ σ, uniformPermutationWeights n σ • (permutedChannel n P σ σ).map
  rw [Fintype.sum_prod_type (fun q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    idealPermutationWeights n q • (permutedChannel n P q.1 q.2).map)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hterm : ∀ τ : Equiv.Perm (Fin n),
      idealPermutationWeights n (σ, τ) • (permutedChannel n P σ τ).map =
        if σ = τ then uniformPermutationWeights n σ • (permutedChannel n P σ σ).map else 0 := by
    intro τ
    by_cases h : σ = τ
    · subst h
      simp [idealPermutationWeights]
    · simp [idealPermutationWeights, h]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- For a permutation-covariant target `F`, conjugating the target by a
permutation of the tensor factors leaves its matrix map unchanged. -/
private theorem symr_map_conj_permutationChannel (n : ℕ)
    (F : Channel (QIT.TensorPower a n) (QIT.TensorPower b n))
    (hF : ∀ σ : Equiv.Perm (Fin n), F.comp (permutationChannel (a := a) n σ) =
      (permutationChannel (a := b) n σ).comp F) (σ : Equiv.Perm (Fin n))
    (X : CMatrix (QIT.TensorPower a n)) :
    (permutationChannel (a := b) n σ⁻¹).map
        (F.map ((permutationChannel (a := a) n σ).map X)) = F.map X := by
  have h : F.map ((permutationChannel (a := a) n σ).map X) =
      (permutationChannel (a := b) n σ).map (F.map X) := by
    have h1 := congrArg Channel.map (hF σ)
    have h2 := DFunLike.congr_fun h1 X
    simp only [Channel.comp, LinearMap.comp_apply] at h2
    exact h2
  rw [h]
  show (((permutationChannel (a := b) n σ⁻¹).comp (permutationChannel (a := b) n σ)).map)
      (F.map X) = _
  rw [permutationChannel_inv_comp, permRef_idChannel_map_apply]

/-- For a permutation-covariant target, the difference between the target and
the symmetrized simulator is the uniform average over `σ` of the conjugated
differences `π_σ⁻¹ ∘ (F - P) ∘ π_σ`. -/
theorem channelDifference_symmetrizedChannel (n : ℕ)
    (F P : Channel (QIT.TensorPower a n) (QIT.TensorPower b n))
    (hF : ∀ σ : Equiv.Perm (Fin n), F.comp (permutationChannel (a := a) n σ) =
      (permutationChannel (a := b) n σ).comp F) :
    MatrixMap.channelDifference F (symmetrizedChannel n P) =
      ∑ σ, uniformPermutationWeights n σ •
        ((permutationChannel (a := b) n σ⁻¹).map.comp
          ((MatrixMap.channelDifference F P).comp (permutationChannel (a := a) n σ).map)) := by
  rw [symmetrizedChannel, channelDifference_convexMixture]
  refine Finset.sum_congr rfl fun σ _ => ?_
  apply LinearMap.ext
  intro X
  show uniformPermutationWeights n σ • (F.map X - (permutationChannel (a := b) n σ⁻¹).map
      (P.map ((permutationChannel (a := a) n σ).map X))) =
    uniformPermutationWeights n σ • ((permutationChannel (a := b) n σ⁻¹).map
      (F.map ((permutationChannel (a := a) n σ).map X) -
        P.map ((permutationChannel (a := a) n σ).map X)))
  congr 1
  rw [← symr_map_conj_permutationChannel n F hF σ X, map_sub]

/-- The difference between a permutation-covariant target and the symmetrized
simulator is covariant: permuting the input tensor factors commutes with the
symmetrized difference up to the same permutation on the output. -/
theorem symmetrizedChannel_postSelectionCovariantDifference (n : ℕ)
    (F P : Channel (QIT.TensorPower a n) (QIT.TensorPower b n))
    (hF : ∀ σ : Equiv.Perm (Fin n), F.comp (permutationChannel (a := a) n σ) =
      (permutationChannel (a := b) n σ).comp F) :
    F.PostSelectionCovariantDifference (symmetrizedChannel n P) := by
  intro π
  refine ⟨permutationChannel (a := b) n π, fun X => ?_⟩
  rw [channelDifference_symmetrizedChannel n F P hF]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  calc
    (∑ σ, uniformPermutationWeights n σ • (permutationChannel (a := b) n σ⁻¹).map
        (MatrixMap.channelDifference F P
          ((permutationChannel (a := a) n σ).map ((permutationChannel (a := a) n π).map X)))) =
        (permutationChannel (a := b) n π).map (∑ σ, uniformPermutationWeights n σ •
          (permutationChannel (a := b) n (π * σ)⁻¹).map
            (MatrixMap.channelDifference F P
              ((permutationChannel (a := a) n (π * σ)).map X))) := by
      rw [map_sum]
      have hsmul : ∀ (c : ℝ) (Y : CMatrix (QIT.TensorPower b n)),
          (permutationChannel (a := b) n π).map (c • Y) =
            c • (permutationChannel (a := b) n π).map Y :=
        fun c Y => map_smul (permutationChannel (a := b) n π).map ((c : ℂ)) Y
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hsmul, permutationChannel_map_comp n σ π X]
      have hinv : σ⁻¹ = (π * σ)⁻¹ * π := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      rw [hinv,
        ← permutationChannel_map_comp n π ((π * σ)⁻¹)
          (MatrixMap.channelDifference F P ((permutationChannel (a := a) n (π * σ)).map X))]
    _ = (permutationChannel (a := b) n π).map (∑ τ, uniformPermutationWeights n τ •
          (permutationChannel (a := b) n τ⁻¹).map
            (MatrixMap.channelDifference F P
              ((permutationChannel (a := a) n τ).map X))) := by
      apply congrArg
      exact Equiv.sum_comp (Equiv.mulLeft (G := Equiv.Perm (Fin n)) π) (fun τ =>
        uniformPermutationWeights n τ • (permutationChannel (a := b) n τ⁻¹).map
          (MatrixMap.channelDifference F P ((permutationChannel (a := a) n τ).map X)))

/-- Convention bridge, without symmetrization: for a post-selection covariant
difference, the unhalved diamond value is at most the polynomial factor
`(n + 1) ^ (|a| ^ 2 - 1)` times the trace norm of the difference acting on the
purified reference
[BertaChristandlRenner2009Qrst, QRST_v18.tex:1426-1433]. -/
theorem postSelection_diamondNorm_le_pow [Nonempty a] (n : ℕ)
    (Φ Ψ : Channel (QIT.TensorPower a n) (QIT.TensorPower b n))
    (hcov : Φ.PostSelectionCovariantDifference Ψ) :
    Φ.diamondNorm Ψ ≤ ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
      traceNorm ((MatrixMap.channelDifference Φ Ψ).kron
        (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
        (ckrPostSelectionPurifiedReferenceState n).matrix) := by
  have hbase := Channel.postSelection_diamondTraceDistance_le_choose
    (a := a) (n := n) (b := QIT.TensorPower b n) Φ Ψ hcov
  have hcard_nat :
      Nat.choose (n + Fintype.card (Prod a a) - 1) n ≤
        (n + 1) ^ (Fintype.card a ^ 2 - 1) := by
    rw [← tensorPowerProfile_card_eq_choose (a := Prod a a) n]
    simpa only [ckrPurifyingRegister] using
      ckrPurifyingRegister_card_le_pow (a := a) n
  have hcard :
      (Nat.choose (n + Fintype.card (Prod a a) - 1) n : ℝ) ≤
        ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) := by
    exact_mod_cast hcard_nat
  have hnonneg :
      0 ≤ (MatrixMap.channelDifference Φ Ψ).ancillaNormalizedTraceAction
        (ckrPostSelectionPurifiedReferenceState n) := by
    dsimp [MatrixMap.ancillaNormalizedTraceAction, MatrixMap.normalizedTraceAction]
    exact mul_nonneg (by positivity) (traceNorm_nonneg _)
  have hpow :
      Φ.diamondTraceDistance Ψ ≤
        ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
          (MatrixMap.channelDifference Φ Ψ).ancillaNormalizedTraceAction
            (ckrPostSelectionPurifiedReferenceState n) :=
    hbase.trans (mul_le_mul_of_nonneg_right hcard hnonneg)
  rw [Channel.diamondNorm_eq_two_mul_diamondTraceDistance]
  refine le_trans
    (mul_le_mul_of_nonneg_left hpow (by positivity)) (le_of_eq ?_)
  simp only [MatrixMap.ancillaNormalizedTraceAction, MatrixMap.normalizedTraceAction]
  ring

/-- A tensor-factor permutation of the reference tensor power inside the reference
system of a tripartite matrix relabels its rows and its columns. -/
private theorem symr_reference_permutation_submatrix {n : ℕ} {β : Type v} [Fintype β]
    [DecidableEq β] {γ : Type x} [Fintype γ] [DecidableEq γ] (σ : Equiv.Perm (Fin n))
    (Y : CMatrix (β × (QIT.TensorPower a n × γ))) :
    ((Channel.idChannel β).map.kron
        ((permutationChannel (a := a) n σ).prod (Channel.idChannel γ)).map) Y =
      Y.submatrix
        (Equiv.prodCongr (Equiv.refl β) (Equiv.prodCongr (permEquiv (a := a) n σ) (Equiv.refl γ)))
        (Equiv.prodCongr (Equiv.refl β)
          (Equiv.prodCongr (permEquiv (a := a) n σ) (Equiv.refl γ))) := by
  ext x y
  have h1 := MatrixMap.kron_idChannel_left_apply_slice
    ((permutationChannel (a := a) n σ).map.kron (Channel.idChannel γ).map) Y x y
  have h2 := MatrixMap.kron_idChannel_apply_slice (permutationChannel (a := a) n σ).map
    (fun j j' => Y (x.1, j) (y.1, j')) x.2 y.2
  have h3 := permutationChannel_map_apply (a := a) n σ
    (fun i i' => (fun j j' => Y (x.1, j) (y.1, j')) (i, x.2.2) (i', y.2.2)) x.2.1 y.2.1
  show (((Channel.idChannel β).map.kron
      (MatrixMap.kron (permutationChannel (a := a) n σ).map (Channel.idChannel γ).map)) Y) x y = _
  rw [h1, h2, h3]
  rfl

/-- The trace norm is invariant under a tensor-factor permutation of the reference
tensor power inside the reference system of a tripartite matrix. -/
private theorem symr_traceNorm_reference_permutation {n : ℕ} {β : Type v} [Fintype β]
    [DecidableEq β] {γ : Type x} [Fintype γ] [DecidableEq γ] (σ : Equiv.Perm (Fin n))
    (Y : CMatrix (β × (QIT.TensorPower a n × γ))) :
    traceNorm (((Channel.idChannel β).map.kron
        ((permutationChannel (a := a) n σ).prod (Channel.idChannel γ)).map) Y) =
      traceNorm Y := by
  rw [symr_reference_permutation_submatrix]
  exact traceNorm_submatrix_equiv _ _

/-- Symmetrization does not increase the trace norm of the difference acting on the
purified reference. -/
theorem symmetrizedChannel_referenceTraceNorm_le [Nonempty a] (n : ℕ)
    (F P : Channel (QIT.TensorPower a n) (QIT.TensorPower b n))
    (hF : ∀ σ : Equiv.Perm (Fin n), F.comp (permutationChannel (a := a) n σ) =
      (permutationChannel (a := b) n σ).comp F) :
    traceNorm ((MatrixMap.channelDifference F (symmetrizedChannel n P)).kron
      (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
      (ckrPostSelectionPurifiedReferenceState n).matrix) ≤
    traceNorm ((MatrixMap.channelDifference F P).kron
      (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
      (ckrPostSelectionPurifiedReferenceState n).matrix) := by
  rw [channelDifference_symmetrizedChannel n F P hF, kron_sum_smul_left, sum_smul_apply]
  have hζ : ∀ σ : Equiv.Perm (Fin n),
      (((permutationChannel (a := a) n σ).map.kron
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map)
        (ckrPostSelectionPurifiedReferenceState n).matrix) =
      ((Channel.idChannel (QIT.TensorPower a n)).map.kron
        (((permutationChannel (a := a) n σ⁻¹).prod
          (Channel.idChannel (ckrPurifyingRegister a n))).map))
        (ckrPostSelectionPurifiedReferenceState n).matrix := by
    intro σ
    have h := congrArg State.matrix
      (ckrPostSelectionPurifiedReferenceState_inputPermutationChannel_eq (a := a) n σ)
    simp only [Channel.applyState, Channel.prod] at h
    exact h
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      traceNorm (MatrixMap.kron
          ((permutationChannel (a := b) n σ⁻¹).map.comp
            ((MatrixMap.channelDifference F P).comp (permutationChannel (a := a) n σ).map))
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) =
      traceNorm ((MatrixMap.channelDifference F P).kron
        (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
        (ckrPostSelectionPurifiedReferenceState n).matrix) := by
    intro σ
    have h2 : MatrixMap.kron
          ((permutationChannel (a := b) n σ⁻¹).map.comp
            ((MatrixMap.channelDifference F P).comp (permutationChannel (a := a) n σ).map))
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix =
        (permutationChannel (a := b) n σ⁻¹).map.kron
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (MatrixMap.kron
            ((MatrixMap.channelDifference F P).comp (permutationChannel (a := a) n σ).map)
            (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
            (ckrPostSelectionPurifiedReferenceState n).matrix) := by
      rw [MatrixMap.kron_comp_apply_general, permRef_idChannel_map_eq_id]
      simp only [LinearMap.id_comp]
    have hsplit : MatrixMap.kron
          ((MatrixMap.channelDifference F P).comp (permutationChannel (a := a) n σ).map)
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix =
        (MatrixMap.channelDifference F P).kron
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (((permutationChannel (a := a) n σ).map.kron
            (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map)
            (ckrPostSelectionPurifiedReferenceState n).matrix) := by
      rw [MatrixMap.kron_comp_apply_general, permRef_idChannel_map_eq_id]
      simp only [LinearMap.id_comp]
    have hnat :
        ((Channel.idChannel (QIT.TensorPower b n)).map.kron
          (((permutationChannel (a := a) n σ⁻¹).prod
            (Channel.idChannel (ckrPurifyingRegister a n))).map))
          (((MatrixMap.channelDifference F P).kron
            (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map)
            (ckrPostSelectionPurifiedReferenceState n).matrix) =
        (MatrixMap.channelDifference F P).kron
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (((Channel.idChannel (QIT.TensorPower a n)).map.kron
            (((permutationChannel (a := a) n σ⁻¹).prod
              (Channel.idChannel (ckrPurifyingRegister a n))).map))
            (ckrPostSelectionPurifiedReferenceState n).matrix) := by
      rw [MatrixMap.kron_comp_apply_general, MatrixMap.kron_comp_apply_general]
      simp only [permRef_idChannel_map_eq_id, LinearMap.id_comp, LinearMap.comp_id]
    rw [h2, hsplit, hζ σ, ← hnat]
    rw [traceNorm_kron_permutationChannel_idChannel (α := b) (n := n)
      (r := QIT.TensorPower a n × ckrPurifyingRegister a n) σ⁻¹]
    exact symr_traceNorm_reference_permutation (β := QIT.TensorPower b n)
      (γ := ckrPurifyingRegister a n) σ⁻¹ _
  refine le_trans (traceNorm_sum_smul_le _ _) (le_of_eq ?_)
  calc
    (∑ σ, |uniformPermutationWeights n σ| * traceNorm (MatrixMap.kron
          ((permutationChannel (a := b) n σ⁻¹).map.comp
            ((MatrixMap.channelDifference F P).comp (permutationChannel (a := a) n σ).map))
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix)) =
        ∑ σ, uniformPermutationWeights n σ * traceNorm ((MatrixMap.channelDifference F P).kron
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hterm σ, abs_of_nonneg (uniformPermutationWeights_nonneg n σ)]
    _ = traceNorm ((MatrixMap.channelDifference F P).kron
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) := by
      rw [← Finset.sum_mul, uniformPermutationWeights_sum, one_mul]

/-! ### Symmetrization does not increase the diamond error -/

/-- Main symmetrization bound: the unhalved diamond value between a
permutation-covariant target and the symmetrized simulator is at most the
polynomial factor `(n + 1) ^ (|a| ^ 2 - 1)` times the trace norm of the
original difference acting on the purified reference. -/
theorem diamondNorm_symmetrizedChannel_le [Nonempty a] (n : ℕ)
    (F P : Channel (QIT.TensorPower a n) (QIT.TensorPower b n))
    (hF : ∀ σ : Equiv.Perm (Fin n), F.comp (permutationChannel (a := a) n σ) =
      (permutationChannel (a := b) n σ).comp F) :
    F.diamondNorm (symmetrizedChannel n P) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference F P).kron
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) := by
  have hcov : F.PostSelectionCovariantDifference (symmetrizedChannel n P) :=
    symmetrizedChannel_postSelectionCovariantDifference (a := a) (n := n) F P hF
  have hpost : F.diamondNorm (symmetrizedChannel n P) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference F (symmetrizedChannel n P)).kron
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) :=
    postSelection_diamondNorm_le_pow (a := a) (n := n) F (symmetrizedChannel n P) hcov
  exact le_trans hpost
    (mul_le_mul_of_nonneg_left
      (symmetrizedChannel_referenceTraceNorm_le (a := a) (n := n) F P hF) (by positivity))

/-- Halved-convention form of the main symmetrization bound. -/
theorem diamondTraceDistance_symmetrizedChannel_le [Nonempty a] (n : ℕ)
    (F P : Channel (QIT.TensorPower a n) (QIT.TensorPower b n))
    (hF : ∀ σ : Equiv.Perm (Fin n), F.comp (permutationChannel (a := a) n σ) =
      (permutationChannel (a := b) n σ).comp F) :
    F.diamondTraceDistance (symmetrizedChannel n P) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) / 2 *
        traceNorm ((MatrixMap.channelDifference F P).kron
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) := by
  have h := diamondNorm_symmetrizedChannel_le (a := a) (n := n) F P hF
  rw [Channel.diamondNorm_eq_two_mul_diamondTraceDistance] at h
  linarith

/-- Source-shaped form: if the reference trace error of the original difference
is at most `β` times the inverse polynomial factor, the symmetrized simulator
is `β`-close to the target in unhalved diamond norm. -/
theorem diamondNorm_symmetrizedChannel_le_of_referenceTraceNorm_le [Nonempty a] (n : ℕ)
    (F P : Channel (QIT.TensorPower a n) (QIT.TensorPower b n))
    (hF : ∀ σ : Equiv.Perm (Fin n), F.comp (permutationChannel (a := a) n σ) =
      (permutationChannel (a := b) n σ).comp F) {β : ℝ}
    (h : traceNorm ((MatrixMap.channelDifference F P).kron
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) ≤
        β * ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ)⁻¹) :
    F.diamondNorm (symmetrizedChannel n P) ≤ β := by
  have hK : (0 : ℝ) < (n + 1) ^ (Fintype.card a ^ 2 - 1) := by
    exact_mod_cast Nat.pow_pos (Nat.succ_pos n)
  calc
    F.diamondNorm (symmetrizedChannel n P) ≤
        ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
          traceNorm ((MatrixMap.channelDifference F P).kron
            (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
            (ckrPostSelectionPurifiedReferenceState n).matrix) :=
      diamondNorm_symmetrizedChannel_le (a := a) (n := n) F P hF
    _ ≤ ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
          (β * ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left h (le_of_lt hK)
    _ = β := by
      rw [mul_comm β ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ)⁻¹, ← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt hK), one_mul]

/-- The difference between a tensor-power target and the symmetrized simulator
is covariant without any covariance hypothesis. -/
theorem tensorPower_symmetrizedChannel_postSelectionCovariantDifference (n : ℕ)
    (E : Channel a b) (P : Channel (QIT.TensorPower a n) (QIT.TensorPower b n)) :
    (E.tensorPower n).PostSelectionCovariantDifference (symmetrizedChannel n P) :=
  symmetrizedChannel_postSelectionCovariantDifference (a := a) (n := n) _ _
    (fun σ => tensorPower_comp_permutationChannel E n σ)

/-- Main symmetrization bound for a tensor-power target, without any covariance
hypothesis
[BertaChristandlRenner2009Qrst, QRST_v18.tex:617-642]. -/
theorem diamondNorm_tensorPower_symmetrizedChannel_le [Nonempty a] (n : ℕ) (E : Channel a b)
    (P : Channel (QIT.TensorPower a n) (QIT.TensorPower b n)) :
    (E.tensorPower n).diamondNorm (symmetrizedChannel n P) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference (E.tensorPower n) P).kron
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) :=
  diamondNorm_symmetrizedChannel_le (a := a) (n := n) _ _
    (fun σ => tensorPower_comp_permutationChannel E n σ)

/-- Source-shaped main symmetrization bound for a tensor-power target, without
any covariance hypothesis. -/
theorem diamondNorm_tensorPower_symmetrizedChannel_le_of_referenceTraceNorm_le [Nonempty a]
    (n : ℕ) (E : Channel a b) (P : Channel (QIT.TensorPower a n) (QIT.TensorPower b n))
    {β : ℝ}
    (h : traceNorm ((MatrixMap.channelDifference (E.tensorPower n) P).kron
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) ≤
        β * ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ)⁻¹) :
    (E.tensorPower n).diamondNorm (symmetrizedChannel n P) ≤ β :=
  diamondNorm_symmetrizedChannel_le_of_referenceTraceNorm_le (a := a) (n := n) _ _
    (fun σ => tensorPower_comp_permutationChannel E n σ) h

/-! ### Perturbation of the symmetrized simulator -/

/-- Triangle inequality for the unhalved diamond value. -/
theorem diamondNorm_triangle [Nonempty a] (Φ Ψ Θ : Channel a b) :
    Φ.diamondNorm Ψ ≤ Φ.diamondNorm Θ + Θ.diamondNorm Ψ := by
  refine Channel.diamondNorm_le_of_inputReferenceBound (fun ω => ?_)
  have h1 := traceNormDistance_matrix_prod_id_le_diamondNorm (a := a) (r := a) Φ Θ ω
  have h2 := traceNormDistance_matrix_prod_id_le_diamondNorm (a := a) (r := a) Θ Ψ ω
  have h3 := normalizedTraceDistance_triangle
    ((Φ.prod (Channel.idChannel a)).applyState ω).matrix
    ((Θ.prod (Channel.idChannel a)).applyState ω).matrix
    ((Ψ.prod (Channel.idChannel a)).applyState ω).matrix
  simp only [normalizedTraceDistance_eq] at h3
  linarith

/-- Any channel that is close to the symmetrized simulator is close to the
permutation-covariant target as well. -/
theorem diamondNorm_le_of_symmetrized_le [Nonempty a] (n : ℕ)
    (F P Q : Channel (QIT.TensorPower a n) (QIT.TensorPower b n))
    (hF : ∀ σ : Equiv.Perm (Fin n), F.comp (permutationChannel (a := a) n σ) =
      (permutationChannel (a := b) n σ).comp F) {η : ℝ}
    (hQ : (symmetrizedChannel n P).diamondNorm Q ≤ η) :
    F.diamondNorm Q ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference F P).kron
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) + η := by
  have h1 := diamondNorm_triangle (a := QIT.TensorPower a n) F Q (symmetrizedChannel n P)
  have h2 := diamondNorm_symmetrizedChannel_le (a := a) (n := n) F P hF
  linarith

/-- A simulator driven by an arbitrary joint law `r` on the pair of shared
permutations is close to a permutation-covariant target: the symmetrization
bound plus the sum of the absolute differences between `r` and the ideal
shared-randomness law. No covariance is claimed for the perturbed simulator
itself. -/
theorem diamondNorm_randomlyPermutedChannel_le [Nonempty a] (n : ℕ)
    (F P : Channel (QIT.TensorPower a n) (QIT.TensorPower b n))
    (hF : ∀ σ : Equiv.Perm (Fin n), F.comp (permutationChannel (a := a) n σ) =
      (permutationChannel (a := b) n σ).comp F)
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ) (hr : ∀ q, 0 ≤ r q)
    (hrsum : ∑ q, r q = 1) :
    F.diamondNorm (randomlyPermutedChannel n P r hr hrsum) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference F P).kron
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) +
        ∑ q, |r q - idealPermutationWeights n q| := by
  have hmix : (symmetrizedChannel n P).diamondNorm (randomlyPermutedChannel n P r hr hrsum) ≤
      ∑ q, |idealPermutationWeights n q - r q| := by
    rw [← randomlyPermutedChannel_ideal n P]
    exact diamondNorm_convexMixture_le (a := QIT.TensorPower a n) (b := QIT.TensorPower b n)
      (ι := Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) (fun q => permutedChannel n P q.1 q.2)
      (idealPermutationWeights n) r (idealPermutationWeights_nonneg n)
      (idealPermutationWeights_sum n) hr hrsum
  calc
    F.diamondNorm (randomlyPermutedChannel n P r hr hrsum) ≤
        ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
            traceNorm ((MatrixMap.channelDifference F P).kron
              (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
              (ckrPostSelectionPurifiedReferenceState n).matrix) +
          ∑ q, |idealPermutationWeights n q - r q| :=
      diamondNorm_le_of_symmetrized_le (a := a) (n := n) F P _ hF hmix
    _ =
        ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
            traceNorm ((MatrixMap.channelDifference F P).kron
              (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
              (ckrPostSelectionPurifiedReferenceState n).matrix) +
          ∑ q, |r q - idealPermutationWeights n q| := by
      exact congrArg _ (Finset.sum_congr rfl fun q _ => abs_sub_comm _ _)

/-- The imperfect-randomness endpoint for a tensor-power target, without any
covariance hypothesis. -/
theorem diamondNorm_tensorPower_randomlyPermutedChannel_le [Nonempty a] (n : ℕ)
    (E : Channel a b) (P : Channel (QIT.TensorPower a n) (QIT.TensorPower b n))
    (r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ) (hr : ∀ q, 0 ≤ r q)
    (hrsum : ∑ q, r q = 1) :
    (E.tensorPower n).diamondNorm (randomlyPermutedChannel n P r hr hrsum) ≤
      ((n + 1) ^ (Fintype.card a ^ 2 - 1) : ℝ) *
        traceNorm ((MatrixMap.channelDifference (E.tensorPower n) P).kron
          (Channel.idChannel (QIT.TensorPower a n × ckrPurifyingRegister a n)).map
          (ckrPostSelectionPurifiedReferenceState n).matrix) +
        ∑ q, |r q - idealPermutationWeights n q| :=
  diamondNorm_randomlyPermutedChannel_le (a := a) (n := n) _ P
    (fun σ => tensorPower_comp_permutationChannel E n σ) r hr hrsum

/-- A convex mixture of copies of one channel is that channel. -/
theorem convexMixture_const {ι : Type w} [Fintype ι] (Φ : Channel a b) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    convexMixture (fun _ => Φ) p hp hsum = Φ := by
  apply ext_of_map_eq
  show (∑ i, p i • Φ.map) = Φ.map
  rw [← Finset.sum_smul, hsum, one_smul]

/-- The symmetrized simulator commutes with every permutation channel. -/
theorem symmetrizedChannel_comp_permutationChannel (n : ℕ)
    (P : Channel (QIT.TensorPower a n) (QIT.TensorPower b n)) (σ : Equiv.Perm (Fin n)) :
    (symmetrizedChannel n P).comp (permutationChannel (a := a) n σ) =
      (permutationChannel (a := b) n σ).comp (symmetrizedChannel n P) := by
  have hterm : ∀ τ : Equiv.Perm (Fin n),
      (permutedChannel n P τ τ).comp (permutationChannel (a := a) n σ) =
        (permutationChannel (a := b) n σ).comp
          (permutedChannel n P (σ * τ) (σ * τ)) := by
    intro τ
    apply ext_of_map_eq
    apply LinearMap.ext
    intro X
    simp only [permutedChannel, Channel.comp, LinearMap.comp_apply]
    rw [permutationChannel_map_comp (a := a) n τ σ X]
    rw [permutationChannel_map_comp (a := b) n σ (σ * τ)⁻¹
      (P.map ((permutationChannel (a := a) n (σ * τ)).map X))]
    have hout : (σ * τ)⁻¹ * σ = τ⁻¹ := by
      group
    rw [hout]
  rw [symmetrizedChannel, convexMixture_comp_left, convexMixture_comp]
  simp only [hterm]
  apply ext_of_map_eq
  show (∑ τ, uniformPermutationWeights n τ •
      ((permutationChannel (a := b) n σ).comp
        (permutedChannel n P (σ * τ) (σ * τ))).map) =
    ∑ τ, uniformPermutationWeights n τ •
      ((permutationChannel (a := b) n σ).comp (permutedChannel n P τ τ)).map
  exact Equiv.sum_comp (Equiv.mulLeft (G := Equiv.Perm (Fin n)) σ) (fun τ =>
    uniformPermutationWeights n τ •
      ((permutationChannel (a := b) n σ).comp (permutedChannel n P τ τ)).map)

/-- The identity permutation leaves the simulator unchanged. -/
theorem permutedChannel_one (n : ℕ) (P : Channel (QIT.TensorPower a n) (QIT.TensorPower b n)) :
    permutedChannel n P 1 1 = P := by
  simp only [permutedChannel, inv_one, permutationChannel_one]
  apply ext_of_map_eq
  simp only [Channel.comp, permRef_idChannel_map_eq_id, LinearMap.id_comp,
    LinearMap.comp_id]

/-- Symmetrizing a single tensor factor changes nothing. -/
theorem symmetrizedChannel_one (P : Channel (QIT.TensorPower a 1) (QIT.TensorPower b 1)) :
    symmetrizedChannel 1 P = P := by
  unfold symmetrizedChannel
  have hfun : (fun τ : Equiv.Perm (Fin 1) => permutedChannel 1 P τ τ) =
      (fun _ => P) := by
    funext τ
    rw [Subsingleton.elim τ 1, permutedChannel_one]
  rw [hfun]
  exact convexMixture_const P (uniformPermutationWeights 1)
    (uniformPermutationWeights_nonneg 1) (uniformPermutationWeights_sum 1)

end Channel

end Symmetrization

end

end QIT
