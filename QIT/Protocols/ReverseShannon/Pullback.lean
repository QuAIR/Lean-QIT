/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Core.Map.QuantumOperation
public import QIT.Measurements.Instrument
public import QIT.Channels.Diamond
public import QIT.Coding.ReverseShannon.ClassicalBound

/-!
# Heisenberg pullbacks for effects and POVMs

Trace-duality tools for moving POVM effects back through channels and
trace-nonincreasing completely positive maps.  The central construction is
`POVM.pullbackChannel`, the Heisenberg-picture pullback of a POVM along a
channel, together with the Born-rule duality that outcome probabilities of the
pulled-back POVM on a state equal outcome probabilities of the original POVM on
the evolved state.  Tensor-factor variants move an adjoint off one tensor
factor of a product test, and the file closes with a Born-rule expansion of
the classical-transcript success probability used by the reverse Shannon
converse module.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w z

noncomputable section

variable {a : Type u} {b : Type v} [Fintype a] [DecidableEq a] [Fintype b]
  [DecidableEq b]

namespace MatrixMap

/-- Conjugate transpose of a Kronecker product, restated for the
`Matrix.kronecker` spelling used throughout QIT. -/
private theorem conjTranspose_kronecker' {c d e f : Type*} (A : Matrix c d ℂ)
    (B : Matrix e f ℂ) :
    Matrix.conjTranspose (Matrix.kronecker A B) =
      Matrix.kronecker (Matrix.conjTranspose A) (Matrix.conjTranspose B) :=
  Matrix.conjTranspose_kronecker A B

/-- Product of Kronecker products, restated for the `Matrix.kronecker`
spelling used throughout QIT. -/
private theorem mul_kronecker_mul' {l m n l' m' n' : Type*} [Fintype m]
    [Fintype m'] (A : Matrix l m ℂ) (B : Matrix m n ℂ) (A' : Matrix l' m' ℂ)
    (B' : Matrix m' n' ℂ) :
    Matrix.kronecker (A * B) (A' * B') =
      Matrix.kronecker A A' * Matrix.kronecker B B' :=
  Matrix.mul_kronecker_mul A B A' B'

omit [Fintype a] [DecidableEq a] [DecidableEq b] in
/-- Kraus Heisenberg adjoints commute with finite sums. -/
theorem krausAdjoint_sum {κ : Type w} [Fintype κ] {ι : Type*}
    [Fintype ι] (K : κ → Matrix b a ℂ) (E : ι → CMatrix b) :
    krausAdjoint K (∑ i, E i) = ∑ i, krausAdjoint K (E i) := by
  unfold krausAdjoint
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]

/-- The trace pairing is nondegenerate on finite matrices. -/
theorem eq_of_trace_mul_eq_trace_mul {A B : CMatrix a}
    (h : ∀ X : CMatrix a, (X * A).trace = (X * B).trace) : A = B := by
  ext i j
  have hij := h (Matrix.single j i (1 : ℂ))
  simpa [Matrix.trace_single_mul] using hij

/-- The Heisenberg adjoint is uniquely determined by trace duality. -/
theorem krausAdjoint_eq_of_trace_duality {κ : Type w} [Fintype κ]
    (K : κ → Matrix b a ℂ) (E : CMatrix b) (F : CMatrix a)
    (h : ∀ X : CMatrix a, ((ofKraus K) X * E).trace = (X * F).trace) :
    krausAdjoint K E = F := by
  apply eq_of_trace_mul_eq_trace_mul
  intro X
  exact (ofKraus_trace_duality K X E).symm.trans (h X)

-- Sums factor out of the left Kronecker factor.
omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
private theorem sum_kronecker {ι : Type*} [Fintype ι] {p q : Type*}
    [Fintype p] [Fintype q]
    (A : ι → Matrix a b ℂ) (B : Matrix p q ℂ) :
    Matrix.kronecker (∑ i, A i) B = ∑ i, Matrix.kronecker (A i) B := by
  ext x y
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Finset.sum_mul]

-- Sums factor out of the right Kronecker factor.
omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
private theorem kronecker_sum {ι : Type*} [Fintype ι] {p q : Type*}
    [Fintype p] [Fintype q]
    (A : Matrix a b ℂ) (B : ι → Matrix p q ℂ) :
    Matrix.kronecker A (∑ i, B i) = ∑ i, Matrix.kronecker A (B i) := by
  ext x y
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Finset.mul_sum]

omit [Fintype a] [DecidableEq a] [DecidableEq b] in
/-- The adjoint of a left-tensor Kraus family splits off product effects. -/
theorem krausAdjoint_kronecker_one {κ : Type w} [Fintype κ] {r : Type z}
    [Fintype r] [DecidableEq r] [Nonempty r]
    (K : κ → Matrix b a ℂ) (F : CMatrix b) (G : CMatrix r) :
    krausAdjoint (fun k => Matrix.kronecker (K k) (1 : CMatrix r))
        (Matrix.kronecker F G) =
      Matrix.kronecker (krausAdjoint K F) G := by
  simp only [krausAdjoint]
  rw [sum_kronecker]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_kronecker', Matrix.conjTranspose_one,
    ← mul_kronecker_mul', ← mul_kronecker_mul', Matrix.one_mul, Matrix.mul_one]

/-- Per-matrix-unit evaluation of a pair-Kraus map against the tensor product
of the two Kraus forms. -/
private theorem ofKraus_pairKraus_kronecker_single {κ : Type w} [Fintype κ]
    {ι : Type z} [Fintype ι] {c : Type*} {d : Type*} [Fintype c]
    [DecidableEq c] [Fintype d] [DecidableEq d]
    (K : κ → Matrix b a ℂ) (L : ι → Matrix d c ℂ)
    (i i' : a × c) (val : ℂ) :
    ofKraus (fun p : κ × ι => Matrix.kronecker (K p.1) (L p.2))
        (Matrix.single i i' val) =
      val • Matrix.kronecker
        (ofKraus K (Matrix.single i.1 i'.1 (1 : ℂ)))
        (ofKraus L (Matrix.single i.2 i'.2 (1 : ℂ))) := by
  have hsplit : Matrix.single i i' val =
      val • Matrix.kronecker (Matrix.single i.1 i'.1 (1 : ℂ))
        (Matrix.single i.2 i'.2 (1 : ℂ)) := by
    rw [← single_prod_eq_kronecker_single, Matrix.smul_single, smul_eq_mul,
      mul_one]
  show (∑ p : κ × ι, Matrix.kronecker (K p.1) (L p.2) *
      Matrix.single i i' val *
      Matrix.conjTranspose (Matrix.kronecker (K p.1) (L p.2))) = _
  rw [hsplit]
  simp only [Matrix.mul_smul, Matrix.smul_mul, conjTranspose_kronecker',
    ← mul_kronecker_mul']
  rw [← Finset.smul_sum]
  congr 1
  rw [← Finset.univ_product_univ, Finset.sum_product]
  have hKS : ofKraus K (Matrix.single i.1 i'.1 (1 : ℂ)) =
      ∑ k, K k * Matrix.single i.1 i'.1 (1 : ℂ) * Matrix.conjTranspose (K k) :=
    rfl
  have hLS : ofKraus L (Matrix.single i.2 i'.2 (1 : ℂ)) =
      ∑ l, L l * Matrix.single i.2 i'.2 (1 : ℂ) * Matrix.conjTranspose (L l) :=
    rfl
  rw [hKS, hLS, sum_kronecker]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [kronecker_sum]

/-- The Kraus form of a tensor product of Kraus maps. -/
theorem ofKraus_kron_ofKraus {κ : Type w} [Fintype κ] {ι : Type z} [Fintype ι]
    {c : Type*} {d : Type*} [Fintype c] [DecidableEq c] [Fintype d]
    [DecidableEq d]
    (K : κ → Matrix b a ℂ) (L : ι → Matrix d c ℂ) :
    ofKraus (fun p : κ × ι => Matrix.kronecker (K p.1) (L p.2)) =
      kron (ofKraus K) (ofKraus L) := by
  apply LinearMap.ext
  intro X
  have hX : X = ∑ i : a × c, ∑ i' : a × c, Matrix.single i i' (X i i') :=
    Matrix.matrix_eq_sum_single X
  conv_lhs => rw [hX]
  simp only [map_sum]
  conv_rhs => rw [map_eq_sum_single (kron (ofKraus K) (ofKraus L)) X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [ofKraus_pairKraus_kronecker_single K L]
  have hs : Matrix.single i i' (1 : ℂ) =
      Matrix.kronecker (Matrix.single i.1 i'.1 (1 : ℂ))
        (Matrix.single i.2 i'.2 (1 : ℂ)) :=
    single_prod_eq_kronecker_single i.1 i'.1 i.2 i'.2
  rw [hs, kron_apply_kronecker]

omit [Fintype a] [DecidableEq a] [DecidableEq b] in
/-- The adjoint of a left-tensor pair-Kraus family with trivial right factor
splits off product effects. -/
private theorem krausAdjoint_pairKraus_unit {κ : Type w} [Fintype κ]
    {r : Type z} [Fintype r] [DecidableEq r] [Nonempty r]
    (K : κ → Matrix b a ℂ) (F : CMatrix b) (G : CMatrix r) :
    krausAdjoint (fun p : κ × Unit =>
        Matrix.kronecker (K p.1) (1 : CMatrix r)) (Matrix.kronecker F G) =
      Matrix.kronecker (krausAdjoint K F) G := by
  simp only [krausAdjoint]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul]
  rw [sum_kronecker]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_kronecker', Matrix.conjTranspose_one,
    ← mul_kronecker_mul', ← mul_kronecker_mul', Matrix.one_mul, Matrix.mul_one]

/-- Trace duality moving a Kraus adjoint off the left tensor factor of a
product test. -/
theorem trace_mul_kronecker_krausAdjoint_eq {κ : Type w} [Fintype κ]
    {r : Type z} [Fintype r] [DecidableEq r] [Nonempty r]
    (K : κ → Matrix b a ℂ) (ρ : CMatrix (Prod a r)) (F : CMatrix b)
    (G : CMatrix r) :
    (ρ * Matrix.kronecker (krausAdjoint K F) G).trace =
      ((kron (ofKraus K) (Channel.idChannel r).map) ρ *
        Matrix.kronecker F G).trace := by
  have hid : (Channel.idChannel r).map =
      ofKraus (fun (_ : Unit) => (1 : CMatrix r)) := rfl
  have hprod : kron (ofKraus K) (ofKraus (fun (_ : Unit) => (1 : CMatrix r))) =
      ofKraus (fun p : κ × Unit =>
        Matrix.kronecker (K p.1) (1 : CMatrix r)) :=
    (ofKraus_kron_ofKraus K (fun (_ : Unit) => (1 : CMatrix r))).symm
  rw [hid, hprod, ofKraus_trace_duality, krausAdjoint_pairKraus_unit K F G]

omit [DecidableEq a] [DecidableEq b] in
/-- The adjoint of a right-tensor pair-Kraus family with trivial left factor
splits off product effects. -/
private theorem krausAdjoint_pairKraus_unit_right {κ : Type w} [Fintype κ]
    {r : Type z} [Fintype r] [DecidableEq r]
    (K : κ → Matrix b a ℂ) (F : CMatrix r) (G : CMatrix b) :
    krausAdjoint (fun p : Unit × κ =>
        Matrix.kronecker (1 : CMatrix r) (K p.2)) (Matrix.kronecker F G) =
      Matrix.kronecker F (krausAdjoint K G) := by
  simp only [krausAdjoint]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul]
  rw [kronecker_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_kronecker', Matrix.conjTranspose_one,
    ← mul_kronecker_mul', ← mul_kronecker_mul', Matrix.one_mul, Matrix.mul_one]

/-- Trace duality moving a Kraus adjoint off the right tensor factor of a
product test. -/
theorem trace_mul_kronecker_krausAdjoint_right_eq {κ : Type w} [Fintype κ]
    {r : Type z} [Fintype r] [DecidableEq r]
    (K : κ → Matrix b a ℂ) (ρ : CMatrix (Prod r a)) (F : CMatrix r)
    (G : CMatrix b) :
    (ρ * Matrix.kronecker F (krausAdjoint K G)).trace =
      ((kron (Channel.idChannel r).map (ofKraus K)) ρ *
        Matrix.kronecker F G).trace := by
  have hid : (Channel.idChannel r).map =
      ofKraus (fun (_ : Unit) => (1 : CMatrix r)) := rfl
  have hprod : kron (ofKraus (fun (_ : Unit) => (1 : CMatrix r))) (ofKraus K) =
      ofKraus (fun p : Unit × κ =>
        Matrix.kronecker (1 : CMatrix r) (K p.2)) :=
    (ofKraus_kron_ofKraus (fun (_ : Unit) => (1 : CMatrix r)) K).symm
  rw [hid, hprod, ofKraus_trace_duality,
    krausAdjoint_pairKraus_unit_right K F G]

end MatrixMap

namespace Channel

/-- A canonical Kraus family for a channel, extracted from Choi
positive-semidefiniteness. -/
noncomputable def krausFamily (E : Channel a b) : (Prod a b) → Matrix b a ℂ :=
  MatrixMap.TraceNonincreasingCP.kraus
    (MatrixMap.traceNonincreasingCP_of_tracePreserving E.completelyPositive
      E.tracePreserving)

/-- The canonical Kraus family represents the channel map. -/
theorem ofKraus_krausFamily (E : Channel a b) :
    MatrixMap.ofKraus E.krausFamily = E.map :=
  MatrixMap.TraceNonincreasingCP.ofKraus_kraus _

/-- The Heisenberg adjoint of a channel's canonical Kraus family is unital. -/
theorem krausAdjoint_krausFamily_one (E : Channel a b) :
    MatrixMap.krausAdjoint E.krausFamily (1 : CMatrix b) = 1 := by
  apply MatrixMap.krausAdjoint_one_of_tracePreserving
  rw [ofKraus_krausFamily]
  exact E.tracePreserving

/-- Pulling a diagonal measurement outcome back through a measurement channel
recovers the corresponding POVM effect. -/
theorem measure_krausAdjoint_single {y : Type*} [Fintype y] [DecidableEq y]
    (M : POVM y a) (y0 : y) :
    MatrixMap.krausAdjoint (measure M).krausFamily
        (Matrix.single y0 y0 (1 : ℂ)) =
      M.effects y0 := by
  apply MatrixMap.krausAdjoint_eq_of_trace_duality
  intro X
  rw [(measure M).ofKraus_krausFamily, measure_map, Matrix.trace_mul_comm,
    Matrix.mul_sum]
  simp only [Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    Matrix.trace_single_mul, smul_eq_mul, Matrix.single_apply,
    mul_ite, mul_one, mul_zero, and_self]
  rw [Finset.sum_ite_eq']
  simp

/-- Pulling an effect back through a right partial trace tensors on the
identity on the traced-out factor. -/
theorem traceOutRight_krausAdjoint_eq_kronecker_one {r : Type z} [Fintype r]
    [DecidableEq r] (F : CMatrix a) :
    MatrixMap.krausAdjoint (traceOutRight a r).krausFamily F =
      Matrix.kronecker F (1 : CMatrix r) := by
  apply MatrixMap.krausAdjoint_eq_of_trace_duality
  intro X
  rw [(traceOutRight a r).ofKraus_krausFamily]
  exact (trace_mul_kronecker_one_right_eq_partialTraceB X F).symm

end Channel

namespace POVM

/-- Heisenberg-picture pullback of a POVM along a channel: effects are the
Kraus adjoints of the channel's canonical Kraus family applied to the
original effects. -/
noncomputable def pullbackChannel {x : Type*} [Fintype x] (E : Channel a b)
    (M : POVM x b) : POVM x a where
  effects y := MatrixMap.krausAdjoint E.krausFamily (M.effects y)
  pos y := MatrixMap.krausAdjoint_mapsPositive _ _ (M.pos y)
  sum_eq_one := by
    have h := MatrixMap.krausAdjoint_sum E.krausFamily M.effects
    rw [M.sum_eq_one, E.krausAdjoint_krausFamily_one] at h
    exact h.symm

/-- The pulled-back effects are the Kraus adjoints of the original effects. -/
theorem pullbackChannel_effects {x : Type*} [Fintype x] (E : Channel a b)
    (M : POVM x b) (y : x) :
    (M.pullbackChannel E).effects y =
      MatrixMap.krausAdjoint E.krausFamily (M.effects y) := rfl

/-- Born-rule duality for the pulled-back POVM: outcome probabilities on the
input state equal those of the original POVM on the evolved state. -/
theorem pullbackChannel_prob {x : Type*} [Fintype x] [DecidableEq x]
    (E : Channel a b) (M : POVM x b) (rho : State a) (y : x) :
    ((M.pullbackChannel E).prob rho y : ℝ) =
      (M.prob (E.applyState rho) y : ℝ) := by
  rw [prob_eq_trace_re, prob_eq_trace_re, pullbackChannel_effects]
  show Complex.re (rho.matrix *
        MatrixMap.krausAdjoint E.krausFamily (M.effects y)).trace =
      Complex.re (E.map rho.matrix * M.effects y).trace
  rw [← E.ofKraus_krausFamily, MatrixMap.ofKraus_trace_duality]

/-- Every POVM effect is bounded above by the identity matrix. -/
theorem effects_le_one {x : Type*} [Fintype x] [DecidableEq x] (M : POVM x a)
    (x0 : x) : M.effects x0 ≤ 1 := by
  rw [Matrix.le_iff]
  have hdecomp : (1 : CMatrix a) - M.effects x0 =
      ∑ xx ∈ Finset.univ.erase x0, M.effects xx := by
    have hsum := Finset.sum_erase_add Finset.univ M.effects (Finset.mem_univ x0)
    rw [M.sum_eq_one] at hsum
    exact (eq_sub_of_add_eq hsum).symm
  rw [hdecomp]
  exact Matrix.posSemidef_sum _ fun xx _ => M.pos xx

end POVM

namespace ClassicalTranscriptCode

variable {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
  {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
  {EA : Type*} [Fintype EA] [DecidableEq EA]
  {EB : Type*} [Fintype EB] [DecidableEq EB] [Nonempty EB]

/-- Born-rule expansion of the per-message success probability over the shared
state, with the encoder and decoder effects pulled back to the two tensor
factors. -/
theorem successProbability_eq_sum_trace_mul_effects
    (C : ClassicalTranscriptCode M X EA EB) (m : M) :
    C.successProbability m =
      Complex.re ((C.sharedState.matrix * ∑ x : X,
        Matrix.kronecker ((C.encoder m).effects x)
          ((C.decoder x).effects m)).trace) := by
  unfold successProbability
  rw [POVM.prob_eq_trace_re]
  show Complex.re ((((Channel.measure (C.encoder m)).prod
          (Channel.idChannel EB)).map C.sharedState.matrix) *
        ∑ x : X, Matrix.kronecker (Matrix.single x x (1 : ℂ))
          ((C.decoder x).effects m)).trace = _
  have hmap : ((Channel.measure (C.encoder m)).prod (Channel.idChannel EB)).map =
      MatrixMap.kron
        (MatrixMap.ofKraus (Channel.measure (C.encoder m)).krausFamily)
        (Channel.idChannel EB).map := by
    show MatrixMap.kron (Channel.measure (C.encoder m)).map
        (Channel.idChannel EB).map = _
    rw [(Channel.measure (C.encoder m)).ofKraus_krausFamily]
  rw [hmap]
  apply congrArg Complex.re
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← MatrixMap.trace_mul_kronecker_krausAdjoint_eq,
    Channel.measure_krausAdjoint_single]

end ClassicalTranscriptCode

end

end QIT
