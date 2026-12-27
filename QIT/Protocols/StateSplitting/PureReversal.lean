/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.CoreCircuitIdentity
public import QIT.Protocols.StateSplitting.Converse
public import QIT.Channels.CoIsometry
public import QIT.Channels.Stinespring

/-!
# Reversing coherent merging with a canonical environment
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT.SplittingReversal

open QIT QIT.CorePackaging

noncomputable section

universe u v

variable {r₁ : Type u} {r₂ : Type v}
variable [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]

/-- The canonical garbage basis vector `|none⟩` on `Option r₂`. -/
def noneBasisVector : PureVector (Option r₂) where
  amp k := if k = none then 1 else 0
  trace_rankOne_eq_one := by
    classical
    simp [rankOneMatrix_trace, dotProduct]

@[simp]
theorem noneBasisVector_amp (k : Option r₂) :
    noneBasisVector.amp k = (if k = none then (1 : ℂ) else 0) := rfl

/-- The explicit Stinespring isometry of the co-isometry channel of `V`, with
environment `Option r₂` carrying the Kraus index of `Channel.coIsometryKraus`. -/
def coIsoStinespring (V : ReferenceIsometry r₁ r₂) (j₀ : r₁) :
    ReferenceIsometry r₂ (Prod r₁ (Option r₂)) :=
  MatrixMap.krausStinespringIsometry (Channel.coIsometryKraus V j₀)
    (MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one _
      (Channel.coIsometryKrausAdjoint_one V j₀))

@[simp]
theorem coIsoStinespring_matrix_apply (V : ReferenceIsometry r₁ r₂) (j₀ : r₁)
    (y : r₁) (k : Option r₂) (x : r₂) :
    (coIsoStinespring V j₀).matrix (y, k) x = Channel.coIsometryKraus V j₀ k y x :=
  rfl

/-- Tracing the explicit environment recovers exactly the co-isometry channel. -/
theorem coIsoStinespring_outputChannel (V : ReferenceIsometry r₁ r₂) (j₀ : r₁) :
    (coIsoStinespring V j₀).outputChannel = Channel.coIsometry V j₀ := by
  apply Channel.ext_map
  ext X y y'
  rw [(coIsoStinespring V j₀).outputChannel_map, Channel.coIsometry_map]
  exact congrFun (congrFun (MatrixMap.partialTraceB_krausStinespringIsometry
    (Channel.coIsometryKraus V j₀)
    (MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one _
      (Channel.coIsometryKrausAdjoint_one V j₀)) X) y) y'

/-- Entry form: on the range of `V`, the explicit isometry is the exact adjoint
on the output factor and the canonical garbage `none` on the environment. -/
theorem coIsoStinespring_mulVec_range (V : ReferenceIsometry r₁ r₂) (j₀ : r₁)
    (v : r₁ → ℂ) (y : r₁) (k : Option r₂) :
    (coIsoStinespring V j₀).matrix.mulVec (V.matrix.mulVec v) (y, k) =
      if k = none then v y else 0 := by
  have h : (coIsoStinespring V j₀).matrix.mulVec (V.matrix.mulVec v) (y, k) =
      ((Channel.coIsometryKraus V j₀ k * V.matrix).mulVec v) y := by
    simp only [Matrix.mulVec, dotProduct, coIsoStinespring_matrix_apply,
      Finset.mul_sum, Matrix.mul_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x' _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [h]
  cases k with
  | none =>
      simp only [Channel.coIsometryKraus, V.isometry, Matrix.one_mulVec]
      simp
  | some j =>
      rw [Channel.coIsometryKraus_some_mul_isometry]
      simp

/-- On the range of `V`, every `some j` garbage amplitude vanishes. -/
theorem coIsoStinespring_range_some_eq_zero (V : ReferenceIsometry r₁ r₂) (j₀ : r₁)
    (v : r₁ → ℂ) (y : r₁) (j : r₂) :
    (coIsoStinespring V j₀).matrix.mulVec (V.matrix.mulVec v) (y, some j) = 0 := by
  rw [coIsoStinespring_mulVec_range]
  simp

/-- On the range of `V`, the `none` garbage amplitude is the adjoint output. -/
theorem coIsoStinespring_range_none_eq (V : ReferenceIsometry r₁ r₂) (j₀ : r₁)
    (v : r₁ → ℂ) (y : r₁) :
    (coIsoStinespring V j₀).matrix.mulVec (V.matrix.mulVec v) (y, none) = v y := by
  rw [coIsoStinespring_mulVec_range]
  simp

end

noncomputable section

universe u v w w' x y z z'

/-! ## Spectator helpers for explicit isometries -/

section Spectator

variable {a : Type u} {b : Type v} {c : Type w} {d : Type x} {s : Type w'}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
  [Fintype d] [DecidableEq d] [Fintype s] [DecidableEq s]

/-- Amplitude form of a product isometry acting on a bipartite vector. -/
theorem applyToPureVector_prod_amp (V : ReferenceIsometry a b) (W : ReferenceIsometry c d)
    (Ψ : PureVector (Prod a c)) (z : Prod b d) :
    ((V.prod W).applyToPureVector Ψ).amp z =
      ∑ x : Prod a c, V.matrix z.1 x.1 * W.matrix z.2 x.2 * Ψ.amp x := by
  rw [ReferenceIsometry.applyToPureVector_amp]
  exact Finset.sum_congr rfl fun x _ => by
    rw [show (V.prod W).matrix z x = V.matrix z.1 x.1 * W.matrix z.2 x.2 from
      Matrix.kronecker_apply V.matrix W.matrix z.1 z.2 x.1 x.2]

/-- A product with the identity spectator acts as the isometry on its factor,
in both the `applyToPureVector` and the `applyPureVector` conventions. -/
theorem prod_idIso_applyToPureVector (V : ReferenceIsometry a b) (s : Type w')
    [Fintype s] [DecidableEq s] (Ψ : PureVector (Prod a s)) :
    (V.prod (ReferenceIsometry.idIso s)).applyToPureVector Ψ = V.applyPureVector Ψ := by
  apply PureVector.amp_ext
  intro z
  rw [applyToPureVector_prod_amp]
  simp only [ReferenceIsometry.idIso, ReferenceIsometry.ofInjective, id_eq,
    Fintype.sum_prod_type, mul_assoc, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp, Matrix.mulVec,
    dotProduct]

/-- A local isometry on the left factor commutes with attaching a garbage
factor on the right and re-associating. -/
theorem prod_idIso_applyToPureVector_reindex_prodAssoc (V : ReferenceIsometry a b)
    (S G : Type*) [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
    (Φ : PureVector (Prod a S)) (ν : PureVector G) :
    (V.prod (ReferenceIsometry.idIso (Prod S G))).applyToPureVector
        ((Φ.prod ν).reindex (Equiv.prodAssoc a S G)) =
      ((V.applyPureVector Φ).prod ν).reindex (Equiv.prodAssoc b S G) := by
  apply PureVector.amp_ext
  rintro ⟨y, ⟨t, g⟩⟩
  have h : (Equiv.prodAssoc b S G).symm (y, (t, g)) = ((y, t), g) := rfl
  rw [applyToPureVector_prod_amp]
  simp only [PureVector.reindex_amp, h, PureVector.prod_amp]
  simp only [ReferenceIsometry.idIso, ReferenceIsometry.ofInjective, id_eq,
    Fintype.sum_prod_type, mul_assoc, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp, Matrix.mulVec,
    dotProduct, Finset.sum_mul]
  have h' : ∀ x : a, (Equiv.prodAssoc a S G).symm (x, t, g) = ((x, t), g) := fun _ => rfl
  simp only [h']
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Overlap is conjugate-symmetric. -/
theorem PureVector.overlap_star_swap {α : Type z'} [Fintype α] [DecidableEq α]
    (Ψ Φ : PureVector α) : Ψ.overlap Φ = star (Φ.overlap Ψ) := by
  rw [PureVector.overlap_eq_sum, PureVector.overlap_eq_sum, star_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [star_mul, star_star]

/-- Layout that moves a trailing `G` factor into the second slot. -/
def tagEquiv (X Y G : Type*) : Prod (Prod X Y) G ≃ Prod (Prod X G) Y where
  toFun z := ((z.1.1, z.2), z.1.2)
  invFun z := ((z.1.1, z.2), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Attach a garbage vector `ν` to a bipartite vector `Ψ`, placing it between
the two factors. -/
def tagWith {X : Type*} {Y : Type*} {G : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype G] [DecidableEq G]
    (ν : PureVector G) (Ψ : PureVector (Prod X Y)) : PureVector (Prod (Prod X G) Y) :=
  (Ψ.prod ν).reindex (tagEquiv X Y G)

theorem tagWith_amp {X Y G : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype G] [DecidableEq G] (ν : PureVector G) (Ψ : PureVector (Prod X Y)) (y : X) (g : G)
    (z : Y) :
    (tagWith ν Ψ).amp ((y, g), z) = Ψ.amp (y, z) * ν.amp g := rfl

/-- The explicit co-isometry Stinespring dilation with a spectator is exact,
with canonical garbage `none`, on the range of the isometry. -/
theorem coIsoStinespring_prod_id_applyToPureVector_range {r₁ : Type*} {r₂ : Type*}
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]
    (V : ReferenceIsometry r₁ r₂) (j₀ : r₁) (s : Type w') [Fintype s] [DecidableEq s]
    (Ψ : PureVector (Prod r₁ s)) :
    ((coIsoStinespring V j₀).prod (ReferenceIsometry.idIso s)).applyToPureVector
        (V.applyPureVector Ψ) = tagWith (noneBasisVector (r₂ := r₂)) Ψ := by
  apply PureVector.amp_ext
  rintro ⟨⟨y, k⟩, z⟩
  rw [applyToPureVector_prod_amp]
  simp only [ReferenceIsometry.idIso, ReferenceIsometry.ofInjective, id_eq,
    Fintype.sum_prod_type, mul_assoc, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp, Matrix.mulVec,
    dotProduct, tagWith_amp]
  rw [show (∑ x : r₂, (coIsoStinespring V j₀).matrix (y, k) x *
        (∑ i : r₁, V.matrix x i * Ψ.amp (i, z))) =
      (coIsoStinespring V j₀).matrix.mulVec (V.matrix.mulVec (fun i => Ψ.amp (i, z))) (y, k) from by
    simp [Matrix.mulVec, dotProduct]]
  rw [coIsoStinespring_mulVec_range]
  by_cases h : k = none <;> simp [h]

end Spectator

/-! ## The explicit reversed circuit for one merging protocol -/

section Reversal

variable {a : Type u} {ap : Type v} {r : Type w} {q : Type x} {e : Type y} {et : Type z}
variable [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
variable [Fintype q] [DecidableEq q] [Fintype e] [DecidableEq e] [Nonempty e] [Fintype et]
variable [DecidableEq et]
variable {ψ : PureVector (Prod (Prod a ap) r)}

/-- Alice's Stinespring garbage type of the reversed circuit. -/
abbrev ReversalGA (a : Type u) (ap : Type v) (et : Type z) : Type (max u v z) :=
  Option (Prod (Prod ap a) et)

/-- Bob's Stinespring garbage type of the reversed circuit. -/
abbrev ReversalGB (q : Type x) (e : Type y) : Type (max x y) := Option (Prod q e)

/-- The canonical garbage vector on Alice's side. -/
abbrev reversalNoneA : PureVector (ReversalGA a ap et) :=
  noneBasisVector (r₂ := Prod (Prod ap a) et)

/-- The canonical garbage vector on Bob's side. -/
abbrev reversalNoneB : PureVector (ReversalGB q e) :=
  noneBasisVector (r₂ := Prod q e)

/-- Mid-circuit regrouping: expose Bob's `(q × e)` with `a × r` and Alice's
garbage as spectators. -/
def reversalMidEquiv (q a GA r e : Type*) :
    Prod (Prod (Prod q a) GA) (Prod r e) ≃ Prod (Prod q e) (Prod (Prod a r) GA) where
  toFun z := ((z.1.1.1, z.2.2), ((z.1.1.2, z.2.1), z.1.2))
  invFun z := (((z.1.1, z.2.1.1), z.2.2), (z.2.1.2, z.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Final regrouping into the Core garbage layout `(A × GA) × (A' × GB)` next
to the reference `R`. -/
def reversalOutEquiv (ap GB a r GA : Type*) :
    Prod ap (Prod GB (Prod (Prod a r) GA)) ≃ Prod (Prod (Prod a GA) (Prod ap GB)) r where
  toFun z := (((z.2.2.1.1, z.2.2.2), (z.1, z.2.1)), z.2.2.1.2)
  invFun z := (z.1.2.1, (z.1.2.2, ((z.1.1.1, z.2), z.1.1.2)))
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 512 in
/-- The explicit reversed merging circuit as one isometry with Option-indexed
garbage: Alice's co-isometry of Bob's merging isometry, then Bob's co-isometry
of Alice's merging isometry followed by the support isometry. -/
def explicitReversalIsometry
    (C : CoherentMergingOneShotProtocol (stateSplittingMergingSource ψ) q e et)
    (j₀ : Prod q a) (j₁ : stateSplittingSourceSupport ψ) :
    ReferenceIsometry (Prod (Prod (Prod ap a) et) (Prod r e))
      (Prod (Prod (Prod a (ReversalGA a ap et)) (Prod ap (ReversalGB q e))) r) :=
  (ReferenceIsometry.ofEquiv (reversalOutEquiv ap (ReversalGB q e) a r (ReversalGA a ap et))).comp
    (((coherentMergingSupportIsometry (stateSplittingMergingSource ψ)).prod
        (ReferenceIsometry.idIso
          (Prod (ReversalGB q e) (Prod (Prod a r) (ReversalGA a ap et))))).comp
      ((ReferenceIsometry.ofEquiv (Equiv.prodAssoc (stateSplittingSourceSupport ψ) (ReversalGB q e)
          (Prod (Prod a r) (ReversalGA a ap et)))).comp
        (((coIsoStinespring C.aliceIsometry j₁).prod
            (ReferenceIsometry.idIso (Prod (Prod a r) (ReversalGA a ap et)))).comp
          ((ReferenceIsometry.ofEquiv (reversalMidEquiv q a (ReversalGA a ap et) r e)).comp
            ((coIsoStinespring C.bobIsometry j₀).prod (ReferenceIsometry.idIso (Prod r e)))))))

/-- The merging output in reversed-circuit input layout. -/
def reversalOutputInput
    (C : CoherentMergingOneShotProtocol (stateSplittingMergingSource ψ) q e et) :
    PureVector (Prod (Prod (Prod ap a) et) (Prod r e)) :=
  C.outputPureVector.reindex (fqswBobOutputToFinalEquiv ap a et r e).symm

/-- The ideal input: the merging target in reversed-circuit input layout. -/
def reversalIdealInput
    (C : CoherentMergingOneShotProtocol (stateSplittingMergingSource ψ) q e et) :
    PureVector (Prod (Prod (Prod ap a) et) (Prod r e)) :=
  C.targetPureVector.reindex (fqswBobOutputToFinalEquiv ap a et r e).symm

/-- Regrouping `(GA × GB) × ((A × A') × R)` into the Core garbage layout
`(A × GA) × (A' × GB)` next to `R`. -/
def reversalTargetEquiv (a ap r GA GB : Type*) :
    Prod (Prod GA GB) (Prod (Prod a ap) r) ≃
      Prod (Prod (Prod a GA) (Prod ap GB)) r where
  toFun z := (((z.2.1.1, z.1.1), (z.2.1.2, z.1.2)), z.2.2)
  invFun z := ((z.1.1.2, z.1.2.2), ((z.1.1.1, z.1.2.1), z.2))
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 512 in
/-- The canonical common-garbage target: the source tagged with `|none⟩` on
both garbage registers, in the Core garbage layout. -/
def reversalCanonicalTarget (ψ : PureVector (Prod (Prod a ap) r)) :
    PureVector (Prod (Prod (Prod a (ReversalGA a ap et)) (Prod ap (ReversalGB q e))) r) :=
  ((reversalNoneA.prod reversalNoneB).prod ψ).reindex
    (reversalTargetEquiv a ap r (ReversalGA a ap et) (ReversalGB q e))

theorem reversalOutputInput_eq
    (C : CoherentMergingOneShotProtocol (stateSplittingMergingSource ψ) q e et) :
    reversalOutputInput C = C.bobIsometry.applyPureVector C.bobInputPureVector := by
  unfold reversalOutputInput
  rw [CoherentMergingOneShotProtocol.outputPureVector_eq, PureVector.reindex_trans,
    Equiv.self_trans_symm, PureVector.reindex_refl]
  rfl

/-- The ideal input is the source together with the resource in circuit layout. -/
theorem reversalIdealInput_eq
    (C : CoherentMergingOneShotProtocol (stateSplittingMergingSource ψ) q e et) :
    reversalIdealInput C =
      (ψ.prod (PureVector.maximallyEntangledOfEmbedding C.ebitEmbedding
        C.ebitEmbedding_injective)).reindex (stateSplittingInputEquiv a ap r e et) := rfl

omit [Nonempty e] in
set_option synthInstance.maxSize 512 in
/-- Amplitude form of the canonical target. -/
theorem reversalCanonicalTarget_amp (ψ : PureVector (Prod (Prod a ap) r)) (a0 : a)
    (gA : ReversalGA a ap et) (x0 : ap) (gB : ReversalGB q e) (r0 : r) :
    (reversalCanonicalTarget ψ).amp (((a0, gA), (x0, gB)), r0) =
      reversalNoneA.amp gA * reversalNoneB.amp gB *
        ψ.amp ((a0, x0), r0) := rfl

/-- After Alice's co-isometry step the none-tagged Bob input, regrouped for
Bob's step, is the re-associated product of Alice's isometry image with the
canonical garbage. -/
theorem bobInput_tagNone_reindex_midEquiv
    (C : CoherentMergingOneShotProtocol (stateSplittingMergingSource ψ) q e et) :
    (tagWith reversalNoneA C.bobInputPureVector).reindex
        (reversalMidEquiv q a (ReversalGA a ap et) r e) =
      ((C.aliceIsometry.applyPureVector
          (coherentMergingCompressedAliceInput (stateSplittingMergingSource ψ))).prod
        reversalNoneA).reindex
      (Equiv.prodAssoc (Prod q e) (Prod a r) (ReversalGA a ap et)) := by
  apply PureVector.amp_ext
  rintro ⟨⟨q0, e0⟩, ⟨⟨a0, r0⟩, gA⟩⟩
  have h1 : (reversalMidEquiv q a (ReversalGA a ap et) r e).symm
      ((q0, e0), ((a0, r0), gA)) = (((q0, a0), gA), (r0, e0)) := rfl
  have h2 : (Equiv.prodAssoc (Prod q e) (Prod a r) (ReversalGA a ap et)).symm
      ((q0, e0), ((a0, r0), gA)) = (((q0, e0), (a0, r0)), gA) := rfl
  have h3 : (fqswAliceOutputToBobInputEquiv q e a r).symm ((q0, a0), (r0, e0)) =
      ((q0, e0), (a0, r0)) := rfl
  simp only [PureVector.reindex_amp, h1, h2, h3, tagWith_amp, PureVector.prod_amp,
    CoherentMergingOneShotProtocol.bobInputPureVector]

set_option synthInstance.maxSize 512 in
omit [Nonempty e] in
/-- The support isometry followed by the final Core-layout regrouping maps the
none-tagged compressed source to the canonical target. -/
theorem supportIso_outEquiv_apply :
    (((coherentMergingSupportIsometry (stateSplittingMergingSource ψ)).prod
          (ReferenceIsometry.idIso
            (Prod (ReversalGB q e) (Prod (Prod a r) (ReversalGA a ap et))))).applyToPureVector
        ((((tagWith (noneBasisVector (r₂ := Prod q e))
              (coherentMergingCompressedAliceInput (stateSplittingMergingSource ψ))).prod
            reversalNoneA).reindex
          (Equiv.prodAssoc
            (Prod (coherentMergingSourceSupport (stateSplittingMergingSource ψ)) (Option (Prod q e)))
            (Prod a r) (ReversalGA a ap et))).reindex
        (Equiv.prodAssoc (stateSplittingSourceSupport ψ) (ReversalGB q e)
          (Prod (Prod a r) (ReversalGA a ap et))))).reindex
      (reversalOutEquiv ap (ReversalGB q e) a r (ReversalGA a ap et)) =
      reversalCanonicalTarget ψ := by
  rw [PureVector.reindex_trans]
  apply PureVector.amp_ext
  rintro ⟨⟨⟨a0, gA⟩, ⟨x0, gB⟩⟩, r0⟩
  have h1 : (reversalOutEquiv ap (ReversalGB q e) a r (ReversalGA a ap et)).symm
      (((a0, gA), (x0, gB)), r0) = (x0, (gB, ((a0, r0), gA))) := rfl
  have h2 : ∀ s0 : stateSplittingSourceSupport ψ,
      ((Equiv.prodAssoc (Prod (stateSplittingSourceSupport ψ) (ReversalGB q e)) (Prod a r)
          (ReversalGA a ap et)).trans
        (Equiv.prodAssoc (stateSplittingSourceSupport ψ) (ReversalGB q e)
          (Prod (Prod a r) (ReversalGA a ap et)))).symm (s0, (gB, ((a0, r0), gA))) =
        (((s0, gB), (a0, r0)), gA) := fun _ => rfl
  have h3 : ∀ s0 : stateSplittingSourceSupport ψ,
      ((tagWith reversalNoneB
            (coherentMergingCompressedAliceInput (stateSplittingMergingSource ψ))).prod
          reversalNoneA).amp (((s0, gB), (a0, r0)), gA) =
        (coherentMergingCompressedAliceInput (stateSplittingMergingSource ψ)).amp (s0, (a0, r0)) *
          reversalNoneB.amp gB * reversalNoneA.amp gA := by
    intro s0
    rw [PureVector.prod_amp, tagWith_amp]
  rw [PureVector.reindex_amp, h1, prod_idIso_applyToPureVector,
    ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp, Matrix.mulVec,
    dotProduct, reversalCanonicalTarget_amp]
  have hsum : (∑ s0 : stateSplittingSourceSupport ψ,
      (coherentMergingSupportIsometry (stateSplittingMergingSource ψ)).matrix x0 s0 *
        (((tagWith reversalNoneB
            (coherentMergingCompressedAliceInput (stateSplittingMergingSource ψ))).prod
          reversalNoneA).reindex
        ((Equiv.prodAssoc (Prod (stateSplittingSourceSupport ψ) (ReversalGB q e)) (Prod a r)
            (ReversalGA a ap et)).trans
          (Equiv.prodAssoc (stateSplittingSourceSupport ψ) (ReversalGB q e)
            (Prod (Prod a r) (ReversalGA a ap et))))).amp (s0, (gB, ((a0, r0), gA)))) =
      ∑ s0 : stateSplittingSourceSupport ψ,
        (coherentMergingSupportIsometry (stateSplittingMergingSource ψ)).matrix x0 s0 *
          ((coherentMergingCompressedAliceInput (stateSplittingMergingSource ψ)).amp (s0, (a0, r0)) *
            (reversalNoneB.amp gB * reversalNoneA.amp gA)) :=
    Finset.sum_congr rfl fun s0 _ => by rw [PureVector.reindex_amp, h2 s0, h3 s0]; ring
  rw [hsum]
  have hfactor : (∑ s0 : stateSplittingSourceSupport ψ,
      (coherentMergingSupportIsometry (stateSplittingMergingSource ψ)).matrix x0 s0 *
        ((coherentMergingCompressedAliceInput (stateSplittingMergingSource ψ)).amp (s0, (a0, r0)) *
          (reversalNoneB.amp gB * reversalNoneA.amp gA))) =
      (∑ s0 : stateSplittingSourceSupport ψ,
          (coherentMergingSupportIsometry (stateSplittingMergingSource ψ)).matrix x0 s0 *
            (coherentMergingCompressedAliceInput (stateSplittingMergingSource ψ)).amp (s0, (a0, r0))) *
        (reversalNoneB.amp gB * reversalNoneA.amp gA) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s0 _ => by ring
  rw [hfactor]
  have hsum' : (∑ s0 : stateSplittingSourceSupport ψ,
      (coherentMergingSupportIsometry (stateSplittingMergingSource ψ)).matrix x0 s0 *
        (coherentMergingCompressedAliceInput (stateSplittingMergingSource ψ)).amp (s0, (a0, r0))) =
      ((coherentMergingSupportIsometry (stateSplittingMergingSource ψ)).applyPureVector
        (coherentMergingCompressedAliceInput (stateSplittingMergingSource ψ))).amp (x0, (a0, r0)) := by
    rw [ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp, Matrix.mulVec,
      dotProduct]
  rw [hsum', coherentMergingSupportIsometry_applyPureVector, coherentMergingAliceInput_amp,
    stateSplittingMergingSource_amp]
  ring

set_option synthInstance.maxSize 512 in
/-- The explicit reversed circuit maps the merging output exactly to the source
tagged with the canonical garbage on both sides. -/
theorem explicitReversal_apply_output
    (C : CoherentMergingOneShotProtocol (stateSplittingMergingSource ψ) q e et)
    (j₀ : Prod q a) (j₁ : stateSplittingSourceSupport ψ) :
    (explicitReversalIsometry C j₀ j₁).applyToPureVector (reversalOutputInput C) =
      reversalCanonicalTarget ψ := by
  unfold explicitReversalIsometry
  simp only [applyToPureVector_comp]
  rw [reversalOutputInput_eq, coIsoStinespring_prod_id_applyToPureVector_range,
    applyToPureVector_ofEquiv, applyToPureVector_ofEquiv, applyToPureVector_ofEquiv,
    bobInput_tagNone_reindex_midEquiv,
    prod_idIso_applyToPureVector_reindex_prodAssoc, ← prod_idIso_applyToPureVector,
    coIsoStinespring_prod_id_applyToPureVector_range]
  exact supportIso_outEquiv_apply (ψ := ψ)

set_option synthInstance.maxSize 512 in
/-- The pure-level error of the reversed circuit on the ideal input against the
canonical common-garbage target is exactly the merging error. -/
theorem explicitReversal_purifiedDistance_eq
    (C : CoherentMergingOneShotProtocol (stateSplittingMergingSource ψ) q e et)
    (j₀ : Prod q a) (j₁ : stateSplittingSourceSupport ψ) :
    ((explicitReversalIsometry C j₀ j₁).applyToPureVector (reversalIdealInput C)).state.toSubnormalized.purifiedDistance
        (reversalCanonicalTarget ψ).state.toSubnormalized = C.purifiedError := by
  rw [PureVector.toSub_purifiedDistance_eq, PureVector.overlapSq_eq_normSq,
    ← explicitReversal_apply_output C j₀ j₁,
    ReferenceIsometry.applyToPureVector_overlap, reversalIdealInput, reversalOutputInput,
    PureVector.overlap_reindex, PureVector.overlap_star_swap,
    CoherentMergingOneShotProtocol.purifiedError_eq, PureVector.overlapSq_eq_normSq]
  exact congrArg (fun t : ℝ => Real.sqrt (1 - t)) (Complex.normSq_conj _)

end Reversal

end

end QIT.SplittingReversal
