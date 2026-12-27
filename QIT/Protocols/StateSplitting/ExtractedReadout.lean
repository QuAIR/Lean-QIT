/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.PureReversal
public import QIT.Protocols.Embezzling.Controlled

/-!
# Coherent readout of an embedded entanglement register
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT.SplittingReversal

open QIT QIT.CorePackaging

noncomputable section

universe u v w w' x y z z'

/-! ## Reading out the embedded ebit register -/

/-- The canonical inclusion of a rank-`2^g` ebit register into the common
rank-`2^E` extracted register. -/
def ebitSubspaceEmbedding (g E : ℕ) (h : g ≤ E) : Fin (2 ^ g) → Fin (2 ^ E) :=
  EmbezzlingResource.commonRegisterEmbedding g E h

/-- The common-register inclusion is injective. -/
theorem ebitSubspaceEmbedding_injective (g E : ℕ) (h : g ≤ E) :
    Function.Injective (ebitSubspaceEmbedding g E h) :=
  EmbezzlingResource.commonRegisterEmbedding_injective g E h

/-- The isometric basis inclusion of the branch ebit register into the common
extracted register. -/
def ebitEmbeddingIsometry (g E : ℕ) (h : g ≤ E) :
    ReferenceIsometry (Fin (2 ^ g)) (Fin (2 ^ E)) :=
  ReferenceIsometry.ofInjective (ebitSubspaceEmbedding g E h)
    (ebitSubspaceEmbedding_injective g E h)

/-- A fixed fallback index in the branch ebit register. -/
def ebitFallback (g : ℕ) : Fin (2 ^ g) :=
  ⟨0, Nat.two_pow_pos g⟩

lemma paddedMaximallyEntangled_eq_ebit_prod
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (R : EmbezzlingResource ea eb pa pb) {g E : ℕ} (h : g ≤ E) :
    R.paddedMaximallyEntangled (e := g) (E := E) h =
      ((ebitEmbeddingIsometry g E h).prod (ebitEmbeddingIsometry g E h)).applyToPureVector
        (PureVector.maximallyEntangled (Equiv.refl (Fin (2 ^ g)))) := by
  apply PureVector.amp_ext
  rintro ⟨x, y⟩
  rw [EmbezzlingResource.paddedMaximallyEntangled_eq_apply_maximallyEntangledOfEmbedding]
  simp only [ReferenceIsometry.applyToPureVector_amp, ReferenceIsometry.applyPureVector_amp,
    ReferenceIsometry.applyAmp, Matrix.mulVec, dotProduct, PureVector.reindex_amp,
    PureVector.maximallyEntangledOfEmbedding_amp, PureVector.maximallyEntangled_amp,
    Equiv.refl_symm, Equiv.refl_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.symm_symm, Prod.map_apply]
  -- rewrite the two matrix entries using the explicit matrix lemmas
  have hmatL : ∀ u : TensorPower pa g,
      (R.aliceCommonIsometry h).matrix x u =
        if x = EmbezzlingResource.commonRegisterEmbedding g E h
          ((R.tensorPowerFinEquiv g) u) then (1 : ℂ) else 0 := by
    intro u
    rfl
  have hmatR : ∀ p : Prod (Fin (2 ^ g)) (Fin (2 ^ g)),
      ((ebitEmbeddingIsometry g E h).prod (ebitEmbeddingIsometry g E h)).matrix (x, y) p =
        (if x = EmbezzlingResource.commonRegisterEmbedding g E h p.1 then (1 : ℂ) else 0) *
          (if y = EmbezzlingResource.commonRegisterEmbedding g E h p.2 then (1 : ℂ) else 0) := by
    intro p
    rfl
  simp only [hmatL, hmatR]
  let T := R.tensorPowerFinEquiv g
  have hLsum : (∑ u : TensorPower pa g,
      (if x = EmbezzlingResource.commonRegisterEmbedding g E h (T u) then (1 : ℂ) else 0) *
        (if EmbezzlingResource.commonRegisterEmbedding g E h (T u) = y then
          (↑√↑(Fintype.card (Fin (2 ^ g))))⁻¹ else 0)) =
      ∑ k : Fin (2 ^ g),
        (if x = EmbezzlingResource.commonRegisterEmbedding g E h k then (1 : ℂ) else 0) *
          (if EmbezzlingResource.commonRegisterEmbedding g E h k = y then
            (↑√↑(Fintype.card (Fin (2 ^ g))))⁻¹ else 0) := by
    refine Fintype.sum_equiv T (fun u =>
      (if x = EmbezzlingResource.commonRegisterEmbedding g E h (T u) then
        (1 : ℂ) else 0) *
        (if EmbezzlingResource.commonRegisterEmbedding g E h (T u) = y then
          (↑√↑(Fintype.card (Fin (2 ^ g))))⁻¹ else 0))
      (fun k =>
        (if x = EmbezzlingResource.commonRegisterEmbedding g E h k then
          (1 : ℂ) else 0) *
          (if EmbezzlingResource.commonRegisterEmbedding g E h k = y then
            (↑√↑(Fintype.card (Fin (2 ^ g))))⁻¹ else 0)) ?_
    intro u
    rfl
  rw [hLsum]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k]
  · by_cases hx : x = EmbezzlingResource.commonRegisterEmbedding g E h k
    · by_cases hy : y = EmbezzlingResource.commonRegisterEmbedding g E h k
      · simp [hx, hy]
      · have hy' : EmbezzlingResource.commonRegisterEmbedding g E h k ≠ y :=
          fun hcontra => hy hcontra.symm
        simp [hx, hy, hy']
    · simp [hx, eq_comm]
  · intro l _ hlk
    have hkl : k ≠ l := Ne.symm hlk
    simp [hkl]
  · intro hnot
    exact absurd (Finset.mem_univ k) hnot

/-! ## The abstract overlap reduction -/

section Factorization

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- If the branch-core isometry factors as `V₂ ∘ V₁`, the ideal input is sent
by `V₁` to `t`, and the canonical target is `V₂ o`, then the pure-level overlap
of the ideal output with the canonical target is the virtual-level overlap. -/
theorem overlap_of_factorization (V₂ : ReferenceIsometry Z Y) (V₁ : ReferenceIsometry X Z)
    (x : PureVector X) (t : PureVector Z) (h₁ : V₁.applyToPureVector x = t)
    (o : PureVector Z) (target : PureVector Y) (h₂ : V₂.applyToPureVector o = target) :
    ((V₂.comp V₁).applyToPureVector x).overlap target = t.overlap o := by
  rw [applyToPureVector_comp, h₁, ← h₂, ReferenceIsometry.applyToPureVector_overlap]

/-- The pure-level error bound for a factored branch-core isometry: it suffices
that the virtual-level overlap of `t` with `o` is at least `1 - ε²`. -/
theorem purifiedDistance_le_of_factorization (V₂ : ReferenceIsometry Z Y)
    (V₁ : ReferenceIsometry X Z) (x : PureVector X) (t : PureVector Z)
    (h₁ : V₁.applyToPureVector x = t) (o : PureVector Z) (target : PureVector Y)
    (h₂ : V₂.applyToPureVector o = target) {ε : ℝ} (hε : 0 ≤ ε)
    (hov : 1 - ε ^ 2 ≤ t.overlapSq o) :
    ((V₂.comp V₁).applyToPureVector x).state.toSubnormalized.purifiedDistance
        target.state.toSubnormalized ≤ ε := by
  rw [PureVector.toSub_purifiedDistance_eq, PureVector.overlapSq_eq_normSq,
    overlap_of_factorization V₂ V₁ x t h₁ o target h₂, ← PureVector.overlapSq_eq_normSq,
    Real.sqrt_le_iff]
  exact ⟨hε, by linarith⟩

/-- Exact virtual-level overlap gives the exact pure-level error. -/
theorem purifiedDistance_eq_of_factorization (V₂ : ReferenceIsometry Z Y)
    (V₁ : ReferenceIsometry X Z) (x : PureVector X) (t : PureVector Z)
    (h₁ : V₁.applyToPureVector x = t) (o : PureVector Z) (target : PureVector Y)
    (h₂ : V₂.applyToPureVector o = target) :
    ((V₂.comp V₁).applyToPureVector x).state.toSubnormalized.purifiedDistance
        target.state.toSubnormalized = Real.sqrt (1 - t.overlapSq o) := by
  rw [PureVector.toSub_purifiedDistance_eq, PureVector.overlapSq_eq_normSq,
    overlap_of_factorization V₂ V₁ x t h₁ o target h₂, ← PureVector.overlapSq_eq_normSq]

end Factorization

/-! ## The canonical tag map and the explicit readout -/

section CanonicalTag

variable {r₁ : Type u} {r₂ : Type v}
variable [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]

/-- The matrix of the canonical tag map `y ↦ (y, none)`. -/
def canonicalTagMatrix : Matrix (Prod r₁ (Option r₂)) r₁ ℂ := fun yk x =>
  if yk.2 = none then if yk.1 = x then 1 else 0 else 0

/-- The canonical tag map `y ↦ (y, none)`: an isometric embedding of `r₁` into
`r₁ × Option r₂` whose garbage is the canonical index. -/
def canonicalTagIso : ReferenceIsometry r₁ (Prod r₁ (Option r₂)) where
  matrix := canonicalTagMatrix (r₂ := r₂)
  isometry := by
    classical
    show Matrix.conjTranspose (canonicalTagMatrix (r₂ := r₂)) *
      (canonicalTagMatrix (r₂ := r₂)) = 1
    ext x x'
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      Matrix.one_apply, canonicalTagMatrix]
    rcases eq_or_ne x x' with h | h
    · simp [h]
    · simp [h, Ne.symm h]

theorem canonicalTagIso_applyToPureVector_amp (Ψ : PureVector r₁) (y : r₁) (k : Option r₂) :
    ((canonicalTagIso (r₂ := r₂)).applyToPureVector Ψ).amp (y, k) =
      if k = none then Ψ.amp y else 0 := by
  rw [ReferenceIsometry.applyToPureVector_amp]
  by_cases h : k = none
  · simp [canonicalTagIso, canonicalTagMatrix, h]
  · simp [canonicalTagIso, canonicalTagMatrix, h]

/-- Composition of reference isometries acts compositionally on bipartite
vectors. -/
theorem ReferenceIsometry.applyPureVector_comp {r₁ : Type*} {r₂ : Type*} {r₃ : Type*}
    {s : Type*} [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂] [Fintype r₃]
    [DecidableEq r₃] [Fintype s] [DecidableEq s] (W : ReferenceIsometry r₂ r₃)
    (V : ReferenceIsometry r₁ r₂) (Ψ : PureVector (Prod r₁ s)) :
    (W.comp V).applyPureVector Ψ = W.applyPureVector (V.applyPureVector Ψ) := by
  apply PureVector.amp_ext
  intro x
  have hL : ((W.comp V).applyPureVector Ψ).amp x =
      ∑ i : r₁, (∑ j : r₂, W.matrix x.1 j * V.matrix j i) * Ψ.amp (i, x.2) := rfl
  have hR : (W.applyPureVector (V.applyPureVector Ψ)).amp x =
      ∑ j : r₂, W.matrix x.1 j * (∑ i : r₁, V.matrix j i * Ψ.amp (i, x.2)) := rfl
  rw [hL, hR]
  calc
    (∑ i : r₁, (∑ j : r₂, W.matrix x.1 j * V.matrix j i) * Ψ.amp (i, x.2)) =
        ∑ i : r₁, ∑ j : r₂, (W.matrix x.1 j * V.matrix j i) * Ψ.amp (i, x.2) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    _ = ∑ j : r₂, ∑ i : r₁, (W.matrix x.1 j * V.matrix j i) * Ψ.amp (i, x.2) :=
      Finset.sum_comm
    _ = ∑ j : r₂, W.matrix x.1 j * (∑ i : r₁, V.matrix j i * Ψ.amp (i, x.2)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

/-- The joint local action is the left isometry applied to the right-isometry
image. -/
theorem bipartiteLocalApply_eq_applyPureVector_applyPureVectorRight {ra : Type*} {rb : Type*}
    {ra' : Type*} {rb' : Type*} [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb]
    [Fintype ra'] [DecidableEq ra'] [Fintype rb'] [DecidableEq rb']
    (V : ReferenceIsometry ra ra') (W : ReferenceIsometry rb rb')
    (ψ : PureVector (Prod ra rb)) :
    bipartiteLocalApply V W ψ = V.applyPureVector (W.applyPureVectorRight ψ) := by
  apply PureVector.amp_ext
  intro z
  have hL : (bipartiteLocalApply V W ψ).amp z =
      ∑ b' : rb, W.matrix z.2 b' * (∑ a' : ra, V.matrix z.1 a' * ψ.amp (a', b')) :=
    bipartiteLocalApply_amp V W ψ z
  have hR : (V.applyPureVector (W.applyPureVectorRight ψ)).amp z =
      ∑ a' : ra, V.matrix z.1 a' * (∑ b' : rb, W.matrix z.2 b' * ψ.amp (a', b')) := rfl
  rw [hL, hR]
  calc
    (∑ b' : rb, W.matrix z.2 b' * (∑ a' : ra, V.matrix z.1 a' * ψ.amp (a', b'))) =
        ∑ b' : rb, ∑ a' : ra, W.matrix z.2 b' * (V.matrix z.1 a' * ψ.amp (a', b')) := by
      exact Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
    _ = ∑ a' : ra, ∑ b' : rb, W.matrix z.2 b' * (V.matrix z.1 a' * ψ.amp (a', b')) :=
      Finset.sum_comm
    _ = ∑ a' : ra, V.matrix z.1 a' * (∑ b' : rb, W.matrix z.2 b' * ψ.amp (a', b')) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring

/-- The explicit co-isometry readout, precomposed with the isometry it reads
out, acts exactly as the canonical tag map: exact, with canonical garbage. -/
theorem coIsoStinespring_comp_applyPureVector (V : ReferenceIsometry r₁ r₂) (j₀ : r₁)
    {s : Type*} [Fintype s] [DecidableEq s] (Ψ : PureVector (Prod r₁ s)) :
    ((coIsoStinespring V j₀).comp V).applyPureVector Ψ =
      canonicalTagIso.applyPureVector Ψ := by
  have htag : ∀ (X : PureVector (Prod r₁ s)) (y : r₁) (k : Option r₂) (z : s),
      (canonicalTagIso.applyPureVector X).amp ((y, k), z) = if k = none then X.amp (y, z) else 0 := by
    intro X y k z
    show (∑ i : r₁, canonicalTagMatrix (y, k) i * X.amp (i, z)) = _
    cases k with
    | none => simp [canonicalTagMatrix]
    | some j => simp [canonicalTagMatrix]
  apply PureVector.amp_ext
  rintro ⟨⟨y, k⟩, z⟩
  rw [ReferenceIsometry.applyPureVector_comp, htag]
  show (∑ x : r₂, (coIsoStinespring V j₀).matrix (y, k) x *
      (∑ i : r₁, V.matrix x i * Ψ.amp (i, z))) = _
  rw [show (∑ x : r₂, (coIsoStinespring V j₀).matrix (y, k) x *
      (∑ i : r₁, V.matrix x i * Ψ.amp (i, z))) =
      (coIsoStinespring V j₀).matrix.mulVec (V.matrix.mulVec (fun i => Ψ.amp (i, z))) (y, k) from by
    simp [Matrix.mulVec, dotProduct]]
  rw [coIsoStinespring_mulVec_range]

/-- Bob's readout isometry of the common extracted register. -/
def extractedReadout (g E : ℕ) (h : g ≤ E) :
    ReferenceIsometry (Fin (2 ^ E)) (Prod (Fin (2 ^ g)) (Option (Fin (2 ^ E)))) :=
  coIsoStinespring (ebitEmbeddingIsometry g E h) (ebitFallback g)

/-- Reading out the embedded branch ebit register from the common extracted
register is the canonical tag map: exact, with canonical garbage. -/
theorem extractedReadout_comp_embedding (g E : ℕ) (h : g ≤ E) {s : Type*} [Fintype s]
    [DecidableEq s] (Ψ : PureVector (Prod (Fin (2 ^ g)) s)) :
    ((extractedReadout g E h).comp (ebitEmbeddingIsometry g E h)).applyPureVector Ψ =
      canonicalTagIso.applyPureVector Ψ :=
  coIsoStinespring_comp_applyPureVector _ _ _

/-- Reading out the first (Alice) factor of the ideal extracted register of the
embezzling resource is the canonical tag map applied to the embedded branch
maximally entangled state: exact, with canonical garbage. -/
theorem extractedReadout_paddedMaximallyEntangled {ea : Type*} {eb : Type*} {pa : Type*}
    {pb : Type*} [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (R : EmbezzlingResource ea eb pa pb) {g E : ℕ} (h : g ≤ E) :
    (extractedReadout g E h).applyPureVector (R.paddedMaximallyEntangled h) =
      canonicalTagIso.applyPureVector
        ((ebitEmbeddingIsometry g E h).applyPureVectorRight
          (PureVector.maximallyEntangled (Equiv.refl (Fin (2 ^ g))))) := by
  rw [paddedMaximallyEntangled_eq_ebit_prod,
    ReferenceIsometry.applyToPureVector_prod_eq_bipartiteLocalApply,
    bipartiteLocalApply_eq_applyPureVector_applyPureVectorRight,
    ← ReferenceIsometry.applyPureVector_comp, extractedReadout_comp_embedding]

end CanonicalTag

end

end QIT.SplittingReversal
