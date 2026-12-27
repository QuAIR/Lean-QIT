/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Simulation.PermutationControl
public import QIT.Protocols.Embezzling.Controlled

/-!
# Reverse Shannon simulation — Seed Resource
-/

@[expose] public section

open QIT
open scoped ComplexOrder MatrixOrder BigOperators

noncomputable section

namespace QIT.ReverseShannonPermutation

universe u v w x y z s t m n o p u₁ u₂

/-! ### Augmenting an embezzling resource by an arbitrary pure bipartite seed -/

section AugmentedResource

variable {ea : Type t} {eb : Type m} {pa : Type o} {pb : Type p}
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable {L : Type x} [Fintype L] [DecidableEq L]

/-- Move the freshly adjoined seed register behind the existing augmented
register on Alice's side. -/
def seedAliceExtractionEquiv (ea : Type t) (L : Type x) (pa : Type o) :
    Prod (Prod ea pa) L ≃ Prod (Prod ea L) pa where
  toFun z := ((z.1.1, z.2), z.1.2)
  invFun z := ((z.1.1, z.2), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bob-side seed regrouping equivalence. -/
def seedBobExtractionEquiv (eb : Type m) (L : Type x) (pb : Type p) :
    Prod (Prod eb pb) L ≃ Prod (Prod eb L) pb where
  toFun z := ((z.1.1, z.2), z.1.2)
  invFun z := ((z.1.1, z.2), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Alice locally extracts the original ebit while carrying the seed register
along unchanged. -/
def seedAliceExtraction (R : EmbezzlingResource ea eb pa pb) (L : Type x)
    [Fintype L] [DecidableEq L] :
    ReferenceIsometry (Prod ea L) (Prod (Prod ea L) pa) :=
  (R.aliceExtraction.prod (ReferenceIsometry.idIso L)).reindexOutputRegister
    (seedAliceExtractionEquiv ea L pa)

/-- Bob-side extraction carrying the seed register. -/
def seedBobExtraction (R : EmbezzlingResource ea eb pa pb) (L : Type x)
    [Fintype L] [DecidableEq L] :
    ReferenceIsometry (Prod eb L) (Prod (Prod eb L) pb) :=
  (R.bobExtraction.prod (ReferenceIsometry.idIso L)).reindexOutputRegister
    (seedBobExtractionEquiv eb L pb)

/-- The resource state with the arbitrary pure seed `ψ` adjoined on the two
labs. -/
def seedAugmentedVector (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod L L)) :
    PureVector (Prod (Prod ea L) (Prod eb L)) :=
  (R.state.prod ψ).reindex (embezzlingTargetEquiv ea eb L L)

private theorem pureVector_reindex_trans' {α : Type u} {β : Type v} {γ : Type w}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (ψ : PureVector α) (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (ψ.reindex e₁).reindex e₂ = ψ.reindex (e₁.trans e₂) := by
  apply PureVector.ext_amp
  funext y
  rfl

private theorem prod_idIso_matrix_general' {r₁ : Type u} {r₂ : Type v}
    {τ : Type w} [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]
    [Fintype τ] [DecidableEq τ] (V : ReferenceIsometry r₁ r₂)
    (i : r₂) (j : r₁) (u u' : τ) :
    (V.prod (ReferenceIsometry.idIso τ)).matrix (i, u) (j, u') =
      if u = u' then V.matrix i j else 0 := by
  have h : (V.prod (ReferenceIsometry.idIso τ)).matrix (i, u) (j, u') =
      V.matrix i j * (if u = u' then (1 : ℂ) else 0) := rfl
  rw [h]
  by_cases h' : u = u' <;> simp [h']

private theorem sum_ite_mul_eq_general' {γ : Type u} [Fintype γ] [DecidableEq γ]
    (u0 : γ) (c : ℂ) (f : γ → ℂ) :
    ∑ u', (if u0 = u' then c else 0) * f u' = c * f u0 := by
  rw [Finset.sum_eq_single u0]
  · simp
  · intro b _ hb
    by_cases hh : u0 = b
    · exact absurd hh (fun h => hb h.symm)
    · simp [hh]
  · intro hnot
    exact absurd (Finset.mem_univ u0) hnot

/-- The augmented extraction output is a common reindexing of the original
extraction output with the seed vector attached on the right. -/
theorem seedAugmented_extraction_output_eq (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod L L)) :
    embezzlingExtractionVector (seedAugmentedVector R ψ)
        (seedAliceExtraction R L) (seedBobExtraction R L) =
      ((embezzlingExtractionVector R.state R.aliceExtraction R.bobExtraction).prod ψ).reindex
        ((embezzlingTargetEquiv (Prod ea pa) (Prod eb pb) L L).trans
          ((seedAliceExtractionEquiv ea L pa).prodCongr
            (seedBobExtractionEquiv eb L pb))) := by
  rw [embezzlingExtractionVector_eq]
  rw [seedAliceExtraction, seedBobExtraction,
    bipartiteLocalApply_reindexOutputRegister]
  have hbase : bipartiteLocalApply
      (R.aliceExtraction.prod (ReferenceIsometry.idIso L))
      (R.bobExtraction.prod (ReferenceIsometry.idIso L))
      (seedAugmentedVector R ψ) =
      ((embezzlingExtractionVector R.state R.aliceExtraction R.bobExtraction).prod ψ).reindex
        (embezzlingTargetEquiv (Prod ea pa) (Prod eb pb) L L) := by
    apply PureVector.ext_amp
    funext z
    rcases z with ⟨⟨⟨a0, p0⟩, u0⟩, ⟨⟨b0, q0⟩, v0⟩⟩
    have hL : (bipartiteLocalApply
        (R.aliceExtraction.prod (ReferenceIsometry.idIso L))
        (R.bobExtraction.prod (ReferenceIsometry.idIso L))
        (seedAugmentedVector R ψ)).amp (((a0, p0), u0), ((b0, q0), v0)) =
        ∑ b' : eb, ∑ t' : L,
          (if v0 = t' then R.bobExtraction.matrix (b0, q0) b' else 0) *
            ∑ a' : ea, ∑ s' : L,
              (if u0 = s' then R.aliceExtraction.matrix (a0, p0) a' else 0) *
                (R.state.amp (a', b') * ψ.amp (s', t')) := by
      rw [bipartiteLocalApply_amp]
      simp only [Fintype.sum_prod_type, prod_idIso_matrix_general',
        seedAugmentedVector, PureVector.reindex_amp, PureVector.prod_amp,
        embezzlingTargetEquiv, Equiv.coe_fn_symm_mk]
    have hR : (((embezzlingExtractionVector R.state R.aliceExtraction
        R.bobExtraction).prod ψ).reindex
        (embezzlingTargetEquiv (Prod ea pa) (Prod eb pb) L L)).amp
          (((a0, p0), u0), ((b0, q0), v0)) =
        (∑ b' : eb, R.bobExtraction.matrix (b0, q0) b' *
          ∑ a' : ea, R.aliceExtraction.matrix (a0, p0) a' * R.state.amp (a', b')) *
            ψ.amp (u0, v0) := by
      rw [PureVector.reindex_amp, PureVector.prod_amp,
        embezzlingExtractionVector_eq, bipartiteLocalApply_amp]
      rfl
    rw [hL, hR]
    simp only [sum_ite_mul_eq_general']
    simp only [← mul_assoc, ← Finset.sum_mul]
  rw [hbase, pureVector_reindex_trans']

/-- The target of the augmented extraction is the same common reindexing of the
original target with the seed vector attached on the right. -/
theorem seedAugmented_extraction_target_eq (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod L L)) :
    ((seedAugmentedVector R ψ).prod
        (PureVector.maximallyEntangled R.ebitPairing)).state.reindex
        (embezzlingTargetEquiv (Prod ea L) (Prod eb L) pa pb) =
      ((((R.state.prod (PureVector.maximallyEntangled R.ebitPairing)).reindex
        (embezzlingTargetEquiv ea eb pa pb)).prod ψ).reindex
        ((embezzlingTargetEquiv (Prod ea pa) (Prod eb pb) L L).trans
          ((seedAliceExtractionEquiv ea L pa).prodCongr
            (seedBobExtractionEquiv eb L pb)))).state := by
  rw [← PureVector.reindex_state]
  congr 1
  apply PureVector.ext_amp
  funext z
  rcases z with ⟨⟨⟨ea0, l0⟩, pa0⟩, ⟨⟨eb0, l1⟩, pb0⟩⟩
  simp [seedAugmentedVector, embezzlingTargetEquiv, PureVector.reindex_amp,
    PureVector.prod_amp, seedAliceExtractionEquiv, seedBobExtractionEquiv,
    mul_assoc, mul_comm]

/-- A genuine embezzling resource on the two labs augmented by an arbitrary
pure bipartite seed.  Its accuracy is exactly the input resource accuracy, the
extracted ebit pairing and rank-two cardinality are unchanged, and the
purified-distance extraction bound is inherited. -/
def seedAugmentedResource (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod L L)) :
    EmbezzlingResource (Prod ea L) (Prod eb L) pa pb where
  state := seedAugmentedVector R ψ
  accuracy := R.accuracy
  accuracy_pos := R.accuracy_pos
  aliceExtraction := seedAliceExtraction R L
  bobExtraction := seedBobExtraction R L
  ebitPairing := R.ebitPairing
  ebitRankTwo := R.ebitRankTwo
  extraction_purifiedDistance_le := by
    change (embezzlingExtractionVector (seedAugmentedVector R ψ)
      (seedAliceExtraction R L) (seedBobExtraction R L)).state.toSubnormalized.purifiedDistance
      (((seedAugmentedVector R ψ).prod
        (PureVector.maximallyEntangled R.ebitPairing)).state.reindex
        (embezzlingTargetEquiv (Prod ea L) (Prod eb L) pa pb)).toSubnormalized ≤ R.accuracy
    rw [seedAugmented_extraction_target_eq]
    rw [seedAugmented_extraction_output_eq]
    rw [PureVector.toSub_purifiedDistance_reindex,
      PureVector.toSub_purifiedDistance_prod_right]
    simpa [PureVector.reindex_state] using R.extraction_purifiedDistance_le

@[simp] theorem seedAugmentedResource_state (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod L L)) :
    (seedAugmentedResource R ψ).state = seedAugmentedVector R ψ := rfl

@[simp] theorem seedAugmentedResource_accuracy (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod L L)) :
    (seedAugmentedResource R ψ).accuracy = R.accuracy := rfl

@[simp] theorem seedAugmentedResource_ebitRankTwo (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod L L)) :
    Fintype.card pa = 2 :=
  (seedAugmentedResource R ψ).ebitRankTwo

end AugmentedResource

end QIT.ReverseShannonPermutation
