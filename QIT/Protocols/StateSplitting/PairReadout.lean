/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.BranchIsometries

/-!
# Local readout of the entangled pair for reversed merging

Reading both halves of the common extracted pair recovers the resource of
the chosen merging circuit. Both local environment tags are exactly `none`,
independently of the branch rank and the embedding into Alice's space.
-/

@[expose] public section

namespace QIT.SplittingReversal

open CorePackaging

noncomputable section

universe u v w x y

section Tags

variable {A : Type u} {B : Type v} {T : Type w}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]

/-- The coherent readout is the tagged identity on the whole embedded subspace. -/
theorem coIsoStinespring_comp_eq_canonicalTag (V : ReferenceIsometry A B) (j₀ : A) :
    (coIsoStinespring V j₀).comp V = canonicalTagIso := by
  apply referenceIsometry_ext
  ext ⟨i, k⟩ j
  change (Channel.coIsometryKraus V j₀ k * V.matrix) i j = canonicalTagMatrix (i, k) j
  cases k with
  | none => simp [Channel.coIsometryKraus, V.isometry, Matrix.one_apply, canonicalTagMatrix]
  | some l =>
    rw [Channel.coIsometryKraus_some_mul_isometry]
    rfl

/-- Applying a local isometry leaves an appended canonical tag untouched. -/
theorem prod_id_comp_canonicalTag (V : ReferenceIsometry A B) :
    (V.prod (ReferenceIsometry.idIso (Option T))).comp canonicalTagIso =
      (canonicalTagIso (r₂ := T)).comp V := by
  apply referenceIsometry_ext
  ext ⟨i, k⟩ j
  cases k <;>
    simp [ReferenceIsometry.comp, ReferenceIsometry.prod, ReferenceIsometry.idIso,
      ReferenceIsometry.ofInjective, canonicalTagIso, canonicalTagMatrix, Matrix.mul_apply,
      Matrix.kronecker, Matrix.kroneckerMap, Fintype.sum_prod_type]

/-- The two canonical tags are in a product of fixed basis states. -/
theorem canonicalTag_prod_amp (χ : PureVector (Prod A B))
    (i : A) (j : B) (k l : Option T) :
    (((canonicalTagIso (r₂ := T)).prod (canonicalTagIso (r₂ := T))).applyToPureVector χ).amp
      ((i, k), (j, l)) = noneBasisVector.amp k * noneBasisVector.amp l * χ.amp (i, j) := by
  rw [applyToPureVector_prod_amp]
  cases k <;> cases l <;>
    simp [canonicalTagIso, canonicalTagMatrix, Fintype.sum_prod_type]

end Tags

section Pair

variable {a : Type u} {ap : Type v} {r : Type w} {q : Type x} {et : Type y}
variable [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
variable [Fintype q] [DecidableEq q] [Fintype et] [DecidableEq et]
variable {ψ : PureVector (Prod (Prod a ap) r)} {g E : ℕ}
variable (C : CoherentMergingOneShotProtocol (stateSplittingMergingSource ψ) q (Fin (2 ^ g)) et)

/-- Alice embeds the extracted rank into the larger entanglement register of the circuit. -/
def reversalPairEmbedding : ReferenceIsometry (Fin (2 ^ g)) et :=
  ReferenceIsometry.ofInjective C.ebitEmbedding C.ebitEmbedding_injective

/-- Alice's local operation on the common register preserves the readout tag. -/
def reversalPairAlice (h : g ≤ E) :
    ReferenceIsometry (Fin (2 ^ E)) (Prod et (Option (Fin (2 ^ E)))) :=
  ((reversalPairEmbedding C).prod (ReferenceIsometry.idIso _)).comp (extractedReadout g E h)

/-- The embedding acts on Alice's half of a standard pair in the Alice-first layout. -/
theorem reversalPairEmbedding_apply :
    ((reversalPairEmbedding C).prod (ReferenceIsometry.idIso (Fin (2 ^ g)))).applyToPureVector
      (PureVector.maximallyEntangled (Equiv.refl (Fin (2 ^ g)))) = reversalPair C := by
  rw [applyToPureVector_prod_id]
  apply PureVector.amp_ext
  rintro ⟨i, j⟩
  simp [ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp, Matrix.mulVec,
    dotProduct, reversalPairEmbedding, ReferenceIsometry.ofInjective, reversalPair,
    PureVector.reindex_amp, PureVector.maximallyEntangled_amp,
    PureVector.maximallyEntangledOfEmbedding_amp, eq_comm]

/-- The embedded branch readout is exact, with a fixed environment. -/
theorem reversalPairAlice_comp_embedding (h : g ≤ E) :
    (reversalPairAlice C h).comp (ebitEmbeddingIsometry g E h) =
      canonicalTagIso.comp (reversalPairEmbedding C) := by
  have hassoc : (reversalPairAlice C h).comp (ebitEmbeddingIsometry g E h) =
      ((reversalPairEmbedding C).prod (ReferenceIsometry.idIso (Option (Fin (2 ^ E))))).comp
        ((extractedReadout g E h).comp (ebitEmbeddingIsometry g E h)) := by
    apply referenceIsometry_ext
    exact Matrix.mul_assoc _ _ _
  rw [hassoc, extractedReadout, coIsoStinespring_comp_eq_canonicalTag,
    prod_id_comp_canonicalTag]

variable {ea : Type*} {eb : Type*} {pa : Type*} {pb : Type*}
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable (R : EmbezzlingResource ea eb pa pb)

/-- Alice and Bob recover the reversal pair coherently from the common extracted pair. -/
theorem reversalPair_readout (h : g ≤ E) :
    ((reversalPairAlice C h).prod (extractedReadout g E h)).applyToPureVector
        (R.paddedMaximallyEntangled h) =
      ((canonicalTagIso (r₂ := Fin (2 ^ E))).prod
        (canonicalTagIso (r₂ := Fin (2 ^ E)))).applyToPureVector (reversalPair C) := by
  have hBob : (extractedReadout g E h).comp (ebitEmbeddingIsometry g E h) =
      canonicalTagIso.comp (ReferenceIsometry.idIso (Fin (2 ^ g))) := by
    rw [extractedReadout, coIsoStinespring_comp_eq_canonicalTag]
    apply referenceIsometry_ext
    change _ = (canonicalTagIso (r₂ := Fin (2 ^ E))).matrix * (1 : CMatrix (Fin (2 ^ g)))
    rw [Matrix.mul_one]
  rw [paddedMaximallyEntangled_eq_ebit_prod, ← applyToPureVector_comp,
    ← referenceIsometry_prod_comp, reversalPairAlice_comp_embedding, hBob,
    referenceIsometry_prod_comp, applyToPureVector_comp, reversalPairEmbedding_apply]

/-- Amplitudes of the recovered pair factor through the same two tags for every branch. -/
theorem reversalPair_readout_amp (h : g ≤ E) (i : et) (j : Fin (2 ^ g))
    (k l : Option (Fin (2 ^ E))) :
    (((reversalPairAlice C h).prod (extractedReadout g E h)).applyToPureVector
      (R.paddedMaximallyEntangled h)).amp ((i, k), (j, l)) =
        noneBasisVector.amp k * noneBasisVector.amp l * (reversalPair C).amp (i, j) := by
  rw [reversalPair_readout, canonicalTag_prod_amp]

/-- Only the double-`none` sector contributes to the pure output. -/
theorem reversalPair_readout_amp_ite (h : g ≤ E) (i : et) (j : Fin (2 ^ g))
    (k l : Option (Fin (2 ^ E))) :
    (((reversalPairAlice C h).prod (extractedReadout g E h)).applyToPureVector
      (R.paddedMaximallyEntangled h)).amp ((i, k), (j, l)) =
        if k = none ∧ l = none then (reversalPair C).amp (i, j) else 0 := by
  rw [reversalPair_readout_amp]
  cases k <;> cases l <;> simp

end Pair

end

end QIT.SplittingReversal
