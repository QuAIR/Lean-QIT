/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.CorePackaging

/-!
# The Core circuit identity of the packaged coherent embezzling circuit

The packaged protocol of `QIT.Protocols.StateSplitting.CorePackaging` runs the
split local circuit of the coherent embezzling protocol
[BertaChristandlRenner2009Qrst, QRST_v18.tex:453-510]: explicit source flagging,
the controlled Alice and Bob extraction and branch isometries, Bob's branch
scalar phase, and the final wire relabeling into the coherent decoder's input
layout.  This module proves that the split circuit computes exactly the coherent
protocol's complete phase-corrected flagged vector, branch by branch, that the
actual combined garbage trace after decoding agrees with the coherent
protocol's sequential catalyst and branch-garbage disposal, and hence that the
normalized output of the actual Core realization equals the coherent output
restricted to the Core wires whenever the explicit source flagging prepares the
coherent protocol's initial vector.  The computed Core error is then bounded by
the coherent output-versus-target estimate plus the explicit discrepancy between
the ideal decoded target and the Core source.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT.CorePackaging

open QIT

noncomputable section

universe u v w x y z u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉

/-! ## Isometry/channel and pure-vector action lemmas -/

section IsometryLemmas

variable {a : Type u} {b : Type v} {c : Type w} {s : Type x}
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype s] [DecidableEq s]

/-- Tensoring an isometry channel with an identity channel is the channel of
the tensor-product isometry. -/
theorem ofReferenceIsometry_prod_id (V : ReferenceIsometry a b) :
    (Channel.ofReferenceIsometry V).prod (Channel.idChannel s) =
      Channel.ofReferenceIsometry (V.prod (ReferenceIsometry.idIso s)) := by
  rw [Channel.mk.injEq]
  ext X i j
  change MatrixMap.kron (MatrixMap.ofReferenceIsometry V)
    (Channel.idChannel s).map X i j = _
  rw [MatrixMap.kron_ofReferenceIsometry_idChannel_apply_eq_applyMatrixLeft,
    Channel.ofReferenceIsometry_map, MatrixMap.ofReferenceIsometry_apply]
  rcases i with ⟨bi, si⟩
  rcases j with ⟨bj, sj⟩
  simp [ReferenceIsometry.applyMatrix, ReferenceIsometry.targetBlock,
    ReferenceIsometry.prod, ReferenceIsometry.idIso,
    ReferenceIsometry.ofInjective, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kronecker, Matrix.kroneckerMap, Fintype.sum_prod_type,
    Finset.sum_mul, apply_ite, mul_assoc]

/-- The channel of an isometry sends a pure state to the state of the applied
pure vector. -/
theorem ofReferenceIsometry_applyState (V : ReferenceIsometry a b)
    (ψ : PureVector a) :
    (Channel.ofReferenceIsometry V).applyState ψ.state =
      (V.applyToPureVector ψ).state := by
  apply State.ext
  simp only [Channel.applyState, Channel.ofReferenceIsometry_map,
    PureVector.state_matrix, MatrixMap.ofReferenceIsometry_apply]
  change V.matrix * rankOneMatrix ψ.amp * Matrix.conjTranspose V.matrix =
    rankOneMatrix (V.applyToPureVector ψ).amp
  have hamp : (V.applyToPureVector ψ).amp = V.matrix.mulVec ψ.amp := by
    funext z
    simp [ReferenceIsometry.applyToPureVector_amp, Matrix.mulVec, dotProduct]
  rw [hamp]
  symm
  rw [rankOneMatrix, rankOneMatrix]
  rw [Matrix.mul_vecMulVec]
  rw [Matrix.vecMulVec_mul]
  congr
  ext i
  simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose, mul_comm]

/-- `Channel.ofReferenceIsometry` respects composition. -/
theorem ofReferenceIsometry_comp (W : ReferenceIsometry b c)
    (V : ReferenceIsometry a b) :
    (Channel.ofReferenceIsometry W).comp (Channel.ofReferenceIsometry V) =
      Channel.ofReferenceIsometry (W.comp V) := by
  rw [Channel.mk.injEq]
  ext X i j
  simp [Channel.comp, Channel.ofReferenceIsometry_map,
    MatrixMap.ofReferenceIsometry_apply, ReferenceIsometry.comp,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Composition of isometries acts sequentially on pure vectors. -/
theorem applyToPureVector_comp (W : ReferenceIsometry b c)
    (V : ReferenceIsometry a b) (ψ : PureVector a) :
    (W.comp V).applyToPureVector ψ =
      W.applyToPureVector (V.applyToPureVector ψ) := by
  apply PureVector.amp_ext
  intro z
  simp only [ReferenceIsometry.applyToPureVector_amp, ReferenceIsometry.comp,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- A basis-equivalence isometry acts by pure-vector reindexing. -/
theorem applyToPureVector_ofEquiv (e : a ≃ b) (ψ : PureVector a) :
    (ReferenceIsometry.ofEquiv e).applyToPureVector ψ = ψ.reindex e := by
  apply PureVector.amp_ext
  intro y
  simp only [ReferenceIsometry.applyToPureVector_amp,
    ReferenceIsometry.ofEquiv, PureVector.reindex_amp]
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hx
    have hy : y ≠ e x := by
      intro h
      apply hx
      simp [h]
    simp [hy]
  · simp

end IsometryLemmas

/-- Two reference isometries with the same matrix are equal. -/
theorem referenceIsometry_ext {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {V W : ReferenceIsometry a b} (h : V.matrix = W.matrix) : V = W := by
  cases V
  cases W
  cases h
  rfl

/-- Product isometries compose factor by factor. -/
theorem referenceIsometry_prod_comp {a : Type u} {b : Type v} {c : Type w}
    {a' : Type x} {b' : Type u₁} {c' : Type u₂}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype a'] [DecidableEq a']
    [Fintype b'] [DecidableEq b'] [Fintype c'] [DecidableEq c']
    (W : ReferenceIsometry b c) (V : ReferenceIsometry a b)
    (W' : ReferenceIsometry b' c') (V' : ReferenceIsometry a' b') :
    (W.comp V).prod (W'.comp V') = (W.prod W').comp (V.prod V') := by
  apply referenceIsometry_ext
  exact Matrix.mul_kronecker_mul W.matrix V.matrix W'.matrix V'.matrix

/-- The identity reference isometry is idempotent under composition. -/
theorem referenceIsometry_id_comp_id {a : Type u} [Fintype a] [DecidableEq a] :
    (ReferenceIsometry.idIso a).comp (ReferenceIsometry.idIso a) =
      ReferenceIsometry.idIso a := by
  apply referenceIsometry_ext
  simp only [ReferenceIsometry.comp, ReferenceIsometry.idIso,
    ReferenceIsometry.ofInjective]
  change (1 : Matrix a a ℂ) * 1 = 1
  exact Matrix.mul_one 1

/-- Composition distributes through tensoring with an identity isometry. -/
theorem referenceIsometry_prod_comp_id_right {a : Type u} {b : Type v} {c : Type w}
    {s : Type x} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype s] [DecidableEq s]
    (W : ReferenceIsometry b c) (V : ReferenceIsometry a b) :
    (W.comp V).prod (ReferenceIsometry.idIso s) =
      (W.prod (ReferenceIsometry.idIso s)).comp
        (V.prod (ReferenceIsometry.idIso s)) := by
  have h := referenceIsometry_prod_comp W V
    (ReferenceIsometry.idIso s) (ReferenceIsometry.idIso s)
  rwa [referenceIsometry_id_comp_id] at h

/-- A permutation isometry tensored with an identity acts by reindexing. -/
theorem applyToPureVector_prod_ofEquiv_id {a : Type u} {b : Type v} {s : Type w}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype s] [DecidableEq s]
    (e : a ≃ b) (χ : PureVector (Prod a s)) :
    ((ReferenceIsometry.ofEquiv e).prod (ReferenceIsometry.idIso s)).applyToPureVector χ =
      χ.reindex (e.prodCongr (Equiv.refl s)) := by
  rw [ReferenceIsometry.applyToPureVector_prod_eq_bipartiteLocalApply]
  apply PureVector.amp_ext
  rintro ⟨b0, s0⟩
  rw [bipartiteLocalApply_amp, PureVector.reindex_amp]
  simp only [ReferenceIsometry.ofEquiv, ReferenceIsometry.idIso,
    ReferenceIsometry.ofInjective, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.refl_symm]
  rw [Finset.sum_eq_single s0]
  · simp only [id_eq, ite_eq_left, one_mul, Prod.map]
    change (∑ a', (if b0 = e a' then (1 : ℂ) else 0) * χ.amp (a', s0)) =
      χ.amp (e.symm b0, s0)
    rw [Finset.sum_eq_single (e.symm b0)]
    · simp
    · intro a' _ ha'
      have hne : b0 ≠ e a' := by
        intro h
        apply ha'
        rw [h, Equiv.symm_apply_apply]
      simp [hne]
    · simp
  · intro b' _ hb'
    simp [Ne.symm hb']
  · simp

/-- Tensoring with an identity is exactly the reference-side action on a
bipartite pure vector. -/
theorem applyToPureVector_prod_id {a : Type u} {b : Type v} {s : Type w}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype s] [DecidableEq s]
    (V : ReferenceIsometry a b) (χ : PureVector (Prod a s)) :
    (V.prod (ReferenceIsometry.idIso s)).applyToPureVector χ =
      V.applyPureVector χ := by
  rw [ReferenceIsometry.applyToPureVector_prod_eq_bipartiteLocalApply]
  apply PureVector.amp_ext
  rintro ⟨b0, s0⟩
  rw [bipartiteLocalApply_amp, ReferenceIsometry.applyPureVector_amp,
    ReferenceIsometry.applyAmp, Matrix.mulVec, dotProduct]
  simp [ReferenceIsometry.idIso, ReferenceIsometry.ofInjective]

/-- Two tensor spectators commute with the reference-side pure-vector action. -/
theorem applyToPureVector_prod_id2 {a : Type u} {b : Type v} {s : Type w} {t : Type x}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    (V : ReferenceIsometry a b) (χ : PureVector (Prod (Prod a s) t)) :
    ((V.prod (ReferenceIsometry.idIso s)).prod
      (ReferenceIsometry.idIso t)).applyToPureVector χ =
      (V.applyPureVector (χ.reindex (Equiv.prodAssoc a s t))).reindex
        (Equiv.prodAssoc b s t).symm := by
  apply PureVector.amp_ext
  rintro ⟨⟨b0, s0⟩, t0⟩
  simp [ReferenceIsometry.applyToPureVector_amp, ReferenceIsometry.prod,
    ReferenceIsometry.idIso, ReferenceIsometry.ofInjective, Matrix.kronecker,
    Matrix.kroneckerMap, Fintype.sum_prod_type,
    ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp,
    Matrix.mulVec, dotProduct, PureVector.reindex_amp]

/-- Three tensor spectators commute with the reference-side pure-vector action. -/
theorem applyToPureVector_prod_id3 {a : Type u} {b : Type v} {s : Type w}
    {t : Type x} {q : Type y}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    [Fintype q] [DecidableEq q]
    (V : ReferenceIsometry a b) (χ : PureVector (Prod (Prod (Prod a s) t) q)) :
    (((V.prod (ReferenceIsometry.idIso s)).prod (ReferenceIsometry.idIso t)).prod
      (ReferenceIsometry.idIso q)).applyToPureVector χ =
      (V.applyPureVector (χ.reindex
        ((Equiv.prodAssoc (Prod a s) t q).trans
          (Equiv.prodAssoc a s (Prod t q))))).reindex
        ((Equiv.prodAssoc b s (Prod t q)).symm.trans
          (Equiv.prodAssoc (Prod b s) t q).symm) := by
  apply PureVector.amp_ext
  rintro ⟨⟨⟨b0, s0⟩, t0⟩, q0⟩
  simp [ReferenceIsometry.applyToPureVector_amp, ReferenceIsometry.prod,
    ReferenceIsometry.idIso, ReferenceIsometry.ofInjective, Matrix.kronecker,
    Matrix.kroneckerMap, Fintype.sum_prod_type,
    ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp,
    Matrix.mulVec, dotProduct, PureVector.reindex_amp]

/-- A basis permutation on the reference side is pure-vector reindexing. -/
theorem ofEquiv_applyPureVector {a : Type u} {b : Type v} {s : Type w}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype s] [DecidableEq s]
    (e : a ≃ b) (χ : PureVector (Prod a s)) :
    (ReferenceIsometry.ofEquiv e).applyPureVector χ =
      χ.reindex (e.prodCongr (Equiv.refl s)) := by
  simpa only [applyToPureVector_prod_id] using
    (applyToPureVector_prod_ofEquiv_id e χ)

/-! ## The actual local circuit as one pre-decode isometry -/

section LocalCircuit

variable {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
  {ι : Type u₇} {a : Type u₁} {ap : Type u₂} {r : Type u₃}
  {ga : Type u₈} {msg : Type u₅} {gb : Type u₉}
  [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
  [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
  [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a]
  [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
  [Fintype ga] [DecidableEq ga] [Fintype msg] [DecidableEq msg]
  [Fintype gb] [DecidableEq gb]

set_option synthInstance.maxSize 512 in
/-- Alice's isometry with Bob's catalyst and the reference retained. -/
def aliceFullIsometry
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι)) :
    ReferenceIsometry
      (Prod (Prod (Prod (Prod a ap) ea) eb) r)
      (Prod (Prod (Prod (Prod a (Prod msg ι)) (Prod ga ea)) eb) r) :=
  ((aliceOperationIsometry K F).prod (ReferenceIsometry.idIso eb)).prod
    (ReferenceIsometry.idIso r)

/-- Bob's extraction/branch/phase map, before decoding, in its actual input
layout. -/
def bobPreDecodeBaseIsometry
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) :
    ReferenceIsometry (Prod (Prod msg ι) eb)
      (Prod (Prod (Prod ap gb) ι) eb) :=
  (ReferenceIsometry.ofEquiv (bobDecodeWireEquiv ap gb eb ι)).comp
    (bobControlledIsometry K)

set_option synthInstance.maxSize 512 in
/-- Bob's pre-decode isometry with Alice's kept/garbage registers and the
reference retained. -/
def bobPreDecodeFullIsometry
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) :
    ReferenceIsometry
      (Prod (Prod (Prod (Prod msg ι) eb) (Prod a (Prod ga ea))) r)
      (Prod (Prod (Prod (Prod (Prod ap gb) ι) eb)
        (Prod a (Prod ga ea))) r) :=
  ((bobPreDecodeBaseIsometry K).prod
    (ReferenceIsometry.idIso (Prod a (Prod ga ea)))).prod
      (ReferenceIsometry.idIso r)

set_option synthInstance.maxSize 512 in
/-- The wire regrouping between Alice and Bob, with the reference retained. -/
def bobInputFullIsometry
    (_K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) :
    ReferenceIsometry
      (Prod (Prod (Prod (Prod a (Prod msg ι)) (Prod ga ea)) eb) r)
      (Prod (Prod (Prod (Prod msg ι) eb) (Prod a (Prod ga ea))) r) :=
  (ReferenceIsometry.ofEquiv
    (stateSplittingBobRegroupEquiv a (Prod msg ι) (Prod ga ea) eb)).prod
      (ReferenceIsometry.idIso r)

/-- Move the actual pre-decode layout to the coherent protocol's flag layout. -/
def preDecodeFlagEquiv (a : Type u₁) (ga : Type u₈) (ap : Type u₂)
    (gb : Type u₉) (ι : Type u₇) (eb : Type v) (ea : Type u) (r : Type u₃) :
    Prod (Prod (Prod (Prod (Prod ap gb) ι) eb)
      (Prod a (Prod ga ea))) r ≃
    Prod (Prod (Prod ap gb) ι)
      (Prod (Prod (Prod a ga) r) (Prod ea eb)) where
  toFun z := (z.1.1.1, (((z.1.2.1, z.1.2.2.1), z.2),
    (z.1.2.2.2, z.1.1.2)))
  invFun z := (((z.1, z.2.2.2), (z.2.1.1.1, (z.2.1.1.2, z.2.2.1))), z.2.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 512 in
/-- The actual local circuit, including explicit source flagging, Alice's and
Bob's split extraction/branch maps, Bob's scalar phase, and the final wire
relabeling into the coherent decoder's input layout. -/
def localFlaggedCircuitIsometry
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι)) :
    ReferenceIsometry
      (Prod (Prod (Prod (Prod a ap) ea) eb) r)
      (Prod (Prod (Prod ap gb) ι)
        (Prod (Prod (Prod a ga) r) (Prod ea eb))) :=
  (ReferenceIsometry.ofEquiv
    (preDecodeFlagEquiv a ga ap gb ι eb ea r)).comp
      ((bobPreDecodeFullIsometry K).comp
        ((bobInputFullIsometry K).comp (aliceFullIsometry K F)))

/-- The normalized pure input before any source weight is applied. -/
def normalizedInputVector
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (ψ : PureVector (Prod (Prod a ap) r)) :
    PureVector (Prod (Prod (Prod (Prod a ap) ea) eb) r) :=
  (ψ.prod K.protocol.resource.state).reindex
    (stateSplittingAttachReferenceEquiv a ap ea eb r)

/-- The state of `normalizedInputVector` is exactly the packaged normalized
input state. -/
theorem normalizedInputVector_state
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (ψ : PureVector (Prod (Prod a ap) r)) :
    (normalizedInputVector K ψ).state = normalizedInputState K ψ := by
  rw [normalizedInputVector, PureVector.reindex_state, PureVector.prod_state,
    normalizedInputState]
  rfl

/-- The actual pure vector presented to the coherent decoder. -/
def localFlaggedCircuitVector
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) :
    PureVector (Prod (Prod (Prod ap gb) ι)
      (Prod (Prod (Prod a ga) r) (Prod ea eb))) :=
  (localFlaggedCircuitIsometry K F).applyToPureVector (normalizedInputVector K ψ)

set_option synthInstance.maxSize 512 in
/-- Alice's post-flagging operation, with Bob's catalyst and the reference
retained. -/
def alicePostFlaggingFullIsometry
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) :
    ReferenceIsometry
      (Prod (Prod (Prod (Prod (Prod a ap) ea) ι) eb) r)
      (Prod (Prod (Prod (Prod a (Prod msg ι)) (Prod ga ea)) eb) r) :=
  (((ReferenceIsometry.ofEquiv (aliceWireOutputEquiv a msg ga ea ι)).comp
    (ReferenceIsometry.controlled (aliceBranchOperation K))).prod
      (ReferenceIsometry.idIso eb)).prod (ReferenceIsometry.idIso r)

/-- Regroup the flagged source/resource input into the coherent protocol's
initial flagged-vector layout. -/
def sourcePrepEquiv (a : Type u₁) (ap : Type u₂) (ea : Type u)
    (eb : Type v) (r : Type u₃) (ι : Type u₇) :
    Prod (Prod (Prod (Prod (Prod a ap) ea) ι) eb) r ≃
      Prod (Prod (Prod ea eb) (Prod (Prod a ap) r)) ι where
  toFun z := (((z.1.1.1.2, z.1.2), ((z.1.1.1.1, z.2))), z.1.1.2)
  invFun z := (((((z.1.2.1.1, z.1.2.1.2), z.1.1.1), z.2), z.1.1.2), z.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 512 in
/-- Source flagging with Bob's catalyst and the reference retained. -/
def sourceFlaggingFullIsometry
    (_K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι)) :
    ReferenceIsometry
      (Prod (Prod (Prod (Prod a ap) ea) eb) r)
      (Prod (Prod (Prod (Prod (Prod a ap) ea) ι) eb) r) :=
  ((aliceSourceFlagging a ap ea ι F).prod (ReferenceIsometry.idIso eb)).prod
    (ReferenceIsometry.idIso r)

/-- The explicitly flagged source and resource in the coherent protocol's
initial layout. -/
def sourcePrepVector
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) :
    PureVector (Prod (Prod (Prod ea eb) (Prod (Prod a ap) r)) ι) :=
  ((sourceFlaggingFullIsometry K F).applyToPureVector
    (normalizedInputVector K ψ)).reindex (sourcePrepEquiv a ap ea eb r ι)

/-- Source preparation is exactly the prepared initial vector; no output or
success hypothesis is involved. -/
theorem sourcePrepVector_eq_preparedInitial
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) :
    sourcePrepVector K F ψ = preparedInitialFlaggedVector K F ψ := by
  rw [sourcePrepVector, sourceFlaggingFullIsometry, aliceSourceFlagging]
  simp only [referenceIsometry_prod_comp_id_right]
  simp only [applyToPureVector_comp]
  simp only [applyToPureVector_prod_id3]
  simp only [applyToPureVector_prod_id2, ofEquiv_applyPureVector]
  apply PureVector.amp_ext
  rintro ⟨⟨⟨ea0, eb0⟩, ⟨⟨a0, ap0⟩, r0⟩⟩, i⟩
  simp [normalizedInputVector, preparedInitialFlaggedVector, preparedFlaggedSource,
    ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp,
    Matrix.mulVec, dotProduct, PureVector.reindex_amp, PureVector.prod_amp,
    sourcePrepEquiv, stateSplittingAttachReferenceEquiv, aliceSourceFlagInputEquiv,
    aliceSourceFlagOutputEquiv, sourceAssociatedEquiv, sourceFlagLayoutEquiv]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Exact source preparation turns the source-prep vector into the coherent
protocol's initial vector. -/
theorem sourcePrepVector_eq_initial
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r))
    (hF : SourceFlaggingSpec K F ψ) :
    sourcePrepVector K F ψ = K.protocol.initialFlaggedVector := by
  rw [sourcePrepVector_eq_preparedInitial]
  exact preparedInitialFlaggedVector_eq K F ψ hF

set_option synthInstance.maxSize 512 in
/-- The remainder of the actual split circuit, starting from the coherent
protocol's initial flagged layout. -/
def localBranchCircuitIsometry
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) :
    ReferenceIsometry
      (Prod (Prod (Prod ea eb) (Prod (Prod a ap) r)) ι)
      (Prod (Prod (Prod ap gb) ι)
        (Prod (Prod (Prod a ga) r) (Prod ea eb))) :=
  (ReferenceIsometry.ofEquiv
    (preDecodeFlagEquiv a ga ap gb ι eb ea r)).comp
      ((bobPreDecodeFullIsometry K).comp
        ((bobInputFullIsometry K).comp
          ((alicePostFlaggingFullIsometry K).comp
            (ReferenceIsometry.ofEquiv (sourcePrepEquiv a ap ea eb r ι).symm))))

set_option synthInstance.maxSize 512 in
/-- The coherent protocol's circuit, including its separate final scalar-phase
layer and the relabeling into decoder input layout. -/
def globalCoherentCircuitIsometry
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) :
    ReferenceIsometry
      (Prod (Prod (Prod ea eb) (Prod (Prod a ap) r)) ι)
      (Prod (Prod (Prod ap gb) ι)
        (Prod (Prod (Prod a ga) r) (Prod ea eb))) :=
  (ReferenceIsometry.ofEquiv
    (coherentFlagLayoutEquiv ea eb r (Prod a ga) (Prod ap gb) ι)).comp
      (K.protocol.phaseCorrection.comp
        (K.protocol.controlledBranchCircuit.comp K.protocol.controlledExtraction))

set_option synthInstance.maxSize 512 in
/-- The global isometry of the coherent protocol computes exactly the
phase-corrected flagged vector in decoder input layout. -/
theorem globalCoherentCircuitIsometry_apply
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) :
    (globalCoherentCircuitIsometry K).applyToPureVector
        K.protocol.initialFlaggedVector =
      K.protocol.phaseCorrectedFullFlaggedVector.reindex
        (coherentFlagLayoutEquiv ea eb r (Prod a ga) (Prod ap gb) ι) := by
  rw [globalCoherentCircuitIsometry, applyToPureVector_comp,
    applyToPureVector_comp, applyToPureVector_comp, applyToPureVector_ofEquiv]
  rfl

/-! ## Split branch circuit and coherent flagged superposition -/

/-- Put a shared branch flag beside the controlled system while retaining an
arbitrary spectator. -/
def flagControlledEquiv (a : Type u) (s : Type v) (ι : Type w) :
    Prod (Prod a s) ι ≃ Prod (Prod a ι) s where
  toFun z := ((z.1.1, z.2), z.1.2)
  invFun z := ((z.1.1, z.2), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- A controlled isometry acts branchwise on a flagged superposition, including
all spectator wires. -/
theorem controlled_applyPureVector_flagged_reindex
    {a : Type u} {b : Type v} {s : Type w} {ι : Type z}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype s] [DecidableEq s] [Fintype ι] [DecidableEq ι]
    (V : ι → ReferenceIsometry a b)
    (p : ι → ℝ) (Υ : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = Υ) (hΥ : 0 < Υ)
    (χ : ι → PureVector (Prod a s)) :
    (ReferenceIsometry.controlled V).applyPureVector
        ((PureVector.flaggedSuperposition p Υ hp hsum hΥ χ).reindex
          (flagControlledEquiv a s ι)) =
      (PureVector.flaggedSuperposition p Υ hp hsum hΥ
        (fun i => (V i).applyPureVector (χ i))).reindex
          (flagControlledEquiv b s ι) := by
  apply PureVector.amp_ext
  rintro ⟨⟨b0, j⟩, s0⟩
  simp [ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp,
    Matrix.mulVec, dotProduct, ReferenceIsometry.controlled,
    PureVector.reindex_amp, PureVector.flaggedSuperposition_amp,
    flagControlledEquiv, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Composition acts sequentially on pure vectors with a spectator. -/
theorem applyPureVector_comp
    {a : Type u} {b : Type v} {c : Type w} {s : Type z}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype s] [DecidableEq s]
    (W : ReferenceIsometry b c) (V : ReferenceIsometry a b)
    (χ : PureVector (Prod a s)) :
    (W.comp V).applyPureVector χ = W.applyPureVector (V.applyPureVector χ) := by
  apply PureVector.amp_ext
  rintro ⟨c0, s0⟩
  simp only [ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp,
    ReferenceIsometry.comp, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- A scalar phase acts by scalar multiplication with spectators retained. -/
theorem phaseScale_applyPureVector_amp
    {a : Type u} {b : Type v} {s : Type w}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype s] [DecidableEq s]
    (c₀ : ℂ) (hc₀ : c₀ * star c₀ = 1) (V : ReferenceIsometry a b)
    (χ : PureVector (Prod a s)) (z : Prod b s) :
    ((ReferenceIsometry.phaseScale c₀ hc₀ V).applyPureVector χ).amp z =
      c₀ * (V.applyPureVector χ).amp z := by
  simp only [ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp,
    ReferenceIsometry.phaseScale, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Input wire order for one split Alice branch. -/
def aliceBranchInputEquiv (ea : Type u) (eb : Type v) (a : Type u₁)
    (ap : Type u₂) (r : Type u₃) :
    Prod (Prod ea eb) (Prod (Prod a ap) r) ≃
      Prod (Prod (Prod a ap) ea) (Prod eb r) where
  toFun z := ((z.2.1, z.1.1), (z.1.2, z.2.2))
  invFun z := ((z.1.2, z.2.1), (z.1.1, z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Wire transport between one split Alice branch and Bob's branch. -/
def aliceToBobBranchEquiv (a : Type u₁) (msg : Type u₅) (ga : Type u₈)
    (ea : Type u) (eb : Type v) (r : Type u₃) :
    Prod (Prod (Prod a msg) (Prod ga ea)) (Prod eb r) ≃
      Prod (Prod eb msg) (Prod (Prod a (Prod ga ea)) r) where
  toFun z := ((z.2.1, z.1.1.2), ((z.1.1.1, z.1.2), z.2.2))
  invFun z := (((z.2.1.1, z.1.2), z.2.1.2), (z.1.1, z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decoder-layout wire order for one split branch output. -/
def splitBranchOutputEquiv (ap : Type u₂) (gb : Type u₉) (eb : Type v)
    (a : Type u₁) (ga : Type u₈) (ea : Type u) (r : Type u₃) :
    Prod (Prod (Prod ap gb) eb) (Prod (Prod a (Prod ga ea)) r) ≃
      Prod (Prod ap gb) (Prod (Prod (Prod a ga) r) (Prod ea eb)) where
  toFun z := (z.1.1, (((z.2.1.1, z.2.1.2.1), z.2.2),
    (z.2.1.2.2, z.1.2)))
  invFun z := ((z.1, z.2.2.2),
    ((z.2.1.1.1, (z.2.1.1.2, z.2.2.1)), z.2.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Move the first summation index past three subsequent indices. -/
theorem sum_move_first_to_fourth
    {a : Type u} {b : Type v} {c : Type w} {d : Type z} {M : Type u₁}
    [Fintype a] [Fintype b] [Fintype c] [Fintype d] [AddCommMonoid M]
    (f : a → b → c → d → M) :
    (∑ x, ∑ y, ∑ z, ∑ w, f x y z w) =
      ∑ y, ∑ z, ∑ w, ∑ x, f x y z w := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_comm]

/-- Each split Alice/Bob branch, including Bob's scalar phase, is exactly the
coherent protocol's phase-aligned branch output in decoder layout. -/
theorem splitBranchOutput_eq_phaseAlign
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) (i : ι) :
    ((bobBranchOperation K i).applyPureVector
      (((aliceBranchOperation K i).applyPureVector
        ((K.protocol.resource.state.prod (K.protocol.sourceBranch i)).reindex
          (aliceBranchInputEquiv ea eb a ap r))).reindex
        (aliceToBobBranchEquiv a msg ga ea eb r))).reindex
      (splitBranchOutputEquiv ap gb eb a ga ea r) =
    (PureVector.phaseAlign (K.protocol.actualBranchOutput i)
      (K.protocol.targetBranchOutput i)).reindex
        (coherentBranchLayoutEquiv ea eb r (Prod a ga) (Prod ap gb)) := by
  simp only [bobBranchOperation, aliceBranchOperation, applyPureVector_comp,
    ofEquiv_applyPureVector]
  apply PureVector.amp_ext
  intro z
  simp only [PureVector.reindex_amp, PureVector.phaseAlign_amp]
  have hphase : PureVector.overlapPhase
      ((K.protocol.actualBranchOutput i).overlap (K.protocol.targetBranchOutput i)) =
      K.protocol.branchPhase i := rfl
  rw [hphase]
  rw [CoherentEmbezzlingProtocol.actualBranchOutput, embezzlingBranchOutput,
    embezzlingBranchCircuitIsometry]
  simp only [applyToPureVector_comp, applyToPureVector_ofEquiv]
  simp [ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp,
    ReferenceIsometry.applyToPureVector_amp, ReferenceIsometry.prod,
    ReferenceIsometry.idIso, ReferenceIsometry.ofInjective,
    Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap,
    Fintype.sum_prod_type, PureVector.reindex_amp, PureVector.prod_amp,
    aliceBranchInputEquiv, aliceToBobBranchEquiv, splitBranchOutputEquiv,
    coherentBranchLayoutEquiv, aliceExtractionRegroupEquiv,
    aliceLocalOutputEquiv, bobExtractionRegroupEquiv,
    embezzlingBranchInputEquiv, embezzlingBranchMessageEquiv,
    embezzlingBranchOutputEquiv, EmbezzlingResource.paddedExtractionOutput,
    ReferenceIsometry.phaseScale, bipartiteLocalApply_amp]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro cb _
  apply Finset.sum_congr rfl
  intro m _
  conv_lhs => rw [sum_move_first_to_fourth]
  apply Finset.sum_congr rfl
  intro ca _
  apply Finset.sum_congr rfl
  intro a0 _
  apply Finset.sum_congr rfl
  intro ap0 _
  apply Finset.sum_congr rfl
  intro cb0 _
  apply Finset.sum_congr rfl
  intro ea0 _
  ring

/-- Alice's output in one coherent branch. -/
noncomputable def aliceCoherentBranchOutput
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) (i : ι) :=
  (aliceBranchOperation K i).applyPureVector
    ((K.protocol.resource.state.prod (K.protocol.sourceBranch i)).reindex
      (aliceBranchInputEquiv ea eb a ap r))

/-- Bob's output in one coherent branch before final wire transport. -/
noncomputable def bobCoherentBranchOutput
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) (i : ι) :=
  (bobBranchOperation K i).applyPureVector
    ((aliceCoherentBranchOutput K i).reindex
      (aliceToBobBranchEquiv a msg ga ea eb r))

/-- Controlled Alice input layout with all spectators. -/
def aliceControlledInputEquiv (ea : Type u) (eb : Type v) (a : Type u₁)
    (ap : Type u₂) (r : Type u₃) (ι : Type u₇) :
    Prod (Prod (Prod ea eb) (Prod (Prod a ap) r)) ι ≃
      Prod (Prod (Prod (Prod a ap) ea) ι) (Prod eb r) :=
  (sourcePrepEquiv a ap ea eb r ι).symm.trans
    (Equiv.prodAssoc (Prod (Prod (Prod a ap) ea) ι) eb r)

/-- Controlled wire transport from Alice to Bob with all spectators. -/
def aliceToBobControlledEquiv (a : Type u₁) (msg : Type u₅) (ga : Type u₈)
    (ea : Type u) (eb : Type v) (r : Type u₃) (ι : Type u₇) :
    Prod (Prod (Prod (Prod a msg) (Prod ga ea)) ι) (Prod eb r) ≃
      Prod (Prod (Prod eb msg) ι) (Prod (Prod a (Prod ga ea)) r) :=
  ((((((((aliceWireOutputEquiv a msg ga ea ι).prodCongr
      (Equiv.refl (Prod eb r))).trans
      (Equiv.prodAssoc (Prod (Prod a (Prod msg ι)) (Prod ga ea)) eb r).symm).trans
      ((stateSplittingBobRegroupEquiv a (Prod msg ι) (Prod ga ea) eb).prodCongr
        (Equiv.refl r))).trans
      (Equiv.prodAssoc (Prod (Prod msg ι) eb) (Prod a (Prod ga ea)) r)).trans
      ((bobWireInputEquiv msg ι eb).prodCongr
        (Equiv.refl (Prod (Prod a (Prod ga ea)) r)))).trans
      (Equiv.prodAssoc (Prod (Prod eb msg) ι) (Prod a (Prod ga ea)) r).symm).trans
      (Equiv.prodAssoc (Prod (Prod eb msg) ι) (Prod a (Prod ga ea)) r))

/-- Controlled Bob output transport into the coherent decoder layout. -/
def bobToDecoderControlledEquiv (ap : Type u₂) (gb : Type u₉) (eb : Type v)
    (a : Type u₁) (ga : Type u₈) (ea : Type u) (r : Type u₃) (ι : Type u₇) :
    Prod (Prod (Prod (Prod ap gb) eb) ι) (Prod (Prod a (Prod ga ea)) r) ≃
      Prod (Prod (Prod ap gb) ι)
        (Prod (Prod (Prod a ga) r) (Prod ea eb)) :=
  (((bobDecodeWireEquiv ap gb eb ι).prodCongr
      (Equiv.refl (Prod (Prod a (Prod ga ea)) r))).trans
    (Equiv.prodAssoc (Prod (Prod (Prod ap gb) ι) eb)
      (Prod a (Prod ga ea)) r).symm).trans
    (preDecodeFlagEquiv a ga ap gb ι eb ea r)

set_option synthInstance.maxSize 512 in
/-- The actual split branch circuit computes the complete phase-corrected
flagged vector of the coherent protocol in decoder layout. -/
theorem localBranchCircuitIsometry_apply
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) :
    (localBranchCircuitIsometry K).applyToPureVector
        K.protocol.initialFlaggedVector =
      K.protocol.phaseCorrectedFullFlaggedVector.reindex
        (coherentFlagLayoutEquiv ea eb r (Prod a ga) (Prod ap gb) ι) := by
  rw [localBranchCircuitIsometry]
  simp only [applyToPureVector_comp, applyToPureVector_ofEquiv]
  unfold alicePostFlaggingFullIsometry bobPreDecodeFullIsometry
    bobInputFullIsometry bobPreDecodeBaseIsometry bobControlledIsometry
  simp only [referenceIsometry_prod_comp_id_right]
  simp only [applyToPureVector_comp]
  simp only [applyToPureVector_prod_id2, ofEquiv_applyPureVector,
    applyToPureVector_prod_ofEquiv_id]
  simp only [PureVector.reindex_trans, Equiv.symm_trans_self,
    PureVector.reindex_refl]
  change ((ReferenceIsometry.controlled (bobBranchOperation K)).applyPureVector
    (((ReferenceIsometry.controlled (aliceBranchOperation K)).applyPureVector
      (K.protocol.initialFlaggedVector.reindex
        (aliceControlledInputEquiv ea eb a ap r ι))).reindex
      (aliceToBobControlledEquiv a msg ga ea eb r ι))).reindex
      (bobToDecoderControlledEquiv ap gb eb a ga ea r ι) = _
  have hAlice :
      K.protocol.initialFlaggedVector.reindex
          (aliceControlledInputEquiv ea eb a ap r ι) =
        (PureVector.flaggedSuperposition K.protocol.weights
          K.protocol.weightNormalizer K.protocol.weights_nonneg K.protocol.weights_sum
          K.protocol.weightNormalizer_pos (fun i =>
            (K.protocol.resource.state.prod (K.protocol.sourceBranch i)).reindex
              (aliceBranchInputEquiv ea eb a ap r))).reindex
          (flagControlledEquiv (Prod (Prod a ap) ea) (Prod eb r) ι) := by
    apply PureVector.amp_ext
    rintro ⟨⟨⟨⟨a0, ap0⟩, ea0⟩, j⟩, eb0, r0⟩
    simp [CoherentEmbezzlingProtocol.initialFlaggedVector,
      aliceControlledInputEquiv, aliceBranchInputEquiv, flagControlledEquiv,
      sourcePrepEquiv, PureVector.reindex_amp, PureVector.flaggedSuperposition_amp,
      PureVector.prod_amp]
  rw [hAlice, controlled_applyPureVector_flagged_reindex]
  have hAliceFun :
      (fun i => (aliceBranchOperation K i).applyPureVector
        ((K.protocol.resource.state.prod (K.protocol.sourceBranch i)).reindex
          (aliceBranchInputEquiv ea eb a ap r))) = aliceCoherentBranchOutput K := rfl
  rw [hAliceFun]
  have hBob :
      ((PureVector.flaggedSuperposition K.protocol.weights
          K.protocol.weightNormalizer K.protocol.weights_nonneg K.protocol.weights_sum
          K.protocol.weightNormalizer_pos (aliceCoherentBranchOutput K)).reindex
        (flagControlledEquiv (Prod (Prod a msg) (Prod ga ea)) (Prod eb r) ι)).reindex
          (aliceToBobControlledEquiv a msg ga ea eb r ι) =
        (PureVector.flaggedSuperposition K.protocol.weights
          K.protocol.weightNormalizer K.protocol.weights_nonneg K.protocol.weights_sum
          K.protocol.weightNormalizer_pos (fun i =>
            (aliceCoherentBranchOutput K i).reindex
              (aliceToBobBranchEquiv a msg ga ea eb r))).reindex
          (flagControlledEquiv (Prod eb msg) (Prod (Prod a (Prod ga ea)) r) ι) := by
    apply PureVector.amp_ext
    rintro ⟨⟨⟨eb0, m0⟩, j⟩, ⟨⟨a0, ga0, ea0⟩, r0⟩⟩
    simp [aliceToBobControlledEquiv, aliceToBobBranchEquiv, flagControlledEquiv,
      aliceWireOutputEquiv, stateSplittingBobRegroupEquiv, bobWireInputEquiv,
      PureVector.reindex_amp, PureVector.flaggedSuperposition_amp]
  rw [hBob, controlled_applyPureVector_flagged_reindex]
  have hBobFun :
      (fun i => (bobBranchOperation K i).applyPureVector
        ((aliceCoherentBranchOutput K i).reindex
          (aliceToBobBranchEquiv a msg ga ea eb r))) = bobCoherentBranchOutput K := rfl
  rw [hBobFun]
  have hFinal :
      ((PureVector.flaggedSuperposition K.protocol.weights
          K.protocol.weightNormalizer K.protocol.weights_nonneg K.protocol.weights_sum
          K.protocol.weightNormalizer_pos (bobCoherentBranchOutput K)).reindex
        (flagControlledEquiv (Prod (Prod ap gb) eb)
          (Prod (Prod a (Prod ga ea)) r) ι)).reindex
          (bobToDecoderControlledEquiv ap gb eb a ga ea r ι) =
        (PureVector.flaggedSuperposition K.protocol.weights
          K.protocol.weightNormalizer K.protocol.weights_nonneg K.protocol.weights_sum
          K.protocol.weightNormalizer_pos (fun i =>
            (bobCoherentBranchOutput K i).reindex
              (splitBranchOutputEquiv ap gb eb a ga ea r))).reindex
          (flagControlledEquiv (Prod ap gb)
            (Prod (Prod (Prod a ga) r) (Prod ea eb)) ι) := by
    apply PureVector.amp_ext
    rintro ⟨⟨⟨ap0, gb0⟩, j⟩, ⟨⟨⟨a0, ga0⟩, r0⟩, ea0, eb0⟩⟩
    simp [bobToDecoderControlledEquiv, splitBranchOutputEquiv, flagControlledEquiv,
      bobDecodeWireEquiv, preDecodeFlagEquiv, PureVector.reindex_amp,
      PureVector.flaggedSuperposition_amp]
  rw [hFinal]
  rw [K.protocol.phaseCorrectedFullFlaggedVector_eq_flaggedSuperposition]
  have hTarget :
      (PureVector.flaggedSuperposition K.protocol.weights
          K.protocol.weightNormalizer K.protocol.weights_nonneg K.protocol.weights_sum
          K.protocol.weightNormalizer_pos (fun i =>
            PureVector.phaseAlign (K.protocol.actualBranchOutput i)
              (K.protocol.targetBranchOutput i))).reindex
          (coherentFlagLayoutEquiv ea eb r (Prod a ga) (Prod ap gb) ι) =
        (PureVector.flaggedSuperposition K.protocol.weights
          K.protocol.weightNormalizer K.protocol.weights_nonneg K.protocol.weights_sum
          K.protocol.weightNormalizer_pos (fun i =>
            (PureVector.phaseAlign (K.protocol.actualBranchOutput i)
              (K.protocol.targetBranchOutput i)).reindex
                (coherentBranchLayoutEquiv ea eb r (Prod a ga) (Prod ap gb)))).reindex
          (flagControlledEquiv (Prod ap gb)
            (Prod (Prod (Prod a ga) r) (Prod ea eb)) ι) := by
    apply PureVector.amp_ext
    rintro ⟨⟨⟨ap0, gb0⟩, j⟩, ⟨⟨⟨a0, ga0⟩, r0⟩, ea0, eb0⟩⟩
    simp [coherentFlagLayoutEquiv, coherentBranchLayoutEquiv, flagControlledEquiv,
      PureVector.reindex_amp, PureVector.flaggedSuperposition_amp]
  rw [hTarget]
  apply PureVector.amp_ext
  intro z
  simp only [PureVector.reindex_amp, PureVector.flaggedSuperposition_amp]
  congr 1
  exact congrArg
    (fun v : PureVector (Prod (Prod ap gb)
      (Prod (Prod (Prod a ga) r) (Prod ea eb))) =>
        v.amp ((flagControlledEquiv (Prod ap gb)
          (Prod (Prod (Prod a ga) r) (Prod ea eb)) ι).symm z).1)
    (splitBranchOutput_eq_phaseAlign K
      ((flagControlledEquiv (Prod ap gb)
        (Prod (Prod (Prod a ga) r) (Prod ea eb)) ι).symm z).2)

set_option synthInstance.maxSize 512 in
/-- The complete actual circuit factors into explicit source preparation
followed by the split Alice/Bob branch circuit. -/
theorem localFlaggedCircuitVector_eq_branch_sourcePrep
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) :
    localFlaggedCircuitVector K F ψ =
      (localBranchCircuitIsometry K).applyToPureVector (sourcePrepVector K F ψ) := by
  rw [localFlaggedCircuitVector, localFlaggedCircuitIsometry,
    localBranchCircuitIsometry, sourcePrepVector]
  simp only [applyToPureVector_comp, applyToPureVector_ofEquiv]
  unfold aliceFullIsometry aliceOperationIsometry alicePostFlaggingFullIsometry
    sourceFlaggingFullIsometry
  simp only [referenceIsometry_prod_comp_id_right]
  simp only [applyToPureVector_comp]
  simp only [PureVector.reindex_trans, Equiv.self_trans_symm,
    PureVector.reindex_refl]

set_option synthInstance.maxSize 512 in
/-- Under exact source flagging, the actual split circuit presents precisely
the coherent protocol's phase-corrected vector to the coherent decoder. -/
theorem localFlaggedCircuitVector_eq_phaseCorrected
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r))
    (hF : SourceFlaggingSpec K F ψ) :
    localFlaggedCircuitVector K F ψ =
      K.protocol.phaseCorrectedFullFlaggedVector.reindex
        (coherentFlagLayoutEquiv ea eb r (Prod a ga) (Prod ap gb) ι) := by
  rw [localFlaggedCircuitVector_eq_branch_sourcePrep,
    sourcePrepVector_eq_initial K F ψ hF, localBranchCircuitIsometry_apply]

end LocalCircuit

/-! ## Decoder transport and actual Core output -/

/-- Reindex the decoded coherent layout so all actual Alice/Bob garbage can be
traced in one left factor. -/
def actualDecodeToGarbageEquiv (a : Type u₁) (ga : Type u₈) (ap : Type u₂)
    (gb : Type u₉) (r : Type u₃) (ea : Type u) (eb : Type v) :
    Prod (Prod ap gb) (Prod (Prod (Prod a ga) r) (Prod ea eb)) ≃
      Prod (Prod (Prod gb eb) (Prod ga ea)) (Prod (Prod a ap) r) where
  toFun z := (((z.1.2, z.2.2.2), (z.2.1.1.2, z.2.2.1)),
    ((z.2.1.1.1, z.1.1), z.2.1.2))
  invFun z := ((z.2.1.2, z.1.1.1),
    (((z.2.1.1, z.1.2.1), z.2.2), (z.1.2.2, z.1.1.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The actual post-decode tail: one wire reindex followed by tracing the
combined Bob and Alice garbage. -/
def actualPostDecodeChannel (a : Type u₁) (ga : Type u₈) (ap : Type u₂)
    (gb : Type u₉) (r : Type u₃) (ea : Type u) (eb : Type v)
    [Fintype a] [DecidableEq a] [Fintype ga] [DecidableEq ga]
    [Fintype ap] [DecidableEq ap] [Fintype gb] [DecidableEq gb]
    [Fintype r] [DecidableEq r] [Fintype ea] [DecidableEq ea]
    [Fintype eb] [DecidableEq eb] :
    Channel (Prod (Prod ap gb)
      (Prod (Prod (Prod a ga) r) (Prod ea eb))) (Prod (Prod a ap) r) :=
  (Channel.traceOutLeft (Prod (Prod gb eb) (Prod ga ea))
    (Prod (Prod a ap) r)).comp
    (Channel.reindex (actualDecodeToGarbageEquiv a ga ap gb r ea eb))

/-- Tensoring a channel with identity commutes with reindexing the spectator. -/
theorem applyState_prod_id_reindex_spectator
    {a : Type u₁} {b : Type u₂} {r : Type u₃} {s : Type u₄}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    (N : Channel a b) (e : r ≃ s) (ρ : State (Prod a r)) :
    (N.prod (Channel.idChannel s)).applyState
        (ρ.reindex ((Equiv.refl a).prodCongr e)) =
      (((N.prod (Channel.idChannel r)).applyState ρ).reindex
        ((Equiv.refl b).prodCongr e)) := by
  apply State.ext
  ext x y
  rcases x with ⟨xb, xs⟩
  rcases y with ⟨yb, ys⟩
  change
    MatrixMap.kron N.map (Channel.idChannel s).map
        (ρ.reindex ((Equiv.refl a).prodCongr e)).matrix (xb, xs) (yb, ys) =
      MatrixMap.kron N.map (Channel.idChannel r).map ρ.matrix
        (xb, e.symm xs) (yb, e.symm ys)
  rw [MatrixMap.kron_idChannel_apply_slice,
    MatrixMap.kron_idChannel_apply_slice]
  congr 1

/-- Reassociate two successive identity spectators around an arbitrary
channel. -/
theorem applyState_prod_id_assoc
    {a : Type u₁} {b : Type u₂} {s : Type u₃} {t : Type u₄}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    (N : Channel a b) (ρ : State (Prod (Prod a s) t)) :
    (N.prod (Channel.idChannel (Prod s t))).applyState
        (ρ.reindex (Equiv.prodAssoc a s t)) =
      (((N.prod (Channel.idChannel s)).prod (Channel.idChannel t)).applyState ρ).reindex
        (Equiv.prodAssoc b s t) := by
  apply State.ext
  ext x y
  rcases x with ⟨xb, xs, xt⟩
  rcases y with ⟨yb, ys, yt⟩
  change
    MatrixMap.kron N.map (Channel.idChannel (Prod s t)).map
        (ρ.reindex (Equiv.prodAssoc a s t)).matrix (xb, (xs, xt))
          (yb, (ys, yt)) =
      MatrixMap.kron
        (MatrixMap.kron N.map (Channel.idChannel s).map)
        (Channel.idChannel t).map ρ.matrix ((xb, xs), xt) ((yb, ys), yt)
  have hLeft := MatrixMap.kron_idChannel_apply_slice N.map
    (ρ.reindex (Equiv.prodAssoc a s t)).matrix (xb, (xs, xt)) (yb, (ys, yt))
  have hRight := MatrixMap.kron_idChannel_apply_slice
    (MatrixMap.kron N.map (Channel.idChannel s).map)
    ρ.matrix ((xb, xs), xt) ((yb, ys), yt)
  have hs := MatrixMap.kron_idChannel_apply_slice N.map
    (fun i i' => ρ.matrix (i, xt) (i', yt)) (xb, xs) (yb, ys)
  calc
    _ = N.map (fun i i' => (ρ.reindex (Equiv.prodAssoc a s t)).matrix
        (i, (xs, xt)) (i', (ys, yt))) xb yb := hLeft
    _ = N.map (fun i i' => ρ.matrix ((i, xs), xt) ((i', ys), yt)) xb yb := by
      congr 1
    _ = MatrixMap.kron N.map (Channel.idChannel s).map
        (fun i i' => ρ.matrix (i, xt) (i', yt)) (xb, xs) (yb, ys) := hs.symm
    _ = _ := hRight.symm

/-- Raw actual decoded layout before the final garbage reindex. -/
def decodedLayoutEquiv (a : Type u₁) (ga : Type u₈) (ap : Type u₂)
    (gb : Type u₉) (r : Type u₃) (ea : Type u) (eb : Type v) :
    Prod (Prod (Prod (Prod ap gb) eb) (Prod a (Prod ga ea))) r ≃
      Prod (Prod ap gb) (Prod (Prod (Prod a ga) r) (Prod ea eb)) where
  toFun z := (z.1.1.1, (((z.1.2.1, z.1.2.2.1), z.2),
    (z.1.2.2.2, z.1.1.2)))
  invFun z := (((z.1, z.2.2.2),
    (z.2.1.1.1, (z.2.1.1.2, z.2.2.1))), z.2.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- A basis-reindex channel tensored with identity is the product reindex. -/
theorem reindex_prod_idChannel
    {a : Type u₁} {b : Type u₂} {s : Type u₃}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype s] [DecidableEq s] (e : a ≃ b) :
    (Channel.reindex e).prod (Channel.idChannel s) =
      Channel.reindex (e.prodCongr (Equiv.refl s)) := by
  rw [Channel.mk.injEq]
  ext X x y
  rcases x with ⟨xb, xs⟩
  rcases y with ⟨yb, ys⟩
  simp only [Channel.prod, Channel.reindex_map_submatrix, Matrix.submatrix_apply]
  change
    MatrixMap.kron (Channel.reindex e).map (Channel.idChannel s).map
        X (xb, xs) (yb, ys) =
      X (e.symm xb, xs) (e.symm yb, ys)
  rw [MatrixMap.kron_idChannel_apply_slice]
  have h := congrFun (congrFun (Channel.reindex_map_submatrix e
    (fun i i' => X (i, xs) (i', ys))) xb) yb
  exact h

/-- Trace the first factor while retaining a right identity spectator. -/
theorem traceOutLeft_prod_id_applyState
    {p : Type u₁} {q : Type u₂} {r : Type u₃}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    [Fintype r] [DecidableEq r] (ρ : State (Prod (Prod p q) r)) :
    ((Channel.traceOutLeft p q).prod (Channel.idChannel r)).applyState ρ =
      (Channel.traceOutLeft p (Prod q r)).applyState
        (ρ.reindex (Equiv.prodAssoc p q r)) := by
  apply State.ext
  ext x y
  rcases x with ⟨xq, xr⟩
  rcases y with ⟨yq, yr⟩
  change
    MatrixMap.kron (Channel.traceOutLeft p q).map (Channel.idChannel r).map
        ρ.matrix (xq, xr) (yq, yr) =
      QIT.partialTraceA (a := p) (b := Prod q r)
        (ρ.reindex (Equiv.prodAssoc p q r)).matrix (xq, xr) (yq, yr)
  rw [MatrixMap.kron_idChannel_apply_slice]
  simp [Channel.traceOutLeft, MatrixMap.partialTraceA, QIT.partialTraceA,
    State.reindex_matrix]

/-- The actual final reindexes and garbage trace are the decoded state in the
coherent decoder's layout followed by `actualPostDecodeChannel`. -/
theorem decode_actual_tail_reindex
    {a : Type u₁} {ga : Type u₈} {ap : Type u₂} {gb : Type u₉}
    {r : Type u₃} {ea : Type u} {eb : Type v}
    [Fintype ap] [DecidableEq ap] [Fintype gb] [DecidableEq gb]
    [Fintype eb] [DecidableEq eb] [Fintype a] [DecidableEq a]
    [Fintype ga] [DecidableEq ga] [Fintype ea] [DecidableEq ea]
    [Fintype r] [DecidableEq r]
    (σ : State (Prod (Prod (Prod (Prod ap gb) eb)
      (Prod a (Prod ga ea))) r)) :
    ((Channel.traceOutLeft (Prod (Prod gb eb) (Prod ga ea))
        (Prod a ap)).prod (Channel.idChannel r)).applyState
      (((Channel.reindex (stateSplittingFinalEquiv ap (Prod gb eb) a
        (Prod ga ea))).prod (Channel.idChannel r)).applyState
        ((((Channel.reindex (Equiv.prodAssoc ap gb eb)).prod
          (Channel.idChannel (Prod a (Prod ga ea)))).prod
            (Channel.idChannel r)).applyState σ)) =
      (actualPostDecodeChannel a ga ap gb r ea eb).applyState
        (σ.reindex (decodedLayoutEquiv a ga ap gb r ea eb)) := by
  simp only [reindex_prod_idChannel, Channel.reindex_applyState,
    actualPostDecodeChannel, Channel.applyState_comp]
  rw [traceOutLeft_prod_id_applyState]
  simp only [Channel.traceOutLeft_applyState, State.reindex_trans]
  rfl

/-- Three nested left-associated spectators reassociated to the right. -/
def tripleAssocEquiv (a : Type u₁) (s : Type u₃) (t : Type u₄) (r : Type u₅) :
    Prod (Prod (Prod a s) t) r ≃ Prod a (Prod s (Prod t r)) :=
  (Equiv.prodAssoc (Prod a s) t r).trans (Equiv.prodAssoc a s (Prod t r))

/-- Reassociate three successive identity spectators around an arbitrary
channel. -/
theorem applyState_prod_id_assoc3
    {a : Type u₁} {b : Type u₂} {s : Type u₃} {t : Type u₄} {r : Type u₅}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    [Fintype r] [DecidableEq r]
    (N : Channel a b) (ρ : State (Prod (Prod (Prod a s) t) r)) :
    (N.prod (Channel.idChannel (Prod s (Prod t r)))).applyState
        (ρ.reindex (tripleAssocEquiv a s t r)) =
      (((((N.prod (Channel.idChannel s)).prod (Channel.idChannel t)).prod
        (Channel.idChannel r)).applyState ρ).reindex
          (tripleAssocEquiv b s t r)) := by
  calc
    _ = (N.prod (Channel.idChannel (Prod s (Prod t r)))).applyState
        ((ρ.reindex (Equiv.prodAssoc (Prod a s) t r)).reindex
          (Equiv.prodAssoc a s (Prod t r))) := by
      rw [tripleAssocEquiv, State.reindex_trans]
    _ = (((N.prod (Channel.idChannel s)).prod
        (Channel.idChannel (Prod t r))).applyState
          (ρ.reindex (Equiv.prodAssoc (Prod a s) t r))).reindex
            (Equiv.prodAssoc b s (Prod t r)) :=
      applyState_prod_id_assoc N (ρ.reindex (Equiv.prodAssoc (Prod a s) t r))
    _ = ((((((N.prod (Channel.idChannel s)).prod (Channel.idChannel t)).prod
        (Channel.idChannel r)).applyState ρ).reindex
          (Equiv.prodAssoc (Prod b s) t r)).reindex
            (Equiv.prodAssoc b s (Prod t r))) := by
      rw [applyState_prod_id_assoc (N.prod (Channel.idChannel s)) ρ]
    _ = _ := by
      rw [State.reindex_trans, tripleAssocEquiv]

/-- Spectator permutation between the raw actual decoder and the coherent
decoder layout. -/
def decoderSpectatorEquiv (a : Type u₁) (ga : Type u₈) (ea : Type u)
    (eb : Type v) (r : Type u₃) :
    Prod eb (Prod (Prod a (Prod ga ea)) r) ≃
      Prod (Prod (Prod a ga) r) (Prod ea eb) where
  toFun z := (((z.2.1.1, z.2.1.2.1), z.2.2), (z.2.1.2.2, z.1))
  invFun z := (z.2.2, ((z.1.1.1, (z.1.1.2, z.2.1)), z.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 512 in
/-- Transport any channel on the flagged Bob system through the actual nested
spectators into the coherent decoder layout. -/
theorem decode_layout_transport
    {a : Type u₁} {ga : Type u₈} {ap : Type u₂} {gb : Type u₉}
    {r : Type u₃} {ea : Type u} {eb : Type v} {ι : Type u₇}
    [Fintype ap] [DecidableEq ap] [Fintype gb] [DecidableEq gb]
    [Fintype ι] [DecidableEq ι] [Fintype eb] [DecidableEq eb]
    [Fintype a] [DecidableEq a] [Fintype ga] [DecidableEq ga]
    [Fintype ea] [DecidableEq ea] [Fintype r] [DecidableEq r]
    (N : Channel (Prod (Prod ap gb) ι) (Prod ap gb))
    (ρ : State (Prod (Prod (Prod (Prod (Prod ap gb) ι) eb)
      (Prod a (Prod ga ea))) r)) :
    (N.prod (Channel.idChannel
      (Prod (Prod (Prod a ga) r) (Prod ea eb)))).applyState
        (ρ.reindex (preDecodeFlagEquiv a ga ap gb ι eb ea r)) =
      (((((N.prod (Channel.idChannel eb)).prod
        (Channel.idChannel (Prod a (Prod ga ea)))).prod
          (Channel.idChannel r)).applyState ρ).reindex
            (decodedLayoutEquiv a ga ap gb r ea eb)) := by
  rw [show preDecodeFlagEquiv a ga ap gb ι eb ea r =
    (tripleAssocEquiv (Prod (Prod ap gb) ι) eb (Prod a (Prod ga ea)) r).trans
      ((Equiv.refl (Prod (Prod ap gb) ι)).prodCongr
        (decoderSpectatorEquiv a ga ea eb r)) from rfl]
  rw [← State.reindex_trans]
  rw [applyState_prod_id_reindex_spectator N
    (decoderSpectatorEquiv a ga ea eb r)
    (ρ.reindex (tripleAssocEquiv (Prod (Prod ap gb) ι) eb
      (Prod a (Prod ga ea)) r))]
  rw [applyState_prod_id_assoc3]
  rw [State.reindex_trans]
  rfl

section DecodedCoreIdentity

variable {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
  {ι : Type u₇} {a : Type u₁} {ap : Type u₂} {r : Type u₃}
  {ga : Type u₈} {msg : Type u₅} {gb : Type u₉}
  [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
  [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
  [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a] [Nonempty a]
  [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
  [Fintype ga] [DecidableEq ga] [Fintype msg] [DecidableEq msg]
  [Fintype gb] [DecidableEq gb]

omit [Nonempty a] in
/-- On every decoded state, the actual combined garbage trace agrees with the
coherent protocol's sequential catalyst and `ga × gb` disposal. -/
theorem actualPostDecodeChannel_eq_coherentCoreChannel
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (ρ : State (Prod (Prod ap gb)
      (Prod (Prod (Prod a ga) r) (Prod ea eb)))) :
    (actualPostDecodeChannel a ga ap gb r ea eb).applyState ρ =
      (coherentCoreChannel K).applyState ρ := by
  simp only [actualPostDecodeChannel, coherentCoreChannel, discardGarbageChannel,
    Channel.applyState_comp, Channel.reindex_applyState,
    Channel.traceOutLeft_applyState, Channel.traceOutRight_applyState]
  apply State.ext
  ext i j
  simp [State.marginalA, State.marginalB, State.reindex, partialTraceA,
    partialTraceB, actualDecodeToGarbageEquiv, coherentCatalystLayoutEquiv,
    coherentOutputLayoutEquiv, coreGarbageEquiv, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_lhs => rw [sum_move_first_to_fourth]
  rw [Finset.sum_comm]

/-- The actual decoded state before garbage disposal. -/
noncomputable def localDecodedActualLayout
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) :
    State (Prod (Prod ap gb)
      (Prod (Prod (Prod a ga) r) (Prod ea eb))) :=
  (K.protocol.decodeChannel K.decode).applyState
    (localFlaggedCircuitVector K F ψ).state

set_option synthInstance.maxSize 512 in
/-- The actual normalized Core realization is exactly coherent decoding of the
actual local circuit followed by the actual combined garbage trace. -/
theorem normalizedOutputState_eq_actualPostDecode
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) :
    normalizedOutputState K F ψ weight hw0 hw1 =
      (actualPostDecodeChannel a ga ap gb r ea eb).applyState
        (localDecodedActualLayout K F ψ) := by
  rw [normalizedOutputState]
  simp only [packagedProtocol, protocolOfLocalOperations,
    ← Channel.comp_prod_idChannel, Channel.applyState_comp]
  simp only [localDecodedActualLayout]
  rw [aliceOperation, ofReferenceIsometry_prod_id, ofReferenceIsometry_prod_id,
    ← normalizedInputVector_state, ofReferenceIsometry_applyState]
  have hregroup :
      Channel.reindex (stateSplittingBobRegroupEquiv a (Prod msg ι) (Prod ga ea) eb) =
        Channel.ofReferenceIsometry (ReferenceIsometry.ofEquiv
          (stateSplittingBobRegroupEquiv a (Prod msg ι) (Prod ga ea) eb)) := rfl
  rw [hregroup, ofReferenceIsometry_prod_id, ofReferenceIsometry_applyState]
  have hBobPre :
      (Channel.reindex (bobDecodeWireEquiv ap gb eb ι)).comp
          (Channel.ofReferenceIsometry (bobControlledIsometry K)) =
        Channel.ofReferenceIsometry (bobPreDecodeBaseIsometry K) := by
    change
      (Channel.ofReferenceIsometry
        (ReferenceIsometry.ofEquiv (bobDecodeWireEquiv ap gb eb ι))).comp
          (Channel.ofReferenceIsometry (bobControlledIsometry K)) = _
    rw [bobPreDecodeBaseIsometry, ofReferenceIsometry_comp]
  rw [bobOperation, hBobPre]
  simp only [← Channel.comp_prod_idChannel, Channel.applyState_comp]
  rw [ofReferenceIsometry_prod_id, ofReferenceIsometry_prod_id,
    ofReferenceIsometry_applyState]
  set χ : PureVector (Prod (Prod (Prod (Prod (Prod ap gb) ι) eb)
      (Prod a (Prod ga ea))) r) :=
    (((bobPreDecodeBaseIsometry K).prod
      (ReferenceIsometry.idIso (Prod a (Prod ga ea)))).prod
        (ReferenceIsometry.idIso r)).applyToPureVector
      (((ReferenceIsometry.ofEquiv
        (stateSplittingBobRegroupEquiv a (Prod msg ι) (Prod ga ea) eb)).prod
          (ReferenceIsometry.idIso r)).applyToPureVector
        ((((aliceOperationIsometry K F).prod (ReferenceIsometry.idIso eb)).prod
          (ReferenceIsometry.idIso r)).applyToPureVector
            (normalizedInputVector K ψ))) with hχ
  have hlocal : (localFlaggedCircuitVector K F ψ).state =
      χ.state.reindex (preDecodeFlagEquiv a ga ap gb ι eb ea r) := by
    rw [hχ]
    simp only [localFlaggedCircuitVector, localFlaggedCircuitIsometry,
      applyToPureVector_comp, applyToPureVector_ofEquiv,
      PureVector.reindex_state, bobPreDecodeFullIsometry,
      bobInputFullIsometry, aliceFullIsometry]
  rw [decode_actual_tail_reindex]
  rw [← decode_layout_transport]
  rw [← hlocal]
  rfl

/-- The Core circuit identity under exact source flagging.  No output equality,
target equality, canonical-garbage, or decoder-fallback hypothesis is assumed. -/
theorem normalizedOutputState_eq_coherentCoreOutput
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1)
    (hF : SourceFlaggingSpec K F ψ) :
    normalizedOutputState K F ψ weight hw0 hw1 = coherentCoreOutput K := by
  calc
    normalizedOutputState K F ψ weight hw0 hw1 =
        (actualPostDecodeChannel a ga ap gb r ea eb).applyState
          (localDecodedActualLayout K F ψ) :=
      normalizedOutputState_eq_actualPostDecode K F ψ weight hw0 hw1
    _ = (coherentCoreChannel K).applyState (localDecodedActualLayout K F ψ) :=
      actualPostDecodeChannel_eq_coherentCoreChannel K _
    _ = coherentCoreOutput K := by
      rw [coherentCoreOutput, CoherentEmbezzlingProtocol.decodedActualLayout,
        localDecodedActualLayout, localFlaggedCircuitVector_eq_phaseCorrected K F ψ hF]

/-- Exact source flagging identifies the weighted actual Core output with the
computed coherent output. -/
theorem packagedProtocol_outputState_eq_coherent_of_sourceFlagging
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1)
    (hF : SourceFlaggingSpec K F ψ) :
    (packagedProtocol K F ψ weight hw0 hw1).outputState =
      SubnormalizedState.ofStateScale (coherentCoreOutput K) weight hw0 hw1 := by
  exact packagedProtocol_outputState_eq_coherent K F ψ weight hw0 hw1
    (normalizedOutputState_eq_coherentCoreOutput K F ψ weight hw0 hw1 hF)

/-- Under exact source flagging, the actual Core error decomposes into the
coherent output-versus-target bound and the explicit ideal-target/source
discrepancy. -/
theorem packagedProtocol_purifiedError_le_coherent_of_sourceFlagging
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1)
    (hF : SourceFlaggingSpec K F ψ) :
    (packagedProtocol K F ψ weight hw0 hw1).purifiedError ≤
      (K.protocol.epsilon + K.protocol.resource.accuracy *
        (K.protocol.maxEbits : ℝ)) +
        (coherentCoreTarget K).purifiedDistance ψ.state := by
  exact packagedProtocol_purifiedError_le_coherent_of_output
    K F ψ weight hw0 hw1
      (normalizedOutputState_eq_coherentCoreOutput K F ψ weight hw0 hw1 hF)

/-- If the ideal decoded Core target is separately identified with the original
source, the target discrepancy vanishes. -/
theorem packagedProtocol_purifiedError_le_coherent_of_sourceFlagging_target
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1)
    (hF : SourceFlaggingSpec K F ψ)
    (htarget : coherentCoreTarget K = ψ.state) :
    (packagedProtocol K F ψ weight hw0 hw1).purifiedError ≤
      K.protocol.epsilon + K.protocol.resource.accuracy *
        (K.protocol.maxEbits : ℝ) := by
  exact packagedProtocol_purifiedError_le_coherent_of_output_target
    K F ψ weight hw0 hw1
      (normalizedOutputState_eq_coherentCoreOutput K F ψ weight hw0 hw1 hF) htarget

end DecodedCoreIdentity

end

end QIT.CorePackaging
