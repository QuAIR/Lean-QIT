/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.BranchIsometries

/-!
# A common message space for pure splitting branches

Alice places the branch message in a subspace of the common payload. Bob
reads out that subspace coherently before applying his branch operation.
The readout has the same pure environment on every embedded input, including
inputs entangled with the reference. The label is handled by the outer circuit.
-/

@[expose] public section

namespace QIT.SplittingReversal

open CorePackaging

noncomputable section

universe u v w x y z u₁ u₂ u₃

section Amplitudes

variable {s t b c : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
variable [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]

private theorem id_prod_amp (V : ReferenceIsometry b c) (ψ : PureVector (Prod (Prod s b) t))
    (i : s) (j : c) (l : t) :
    (((ReferenceIsometry.idIso s).prod V).applyPureVector ψ).amp ((i, j), l) =
      ∑ x : b, V.matrix j x * ψ.amp ((i, x), l) := by
  simp [ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ReferenceIsometry.prod,
    ReferenceIsometry.idIso, ReferenceIsometry.ofInjective, Matrix.kronecker,
    Matrix.kroneckerMap]

private theorem prod_id_amp (V : ReferenceIsometry b c) (ψ : PureVector (Prod (Prod b s) t))
    (i : c) (j : s) (l : t) :
    ((V.prod (ReferenceIsometry.idIso s)).applyPureVector ψ).amp ((i, j), l) =
      ∑ x : b, V.matrix i x * ψ.amp ((x, j), l) := by
  simp [ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ReferenceIsometry.prod,
    ReferenceIsometry.idIso, ReferenceIsometry.ofInjective, Matrix.kronecker,
    Matrix.kroneckerMap]

end Amplitudes

variable {a : Type u} {ap : Type v} {r : Type w}
variable {q : Type x} {Q : Type y} {ao : Type z} {bo : Type u₁} {ca : Type u₂} {cb : Type u₃}
variable [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
variable [Fintype q] [DecidableEq q] [Fintype Q] [DecidableEq Q]
variable [Fintype ao] [DecidableEq ao] [Fintype bo] [DecidableEq bo]
variable [Fintype ca] [DecidableEq ca] [Fintype cb] [DecidableEq cb]

variable (V : ReferenceIsometry q Q) (j₀ : q)
variable (VA : ReferenceIsometry (Prod ca (Prod a ap)) (Prod ao q))
variable (VB : ReferenceIsometry (Prod cb q) bo)

/-- Alice encodes only the message into the chosen payload space. -/
def payloadAlice : ReferenceIsometry (Prod ca (Prod a ap)) (Prod ao Q) :=
  ((ReferenceIsometry.idIso ao).prod V).comp VA

/-- Bob retains the readout environment locally. -/
def payloadBob : ReferenceIsometry (Prod cb Q) (Prod bo (Option Q)) :=
  (VB.prod (ReferenceIsometry.idIso (Option Q))).comp
    ((ReferenceIsometry.ofEquiv (Equiv.prodAssoc cb q (Option Q)).symm).comp
      ((ReferenceIsometry.idIso cb).prod (coIsoStinespring V j₀)))

/-- The ideal output with a canonical readout tag on Bob's side. -/
def payloadTarget (Q : Type y) [Fintype Q] [DecidableEq Q]
    (φ : PureVector (Prod (Prod ao bo) r)) :
    PureVector (Prod (Prod ao (Prod bo (Option Q))) r) :=
  ((ReferenceIsometry.idIso ao).prod canonicalTagIso).applyPureVector φ

theorem payloadTarget_amp (φ : PureVector (Prod (Prod ao bo) r))
    (i : ao) (j : bo) (k : Option Q) (l : r) :
    (payloadTarget Q φ).amp ((i, j, k), l) = if k = none then φ.amp ((i, j), l) else 0 := by
  rw [payloadTarget, id_prod_amp]
  cases k <;> simp [canonicalTagIso, canonicalTagMatrix]

/-- Reading out the payload after transmission preserves the message coherently. -/
private theorem payload_readout_amp (ψ : PureVector (Prod (Prod ao q) (Prod cb r)))
    (c : cb) (x : q) (k : Option Q) (i : ao) (l : r) :
    (((ReferenceIsometry.idIso cb).prod (coIsoStinespring V j₀)).applyPureVector
      ((((ReferenceIsometry.idIso ao).prod V).applyPureVector ψ).reindex
        (branchCoreMidEquiv ao Q cb r))).amp ((c, x, k), i, l) =
      if k = none then ψ.amp ((i, x), c, l) else 0 := by
  rw [id_prod_amp]
  simp only [PureVector.reindex_amp, branchCoreMidEquiv, Equiv.coe_fn_symm_mk, id_prod_amp]
  exact coIsoStinespring_mulVec_range V j₀ (fun y ↦ ψ.amp ((i, y), c, l)) x k

variable (χ : PureVector (Prod ca cb)) (ψ : PureVector (Prod (Prod a ap) r))

/-- The padded circuit yields the original amplitude on the canonical tag and
zero amplitude on every other tag. -/
theorem branchCoreOutput_payload_amp (i : ao) (j : bo) (k : Option Q) (l : r) :
    (branchCoreOutput (payloadAlice V VA) (payloadBob V j₀ VB) χ ψ).amp ((i, j, k), l) =
      if k = none then (branchCoreOutput VA VB χ ψ).amp ((i, j), l) else 0 := by
  unfold branchCoreOutput branchCoreIsometry payloadAlice payloadBob
  simp only [applyToPureVector_comp, applyToPureVector_ofEquiv, applyToPureVector_prod_id,
    ReferenceIsometry.applyPureVector_comp, ofEquiv_applyPureVector, PureVector.reindex_amp,
    branchCoreOutputEquiv, Equiv.coe_fn_symm_mk, prod_id_amp]
  simp only [Fintype.sum_prod_type, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, Prod.map,
    Equiv.refl_symm, Equiv.refl_apply, payload_readout_amp]
  cases k <;> simp [ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, PureVector.reindex_amp,
    branchCoreMidEquiv]

/-- The common-payload construction adds a fixed pure tag to the branch output. -/
theorem branchCoreOutput_payload :
    branchCoreOutput (payloadAlice V VA) (payloadBob V j₀ VB) χ ψ =
      payloadTarget Q (branchCoreOutput VA VB χ ψ) := by
  apply PureVector.amp_ext
  rintro ⟨⟨i, j, k⟩, l⟩
  rw [branchCoreOutput_payload_amp, payloadTarget_amp]

/-- The same payload tag is used on the actual output and the ideal target, so
the branch error is unchanged. -/
theorem branchCoreOutput_payload_purifiedDistance (φ : PureVector (Prod (Prod ao bo) r)) :
    (branchCoreOutput (payloadAlice V VA) (payloadBob V j₀ VB) χ ψ).state.toSubnormalized.purifiedDistance
        (payloadTarget Q φ).state.toSubnormalized =
      (branchCoreOutput VA VB χ ψ).state.toSubnormalized.purifiedDistance
        φ.state.toSubnormalized := by
  rw [branchCoreOutput_payload, PureVector.toSub_purifiedDistance_eq,
    PureVector.toSub_purifiedDistance_eq, PureVector.overlapSq_eq_normSq,
    PureVector.overlapSq_eq_normSq, payloadTarget, payloadTarget,
    ← applyToPureVector_prod_id, ← applyToPureVector_prod_id,
    ReferenceIsometry.applyToPureVector_overlap]

section Regroup

variable {ga : Type*} {gb : Type*}
variable [Fintype ga] [DecidableEq ga] [Fintype gb] [DecidableEq gb]

/-- Regroup the tag with Bob's previous environment, leaving his output system unchanged. -/
def payloadBobAssoc (VB : ReferenceIsometry (Prod cb q) (Prod ap gb)) :
    ReferenceIsometry (Prod cb Q) (Prod ap (Prod gb (Option Q))) :=
  (ReferenceIsometry.ofEquiv (Equiv.prodAssoc ap gb (Option Q))).comp (payloadBob V j₀ VB)

/-- Apply the same regrouping to the ideal target. -/
def payloadTargetAssoc (Q : Type y) [Fintype Q] [DecidableEq Q]
    (φ : PureVector (Prod (Prod ao (Prod ap gb)) r)) :
    PureVector (Prod (Prod ao (Prod ap (Prod gb (Option Q)))) r) :=
  (payloadTarget Q φ).reindex
    (((Equiv.refl ao).prodCongr (Equiv.prodAssoc ap gb (Option Q))).prodCongr (Equiv.refl r))

theorem payloadTargetAssoc_amp (φ : PureVector (Prod (Prod ao (Prod ap gb)) r))
    (i : ao) (j : ap) (h : gb) (k : Option Q) (l : r) :
    (payloadTargetAssoc Q φ).amp ((i, j, h, k), l) =
      if k = none then φ.amp ((i, j, h), l) else 0 :=
  payloadTarget_amp φ i (j, h) k l

/-- A common pure environment remains common after adding the payload tag. -/
theorem payloadTargetAssoc_factor (φ : PureVector (Prod (Prod (Prod a ga) (Prod ap gb)) r))
    (ν : PureVector (Prod ga gb))
    (hφ : ∀ i g j h l, φ.amp (((i, g), j, h), l) = ν.amp (g, h) * ψ.amp ((i, j), l))
    (i : a) (g : ga) (j : ap) (h : gb) (k : Option Q) (l : r) :
    (payloadTargetAssoc Q φ).amp (((i, g), j, h, k), l) =
      ((ν.prod noneBasisVector).reindex (Equiv.prodAssoc ga gb (Option Q))).amp (g, h, k) *
        ψ.amp ((i, j), l) := by
  rw [payloadTargetAssoc_amp, hφ]
  change _ = ν.amp (g, h) * noneBasisVector.amp k * ψ.amp ((i, j), l)
  cases k <;> simp

variable (B : ReferenceIsometry (Prod cb q) (Prod ap gb))

/-- Regrouping Bob's local tag preserves the equality of pure branch outputs. -/
theorem branchCoreOutput_payloadAssoc :
    branchCoreOutput (payloadAlice V VA) (payloadBobAssoc V j₀ B) χ ψ =
      payloadTargetAssoc Q (branchCoreOutput VA B χ ψ) := by
  unfold payloadTargetAssoc
  rw [← branchCoreOutput_payload V j₀]
  unfold branchCoreOutput branchCoreIsometry payloadBobAssoc
  simp only [applyToPureVector_comp, applyToPureVector_ofEquiv, applyToPureVector_prod_id,
    ReferenceIsometry.applyPureVector_comp, ofEquiv_applyPureVector]
  apply PureVector.amp_ext
  rintro ⟨⟨i, j, h, k⟩, l⟩
  rfl

/-- The regrouped readout error is exactly the original pure branch error. -/
theorem branchCoreOutput_payloadAssoc_purifiedDistance
    (φ : PureVector (Prod (Prod ao (Prod ap gb)) r)) :
    (branchCoreOutput (payloadAlice V VA) (payloadBobAssoc V j₀ B) χ ψ).state.toSubnormalized.purifiedDistance
        (payloadTargetAssoc Q φ).state.toSubnormalized =
      (branchCoreOutput VA B χ ψ).state.toSubnormalized.purifiedDistance
        φ.state.toSubnormalized := by
  rw [branchCoreOutput_payloadAssoc, payloadTargetAssoc, payloadTargetAssoc,
    ← branchCoreOutput_payload V j₀]
  refine Eq.trans ?_ (branchCoreOutput_payload_purifiedDistance V j₀ VA B χ ψ φ)
  rw [PureVector.toSub_purifiedDistance_eq, PureVector.toSub_purifiedDistance_eq,
    PureVector.overlapSq_eq_normSq, PureVector.overlapSq_eq_normSq, PureVector.overlap_reindex]

end Regroup

section Direct

/-- With no extracted ebits, the padded pair is concentrated on a single
pair of canonical basis indices independently of the resource. -/
theorem paddedMaximallyEntangled_zero_amp
    {ea eb pa pb : Type*} [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (R : EmbezzlingResource ea eb pa pb) {E : ℕ} (h : 0 ≤ E) (i j : Fin (2 ^ E)) :
    (R.paddedMaximallyEntangled h).amp (i, j) =
      (if i = ebitFallback E then 1 else 0) * (if j = ebitFallback E then 1 else 0) := by
  rw [paddedMaximallyEntangled_eq_ebit_prod, applyToPureVector_prod_amp]
  have : Subsingleton (Fin (2 ^ 0)) := by rw [pow_zero]; infer_instance
  rw [Fintype.sum_subsingleton _ (ebitFallback 0, ebitFallback 0)]
  have hm (x : Fin (2 ^ E)) :
      (ebitEmbeddingIsometry 0 E h).matrix x (ebitFallback 0) =
        if x = ebitFallback E then 1 else 0 := rfl
  rw [hm, hm]
  simp [PureVector.maximallyEntangled_amp]

/-- For a branch that sends the whole transferred system, Alice forwards it and
keeps her half of the extracted register untouched. -/
def directBranchAlice (a : Type u) (ap : Type v) (ca : Type u₂)
    [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap] [Fintype ca] [DecidableEq ca] :
    ReferenceIsometry (Prod ca (Prod a ap)) (Prod (Prod a ca) ap) :=
  ReferenceIsometry.ofEquiv ((Equiv.prodAssoc ca a ap).symm.trans
    ((Equiv.prodComm ca a).prodCongr (Equiv.refl ap)))

/-- Bob keeps the transferred system and sets aside his half of the extracted pair. -/
def directBranchBob (ap : Type v) (cb : Type u₃)
    [Fintype ap] [DecidableEq ap] [Fintype cb] [DecidableEq cb] :
    ReferenceIsometry (Prod cb ap) (Prod ap cb) :=
  ReferenceIsometry.ofEquiv (Equiv.prodComm cb ap)

/-- The direct branch restores the source exactly and factors out the same pure
pair, even when the source is entangled with the reference. -/
theorem branchCoreOutput_direct :
    branchCoreOutput (directBranchAlice a ap ca) (directBranchBob ap cb) χ ψ =
      (χ.prod ψ).reindex (reversalTargetEquiv a ap r ca cb) := by
  unfold branchCoreOutput branchCoreIsometry directBranchAlice directBranchBob
  simp only [applyToPureVector_comp, applyToPureVector_ofEquiv, applyToPureVector_prod_id,
    ofEquiv_applyPureVector]
  apply PureVector.amp_ext
  rintro ⟨⟨⟨i, g⟩, j, h⟩, l⟩
  rfl

/-- Direct transmission in the common payload has zero pure-state error. -/
theorem branchCoreOutput_direct_payload_zero (J : ReferenceIsometry ap Q) (j : ap) :
    (branchCoreOutput (payloadAlice J (directBranchAlice a ap ca))
      (payloadBobAssoc J j (directBranchBob ap cb)) χ ψ).state.toSubnormalized.purifiedDistance
        (payloadTargetAssoc Q ((χ.prod ψ).reindex
          (reversalTargetEquiv a ap r ca cb))).state.toSubnormalized = 0 := by
  rw [branchCoreOutput_payloadAssoc, branchCoreOutput_direct, SubnormalizedState.purifiedDistance_self]

end Direct

end

end QIT.SplittingReversal
