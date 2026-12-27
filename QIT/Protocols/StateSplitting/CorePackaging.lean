/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.Embezzling.Controlled
public import QIT.Protocols.StateSplitting.Core
public import QIT.Protocols.StateSplitting.MaximallyEntangled

/-!
# Packaging a coherent embezzling circuit as a state-splitting protocol

A coherent embezzling circuit [BertaChristandlRenner2009Qrst, QRST_v18.tex:453-510]
whose branch outputs explicitly separate the Core output registers `a` and `ap`
from arbitrary local garbage registers `ga` and `gb` is packaged as a
`StateSplittingProtocol`: explicit local Alice and Bob channels, the exact Core
realization map, and the computed communication cost of the actual transmitted
wire `msg × ι`, which carries the common message and the single coherent branch
flag.  Alice does not keep or trace a second flag copy; Bob uses the flag for
controlled extraction and branch application and removes it with the supplied
coherent decoder.  No canonical Stinespring representation is assumed: the
garbage types are arbitrary explicit parameters.

The output and target states of the packaged protocol are exactly the common
source weight applied to the normalized circuit output and to the source.
Common source-weight scaling in `[0,1]` does not increase the purified
distance, so the computed Core error is at most the normalized circuit error
and decomposes through any normalized intermediate state.  Restricted to the
Core wires, the decoded coherent output and the ideal decoded target dispose
of exactly the explicit branch garbage, which preserves the coherent
output-versus-target estimate.  Under a normalized-output identity, the Core
error is bounded by that estimate plus the explicit discrepancy between the
ideal decoded target and the Core source.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT.CorePackaging

open QIT

noncomputable section

universe u v w x y z m n o p u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁

/-! ## Wire equivalences -/

section Equivs

variable {a : Type u₁} {ap : Type u₂} {r : Type u₃} {ao : Type u₄}
  {msg : Type u₅} {bo : Type u₆} {ι : Type u₇} {ga : Type u₈} {gb : Type u₉}
  {ea : Type u} {eb : Type v} {cA : Type u₁₀} {cB : Type u₁₁}

/-- Regroup the output of Alice's branch isometry into kept `a`, transmitted
message, and branch garbage. -/
def aliceBranchSplitEquiv (a : Type u₁) (ga : Type u₈) (msg : Type u₅) :
    Prod (Prod a ga) msg ≃ Prod (Prod a msg) ga where
  toFun z := ((z.1.1, z.2), z.1.2)
  invFun z := ((z.1.1, z.2), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Attach the branch flag to the transmitted message, leaving kept `a` and
garbage untouched. -/
def aliceFlagAttachEquiv (a : Type u₁) (msg : Type u₅) (ga : Type u₈) (ι : Type u₇) :
    Prod (Prod (Prod a msg) ga) ι ≃ Prod (Prod a (Prod msg ι)) ga where
  toFun z := ((z.1.1.1, (z.1.1.2, z.2)), z.1.2)
  invFun z := (((z.1.1, z.1.2.1), z.2), z.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bundle a retained flag copy with Alice's catalyst half.  The protocol below
transmits its only flag copy on the wire and keeps no retained copy, so it does
not use this equivalence. -/
def aliceTrashBundleEquiv (a : Type u₁) (msg : Type u₅) (ι : Type u₇)
    (ga : Type u₈) (ea : Type u) :
    Prod (Prod (Prod a (Prod msg ι)) ga) (Prod ι ea) ≃
      Prod (Prod a (Prod msg ι)) (Prod ι (Prod ga ea)) where
  toFun z := (z.1.1, (z.2.1, (z.1.2, z.2.2)))
  invFun z := ((z.1, z.2.2.1), (z.2.1, z.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Regroup Bob's input so his branch isometry acts on the extracted register
beside the transmitted message. -/
def bobInputRegroupEquiv (msg : Type u₅) (ι : Type u₇) (eb : Type v)
    (cB : Type u₁₁) :
    Prod (Prod msg ι) (Prod eb cB) ≃ Prod (Prod cB msg) (Prod eb ι) where
  toFun z := ((z.2.2, z.1.1), (z.2.1, z.1.2))
  invFun z := ((z.1.2, z.2.2), (z.2.1, z.1.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bob's branch output splits into transferred `ap` and his branch garbage. -/
def bobBranchSplitEquiv (ap : Type u₂) (gb : Type u₉) (eb : Type v) (ι : Type u₇) :
    Prod (Prod ap gb) (Prod eb ι) ≃ Prod (Prod ap (Prod eb ι)) gb where
  toFun z := ((z.1.1, z.2), z.1.2)
  invFun z := ((z.1.1, z.2), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- After Bob's branch isometry, move his extracted register beside the
transferred `ap` for the coherent decode. -/
def bobDecodeInputEquiv (ap : Type u₂) (eb : Type v) (ι : Type u₇) (gb : Type u₉) :
    Prod (Prod ap (Prod eb ι)) gb ≃ Prod (Prod (Prod eb ι) ap) gb where
  toFun z := (((z.1.2.1, z.1.2.2), z.1.1), z.2)
  invFun z := ((z.1.2, (z.1.1.1, z.1.1.2)), z.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coherent decode acts on `(bo × ι)` where `bo = ap × gb`. -/
def bobDecodeRegroupEquiv (ap : Type u₂) (gb : Type u₉) (eb : Type v) (ι : Type u₇) :
    Prod (Prod (Prod eb ι) ap) gb ≃ Prod (Prod (Prod ap gb) ι) eb where
  toFun z := (((z.1.2, z.2), z.1.1.2), z.1.1.1)
  invFun z := (((z.2, z.1.2), z.1.1.1), z.1.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Regroup a decoded output with the catalyst still attached to the
conventional `((ao × bo) × r) × (ea × eb)` layout. -/
def bobDecodeOutputEquiv (ao : Type u₄) (ap : Type u₂) (gb : Type u₉) (r : Type u₃)
    (ea : Type u) (eb : Type v) :
    Prod (Prod ap gb) (Prod (Prod ao r) (Prod ea eb)) ≃
      Prod (Prod (Prod ao (Prod ap gb)) r) (Prod ea eb) where
  toFun z := (((z.2.1.1, z.1), z.2.1.2), z.2.2)
  invFun z := (z.1.1.2, ((z.1.1.1, z.1.2), z.2))
  left_inv _ := rfl
  right_inv _ := rfl

end Equivs

/-! ## A generic aligned coherent package -/

/-- A coherent protocol/decoder pair whose branch outputs explicitly separate
the Core output registers from arbitrary local garbage.  The product shape is
part of the interface rather than an assertion about a canonical dilation. -/
structure CoherentPackagingData
    (ea : Type u) (eb : Type v) (pa : Type w) (pb : Type x)
    (ι : Type u₇) (a : Type u₁) (ap : Type u₂) (r : Type u₃)
    (ga : Type u₈) (msg : Type u₅) (gb : Type u₉)
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a]
    [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
    [Fintype ga] [DecidableEq ga] [Fintype msg] [DecidableEq msg]
    [Fintype gb] [DecidableEq gb] where
  protocol : CoherentEmbezzlingProtocol ea eb pa pb ι a ap r
    (Prod a ga) msg (Prod ap gb)
  decode : CoherentEmbezzlingDecode protocol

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

/-- Put `ap` first for a source-flagging isometry, with Alice's kept source
register and catalyst half as spectators. -/
def aliceSourceFlagInputEquiv (a : Type u₁) (ap : Type u₂) (ea : Type u) :
    Prod (Prod a ap) ea ≃ Prod ap (Prod a ea) where
  toFun z := (z.1.2, (z.1.1, z.2))
  invFun z := ((z.2.1, z.1), z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Restore the flagged source and Alice's catalyst half after flagging `ap`. -/
def aliceSourceFlagOutputEquiv (a : Type u₁) (ap : Type u₂) (ea : Type u)
    (ι : Type u₇) :
    Prod (Prod ap ι) (Prod a ea) ≃ Prod (Prod (Prod a ap) ea) ι where
  toFun z := (((z.2.1, z.1.1), z.2.2), z.1.2)
  invFun z := ((z.1.1.2, z.2), (z.1.1.1, z.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- After Alice's controlled extraction, expose her branch-isometry input and
keep the catalyst half on the right. -/
def aliceExtractionRegroupEquiv (a : Type u₁) (ap : Type u₂) (ea : Type u)
    (c : Type u₁₀) :
    Prod (Prod a ap) (Prod ea c) ≃ Prod (Prod c (Prod a ap)) ea where
  toFun z := ((z.2.2, z.1), z.2.1)
  invFun z := (z.1.2, (z.2, z.1.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Separate Alice's kept output, message, branch garbage, and catalyst half. -/
def aliceLocalOutputEquiv (a : Type u₁) (ga : Type u₈) (msg : Type u₅)
    (ea : Type u) :
    Prod (Prod (Prod a ga) msg) ea ≃ Prod (Prod a msg) (Prod ga ea) where
  toFun z := ((z.1.1.1, z.1.2), (z.1.1.2, z.2))
  invFun z := (((z.1.1, z.2.1), z.1.2), z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Move the single coherent flag onto the transmitted message after Alice's
controlled local operation. -/
def aliceWireOutputEquiv (a : Type u₁) (msg : Type u₅) (ga : Type u₈)
    (ea : Type u) (ι : Type u₇) :
    Prod (Prod (Prod a msg) (Prod ga ea)) ι ≃
      Prod (Prod a (Prod msg ι)) (Prod ga ea) where
  toFun z := ((z.1.1.1, (z.1.1.2, z.2)), z.1.2)
  invFun z := (((z.1.1, z.1.2.1), z.2), z.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Alice's operation in one branch: controlled padded extraction followed by
the supplied branch isometry. -/
def aliceBranchOperation
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) (i : ι) :
    ReferenceIsometry (Prod (Prod a ap) ea) (Prod (Prod a msg) (Prod ga ea)) :=
  (ReferenceIsometry.ofEquiv (aliceLocalOutputEquiv a ga msg ea)).comp
    (((K.protocol.aliceBranch i).prod (ReferenceIsometry.idIso ea)).comp
      ((ReferenceIsometry.ofEquiv
        (aliceExtractionRegroupEquiv a ap ea (Fin (2 ^ K.protocol.E)))).comp
        ((ReferenceIsometry.idIso (Prod a ap)).prod
          (K.protocol.resource.alicePaddedExtractionPower
            (K.protocol.ebits_le_E i)))))

/-- Coherently attach a source flag supplied by an explicit isometry on `ap`. -/
def aliceSourceFlagging (a : Type u₁) (ap : Type u₂) (ea : Type u)
    (ι : Type u₇) [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap]
    [Fintype ea] [DecidableEq ea] [Fintype ι] [DecidableEq ι]
    (F : ReferenceIsometry ap (Prod ap ι)) :
    ReferenceIsometry (Prod (Prod a ap) ea) (Prod (Prod (Prod a ap) ea) ι) :=
  (ReferenceIsometry.ofEquiv (aliceSourceFlagOutputEquiv a ap ea ι)).comp
    ((F.prod (ReferenceIsometry.idIso (Prod a ea))).comp
      (ReferenceIsometry.ofEquiv (aliceSourceFlagInputEquiv a ap ea)))

/-- Alice's complete local isometry.  The only flag after this operation is on
the transmitted wire; `ga × ea` contains no flag copy. -/
def aliceOperationIsometry
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι)) :
    ReferenceIsometry (Prod (Prod a ap) ea)
      (Prod (Prod a (Prod msg ι)) (Prod ga ea)) :=
  (ReferenceIsometry.ofEquiv (aliceWireOutputEquiv a msg ga ea ι)).comp
    ((ReferenceIsometry.controlled (aliceBranchOperation K)).comp
      (aliceSourceFlagging a ap ea ι F))

/-- Alice's explicit Core channel. -/
def aliceOperation
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι)) :
    Channel (Prod (Prod a ap) ea) (Prod (Prod a (Prod msg ι)) (Prod ga ea)) :=
  Channel.ofReferenceIsometry (aliceOperationIsometry K F)

/-- Put Bob's extracted catalyst half beside the message before his branch
operation, retaining the other catalyst half as a spectator. -/
def bobExtractionRegroupEquiv (eb : Type v) (c : Type u₁₀) (msg : Type u₅) :
    Prod (Prod eb c) msg ≃ Prod (Prod c msg) eb where
  toFun z := ((z.1.2, z.2), z.1.1)
  invFun z := ((z.2, z.1.1), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Put Bob's message, received flag, and catalyst half into controlled-isometry
layout. -/
def bobWireInputEquiv (msg : Type u₅) (ι : Type u₇) (eb : Type v) :
    Prod (Prod msg ι) eb ≃ Prod (Prod eb msg) ι where
  toFun z := ((z.2, z.1.1), z.1.2)
  invFun z := ((z.1.2, z.2), z.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Expose `(bo × ι)` for coherent decoding, with Bob's catalyst half as the
only spectator. -/
def bobDecodeWireEquiv (ap : Type u₂) (gb : Type u₉) (eb : Type v) (ι : Type u₇) :
    Prod (Prod (Prod ap gb) eb) ι ≃ Prod (Prod (Prod ap gb) ι) eb where
  toFun z := ((z.1.1, z.2), z.1.2)
  invFun z := ((z.1.1, z.2), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bob's operation in one branch, including the same branch-dependent scalar
phase used by the coherent protocol's global phase-correction layer. -/
def bobBranchOperation
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) (i : ι) :
    ReferenceIsometry (Prod eb msg) (Prod (Prod ap gb) eb) :=
  ((ReferenceIsometry.phaseScale (K.protocol.branchPhase i)
    (K.protocol.branchPhase_mul_star i) (K.protocol.bobBranch i)).prod
      (ReferenceIsometry.idIso eb)).comp
    ((ReferenceIsometry.ofEquiv
      (bobExtractionRegroupEquiv eb (Fin (2 ^ K.protocol.E)) msg)).comp
      ((K.protocol.resource.bobPaddedExtractionPower
        (K.protocol.ebits_le_E i)).prod (ReferenceIsometry.idIso msg)))

/-- Bob's controlled extraction, branch operation, and phase correction before
coherent flag removal. -/
def bobControlledIsometry
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) :
    ReferenceIsometry (Prod (Prod msg ι) eb) (Prod (Prod (Prod ap gb) eb) ι) :=
  (ReferenceIsometry.controlled (bobBranchOperation K)).comp
    (ReferenceIsometry.ofEquiv (bobWireInputEquiv msg ι eb))

/-- Bob's explicit Core channel.  The supplied co-isometry decoder acts before
`gb × eb` is discarded by the Core realization. -/
def bobOperation (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) :
    Channel (Prod (Prod msg ι) eb) (Prod ap (Prod gb eb)) :=
  (Channel.reindex (Equiv.prodAssoc ap gb eb)).comp
    (((Channel.coIsometry (K.protocol.decodeIsometry K.decode) K.decode.fallback).prod
      (Channel.idChannel eb)).comp
      ((Channel.reindex (bobDecodeWireEquiv ap gb eb ι)).comp
        (Channel.ofReferenceIsometry (bobControlledIsometry K))))

end LocalCircuit

/-! ## Explicit source-flag preparation -/

section SourceFlagging

variable {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
  {ι : Type u₇} {a : Type u₁} {ap : Type u₂} {r : Type u₃}
  {ga : Type u₈} {msg : Type u₅} {gb : Type u₉}
  [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
  [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
  [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a]
  [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
  [Fintype ga] [DecidableEq ga] [Fintype msg] [DecidableEq msg]
  [Fintype gb] [DecidableEq gb]

/-- Expose `ap` with its kept/source-reference spectator. -/
def sourceAssociatedEquiv (a : Type u₁) (ap : Type u₂) (r : Type u₃) :
    Prod ap (Prod a r) ≃ Prod (Prod a ap) r where
  toFun z := ((z.2.1, z.1), z.2.2)
  invFun z := (z.1.2, (z.1.1, z.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Restore the physical source order after attaching the coherent flag. -/
def sourceFlagLayoutEquiv (a : Type u₁) (ap : Type u₂) (r : Type u₃)
    (ι : Type u₇) :
    Prod (Prod ap ι) (Prod a r) ≃ Prod (Prod (Prod a ap) r) ι where
  toFun z := (((z.2.1, z.1.1), z.2.2), z.1.2)
  invFun z := ((z.1.1.2, z.2), (z.1.1.1, z.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The flagged source prepared by the explicit local isometry `F`. -/
def preparedFlaggedSource
    (F : ReferenceIsometry ap (Prod ap ι)) (ψ : PureVector (Prod (Prod a ap) r)) :
    PureVector (Prod (Prod (Prod a ap) r) ι) :=
  (F.applyPureVector (ψ.reindex (sourceAssociatedEquiv a ap r).symm)).reindex
    (sourceFlagLayoutEquiv a ap r ι)

/-- The weighted source branches required by the coherent protocol. -/
def expectedFlaggedSource
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) :
    PureVector (Prod (Prod (Prod a ap) r) ι) :=
  PureVector.flaggedSuperposition K.protocol.weights K.protocol.weightNormalizer
    K.protocol.weights_nonneg K.protocol.weights_sum K.protocol.weightNormalizer_pos
    K.protocol.sourceBranch

/-- Exact source-preparation specification.  It is separate from the Core
constructor, which is total for every `F`; it is required for identifying the
constructed circuit with the coherent protocol. -/
def SourceFlaggingSpec
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι)) (ψ : PureVector (Prod (Prod a ap) r)) : Prop :=
  preparedFlaggedSource F ψ = expectedFlaggedSource K

/-- Attach the embezzling resource to the explicitly prepared flagged source. -/
def preparedInitialFlaggedVector
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι)) (ψ : PureVector (Prod (Prod a ap) r)) :
    PureVector (Prod (Prod (Prod ea eb) (Prod (Prod a ap) r)) ι) :=
  (K.protocol.resource.state.prod (preparedFlaggedSource F ψ)).reindex
    (Equiv.prodAssoc (Prod ea eb) (Prod (Prod a ap) r) ι).symm

/-- Exact source preparation gives exactly the coherent protocol's initial
vector, including all branch weights and cross-branch amplitudes. -/
theorem preparedInitialFlaggedVector_eq
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι)) (ψ : PureVector (Prod (Prod a ap) r))
    (hF : SourceFlaggingSpec K F ψ) :
    preparedInitialFlaggedVector K F ψ = K.protocol.initialFlaggedVector := by
  rw [preparedInitialFlaggedVector, hF, expectedFlaggedSource,
    CoherentEmbezzlingProtocol.initialFlaggedVector]
  apply PureVector.amp_ext
  rintro ⟨⟨e, s⟩, i⟩
  simp only [PureVector.reindex_amp, PureVector.prod_amp,
    PureVector.flaggedSuperposition_amp]
  change K.protocol.resource.state.amp e *
      (((Real.sqrt (K.protocol.weights i / K.protocol.weightNormalizer) : ℝ) : ℂ) *
        (K.protocol.sourceBranch i).amp s) =
    ((Real.sqrt (K.protocol.weights i / K.protocol.weightNormalizer) : ℝ) : ℂ) *
      (K.protocol.resource.state.amp e * (K.protocol.sourceBranch i).amp s)
  ring

end SourceFlagging

/-! ## Common source-weight scaling -/

section WeightScaling

variable {α : Type u₁₀} [Fintype α] [DecidableEq α]

/-- The completely positive map multiplying a matrix by a nonnegative real
weight, represented by one Kraus operator. -/
def weightMap (w : ℝ) : MatrixMap α α :=
  MatrixMap.ofKraus (fun _ : PUnit.{u₁₀ + 1} =>
    (Real.sqrt w : ℂ) • (1 : CMatrix α))

/-- The one-Kraus weight map is scalar multiplication. -/
theorem weightMap_apply (w : ℝ) (hw0 : 0 ≤ w) (X : CMatrix α) :
    weightMap (α := α) w X = (w : ℂ) • X := by
  classical
  change (∑ _k : PUnit.{u₁₀ + 1},
    ((Real.sqrt w : ℂ) • (1 : CMatrix α)) * X *
      Matrix.conjTranspose ((Real.sqrt w : ℂ) • (1 : CMatrix α))) = (w : ℂ) • X
  rw [Fintype.sum_subsingleton _ PUnit.unit]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [show star (Real.sqrt w : ℂ) = (Real.sqrt w : ℂ) from Complex.conj_ofReal _,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hw0]

/-- Downward source-weight scaling is trace-nonincreasing and completely
positive. -/
theorem weightMap_traceNonincreasingCP {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    MatrixMap.TraceNonincreasingCP (weightMap (α := α) w) where
  completelyPositive := MatrixMap.ofKraus_isCompletelyPositive _
  traceNonincreasing := by
    intro X hX
    rw [weightMap_apply w hw0 X, Matrix.trace_smul]
    have htrace : 0 ≤ X.trace.re := (Complex.nonneg_iff.mp hX.trace_nonneg).1
    simpa [smul_eq_mul, Complex.mul_re] using
      (mul_le_mul_of_nonneg_right hw1 htrace)

/-- `ofStateScale` is application of the physical weight map to the normalized
state embedded as a subnormalized state. -/
theorem toSubnormalized_applyWeightMap_eq_ofStateScale
    (ρ : State α) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ρ.toSubnormalized.applyTraceNonincreasingCP (weightMap w)
      (weightMap_traceNonincreasingCP hw0 hw1) =
        SubnormalizedState.ofStateScale ρ w hw0 hw1 := by
  apply SubnormalizedState.ext
  rw [SubnormalizedState.applyTraceNonincreasingCP_matrix, weightMap_apply w hw0]
  ext i j
  simp [Complex.real_smul]

/-- Applying the same source weight in `[0,1]` to two normalized states cannot
increase their purified distance. -/
theorem ofStateScale_purifiedDistance_le
    (ρ σ : State α) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (SubnormalizedState.ofStateScale ρ w hw0 hw1).purifiedDistance
      (SubnormalizedState.ofStateScale σ w hw0 hw1) ≤ ρ.purifiedDistance σ := by
  rw [← toSubnormalized_applyWeightMap_eq_ofStateScale ρ w hw0 hw1,
    ← toSubnormalized_applyWeightMap_eq_ofStateScale σ w hw0 hw1,
    ← State.toSubnormalized_purifiedDistance_eq]
  exact SubnormalizedState.purifiedDistance_mono_traceNonincreasingCP
    ρ.toSubnormalized σ.toSubnormalized (weightMap w)
    (weightMap_traceNonincreasingCP hw0 hw1)

end WeightScaling

/-! ## The actual Core protocol -/

section Protocol

variable {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
  {ι : Type u₇} {a : Type u₁} {ap : Type u₂} {r : Type u₃}
  {ga : Type u₈} {msg : Type u₅} {gb : Type u₉}
  [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
  [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
  [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a] [Nonempty a]
  [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
  [Fintype ga] [DecidableEq ga] [Fintype msg] [DecidableEq msg]
  [Fintype gb] [DecidableEq gb]

/-- Construct the exact Core realization required for any pair of local
channels.  This helper only packages channel composition and garbage trace; the
local channels supplied below are the explicit coherent circuit above. -/
def protocolOfLocalOperations
    (R : EmbezzlingResource ea eb pa pb)
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1)
    {q : Type u₁₀} {tA : Type u₁₁} {tB : Type z}
    [Fintype q] [DecidableEq q] [Fintype tA] [DecidableEq tA]
    [Fintype tB] [DecidableEq tB]
    (A : Channel (Prod (Prod a ap) ea) (Prod (Prod a q) tA))
    (B : Channel (Prod q eb) (Prod ap tB)) :
    StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ weight where
  weight_nonneg := hw0
  weight_le_one := hw1
  resource := R
  aliceOperation := A
  bobOperation := B
  realization :=
    (Channel.traceOutLeft (Prod tB tA) (Prod a ap)).comp
      ((Channel.reindex (stateSplittingFinalEquiv ap tB a tA)).comp
        ((B.prod (Channel.idChannel (Prod a tA))).comp
          ((Channel.reindex (stateSplittingBobRegroupEquiv a q tA eb)).comp
            (A.prod (Channel.idChannel eb)))))
  realization_map := by
    intro M
    rfl

/-- The actual Core protocol implemented by the coherent local circuit. -/
def packagedProtocol
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) :
    StateSplittingProtocol a ap r (Prod msg ι) (Prod ga ea) (Prod gb eb)
      ea eb pa pb ψ weight :=
  protocolOfLocalOperations K.protocol.resource ψ weight hw0 hw1
    (aliceOperation K F) (bobOperation K)

/-- Alice's field is definitionally the explicit coherent local channel. -/
theorem packagedProtocol_aliceOperation
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) :
    (packagedProtocol K F ψ weight hw0 hw1).aliceOperation = aliceOperation K F := rfl

/-- Bob's field is definitionally the explicit controlled/decode channel. -/
theorem packagedProtocol_bobOperation
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) :
    (packagedProtocol K F ψ weight hw0 hw1).bobOperation = bobOperation K := rfl

/-- The computed wire cost includes both the common message and the coherent
branch flag actually transmitted to Bob. -/
theorem packagedProtocol_quantumCommunicationCost
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) :
    (packagedProtocol K F ψ weight hw0 hw1).quantumCommunicationCost =
      log2 (Fintype.card (Prod msg ι) : ℝ) := rfl

/-- Cardinality form of the computed communication cost. -/
theorem packagedProtocol_quantumCommunicationCost_card
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) :
    (packagedProtocol K F ψ weight hw0 hw1).quantumCommunicationCost =
      log2 ((Fintype.card msg : ℝ) * (Fintype.card ι : ℝ)) := by
  change log2 (Fintype.card (Prod msg ι) : ℝ) = _
  rw [Fintype.card_prod, Nat.cast_mul]

/-- The normalized input state before the source weight is applied. -/
def normalizedInputState
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (ψ : PureVector (Prod (Prod a ap) r)) :
    State (Prod (Prod (Prod (Prod a ap) ea) eb) r) :=
  (ψ.state.prod K.protocol.resource.resourceState).reindex
    (stateSplittingAttachReferenceEquiv a ap ea eb r)

/-- The normalized output of the actual Core realization, before applying the
source weight. -/
def normalizedOutputState
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) : State (Prod (Prod a ap) r) :=
  ((packagedProtocol K F ψ weight hw0 hw1).realization.prod
    (Channel.idChannel r)).applyState (normalizedInputState K ψ)

/-- Move Alice's and Bob's explicit branch garbage to the left of the final
Core output and reference. -/
def coreGarbageEquiv (a : Type u₁) (ga : Type u₈) (ap : Type u₂) (gb : Type u₉)
    (r : Type u₃) :
    Prod (Prod (Prod a ga) (Prod ap gb)) r ≃
      Prod (Prod ga gb) (Prod (Prod a ap) r) where
  toFun z := ((z.1.1.2, z.1.2.2), ((z.1.1.1, z.1.2.1), z.2))
  invFun z := ((((z.2.1.1, z.1.1), (z.2.1.2, z.1.2)), z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Discard only the explicit branch garbage after the coherent decoder and
catalyst disposal have taken place. -/
def discardGarbageChannel (a : Type u₁) (ga : Type u₈) (ap : Type u₂) (gb : Type u₉)
    (r : Type u₃) [Fintype a] [DecidableEq a] [Fintype ga] [DecidableEq ga]
    [Fintype ap] [DecidableEq ap] [Fintype gb] [DecidableEq gb]
    [Fintype r] [DecidableEq r] :
    Channel (Prod (Prod (Prod a ga) (Prod ap gb)) r) (Prod (Prod a ap) r) :=
  (Channel.traceOutLeft (Prod ga gb) (Prod (Prod a ap) r)).comp
    (Channel.reindex (coreGarbageEquiv a ga ap gb r))

/-- The normalized decoded coherent output followed by exactly the same
catalyst/output relabelings as the coherent protocol, then disposal of
`ga × gb`. -/
def coherentCoreChannel
    (_K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) :
    Channel
      (Prod (Prod ap gb) (Prod (Prod (Prod a ga) r) (Prod ea eb)))
      (Prod (Prod a ap) r) :=
  (discardGarbageChannel a ga ap gb r).comp
    ((Channel.reindex (coherentOutputLayoutEquiv r (Prod a ga) (Prod ap gb))).comp
      ((Channel.traceOutRight
        (Prod (Prod ap gb) (Prod (Prod a ga) r)) (Prod ea eb)).comp
        (Channel.reindex
          (coherentCatalystLayoutEquiv ea eb r (Prod a ga) (Prod ap gb)))))

/-- Normalized actual decoded output restricted to the Core wires. -/
def coherentCoreOutput (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) :
    State (Prod (Prod a ap) r) :=
  (coherentCoreChannel K).applyState (K.protocol.decodedActualLayout K.decode)

/-- Normalized ideal decoded target restricted to the Core wires. -/
def coherentCoreTarget (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) :
    State (Prod (Prod a ap) r) :=
  (coherentCoreChannel K).applyState (K.protocol.decodedTargetLayout K.decode)

omit [Nonempty a] in
/-- The normalized actual output is the computed subnormalized output
followed by disposal of the explicit branch garbage. -/
theorem coherentCoreOutput_toSubnormalized
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) :
    (coherentCoreOutput K).toSubnormalized =
      (K.protocol.outputState K.decode).applyTraceNonincreasingCP
        (discardGarbageChannel a ga ap gb r).map
        (discardGarbageChannel a ga ap gb r).traceNonincreasingCP_map := by
  apply SubnormalizedState.ext
  simp only [coherentCoreOutput, coherentCoreChannel, Channel.applyState,
    Channel.comp, LinearMap.comp_apply, CoherentEmbezzlingProtocol.outputState,
    CoherentEmbezzlingProtocol.actualOutputLayout,
    CoherentEmbezzlingProtocol.decodedActualCatalystLayout,
    SubnormalizedState.applyTraceNonincreasingCP_matrix,
    State.toSubnormalized_matrix, State.reindex_matrix,
    Channel.reindex_map_submatrix]
  rfl

omit [Nonempty a] in
/-- The analogous identity for the computed ideal target. -/
theorem coherentCoreTarget_toSubnormalized
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) :
    (coherentCoreTarget K).toSubnormalized =
      (K.protocol.targetState K.decode).applyTraceNonincreasingCP
        (discardGarbageChannel a ga ap gb r).map
        (discardGarbageChannel a ga ap gb r).traceNonincreasingCP_map := by
  apply SubnormalizedState.ext
  simp only [coherentCoreTarget, coherentCoreChannel, Channel.applyState,
    Channel.comp, LinearMap.comp_apply, CoherentEmbezzlingProtocol.targetState,
    CoherentEmbezzlingProtocol.targetOutputLayout,
    CoherentEmbezzlingProtocol.decodedTargetCatalystLayout,
    SubnormalizedState.applyTraceNonincreasingCP_matrix,
    State.toSubnormalized_matrix, State.reindex_matrix,
    Channel.reindex_map_submatrix]
  rfl

omit [Nonempty a] in
/-- Disposing of the explicit branch garbage preserves the coherent protocol's
output-versus-target estimate. -/
theorem coherentCore_purifiedDistance_le
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb) :
    (coherentCoreOutput K).purifiedDistance (coherentCoreTarget K) ≤
      K.protocol.epsilon + K.protocol.resource.accuracy *
        (K.protocol.maxEbits : ℝ) := by
  rw [← State.toSubnormalized_purifiedDistance_eq,
    coherentCoreOutput_toSubnormalized, coherentCoreTarget_toSubnormalized]
  exact (SubnormalizedState.purifiedDistance_mono_traceNonincreasingCP
    (K.protocol.outputState K.decode) (K.protocol.targetState K.decode)
    (discardGarbageChannel a ga ap gb r).map
    (discardGarbageChannel a ga ap gb r).traceNonincreasingCP_map).trans
      (K.protocol.output_purifiedDistance_le K.decode)

/-- The computed Core output is exactly the common source weight applied to the
output of the normalized circuit. -/
theorem packagedProtocol_outputState
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) :
    (packagedProtocol K F ψ weight hw0 hw1).outputState =
      SubnormalizedState.ofStateScale (normalizedOutputState K F ψ weight hw0 hw1)
        weight hw0 hw1 := by
  apply SubnormalizedState.ext
  let Φ := MatrixMap.kron (packagedProtocol K F ψ weight hw0 hw1).realization.map
    (Channel.idChannel r).map
  change Φ (packagedProtocol K F ψ weight hw0 hw1).initialState.matrix =
    weight • Φ (normalizedInputState K ψ).matrix
  have hinput : (packagedProtocol K F ψ weight hw0 hw1).initialState.matrix =
      (weight : ℂ) • (normalizedInputState K ψ).matrix := by
    ext i j
    simp [packagedProtocol, protocolOfLocalOperations,
      StateSplittingProtocol.initialState, StateSplittingProtocol.sourceState,
      normalizedInputState, SubnormalizedState.prod, SubnormalizedState.reindex,
      State.prod, State.reindex, Matrix.kronecker, Matrix.kroneckerMap_apply,
      Complex.real_smul, mul_assoc]
  rw [hinput, map_smul]
  ext i j
  simp [Complex.real_smul]

/-- Core's target is exactly the equally weighted original source. -/
theorem packagedProtocol_targetState
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) :
    (packagedProtocol K F ψ weight hw0 hw1).targetState =
      SubnormalizedState.ofStateScale ψ.state weight hw0 hw1 := by
  apply SubnormalizedState.ext
  rfl

/-- Conditional identification with the decoded coherent output.  The
hypothesis is a normalized-output identity that the Core constructor does not
assume. -/
theorem packagedProtocol_outputState_eq_coherent
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1)
    (hout : normalizedOutputState K F ψ weight hw0 hw1 = coherentCoreOutput K) :
    (packagedProtocol K F ψ weight hw0 hw1).outputState =
      SubnormalizedState.ofStateScale (coherentCoreOutput K) weight hw0 hw1 := by
  rw [packagedProtocol_outputState, hout]

/-- Common source-weight scaling transfers the normalized circuit error to the
computed Core error without an additional error term. -/
theorem packagedProtocol_purifiedError_le_normalized
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) :
    (packagedProtocol K F ψ weight hw0 hw1).purifiedError ≤
      (normalizedOutputState K F ψ weight hw0 hw1).purifiedDistance ψ.state := by
  rw [StateSplittingProtocol.purifiedError, packagedProtocol_outputState,
    packagedProtocol_targetState]
  exact ofStateScale_purifiedDistance_le _ _ weight hw0 hw1

/-- Error decomposition through any normalized intermediate output: the first
term is the normalized circuit error and the second is the exact target
discrepancy. -/
theorem packagedProtocol_purifiedError_le_add
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1)
    (σ : State (Prod (Prod a ap) r)) :
    (packagedProtocol K F ψ weight hw0 hw1).purifiedError ≤
      (normalizedOutputState K F ψ weight hw0 hw1).purifiedDistance σ +
        σ.purifiedDistance ψ.state :=
  (packagedProtocol_purifiedError_le_normalized K F ψ weight hw0 hw1).trans
    (State.purifiedDistance_triangle _ _ _)

/-- Conditional coherent error decomposition: the coherent protocol's
actual-versus-ideal bound plus the exact discrepancy between the ideal decoded
target and the Core source. -/
theorem packagedProtocol_purifiedError_le_coherent_of_output
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1)
    (hout : normalizedOutputState K F ψ weight hw0 hw1 = coherentCoreOutput K) :
    (packagedProtocol K F ψ weight hw0 hw1).purifiedError ≤
      (K.protocol.epsilon + K.protocol.resource.accuracy *
        (K.protocol.maxEbits : ℝ)) +
        (coherentCoreTarget K).purifiedDistance ψ.state := by
  calc
    (packagedProtocol K F ψ weight hw0 hw1).purifiedError ≤
        (normalizedOutputState K F ψ weight hw0 hw1).purifiedDistance
          (coherentCoreTarget K) + (coherentCoreTarget K).purifiedDistance ψ.state :=
      packagedProtocol_purifiedError_le_add K F ψ weight hw0 hw1 (coherentCoreTarget K)
    _ = (coherentCoreOutput K).purifiedDistance (coherentCoreTarget K) +
        (coherentCoreTarget K).purifiedDistance ψ.state := by rw [hout]
    _ ≤ (K.protocol.epsilon + K.protocol.resource.accuracy *
        (K.protocol.maxEbits : ℝ)) +
        (coherentCoreTarget K).purifiedDistance ψ.state := by
      have hdist := coherentCore_purifiedDistance_le K
      linarith

/-- If the ideal decoded target is exactly the Core source, the target
discrepancy vanishes and the original coherent bound applies directly. -/
theorem packagedProtocol_purifiedError_le_coherent_of_output_target
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (F : ReferenceIsometry ap (Prod ap ι))
    (ψ : PureVector (Prod (Prod a ap) r)) (weight : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1)
    (hout : normalizedOutputState K F ψ weight hw0 hw1 = coherentCoreOutput K)
    (htarget : coherentCoreTarget K = ψ.state) :
    (packagedProtocol K F ψ weight hw0 hw1).purifiedError ≤
      K.protocol.epsilon + K.protocol.resource.accuracy *
        (K.protocol.maxEbits : ℝ) := by
  have h := packagedProtocol_purifiedError_le_coherent_of_output
    K F ψ weight hw0 hw1 hout
  rw [htarget, State.purifiedDistance_self, add_zero] at h
  exact h

end Protocol

end

end QIT.CorePackaging
