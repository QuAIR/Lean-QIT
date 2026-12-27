/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.LocalBranch
public import QIT.Protocols.StateSplitting.BranchCatalyst
public import QIT.Protocols.StateSplitting.ProjectiveDecode
public import QIT.Protocols.StateSplitting.CoherentTarget

/-!
# Assembly of physical splitting branches

Projective source preparation supplies the exact support needed to decode the
label. The embedding of the two local environments sends the distinguished
indices of every branch to the same basis vector, preserving their relative phases.
-/

@[expose] public section

namespace QIT.SplittingReversal

open CorePackaging SplittingLocalProtocol SubnormalizedState

noncomputable section

variable {ι a ap r Q : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap]
variable [Fintype r] [DecidableEq r] [Fintype Q] [DecidableEq Q]

/-- A spectral decomposition specified at amplitude level, with the normalization
for the retained mass explicit. -/
structure ProjectedEnsemble (ι : Type) [Fintype ι] [DecidableEq ι]
    (φ : PureVector (Prod (Prod a ap) r)) where
  p : ι → ℝ
  positive : ∀ i, 0 < p i
  branch : ι → PureVector (Prod (Prod a ap) r)
  measurement : ProjectiveMeasurement ι ap
  flag : ∀ i s t l, (Real.sqrt (p i / ∑ j, p j) : ℂ) * (branch i).amp ((s, t), l) =
    ∑ z, measurement.effects i t z * φ.amp ((s, z), l)

namespace ProjectedEnsemble

variable {φ : PureVector (Prod (Prod a ap) r)} (D : ProjectedEnsemble ι φ)
variable {g : ι → ℕ} {E : ℕ} {h : ∀ i, g i ≤ E} {ε : ℝ}
variable (L : ∀ i, LocalBranch (D.branch i) Q (h i) ε)
variable {ea eb pa pb : Type} [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable (R : EmbezzlingResource ea eb pa pb)

set_option synthInstance.maxSize 1024 in
/-- Embed both local environment families into common registers before performing
the controlled operations. -/
def protocol (hε : 0 ≤ ε) :
    CoherentEmbezzlingProtocol ea eb pa pb ι a ap r
      (Prod a (CommonEnvironment (fun i ↦ (L i).ga))) Q
      (Prod ap (CommonEnvironment (fun i ↦ (L i).gb))) where
  resource := R
  E := E
  ebits := g
  ebits_le_E := h
  weights := D.p
  weights_nonneg := fun i ↦ (D.positive i).le
  weights_sum_pos := Finset.sum_pos (fun i _ ↦ D.positive i) Finset.univ_nonempty
  sourceBranch := D.branch
  aliceBranch i := liftAliceEnvironment (environmentEmbedding (fun j ↦ (L j).ga) i (L i).u)
    (L i).alice
  bobBranch i := liftBobEnvironment (environmentEmbedding (fun j ↦ (L j).gb) i (L i).v)
    (L i).bob
  targetBranch i := taggedBranchTarget none none (D.branch i)
  epsilon := ε
  epsilon_nonneg := hε
  ideal_purifiedDistance_le := by
    intro i
    rw [embezzlingBranchOutput_purifiedDistance_eq]
    exact (commonEnvironment_purifiedDistance (fun j ↦ (L j).ga) (fun j ↦ (L j).gb)
      i (L i).u (L i).v (L i).alice (L i).bob (R.paddedMaximallyEntangled (h i))
      (D.branch i)).le.trans ((L i).error_le R)

variable [Nonempty ap]

set_option synthInstance.maxSize 1024 in
/-- Complete package with the reference-preserving projective decoder. -/
def package (hε : 0 ≤ ε) :
    CoherentPackagingData ea eb pa pb ι a ap r
      (CommonEnvironment (fun i ↦ (L i).ga)) Q (CommonEnvironment (fun i ↦ (L i).gb)) where
  protocol := D.protocol L R hε
  decode := projectiveDecode (D.protocol L R hε) D.measurement none none (fun _ ↦ rfl)
    (source_support_of_flagging (D.protocol L R hε) D.measurement φ D.flag D.positive)

set_option synthInstance.maxSize 1024 in
/-- The explicit prepared vector agrees with the flagged superposition. -/
theorem package_flag (hε : 0 ≤ ε) :
    SourceFlaggingSpec (D.package L R hε) D.measurement.coherentFlagIsometry φ := by
  apply PureVector.amp_ext
  rintro ⟨⟨⟨s, t⟩, l⟩, i⟩
  exact (D.flag i s t l).symm

variable [Nonempty a] [Nonempty Q]

include L in
set_option synthInstance.maxSize 1024 in
/-- A physical splitting protocol on the original state. The truncation radius is
paid twice, and the branch label is included exactly once in the communication. -/
theorem canSplit (hε : 0 ≤ ε) (ψ : PureVector (Prod (Prod a ap) r))
    {η : ℝ} (hη : (ofStateScale ψ.state 1 zero_le_one le_rfl).purifiedBall η
      (ofStateScale φ.state 1 zero_le_one le_rfl)) :
    CanSplit ψ 1 (ε + R.accuracy * (Finset.univ.sup g : ℕ) + 2 * η)
      (log2 (Fintype.card (Prod Q ι) : ℝ)) R.accuracy := by
  let K := D.package L R hε
  let χ := (basisPureVectorAt (none : CommonEnvironment (fun i ↦ (L i).ga))).prod
    (basisPureVectorAt (none : CommonEnvironment (fun i ↦ (L i).gb)))
  have he := projective_package_error_and_cost K χ φ D.measurement (D.package_flag L R hε)
    (fun _ _ _ _ _ _ ↦ rfl) ψ zero_le_one le_rfl hη
  exact ⟨_, .intro (changeSource (packagedProtocol K D.measurement.coherentFlagIsometry
    φ 1 zero_le_one le_rfl) ψ zero_le_one le_rfl) he.1 le_rfl, le_rfl⟩

end ProjectedEnsemble

end

end QIT.SplittingReversal
