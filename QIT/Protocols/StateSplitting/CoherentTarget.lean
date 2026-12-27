/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.CoreCircuitIdentity
public import QIT.Protocols.StateSplitting.ProtocolTransfer
public import QIT.Protocols.StateSplitting.SpectralBinning

/-!
# Coherent recombination with a common environment

A single pure environment shared by all ideal branches preserves every off-diagonal
term when the local workspaces are discarded. The final bound charges the label
once and compares the circuit on the original source with the retained state.
-/

@[expose] public section

namespace QIT.CorePackaging

open SplittingLocalProtocol SubnormalizedState
open scoped ComplexOrder MatrixOrder

noncomputable section

universe u v w x z u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉

/-- The decoded unflagged target amplitude is the common-environment
factor `resource.state` times the weighted coherent sum of the ideal branch
targets.  This holds for every `CoherentEmbezzlingProtocol` and its decoder. -/
theorem unflaggedTarget_amp_eq_sum_target
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type u₄}
    {ι : Type z} {a : Type u₁} {ap : Type u₂} {r : Type u₃}
    {ao : Type u₈} {msg : Type u₅} {bo : Type u₆}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a]
    [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
    [Fintype ao] [DecidableEq ao] [Fintype msg] [DecidableEq msg]
    [Fintype bo] [DecidableEq bo]
    (P : CoherentEmbezzlingProtocol ea eb pa pb ι a ap r ao msg bo)
    (Dc : CoherentEmbezzlingDecode P)
    (b : bo) (ao0 : ao) (r0 : r) (cat : Prod ea eb) :
    (P.unflaggedTargetVector Dc).amp (b, ((ao0, r0), cat)) =
      P.resource.state.amp cat *
        ∑ i, ((Real.sqrt (P.weights i / P.weightNormalizer) : ℝ) : ℂ) *
          (P.targetBranch i).amp ((ao0, b), r0) := by
  rw [CoherentEmbezzlingProtocol.unflaggedTargetVector_amp]
  unfold CoherentEmbezzlingProtocol.unflaggedTargetAmp
    CoherentEmbezzlingProtocol.decodeBranchTarget
    CoherentEmbezzlingProtocol.targetBranchOutput
  simp only [PureVector.reindex_amp, PureVector.prod_amp, coherentBranchLayoutEquiv,
    Equiv.symm_mk, Equiv.coe_fn_mk]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A pure vector has total squared amplitude sum one. -/
theorem pureVector_norm_sum {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : PureVector α) : (∑ x, ψ.amp x * star (ψ.amp x)) = 1 := by
  have h := ψ.trace_rankOne_eq_one
  rw [rankOneMatrix_trace, dotProduct] at h
  simpa [Finset.sum_apply] using h

/-- The computed ideal target state is exactly the rank-one state of the
weighted coherent sum of the ideal branch targets.  The embezzling catalyst
traces out with unit factor because the resource state is normalized. -/
theorem targetState_matrix_eq_sum_target
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type u₄}
    {ι : Type z} {a : Type u₁} {ap : Type u₂} {r : Type u₃}
    {ao : Type u₈} {msg : Type u₅} {bo : Type u₆}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a]
    [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
    [Fintype ao] [DecidableEq ao] [Fintype msg] [DecidableEq msg]
    [Fintype bo] [DecidableEq bo]
    (P : CoherentEmbezzlingProtocol ea eb pa pb ι a ap r ao msg bo)
    (Dc : CoherentEmbezzlingDecode P)
    (ao0 : ao) (bo0 : bo) (r0 : r) (ao1 : ao) (bo1 : bo) (r1 : r) :
    (P.targetState Dc).matrix ((ao0, bo0), r0) ((ao1, bo1), r1) =
      (∑ i, ((Real.sqrt (P.weights i / P.weightNormalizer) : ℝ) : ℂ) *
          (P.targetBranch i).amp ((ao0, bo0), r0)) *
        star (∑ i, ((Real.sqrt (P.weights i / P.weightNormalizer) : ℝ) : ℂ) *
          (P.targetBranch i).amp ((ao1, bo1), r1)) := by
  unfold CoherentEmbezzlingProtocol.targetState
    CoherentEmbezzlingProtocol.targetOutputLayout
    CoherentEmbezzlingProtocol.decodedTargetCatalystLayout
  simp only [SubnormalizedState.applyTraceNonincreasingCP_matrix,
    State.toSubnormalized_matrix, State.reindex_matrix,
    Channel.reindex_map_submatrix, Matrix.submatrix_apply,
    MatrixMap.partialTraceB_apply, QIT.partialTraceB,
    coherentOutputLayoutEquiv, coherentCatalystLayoutEquiv,
    Equiv.symm_mk, Equiv.coe_fn_mk]
  rw [CoherentEmbezzlingProtocol.decodedTargetLayout_eq_unflaggedTargetVector]
  simp only [PureVector.state_matrix_apply]
  trans (∑ x : Prod ea eb,
      (P.resource.state.amp x *
          ∑ i, ((Real.sqrt (P.weights i / P.weightNormalizer) : ℝ) : ℂ) *
            (P.targetBranch i).amp ((ao0, bo0), r0)) *
        star (P.resource.state.amp x *
          ∑ i, ((Real.sqrt (P.weights i / P.weightNormalizer) : ℝ) : ℂ) *
            (P.targetBranch i).amp ((ao1, bo1), r1)))
  · apply Finset.sum_congr rfl
    intro x _
    rw [unflaggedTarget_amp_eq_sum_target P Dc bo0 ao0 r0 x,
      unflaggedTarget_amp_eq_sum_target P Dc bo1 ao1 r1 x]
  rw [show (∑ x : Prod ea eb,
      (P.resource.state.amp x *
          ∑ i, ((Real.sqrt (P.weights i / P.weightNormalizer) : ℝ) : ℂ) *
            (P.targetBranch i).amp ((ao0, bo0), r0)) *
        star (P.resource.state.amp x *
          ∑ i, ((Real.sqrt (P.weights i / P.weightNormalizer) : ℝ) : ℂ) *
            (P.targetBranch i).amp ((ao1, bo1), r1))) =
    (∑ x : Prod ea eb, P.resource.state.amp x * star (P.resource.state.amp x)) *
      ((∑ i, ((Real.sqrt (P.weights i / P.weightNormalizer) : ℝ) : ℂ) *
          (P.targetBranch i).amp ((ao0, bo0), r0)) *
        star (∑ i, ((Real.sqrt (P.weights i / P.weightNormalizer) : ℝ) : ℂ) *
          (P.targetBranch i).amp ((ao1, bo1), r1))) by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    simp only [star_mul]
    ring]
  rw [pureVector_norm_sum P.resource.state, one_mul]

/-- Explicit matrix entry of the Core garbage-disposal channel: it maps a
matrix on `(A × ga) × (A' × gb) × R` to the trace over `ga × gb`. -/
theorem discardGarbageChannel_map_apply
    {a : Type u} {ap : Type v} {r : Type w} {ga : Type u₄} {gb : Type u₅}
    [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap]
    [Fintype r] [DecidableEq r] [Fintype ga] [DecidableEq ga]
    [Fintype gb] [DecidableEq gb]
    (M : CMatrix (Prod (Prod (Prod a ga) (Prod ap gb)) r))
    (a0 : a) (x0 : ap) (r0 : r) (a1 : a) (x1 : ap) (r1 : r) :
    (discardGarbageChannel a ga ap gb r).map M ((a0, x0), r0) ((a1, x1), r1) =
      ∑ zga : ga, ∑ zgb : gb,
        M (((a0, zga), (x0, zgb)), r0) (((a1, zga), (x1, zgb)), r1) := by
  unfold discardGarbageChannel
  change ((Channel.traceOutLeft (Prod ga gb) (Prod (Prod a ap) r)).map
      ((Channel.reindex (coreGarbageEquiv a ga ap gb r)).map M))
        ((a0, x0), r0) ((a1, x1), r1) = _
  rw [Channel.traceOutLeft_map, Channel.reindex_map_submatrix]
  simp only [Matrix.submatrix_apply, QIT.partialTraceA, coreGarbageEquiv,
    Equiv.symm_mk, Equiv.coe_fn_mk, Fintype.sum_prod_type]

/-- Matrix entry of the Core target after discarding the explicit garbage,
for any packaging data whose computed ideal target is rank-one with amplitude
`U` on the combined `(A × ga) × (A' × gb) × R` layout. -/
theorem coherentCoreTarget_matrix_eq_of_targetState_rankOne
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type u₄}
    {ι : Type z} {a : Type u₁} {ap : Type u₂} {r : Type u₃}
    {ga : Type u₅} {msg : Type u₆} {gb : Type u₇}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a]
    [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
    [Fintype ga] [DecidableEq ga] [Fintype msg] [DecidableEq msg]
    [Fintype gb] [DecidableEq gb]
    (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
    (U : Prod (Prod (Prod a ga) (Prod ap gb)) r → ℂ)
    (hU : ∀ y y', (K.protocol.targetState K.decode).matrix y y' = U y * star (U y'))
    (a0 : a) (x0 : ap) (r0 : r) (a1 : a) (x1 : ap) (r1 : r) :
    (coherentCoreTarget K).matrix ((a0, x0), r0) ((a1, x1), r1) =
      ∑ zga : ga, ∑ zgb : gb,
        U (((a0, zga), (x0, zgb)), r0) *
          star (U (((a1, zga), (x1, zgb)), r1)) := by
  rw [← State.toSubnormalized_matrix]
  rw [coherentCoreTarget_toSubnormalized K]
  rw [SubnormalizedState.applyTraceNonincreasingCP_matrix]
  rw [discardGarbageChannel_map_apply]
  apply Finset.sum_congr rfl
  intro zga _
  apply Finset.sum_congr rfl
  intro zgb _
  exact hU _ _

/-- The garbage overlap of a canonical target pair collapses to one. -/
theorem sum_mul_star_factor {GA GB : Type*} [Fintype GA] [DecidableEq GA] [Fintype GB]
    [DecidableEq GB] (χ : PureVector (Prod GA GB)) (A B : ℂ) :
    (∑ zga : GA, ∑ zgb : GB, (χ.amp (zga, zgb) * A) * star (χ.amp (zga, zgb) * B)) =
      A * star B := by
  rw [← Fintype.sum_prod_type (f := fun z => (χ.amp z * A) * star (χ.amp z * B))]
  have h : ∀ z : Prod GA GB,
      (χ.amp z * A) * star (χ.amp z * B) = (χ.amp z * star (χ.amp z)) * (A * star B) := by
    intro z
    rw [star_mul]
    ring
  rw [Finset.sum_congr rfl fun z _ => h z, ← Finset.sum_mul, pureVector_norm_sum χ, one_mul]

variable {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
  {ι : Type u₇} {a : Type u₁} {ap : Type u₂} {r : Type u₃}
  {ga : Type u₈} {msg : Type u₅} {gb : Type u₉}
  [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
  [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
  [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a] [Nonempty a]
  [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
  [Fintype ga] [DecidableEq ga] [Fintype msg] [DecidableEq msg]
  [Fintype gb] [DecidableEq gb]

variable (K : CoherentPackagingData ea eb pa pb ι a ap r ga msg gb)
variable (χ : PureVector (Prod ga gb)) (φ : PureVector (Prod (Prod a ap) r))

omit [Nonempty a] in
/-- The decoded target is exact if the common pure environment factors out of
the coherent sum. Diagonal branch density matrices alone would not suffice. -/
theorem coherentCoreTarget_eq_of_common_environment
    (hχ : ∀ i a₀ g x₀ h r₀,
      (K.protocol.targetBranch i).amp (((a₀, g), (x₀, h)), r₀) =
        χ.amp (g, h) * (K.protocol.sourceBranch i).amp ((a₀, x₀), r₀))
    (hφ : ∀ y, ∑ i, (Real.sqrt (K.protocol.weights i / K.protocol.weightNormalizer) : ℂ) *
      (K.protocol.sourceBranch i).amp y = φ.amp y) :
    coherentCoreTarget K = φ.state := by
  let U : Prod (Prod (Prod a ga) (Prod ap gb)) r → ℂ :=
    fun z ↦ χ.amp (z.1.1.2, z.1.2.2) * φ.amp ((z.1.1.1, z.1.2.1), z.2)
  have ham (s : a) (g : ga) (t : ap) (h : gb) (l : r) :
      ∑ i, (Real.sqrt (K.protocol.weights i / K.protocol.weightNormalizer) : ℂ) *
        (K.protocol.targetBranch i).amp (((s, g), (t, h)), l) =
        U (((s, g), (t, h)), l) := by
    simp only [U, hχ, ← hφ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  have hU : ∀ y y', (K.protocol.targetState K.decode).matrix y y' = U y * star (U y') := by
    rintro ⟨⟨⟨s, g⟩, t, h⟩, l⟩ ⟨⟨⟨s', g'⟩, t', h'⟩, l'⟩
    rw [targetState_matrix_eq_sum_target, ham, ham]
  apply State.ext
  ext ⟨⟨s, t⟩, l⟩ ⟨⟨s', t'⟩, l'⟩
  rw [coherentCoreTarget_matrix_eq_of_targetState_rankOne K U hU]
  exact sum_mul_star_factor χ (φ.amp ((s, t), l)) (φ.amp ((s', t'), l'))

omit [Nonempty a] in
/-- Summing the flagged amplitudes of a complete projective measurement recovers
the initial vector, including all phases. -/
theorem sum_source_of_projective_flagging (P : ProjectiveMeasurement ι ap)
    (hF : SourceFlaggingSpec K P.coherentFlagIsometry φ) (y : Prod (Prod a ap) r) :
    ∑ i, (Real.sqrt (K.protocol.weights i / K.protocol.weightNormalizer) : ℂ) *
      (K.protocol.sourceBranch i).amp y = φ.amp y := by
  obtain ⟨⟨s, x⟩, l⟩ := y
  change ∑ i, (expectedFlaggedSource K).amp (((s, x), l), i) = _
  rw [← hF]
  simp only [preparedFlaggedSource, PureVector.reindex_amp,
    sourceFlagLayoutEquiv, Equiv.coe_fn_symm_mk, P.coherentFlagIsometry_applyPureVector_amp,
    Equiv.symm_symm, sourceAssociatedEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Matrix.sum_apply, P.sum_eq_one]
  simp [Matrix.one_apply]


/-- A projective flag and common environment suffice to run the concrete package
on the untruncated source. Both input and target displacements are accounted for.
The message contains the payload and a single label. -/
theorem projective_package_error_and_cost
    (P : ProjectiveMeasurement ι ap)
    (hF : SourceFlaggingSpec K P.coherentFlagIsometry φ)
    (hχ : ∀ i a₀ g x₀ h r₀,
      (K.protocol.targetBranch i).amp (((a₀, g), (x₀, h)), r₀) =
        χ.amp (g, h) * (K.protocol.sourceBranch i).amp ((a₀, x₀), r₀))
    (ψ : PureVector (Prod (Prod a ap) r)) {t η : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hη : (ofStateScale ψ.state t ht ht').purifiedBall η (ofStateScale φ.state t ht ht')) :
    let W := changeSource (packagedProtocol K P.coherentFlagIsometry φ t ht ht') ψ ht ht'
    W.purifiedError ≤ K.protocol.epsilon + K.protocol.resource.accuracy *
      (K.protocol.maxEbits : ℝ) + 2 * η ∧
    W.quantumCommunicationCost = log2 (Fintype.card (Prod msg ι) : ℝ) := by
  intro W
  have htarget := coherentCoreTarget_eq_of_common_environment K χ φ hχ
    (sum_source_of_projective_flagging K φ P hF)
  let Q := packagedProtocol K P.coherentFlagIsometry φ t ht ht'
  have he := packagedProtocol_purifiedError_le_coherent_of_sourceFlagging_target
    K P.coherentFlagIsometry φ t ht ht' hF htarget
  exact ⟨(changeSource_purifiedError_le Q ψ ht ht' hη).trans (add_le_add he le_rfl), rfl⟩

end

end QIT.CorePackaging
