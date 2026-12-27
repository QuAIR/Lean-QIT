/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.BranchIsometries
public import QIT.Protocols.Embezzling.Controlled

/-!
# The catalyst in an ideal splitting branch

In an ideal extraction, the two local branch operations act only on the extracted
pair, the source and the message. The resource survives as a pure tensor factor.
Removing that common factor preserves the exact purified distance to the target.
-/

@[expose] public section

namespace QIT.SplittingReversal

open CorePackaging

noncomputable section

universe u v w x u₁ u₂ u₃ u₄ u₅ u₆ u₇

/-- The embezzling branch circuit on a regrouped product extraction
`ρ ⊗ χ` factorizes as the catalyst-free branch core on `χ` tensored with the
untouched resource `ρ`. -/
theorem embezzlingBranchOutput_eq_branchCore_prod
    {ea : Type u} {eb : Type v} {ca : Type w} {cb : Type x}
    {a : Type u₁} {a' : Type u₂} {r : Type u₃}
    {ao : Type u₄} {m : Type u₅} {bo : Type u₆}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype ca] [DecidableEq ca] [Fintype cb] [DecidableEq cb]
    [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    [Fintype r] [DecidableEq r] [Fintype ao] [DecidableEq ao]
    [Fintype m] [DecidableEq m] [Fintype bo] [DecidableEq bo]
    (VA : ReferenceIsometry (Prod ca (Prod a a')) (Prod ao m))
    (VB : ReferenceIsometry (Prod cb m) bo)
    (χ : PureVector (Prod ca cb)) (ρ : PureVector (Prod ea eb))
    (ψ : PureVector (Prod (Prod a a') r)) :
    embezzlingBranchOutput VA VB ((ρ.prod χ).reindex (embezzlingTargetEquiv ea eb ca cb)) ψ =
      (branchCoreOutput VA VB χ ψ).prod ρ := by
  apply PureVector.amp_ext
  rintro ⟨⟨⟨ao0, bo0⟩, r0⟩, ⟨ea0, eb0⟩⟩
  simp only [embezzlingBranchOutput, embezzlingBranchCircuitIsometry, branchCoreOutput,
    branchCoreIsometry, applyToPureVector_comp, applyToPureVector_ofEquiv,
    applyToPureVector_prod_id]
  change (∑ p : Prod cb m, VB.matrix bo0 p *
      ∑ q : Prod ca (Prod a a'), VA.matrix (ao0, p.2) q *
        (ρ.amp (ea0, eb0) * χ.amp (q.1, p.1) * ψ.amp (q.2, r0))) =
    (∑ p : Prod cb m, VB.matrix bo0 p *
      ∑ q : Prod ca (Prod a a'), VA.matrix (ao0, p.2) q *
        (χ.amp (q.1, p.1) * ψ.amp (q.2, r0))) * ρ.amp (ea0, eb0)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_assoc, Finset.sum_mul]
  refine congrArg (VB.matrix bo0 p * ·) ?_
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Instantiation on the padded target vector: the embezzling branch circuit
applied to `paddedTargetVector` equals the branch core on the padded maximally
entangled register tensored with the resource state. -/
theorem embezzlingBranchOutput_paddedTargetVector_eq
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (R : EmbezzlingResource ea eb pa pb) {e E : ℕ} (h : e ≤ E)
    {a : Type u₁} {a' : Type u₂} {r : Type u₃}
    {ao : Type u₄} {m : Type u₅} {bo : Type u₆}
    [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    [Fintype r] [DecidableEq r] [Fintype ao] [DecidableEq ao]
    [Fintype m] [DecidableEq m] [Fintype bo] [DecidableEq bo]
    (VA : ReferenceIsometry (Prod (Fin (2 ^ E)) (Prod a a')) (Prod ao m))
    (VB : ReferenceIsometry (Prod (Fin (2 ^ E)) m) bo)
    (ψ : PureVector (Prod (Prod a a') r)) :
    embezzlingBranchOutput VA VB (R.paddedTargetVector h) ψ =
      ((branchCoreOutput VA VB (R.paddedMaximallyEntangled h) ψ).prod R.state) := by
  rw [EmbezzlingResource.paddedTargetVector]
  exact embezzlingBranchOutput_eq_branchCore_prod VA VB (R.paddedMaximallyEntangled h)
    R.state ψ

variable {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable {a : Type u₁} {a' : Type u₂} {r : Type u₃}
variable {ao : Type u₄} {m : Type u₅} {bo : Type u₆}
variable [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
variable [Fintype r] [DecidableEq r] [Fintype ao] [DecidableEq ao]
variable [Fintype m] [DecidableEq m] [Fintype bo] [DecidableEq bo]

/-- The error field required to construct a coherent protocol can be checked on
the catalyst-free branch output alone. -/
theorem embezzlingBranchOutput_purifiedDistance_eq
    (R : EmbezzlingResource ea eb pa pb) {e E : ℕ} (h : e ≤ E)
    (VA : ReferenceIsometry (Prod (Fin (2 ^ E)) (Prod a a')) (Prod ao m))
    (VB : ReferenceIsometry (Prod (Fin (2 ^ E)) m) bo)
    (ψ : PureVector (Prod (Prod a a') r)) (target : PureVector (Prod (Prod ao bo) r)) :
    (embezzlingBranchOutput VA VB (R.paddedTargetVector h) ψ).state.toSubnormalized.purifiedDistance
        (target.prod R.state).state.toSubnormalized =
      (branchCoreOutput VA VB (R.paddedMaximallyEntangled h) ψ).state.toSubnormalized.purifiedDistance
        target.state.toSubnormalized := by
  rw [embezzlingBranchOutput_paddedTargetVector_eq, PureVector.toSub_purifiedDistance_prod_right]

/-- The same equality for the computed outputs of a packaged protocol. -/
theorem idealBranchOutput_purifiedDistance_eq
    {ι : Type u₇} [Fintype ι] [DecidableEq ι]
    (P : CoherentEmbezzlingProtocol ea eb pa pb ι a a' r ao m bo) (i : ι) :
    (P.idealBranchOutput i).state.toSubnormalized.purifiedDistance
        (P.targetBranchOutput i).state.toSubnormalized =
      (branchCoreOutput (P.aliceBranch i) (P.bobBranch i)
        (P.resource.paddedMaximallyEntangled (P.ebits_le_E i))
        (P.sourceBranch i)).state.toSubnormalized.purifiedDistance
          (P.targetBranch i).state.toSubnormalized :=
  embezzlingBranchOutput_purifiedDistance_eq P.resource (P.ebits_le_E i)
    (P.aliceBranch i) (P.bobBranch i) (P.sourceBranch i) (P.targetBranch i)

end

end QIT.SplittingReversal
