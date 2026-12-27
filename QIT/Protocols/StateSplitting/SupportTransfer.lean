/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.LocalBranch
public import QIT.Protocols.CoherentStateTransfer.OneShot
public import QIT.Protocols.StateSplitting.MaximallyEntangled

/-!
# Exact splitting on the compressed source support

When the chosen branch extracts no ebits, the payload can be the support of
the transferred marginal. Reversing a support expansion yields the local
splitting operations with zero error on the original source.
-/

@[expose] public section

namespace QIT.SplittingReversal

noncomputable section

universe u v w

/-- Append the unique basis state of `Fin 1`. -/
def directZeroIso (a : Type u) [Fintype a] [DecidableEq a] :
    ReferenceIsometry a (Prod a (Fin 1)) :=
  ReferenceIsometry.ofInjective (fun x => (x, 0)) (fun _ _ h => congrArg Prod.fst h)

/-- A coherent merging protocol which simply expands the compressed source on
Bob's side.  It uses no entanglement and transmits the whole compressed
register. -/
def directTransferMerging
    {a : Type u} {ap : Type v} {r : Type w}
    [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap]
    [Fintype r] [DecidableEq r]
    (χ : PureVector (Prod (Prod ap a) r)) :
    CoherentMergingOneShotProtocol χ (coherentMergingSourceSupport χ) (Fin 1) (Fin 1) where
  aliceIsometry := directZeroIso (coherentMergingSourceSupport χ)
  ebitEmbedding := fun _ => 0
  ebitEmbedding_injective := fun _ _ _ => Subsingleton.elim _ _
  bobIsometry := (directZeroIso (Prod ap a)).comp
    ((coherentMergingSupportIsometry χ).prod (ReferenceIsometry.idIso a))

/-- The direct merging circuit is exact. Bob's support expansion undoes the
source compression, and the unique one-dimensional resource is carried through
unchanged. -/
theorem directTransferMerging_outputPureVector
    {a : Type u} {ap : Type v} {r : Type w}
    [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap]
    [Fintype r] [DecidableEq r]
    (χ : PureVector (Prod (Prod ap a) r)) :
    (directTransferMerging χ).outputPureVector =
      (directTransferMerging χ).targetPureVector := by
  apply PureVector.amp_ext
  rintro ⟨⟨⟨x, y⟩, s⟩, e, et⟩
  fin_cases e
  fin_cases et
  unfold CoherentMergingOneShotProtocol.outputPureVector
  dsimp only
  simp only [directTransferMerging]
  rw [ReferenceIsometry.applyPureVector_comp]
  have hsource := coherentMergingSupportIsometry_applyPureVector χ
  have hamp := congrFun (congrArg PureVector.amp hsource) (x, (y, s))
  simpa [CoherentMergingOneShotProtocol.outputPureVector,
    CoherentMergingOneShotProtocol.targetPureVector,
    CoherentMergingOneShotProtocol.ebitVector, directTransferMerging,
    ReferenceIsometry.applyPureVector_comp,
    ReferenceIsometry.applyPureVector, ReferenceIsometry.applyAmp,
    ReferenceIsometry.prod, directZeroIso,
    fqswAliceOutputToBobInputEquiv, fqswBobOutputToFinalEquiv,
    coherentMergingAliceInput, fqswSourceToAliceInputEquiv,
    ReferenceIsometry.ofInjective, ReferenceIsometry.idIso,
    Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.kronecker, Matrix.kroneckerMap, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type,
    PureVector.maximallyEntangledOfEmbedding] using hamp

/-- Direct transfer has exactly zero normalized purified error. -/
theorem directTransferMerging_purifiedError
    {a : Type u} {ap : Type v} {r : Type w}
    [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap]
    [Fintype r] [DecidableEq r]
    (χ : PureVector (Prod (Prod ap a) r)) :
    (directTransferMerging χ).purifiedError = 0 := by
  unfold CoherentMergingOneShotProtocol.purifiedError
  rw [CoherentMergingOneShotProtocol.outputState,
    CoherentMergingOneShotProtocol.targetState,
    directTransferMerging_outputPureVector]
  exact State.purifiedDistance_self _

/-- Send the compressed support with zero ebit gain, for any ambient pair size. -/
def LocalBranch.supportTransfer {a ap r : Type}
    [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
    (ψ : PureVector (Prod (Prod a ap) r)) (E : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    LocalBranch ψ (stateSplittingSourceSupport ψ) (Nat.zero_le E) ε := by
  let j : stateSplittingSourceSupport ψ := Classical.choice
    (coherentMergingSourceSupport_nonempty (stateSplittingMergingSource ψ))
  let i : a := Classical.choice ψ.nonempty_kept
  exact LocalBranch.ofMerging (Nat.zero_le E)
    (directTransferMerging (stateSplittingMergingSource ψ)) (j, i) j
    ((directTransferMerging_purifiedError _).le.trans hε)

end

end QIT.SplittingReversal
