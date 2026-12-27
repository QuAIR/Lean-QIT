/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.BranchReadout
public import QIT.Protocols.StateSplitting.PairReadout
public import QIT.Protocols.StateSplitting.Payload
public import QIT.Protocols.StateSplitting.CommonEnvironment

/-!
# Physical splitting branches with a common payload

The merging error is unchanged by reading out the entangled pair, reversing the local
isometries and padding the message. All extra tags are kept locally. The environments
may depend on the branch at this stage, and each has a distinguished pure basis state.
-/

@[expose] public section

namespace QIT.SplittingReversal

noncomputable section

variable {a ap r q et Q : Type}
variable [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap]
variable [Fintype r] [DecidableEq r] [Fintype q] [DecidableEq q]
variable [Fintype et] [DecidableEq et] [Fintype Q] [DecidableEq Q]
variable {g E : ℕ} {ψ : PureVector (Prod (Prod a ap) r)} {ε : ℝ}

/-- A pair of local operations and the ideal error guarantee, before aligning
the two environment types across branches. -/
structure LocalBranch (ψ : PureVector (Prod (Prod a ap) r))
    (q : Type) [Fintype q] [DecidableEq q] (h : g ≤ E) (ε : ℝ) where
  ga : Type
  gb : Type
  [fa : Fintype ga]
  [da : DecidableEq ga]
  [fb : Fintype gb]
  [db : DecidableEq gb]
  u : ga
  v : gb
  alice : ReferenceIsometry (Prod (Fin (2 ^ E)) (Prod a ap)) (Prod (Prod a ga) q)
  bob : ReferenceIsometry (Prod (Fin (2 ^ E)) q) (Prod ap gb)
  error_le : ∀ {ea eb pa pb : Type} [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
    (R : EmbezzlingResource ea eb pa pb),
    (branchCoreOutput alice bob (R.paddedMaximallyEntangled h) ψ).state.toSubnormalized.purifiedDistance
      (taggedBranchTarget u v ψ).state.toSubnormalized ≤ ε

attribute [instance] LocalBranch.fa LocalBranch.da LocalBranch.fb LocalBranch.db

namespace LocalBranch

private theorem tag_payload {ga gb : Type} [Fintype ga] [DecidableEq ga]
    [Fintype gb] [DecidableEq gb] (u : ga) (v : gb) :
    payloadTargetAssoc Q (taggedBranchTarget u v ψ) =
      taggedBranchTarget u (v, (none : Option Q)) ψ := by
  apply PureVector.amp_ext
  rintro ⟨⟨⟨i, x⟩, j, y, k⟩, l⟩
  rw [payloadTargetAssoc_amp, taggedBranchTarget_amp, taggedBranchTarget_amp]
  cases k <;> simp [basisPureVectorAt_amp]

/-- Extend the payload without changing the branch error or the number of extracted pairs. -/
def pad {h : g ≤ E} (L : LocalBranch ψ q h ε) (V : ReferenceIsometry q Q) (j : q) :
    LocalBranch ψ Q h ε where
  ga := L.ga
  gb := Prod L.gb (Option Q)
  u := L.u
  v := (L.v, none)
  alice := payloadAlice V L.alice
  bob := payloadBobAssoc V j L.bob
  error_le := by
    intro ea eb pa pb _ _ _ _ _ _ _ _ _ R
    rw [← tag_payload, branchCoreOutput_payloadAssoc_purifiedDistance]
    exact L.error_le R

set_option synthInstance.maxSize 1024 in
/-- Reverse a concrete merging circuit on the full extracted register. The reference
is untouched and neither readout tag is transmitted. -/
def ofMerging (h : g ≤ E)
    (C : CoherentMergingOneShotProtocol (stateSplittingMergingSource ψ) q (Fin (2 ^ g)) et)
    (j₀ : Prod q a) (j₁ : stateSplittingSourceSupport ψ) (he : C.purifiedError ≤ ε) :
    LocalBranch ψ q h ε where
  ga := Prod (ReversalGA a ap et) (Option (Fin (2 ^ E)))
  gb := Prod (ReversalGB q (Fin (2 ^ g))) (Option (Fin (2 ^ E)))
  u := (none, none)
  v := (none, none)
  alice := regroupAliceEnvironment (withAliceReadout (reversalPairAlice C h) (reversalAlice C j₀))
  bob := regroupBobEnvironment (withReadout (extractedReadout g E h) (reversalBob C j₁))
  error_le := by
    intro ea eb pa pb _ _ _ _ _ _ _ _ _ R
    let X := branchCoreOutput (reversalAlice C j₀) (reversalBob C j₁) (reversalPair C) ψ
    rw [regroup_purifiedDistance _ _ _ _ X]
    · change X.state.toSubnormalized.purifiedDistance
        (reversalCanonicalTarget ψ).state.toSubnormalized ≤ ε
      exact (branchCoreOutput_reversal_error C j₀ j₁).le.trans he
    · intro i j s
      unfold X
      rw [branchCoreOutput_readout_amp, branchCoreOutput_amp]
      simp only [reversalPair_readout_amp_ite, and_self, ite_true]

/-- In a branch that sends the entire transferred register, request zero pairs.
Both idle extracted halves then have a deterministic basis state. -/
def direct (ψ : PureVector (Prod (Prod a ap) r)) (E : ℕ) (hε : 0 ≤ ε) :
    LocalBranch ψ ap (Nat.zero_le E) ε where
  ga := Fin (2 ^ E)
  gb := Fin (2 ^ E)
  u := ebitFallback E
  v := ebitFallback E
  alice := directBranchAlice a ap _
  bob := directBranchBob ap _
  error_le := by
    intro ea eb pa pb _ _ _ _ _ _ _ _ _ R
    have hχ : R.paddedMaximallyEntangled (Nat.zero_le E) =
        (basisPureVectorAt (ebitFallback E)).prod (basisPureVectorAt (ebitFallback E)) := by
      apply PureVector.amp_ext
      rintro ⟨i, j⟩
      rw [paddedMaximallyEntangled_zero_amp, PureVector.prod_amp, basisPureVectorAt_amp,
        basisPureVectorAt_amp]
    rw [branchCoreOutput_direct, hχ, taggedBranchTarget, SubnormalizedState.purifiedDistance_self]
    exact hε

end LocalBranch

end

end QIT.SplittingReversal
