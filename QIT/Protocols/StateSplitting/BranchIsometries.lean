/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.ExtractedReadout

/-!
# Reversed merging as two local branch operations

Alice acts on her half of the extracted state and the source. Bob acts only on
the transmitted register and his own half. The pure output has an explicit
environment on each side, including on components outside the merging image.
-/

@[expose] public section

namespace QIT.SplittingReversal

open CorePackaging

noncomputable section

universe u v w x y z u₁ u₂ u₃

variable {a : Type u} {ap : Type v} {r : Type w}
variable [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]

section Core

variable {ca : Type u₁} {cb : Type u₂} {ao : Type u₃} {m : Type z} {bo : Type y}
variable [Fintype ca] [DecidableEq ca] [Fintype cb] [DecidableEq cb]
variable [Fintype ao] [DecidableEq ao] [Fintype m] [DecidableEq m]
variable [Fintype bo] [DecidableEq bo]

/-- Regroup a source-plus-entanglement input so Alice's isometry acts on the
left factor and Bob's untouched register and reference are spectators. -/
def branchCoreInputEquiv (ca : Type u₁) (cb : Type u₂) (a : Type u)
    (ap : Type v) (r : Type w) :
    Prod (Prod ca cb) (Prod (Prod a ap) r) ≃
      Prod (Prod ca (Prod a ap)) (Prod cb r) where
  toFun z := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  invFun z := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Hand Alice's message to Bob while keeping the reference at Bob's side. -/
def branchCoreMidEquiv (ao : Type u₃) (m : Type z) (cb : Type u₂)
    (r : Type w) :
    Prod (Prod ao m) (Prod cb r) ≃ Prod (Prod cb m) (Prod ao r) where
  toFun z := ((z.2.1, z.1.2), (z.1.1, z.2.2))
  invFun z := ((z.2.1, z.1.2), (z.1.1, z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Restore the conventional `(A B) R` wire order. -/
def branchCoreOutputEquiv (ao : Type u₃) (bo : Type y) (r : Type w) :
    Prod bo (Prod ao r) ≃ Prod (Prod ao bo) r where
  toFun z := ((z.2.1, z.1), z.2.2)
  invFun z := (z.1.2, (z.1.1, z.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The catalyst-free local branch circuit associated with a pair of branch
isometries acting on a common extracted register `ca = cb`. -/
def branchCoreIsometry
    (VA : ReferenceIsometry (Prod ca (Prod a ap)) (Prod ao m))
    (VB : ReferenceIsometry (Prod cb m) bo) :
    ReferenceIsometry (Prod (Prod ca cb) (Prod (Prod a ap) r))
      (Prod (Prod ao bo) r) :=
  (ReferenceIsometry.ofEquiv (branchCoreOutputEquiv ao bo r)).comp
    ((VB.prod (ReferenceIsometry.idIso (Prod ao r))).comp
      ((ReferenceIsometry.ofEquiv (branchCoreMidEquiv ao m cb r)).comp
        ((VA.prod (ReferenceIsometry.idIso (Prod cb r))).comp
          (ReferenceIsometry.ofEquiv (branchCoreInputEquiv ca cb a ap r)))))

/-- The catalyst-free branch output on a shared entangled state `χ` between
the two extracted registers and the pure source `ψ`. -/
def branchCoreOutput
    (VA : ReferenceIsometry (Prod ca (Prod a ap)) (Prod ao m))
    (VB : ReferenceIsometry (Prod cb m) bo)
    (χ : PureVector (Prod ca cb))
    (ψ : PureVector (Prod (Prod a ap) r)) :
    PureVector (Prod (Prod ao bo) r) :=
  (branchCoreIsometry VA VB).applyToPureVector (χ.prod ψ)

end Core

variable {q : Type x} {e : Type y} {et : Type z}
variable [Fintype q] [DecidableEq q] [Fintype e] [DecidableEq e] [Nonempty e] [Fintype et]
variable [DecidableEq et]
variable {ψ : PureVector (Prod (Prod a ap) r)}

/-- Alice's input in the order required by the inverse of the merging decoder. -/
def reversalAliceInput (et a ap : Type*) :
    Prod et (Prod a ap) ≃ Prod (Prod ap a) et where
  toFun z := ((z.2.2, z.2.1), z.1)
  invFun z := (z.2, z.1.2, z.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The message is the last factor in the branch operation. -/
def reversalAliceOutput (q a ga : Type*) :
    Prod (Prod q a) ga ≃ Prod (Prod a ga) q where
  toFun z := ((z.1.2, z.2), z.1.1)
  invFun z := ((z.2, z.1.1), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (C : CoherentMergingOneShotProtocol (stateSplittingMergingSource ψ) q e et)
variable (j₀ : Prod q a) (j₁ : stateSplittingSourceSupport ψ)

/-- Alice reverses the merging decoder and sends exactly its former input message. -/
def reversalAlice :
    ReferenceIsometry (Prod et (Prod a ap)) (Prod (Prod a (ReversalGA a ap et)) q) :=
  (ReferenceIsometry.ofEquiv (reversalAliceOutput q a _)).comp
    ((coIsoStinespring C.bobIsometry j₀).comp
      (ReferenceIsometry.ofEquiv (reversalAliceInput et a ap)))

/-- Bob reverses the merging encoder and embeds the source support back into its space. -/
def reversalBob : ReferenceIsometry (Prod e q) (Prod ap (ReversalGB q e)) :=
  ((coherentMergingSupportIsometry (stateSplittingMergingSource ψ)).prod
    (ReferenceIsometry.idIso _)).comp
    ((coIsoStinespring C.aliceIsometry j₁).comp (ReferenceIsometry.ofEquiv (Equiv.prodComm e q)))

/-- The extracted pair in Alice-first order, including the embedding into her larger space. -/
def reversalPair : PureVector (Prod et e) :=
  (PureVector.maximallyEntangledOfEmbedding C.ebitEmbedding
    C.ebitEmbedding_injective).reindex (Equiv.prodComm e et)

private theorem prod_id_applyPureVector {A B S T : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] (V : ReferenceIsometry A B) (χ : PureVector (Prod (Prod A S) T)) :
    (V.prod (ReferenceIsometry.idIso S)).applyPureVector χ =
      (V.applyPureVector (χ.reindex (Equiv.prodAssoc A S T))).reindex (Equiv.prodAssoc B S T).symm := by
  rw [← applyToPureVector_prod_id, applyToPureVector_prod_id2]

set_option synthInstance.maxSize 512 in
/-- The two local operations realize the explicit reversed isometry on the ideal input. -/
theorem branchCoreOutput_reversal :
    branchCoreOutput (reversalAlice C j₀) (reversalBob C j₁) (reversalPair C) ψ =
      (explicitReversalIsometry C j₀ j₁).applyToPureVector (reversalIdealInput C) := by
  unfold branchCoreOutput branchCoreIsometry reversalAlice reversalBob explicitReversalIsometry
  simp only [applyToPureVector_comp, applyToPureVector_ofEquiv, prod_id_applyPureVector,
    applyToPureVector_prod_id, ReferenceIsometry.applyPureVector_comp, ofEquiv_applyPureVector,
    reversalIdealInput_eq]
  apply PureVector.amp_ext
  rintro ⟨⟨⟨i, g⟩, j, h⟩, l⟩
  simp only [PureVector.reindex_amp, ReferenceIsometry.applyPureVector_amp,
    ReferenceIsometry.applyAmp, Matrix.mulVec, dotProduct, PureVector.prod_amp,
    reversalPair, branchCoreInputEquiv, branchCoreMidEquiv, branchCoreOutputEquiv,
    reversalAliceInput, reversalAliceOutput, reversalMidEquiv, reversalOutEquiv,
    stateSplittingInputEquiv, Equiv.coe_fn_symm_mk, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.map,
    Equiv.refl_symm, Equiv.refl_apply, Equiv.prodAssoc_symm_apply, Equiv.symm_symm,
    Equiv.prodAssoc_apply]
  refine Finset.sum_congr rfl fun _ _ ↦ congrArg (_ * ·) ?_
  refine Finset.sum_congr rfl fun _ _ ↦ congrArg (_ * ·) ?_
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg (_ * ·) (mul_comm _ _)

set_option synthInstance.maxSize 512 in
/-- The local branch incurs precisely the original merging error against a
fixed pair of environment tags. -/
theorem branchCoreOutput_reversal_error :
    (branchCoreOutput (reversalAlice C j₀) (reversalBob C j₁)
      (reversalPair C) ψ).state.toSubnormalized.purifiedDistance
        (reversalCanonicalTarget ψ).state.toSubnormalized = C.purifiedError := by
  rw [branchCoreOutput_reversal, explicitReversal_purifiedDistance_eq]

end

end QIT.SplittingReversal
