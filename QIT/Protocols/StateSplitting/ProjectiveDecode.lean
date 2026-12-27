/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.CommonEnvironment
public import QIT.Protocols.StateSplitting.SpectralBinning

/-!
# Projective decoding for splitting branches

The projectors used to prepare the source branches also decode the label on
Bob's side. Tensoring them with the identity on Bob's local environment
preserves the tagged ideal vectors, including the unchanged catalyst.
-/

@[expose] public section

namespace QIT.SplittingReversal

noncomputable section

variable {ea eb pa pb ι a ap r GA GB Q : Type*}
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a]
variable [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
variable [Fintype GA] [DecidableEq GA] [Fintype GB] [DecidableEq GB]
variable [Fintype Q] [DecidableEq Q]

variable (P : CoherentEmbezzlingProtocol ea eb pa pb ι a ap r (Prod a GA) Q (Prod ap GB))
variable (D : ProjectiveMeasurement ι ap)

/-- For positive branch weights, a coherent projective preparation implies
support on the corresponding measurement outcome. -/
theorem source_support_of_flagging (φ : PureVector (Prod (Prod a ap) r))
    (hflag : ∀ i s t l, (Real.sqrt (P.weights i / P.weightNormalizer) : ℂ) *
      (P.sourceBranch i).amp ((s, t), l) = ∑ z, D.effects i t z * φ.amp ((s, z), l))
    (hpos : ∀ i, 0 < P.weights i) :
    ∀ i s t l, ∑ z, D.effects i t z * (P.sourceBranch i).amp ((s, z), l) =
      (P.sourceBranch i).amp ((s, t), l) := by
  intro i s t l
  let c : ℂ := Real.sqrt (P.weights i / P.weightNormalizer)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (div_pos (hpos i) P.weightNormalizer_pos)).ne'
  let v : ap → ℂ := fun z ↦ φ.amp ((s, z), l)
  apply mul_left_cancel₀ hc
  calc
    _ = (D.effects i).mulVec ((D.effects i).mulVec v) t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [mul_left_comm]
      exact congrArg (D.effects i t z * ·) (hflag i s z l)
    _ = (D.effects i).mulVec v t := by rw [Matrix.mulVec_mulVec, D.idempotent]
    _ = _ := (hflag i s t l).symm

/-- Decode the label using the source projectors on the transferred system,
acting trivially on the environment. The fallback is used outside the image. -/
def projectiveDecode [Nonempty ap] (x : GA) (y : GB)
    (hcanon : ∀ i, P.targetBranch i = taggedBranchTarget x y (P.sourceBranch i))
    (hsupport : ∀ i s t l, ∑ z, D.effects i t z * (P.sourceBranch i).amp ((s, z), l) =
      (P.sourceBranch i).amp ((s, t), l)) :
    CoherentEmbezzlingDecode P where
  projector := D.jointEffect
  hermitian := (D.jointMeasurement (b := GB)).isHermitian
  idempotent := D.jointEffect_idempotent
  complete := D.sum_jointEffect
  fallback := (Classical.choice inferInstance, y)
  target_support := by
    rintro i ⟨t, h⟩ ⟨⟨⟨s, g⟩, l⟩, cat⟩
    simp only [CoherentEmbezzlingProtocol.targetBranchOutput, hcanon i,
      PureVector.reindex_amp, coherentBranchLayoutEquiv, Equiv.coe_fn_symm_mk,
      PureVector.prod_amp, Fintype.sum_prod_type, taggedBranchTarget_amp]
    let c := (basisPureVectorAt x).amp g * (basisPureVectorAt y).amp h
    have he (z : ap) :
        ∑ h' : GB, D.jointEffect i (t, h) (z, h') *
          ((basisPureVectorAt x).amp g * (basisPureVectorAt y).amp h' *
            (P.sourceBranch i).amp ((s, z), l) * P.resource.state.amp cat) =
          c * (D.effects i t z * (P.sourceBranch i).amp ((s, z), l)) *
            P.resource.state.amp cat := by
      simp [ProjectiveMeasurement.jointEffect, Matrix.kronecker, Matrix.kroneckerMap,
        Matrix.one_apply, c]
      split_ifs <;> ring
    simp only [he, ← Finset.sum_mul, ← Finset.mul_sum, hsupport i s t l]
    rfl

end

end QIT.SplittingReversal
