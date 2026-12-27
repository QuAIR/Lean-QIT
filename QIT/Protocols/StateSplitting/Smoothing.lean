/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.ProtocolTransfer

/-!
# Smoothing a family of state-splitting circuits

The smoothing problem in [BertaChristandlRenner2009Qrst, QRST_v18.tex:392-411]
admits two different guarantees. Retaining the reference marginal allows one radius in the
error bound. For the unrestricted ball we pay two radii and retain the ordinary smooth
max-information in the communication bound. Neither result assumes attainment of an infimum.
-/

@[expose] public section

namespace QIT.SplittingLocalProtocol

open QIT.SubnormalizedState QIT.SpectralBinning QIT.SplittingFixedReference QIT.SplittingSmoothing

noncomputable section

variable {a ap r : Type} [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap]
variable [Fintype r] [DecidableEq r]

/-- The register, resource and local channels can depend on the input and weight. -/
def SplittingFamily (a ap r : Type) [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r] (η overhead : ℝ)
    (d : WithTop ℝ := ⊤) : Prop :=
  ∀ (φ : PureVector (Prod (Prod a ap) r)) (w : ℝ) (hw : 0 < w) (hw' : w ≤ 1),
    CanSplit φ w η
      ((stateSplittingAPrimeRMarginal (ofStateScale φ.state w hw.le hw')).maxInformationReal / 2 +
        overhead) d

variable (ψ : PureVector (Prod (Prod a ap) r)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
variable {ρ η overhead : ℝ} {d : WithTop ℝ}

/-- Transfer the family to the padded original by precomposing Alice's operation.
The only error increment is the distance from the lifted candidate to the original. -/
theorem canSplit_fixedReference_of_family
    (hρ : 0 ≤ ρ) (hdom : ρ < Real.sqrt
      (stateSplittingAPrimeRMarginal (ofStateScale ψ.state t ht0 ht1)).matrix.trace.re)
    (family : SplittingFamily (ACPlusReference ap r a) ap r η overhead d) :
    CanSplit (qrstPaddedOriginalPure ψ) t (η + ρ)
      (fixedRSmoothMaxInformationReal
        (stateSplittingAPrimeRMarginal (ofStateScale ψ.state t ht0 ht1)) ρ / 2 + overhead) d := by
  apply canSplit_of_forall_pos
  intro δ hδ
  obtain ⟨τ, hp, φ, _, hmarg, hball, hcost, ht, _, V, hV⟩ :=
    exists_lifted_fixedRMarginal_candidate_with_cost_bound ψ t ht0 ht1 hρ hdom hδ
  obtain ⟨k, hw, hc⟩ := family φ _ hp τ.trace_le_one
  rw [hmarg] at hc
  subst t
  refine ⟨k, ?_, by linarith⟩
  cases hw with
  | intro P he ha =>
    exact .intro (precomposedProtocol P _ V)
      ((precomposedProtocol_purifiedError_le P _ V hV hball).trans (add_le_add he le_rfl)) ha

/-- Unrestricted smoothing, including candidates of a different trace. This is the version
suitable for the uniform smooth max-information AEP. -/
theorem canSplit_smooth_of_family [Nonempty ap] [Nonempty r]
    (hρ : 0 ≤ ρ) (hdom : ρ < Real.sqrt
      (stateSplittingAPrimeRMarginal (ofStateScale ψ.state t ht0 ht1)).matrix.trace.re)
    (family : SplittingFamily (ACPlusReference ap r a) ap r η overhead d) :
    CanSplit (qrstPaddedOriginalPure ψ) t (η + 2 * ρ)
      (smoothMaxInformationReal
        (stateSplittingAPrimeRMarginal (ofStateScale ψ.state t ht0 ht1)) ρ hρ / 2 + overhead) d := by
  apply canSplit_of_forall_pos
  intro δ hδ
  obtain ⟨τ, hτ, hcost⟩ := exists_purifiedBall_maxInformationReal_le_smooth_add _ hρ
    ((smoothMaxInformationE_ne_bot_iff_sqrt_trace_lt _ hρ).mpr hdom) hδ
  have hp := SubnormalizedState.purifiedBall_trace_pos_of_lt_sqrt_trace _ τ hdom hτ
  obtain ⟨φ, hmarg, hball⟩ := exists_qrst_scaledPureSource_of_purifiedBall ψ t ht0 ht1 hτ hp
  obtain ⟨k, hw, hc⟩ := family φ _ hp τ.trace_le_one
  rw [hmarg] at hc
  refine ⟨k, ?_, by linarith⟩
  cases hw with
  | intro P he ha =>
    exact .intro (changeSource P _ ht0 ht1)
      ((changeSource_purifiedError_le P _ ht0 ht1 hball).trans (add_le_add he le_rfl)) ha

end

end QIT.SplittingLocalProtocol
