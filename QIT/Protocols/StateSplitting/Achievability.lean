/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.SpectralEnsemble

/-!
# One-shot state splitting with an embezzling resource

For [BertaChristandlRenner2009Qrst, QRST_v18.tex:392-411], preserving the
reference marginal allows a single smoothing radius. With unrestricted
smoothing the nearby purification can have a different reference marginal.
The two applications of the triangle inequality then charge two radii.
Both protocols use an embezzling resource of accuracy at most δ.
The reverse Shannon construction can absorb the second radius.
-/

@[expose] public section

namespace QIT.SplittingLocalProtocol

open SubnormalizedState SpectralBinning SplittingFixedReference SplittingReversal

variable {a ap r : Type} [Fintype a] [DecidableEq a] [Nonempty a]
variable [Fintype ap] [DecidableEq ap] [Nonempty ap] [Fintype r] [DecidableEq r] [Nonempty r]
variable {ε δ ρ : ℝ}
variable (ψ : PureVector (Prod (Prod a ap) r)) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
variable (hd : 2 ≤ Fintype.card ap) (hε : 0 < ε) (hε' : ε ≤ 1) (hδ : 0 < δ)
variable (hρ : 0 ≤ ρ) (hdom : ρ < Real.sqrt
  (stateSplittingAPrimeRMarginal (ofStateScale ψ.state t ht ht')).matrix.trace.re)

include hd hε hε' hδ hρ hdom in
/-- Fixed reference marginal, one smoothing radius and the original kept register. -/
theorem fixedReference :
    CanSplit ψ t (ε + ρ + δ * log2 (Fintype.card ap : ℝ) +
      (Fintype.card ap : ℝ) ^ (-(1 / 2) : ℝ))
      (fixedRSmoothMaxInformationReal (stateSplittingAPrimeRMarginal
        (ofStateScale ψ.state t ht ht')) ρ / 2 + 2 * log2 (1 / ε) + 4 +
          log2 (log2 (Fintype.card ap : ℝ))) δ :=
  fixedReference_of_normalized ψ t ht ht' hd hε hε' hδ hρ hdom (normalizedSplitting hd)

include hd hε hε' hδ hρ hdom in
/-- Unrestricted smooth max-information, two radii and the original kept register. -/
theorem smooth :
    CanSplit ψ t (ε + 2 * ρ + δ * log2 (Fintype.card ap : ℝ) +
      (Fintype.card ap : ℝ) ^ (-(1 / 2) : ℝ))
      (smoothMaxInformationReal (stateSplittingAPrimeRMarginal
        (ofStateScale ψ.state t ht ht')) ρ hρ / 2 + 2 * log2 (1 / ε) + 4 +
          log2 (log2 (Fintype.card ap : ℝ))) δ :=
  smooth_of_normalized ψ t ht ht' hd hε hε' hδ hρ hdom (normalizedSplitting hd)

include hd hε hε' hδ hρ hdom in
/-- Both smoothing conventions, with the same communication overhead. -/
theorem achievability :
    CanSplit ψ t (ε + ρ + δ * log2 (Fintype.card ap : ℝ) +
      (Fintype.card ap : ℝ) ^ (-(1 / 2) : ℝ))
      (fixedRSmoothMaxInformationReal (stateSplittingAPrimeRMarginal
        (ofStateScale ψ.state t ht ht')) ρ / 2 + 2 * log2 (1 / ε) + 4 +
          log2 (log2 (Fintype.card ap : ℝ))) δ ∧
    CanSplit ψ t (ε + 2 * ρ + δ * log2 (Fintype.card ap : ℝ) +
      (Fintype.card ap : ℝ) ^ (-(1 / 2) : ℝ))
      (smoothMaxInformationReal (stateSplittingAPrimeRMarginal
        (ofStateScale ψ.state t ht ht')) ρ hρ / 2 + 2 * log2 (1 / ε) + 4 +
          log2 (log2 (Fintype.card ap : ℝ))) δ :=
  ⟨fixedReference ψ t ht ht' hd hε hε' hδ hρ hdom, smooth ψ t ht ht' hd hε hε' hδ hρ hdom⟩

end QIT.SplittingLocalProtocol
