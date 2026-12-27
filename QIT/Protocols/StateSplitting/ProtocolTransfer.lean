/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.LocalProtocol
public import QIT.Protocols.StateSplitting.FixedReference
public import QIT.Information.Entropy.Log2Lemmas

/-!
# Transferring an actual circuit from a smoothed source

With an unchanged reference marginal, Alice can first apply the Uhlmann isometry.
For unrestricted smoothing, the same circuit incurs two radii, one at each endpoint.
Both constructions keep the resource and transmitted register. Minimizing the cardinality of
that register removes the approximation slack without assuming an entropy optimizer.
-/

@[expose] public section

namespace QIT.SplittingLocalProtocol

open QIT.SubnormalizedState QIT.SpectralBinning QIT.SplittingFixedReference QIT.SplittingSmoothing
open scoped ComplexOrder MatrixOrder

noncomputable section

section Circuit

variable {a ap r q tA tB ea eb pa pb : Type*}
variable [Fintype a] [DecidableEq a] [Nonempty a] [Fintype ap] [DecidableEq ap]
variable [Fintype r] [DecidableEq r] [Fintype q] [DecidableEq q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable {φ : PureVector (Prod (Prod a ap) r)} {w : ℝ}

/-- Run the same physical operations on another source, allowing its weight to change. -/
def changeSource (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb φ w)
    (ψ : PureVector (Prod (Prod a ap) r)) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ t where
  weight_nonneg := ht
  weight_le_one := ht'
  resource := P.resource
  aliceOperation := P.aliceOperation
  bobOperation := P.bobOperation
  realization := P.realization
  realization_map := P.realization_map

/-- The same circuit works with the two-radius guarantee even if the reference changes. -/
theorem changeSource_purifiedError_le
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb φ w)
    (ψ : PureVector (Prod (Prod a ap) r)) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {ρ : ℝ} (h : (ofStateScale ψ.state t ht ht').purifiedBall ρ P.sourceState) :
    (changeSource P ψ ht ht').purifiedError ≤ P.purifiedError + 2 * ρ := by
  unfold StateSplittingProtocol.purifiedError
  rw [outputState_eq_apply_aliceInducedMap, outputState_eq_apply_aliceInducedMap P]
  exact purifiedDistance_transfer_le _ P.sourceState _
    (MatrixMap.traceNonincreasingCP_kron_id (a := r) (aliceInducedMap_traceNonincreasingCP P))
    h le_rfl

/-- Alice precomposes the protocol with an isometry taking the original to the candidate.
This pays just one smoothing radius, at the output. -/
theorem precomposedProtocol_purifiedError_le
    (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb φ w)
    (ψ : PureVector (Prod (Prod a ap) r)) (V : ReferenceIsometry (Prod a ap) (Prod a ap))
    (hφ : φ = V.applyPureVector ψ) {ρ : ℝ}
    (h : (ofStateScale ψ.state w P.weight_nonneg P.weight_le_one).purifiedBall ρ P.sourceState) :
    (precomposedProtocol P ψ V).purifiedError ≤ P.purifiedError + ρ := by
  unfold StateSplittingProtocol.purifiedError
  rw [outputState_eq_apply_aliceInducedMap, outputState_eq_apply_aliceInducedMap P]
  simp only [aliceInducedMap_precomposedProtocol]
  exact (scaled_single_radius_AliceLocal_transfer ψ φ V hφ (aliceInducedMap P)
    (aliceInducedMap_traceNonincreasingCP P) P.weight_nonneg P.weight_le_one le_rfl).trans
    (add_le_add le_rfl h)

end Circuit

/-- A witness keeps its own register types, finite bases, and literal wire cardinality. -/
inductive SplitsWithCard {a ap r : Type}
    [Fintype a] [DecidableEq a] [Nonempty a] [Fintype ap] [DecidableEq ap]
    [Fintype r] [DecidableEq r] (ψ : PureVector (Prod (Prod a ap) r))
    (t η : ℝ) (δ : WithTop ℝ) : ℕ → Prop where
  | intro {q tA tB ea eb pa pb : Type} [Fintype q] [DecidableEq q] [Nonempty q]
      [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
      [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
      [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
      (P : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ t)
      (herr : P.purifiedError ≤ η) (hacc : (P.resource.accuracy : WithTop ℝ) ≤ δ) :
      SplitsWithCard ψ t η δ (Fintype.card q)

variable {a ap r : Type} [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap]
variable [Fintype r] [DecidableEq r]

/-- A physical protocol with simultaneous bounds on its error, wire and embezzling
accuracy. The default leaves the resource accuracy unconstrained. -/
def CanSplit [Nonempty a] (ψ : PureVector (Prod (Prod a ap) r)) (t η cost : ℝ)
    (δ : WithTop ℝ := ⊤) : Prop :=
  ∃ k : ℕ, SplitsWithCard ψ t η δ k ∧ log2 (k : ℝ) ≤ cost

/-- The same protocol witnesses any weaker resource requirement. -/
theorem CanSplit.mono_accuracy [Nonempty a] {ψ : PureVector (Prod (Prod a ap) r)}
    {t η cost : ℝ} {δ δ' : WithTop ℝ} (h : CanSplit ψ t η cost δ) (hle : δ ≤ δ') :
    CanSplit ψ t η cost δ' := by
  obtain ⟨k, hw, hc⟩ := h
  refine ⟨k, ?_, hc⟩
  cases hw with
  | intro P he ha => exact .intro P he (ha.trans hle)

/-- Discreteness of the wire dimension suffices to remove arbitrary positive slack. -/
theorem canSplit_of_forall_pos [Nonempty a] {ψ : PureVector (Prod (Prod a ap) r)}
    {t η cost : ℝ} {d : WithTop ℝ} (h : ∀ δ : ℝ, 0 < δ → CanSplit ψ t η (cost + δ) d) :
    CanSplit ψ t η cost d := by
  classical
  obtain ⟨k, hk, _⟩ := h 1 one_pos
  have hex : ∃ m, SplitsWithCard ψ t η d m := ⟨k, hk⟩
  have hmin := Nat.find_spec hex
  have hpos : ∀ m, SplitsWithCard ψ t η d m → 0 < m := by
    rintro _ ⟨P, _, _⟩
    exact Fintype.card_pos
  refine ⟨Nat.find hex, hmin, ?_⟩
  by_contra! hlt
  obtain ⟨m, hm, hcost⟩ := h ((log2 (Nat.find hex : ℝ) - cost) / 2) (by linarith)
  have hm' := log2_mono_of_pos (Nat.cast_pos.mpr (hpos _ hmin))
    (Nat.cast_le.mpr (Nat.find_min' hex hm) : (Nat.find hex : ℝ) ≤ m)
  linarith

end

end QIT.SplittingLocalProtocol
