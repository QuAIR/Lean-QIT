/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Information.Entropy.Entropy
public import QIT.Information.Entropy.ConditionalEntropyConcavity
public import QIT.Information.Entropy.MutualInformationDPI
public import QIT.Information.AlickiFannesWinter
public import QIT.Coding.Classical.RandomnessDistribution
public import QIT.Coding.EntanglementAssisted.Basic

/-!
# Classical communication bound with shared entanglement

This module proves that a forward classical transcript `X` cannot transmit more
than `log₂ |X|` classical bits even when Alice and Bob share arbitrary
message-independent entanglement and apply arbitrary local quantum operations
[BertaChristandlRenner2009Qrst, QRST_v18.tex:607-609].

Key results:
- `cqState_marginalB_vonNeumann_le`: for any classical-quantum state `ρ_{XQ}`,
  `S(Q) ≤ S(XQ)` (equivalently `S(X | Q) ≥ 0`).
- `ClassicalTranscriptCode`: one-way entanglement-assisted classical
  communication over a finite classical transcript register `X` with a
  message-independent shared state `σ_{E_A E_B}`.
- `ClassicalTranscriptCode.mutualInformation_transcript_le_log_card`:
  `I(M : X E_B) ≤ log₂ |X|`.
- `ClassicalTranscriptCode.mutualInformation_decoded_le_log_card`:
  `I(M : M') ≤ log₂ |X|`.
- `ClassicalTranscriptCode.fano_log_card_le_transcript` and
  `ClassicalTranscriptCode.log_card_le_div_one_sub`: finite-code Fano bounds
  connecting maximal error `ε` to `log₂ |X|`.
- `Channel.completelyDephasing` and
  `Channel.completelyDephasing_entanglementAssistedInformation_le_log_card`:
  the ideal classical channel `Δ_X` satisfies `I(Δ_X) ≤ log₂ |X|`.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder NNReal

namespace QIT

universe u v w z

noncomputable section

/-! ## Classical-quantum conditional entropy nonnegativity -/

/-- For any classical-quantum state `ρ_{XQ} = ∑_x p_x |x⟩⟨x| ⊗ ρ_x`, the
quantum marginal entropy is bounded above by the joint entropy:
`S(Q) ≤ S(XQ)` (equivalently `S(X | Q) ≥ 0`). -/
theorem cqState_marginalB_vonNeumann_le
    {ι : Type u} {a : Type v} [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a]
    (E : Ensemble ι a) :
    E.averageState.vonNeumann ≤ E.cqState.vonNeumann := by
  have hconc := Ensemble.vonNeumann_average_le_shannon_add_sum E
  rw [cqState_vonNeumann E]
  linarith

/-- Any PSD matrix with zero trace is zero. -/
private theorem eq_zero_of_posSemidef_trace_eq_zero
    {a : Type u} [Fintype a] [DecidableEq a] {A : CMatrix a}
    (hA : A.PosSemidef) (htr : A.trace = 0) : A = 0 := by
  have hH := hA.isHermitian
  have heig_nonneg : ∀ i : a, 0 ≤ hH.eigenvalues i := hA.eigenvalues_nonneg
  have hsum_eig : ∑ i : a, hH.eigenvalues i = 0 := by
    have htr_eig := hH.trace_eq_sum_eigenvalues
    rw [htr] at htr_eig
    have hre := congrArg Complex.re htr_eig
    simpa using hre.symm
  have heig_zero : ∀ i : a, hH.eigenvalues i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => heig_nonneg j)).mp hsum_eig i (Finset.mem_univ i)
  have hspec := hH.spectral_theorem
  have hdiag_zero : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) = (0 : CMatrix a) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [heig_zero i]
    · simp [h]
  rw [hdiag_zero, map_zero] at hspec
  exact hspec

/-- Each diagonal block of a bipartite PSD matrix is PSD. -/
private theorem block_posSemidef
    {X : Type u} {Q : Type v} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]
    {A : CMatrix (Prod X Q)} (hA : A.PosSemidef) (x : X) :
    (Classical.block A x x).PosSemidef := by
  exact hA.submatrix (fun q => (x, q))

/-- Any bipartite state `ρ : State (Prod X Q)` that is block-diagonal in `X`
is the `cqState` of an `Ensemble X Q`. -/
private theorem exists_ensemble_cqState_eq_of_blockDiagonal
    {X : Type u} {Q : Type v} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]
    (ρ : State (Prod X Q))
    (hdiag : ∀ x₁ x₂ q₁ q₂, x₁ ≠ x₂ → ρ.matrix (x₁, q₁) (x₂, q₂) = 0) :
    ∃ E : Ensemble X Q, E.cqState = ρ := by
  have : Nonempty Q := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr : ρ.matrix.trace = 0 := by
      simp [Matrix.trace]
    have h1 := ρ.trace_eq_one
    rw [htr] at h1
    exact zero_ne_one h1
  let B : X → CMatrix Q := fun x => Classical.block ρ.matrix x x
  have hBpos : ∀ x : X, (B x).PosSemidef := fun x => block_posSemidef ρ.pos x
  have hBtr_nonneg : ∀ x : X, 0 ≤ ((B x).trace).re := fun x =>
    (hBpos x).trace_nonneg.1
  have hBtr_im : ∀ x : X, ((B x).trace).im = 0 := fun x =>
    (hBpos x).trace_nonneg.2.symm
  let p : X → ℝ≥0 := fun x => ⟨((B x).trace).re, hBtr_nonneg x⟩
  have hp_coe : ∀ x : X, (p x : ℝ) = ((B x).trace).re := fun _ => rfl
  have hp_sum : ∑ x : X, p x = 1 := by
    apply NNReal.eq
    push_cast
    have htr_sum : ∑ x : X, (B x).trace = 1 := by
      have h1 : ∑ x : X, (B x).trace = ρ.matrix.trace := by
        simp [B, Classical.block, Matrix.trace, Fintype.sum_prod_type]
      rw [h1, ρ.trace_eq_one]
    have hre := congrArg Complex.re htr_sum
    simpa [hp_coe] using hre
  let fallback : State Q := ρ.marginalB
  let states : X → State Q := fun x =>
    if hx : p x = 0 then fallback
    else
      { matrix := ((p x : ℝ)⁻¹ : ℝ) • B x
        pos := (hBpos x).smul (inv_nonneg.mpr (NNReal.coe_nonneg (p x)))
        trace_eq_one := by
          have hp_pos : (p x : ℝ) ≠ 0 := by exact_mod_cast hx
          have hBtr_eq : (B x).trace = ((p x : ℝ) : ℂ) := by
            apply Complex.ext
            · simp [hp_coe]
            · simp [hBtr_im x]
          rw [Matrix.trace_smul, Complex.real_smul, hBtr_eq]
          norm_cast
          exact inv_mul_cancel₀ hx }
  refine ⟨⟨p, hp_sum, states⟩, ?_⟩
  apply State.ext
  ext ⟨x₁, q₁⟩ ⟨x₂, q₂⟩
  simp only [Ensemble.cqState_matrix, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.single_apply]
  by_cases hx : x₁ = x₂
  · subst hx
    rw [Finset.sum_eq_single x₁]
    · simp only [and_self, ite_true, one_mul]
      by_cases hp0 : p x₁ = 0
      · have hBtr0 : (B x₁).trace = 0 := by
          apply Complex.ext
          · have hre : ((B x₁).trace).re = 0 := by
              have := congrArg NNReal.toReal hp0
              simpa [hp_coe] using this
            exact hre
          · exact hBtr_im x₁
        have hB0 : B x₁ = 0 := eq_zero_of_posSemidef_trace_eq_zero (hBpos x₁) hBtr0
        have hentry : ρ.matrix (x₁, q₁) (x₁, q₂) = 0 := by
          have h := congrArg (fun M : CMatrix Q => M q₁ q₂) hB0
          simpa [B, Classical.block] using h
        simp [hp0, hentry]
      · simp only [states, hp0, dite_false]
        rw [Matrix.smul_apply, NNReal.smul_def, Complex.real_smul, Complex.real_smul, ← mul_assoc]
        have hcancel : (((p x₁ : ℝ) : ℂ) * (((p x₁ : ℝ)⁻¹ : ℝ) : ℂ)) = 1 := by
          norm_cast
          exact mul_inv_cancel₀ hp0
        rw [hcancel, one_mul]
        rfl
    · intro x _ hne
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ x₁) h
  · have hzero : ∀ x : X, ¬(x = x₁ ∧ x = x₂) := fun x h => hx (h.1.symm.trans h.2)
    simp [hzero, hdiag x₁ x₂ q₁ q₂ hx]

/-- Reindexing equivalence `(M × (X × EB)) ≃ (X × (M × EB))`. -/
def transcriptRegroupEquiv (M : Type u) (X : Type v) (EB : Type z) :
    Prod M (Prod X EB) ≃ Prod X (Prod M EB) where
  toFun := fun ⟨m, x, e⟩ => ⟨x, m, e⟩
  invFun := fun ⟨x, m, e⟩ => ⟨m, x, e⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

/-- Core tripartite mutual-information bound for a classical transcript `X`:
if reindexing `ρ_{M (X E_B)}` to `X × (M × E_B)` yields a classical-quantum
state `E.cqState` whose `(M, E_B)` marginal is a product state `ρ_M ⊗ σ_{E_B}`,
then `I(M : X E_B)_ρ ≤ log₂ |X|`. -/
theorem mutualInformation_le_log_card_of_cqTranscript
    {M : Type u} {X : Type v} {EB : Type z}
    [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X] [Fintype EB] [DecidableEq EB]
    (ρ : State (Prod M (Prod X EB)))
    (E : Ensemble X (Prod M EB))
    (hre : ρ.reindex (transcriptRegroupEquiv M X EB) = E.cqState)
    (hprod : E.averageState = ρ.marginalA.prod ρ.marginalB.marginalB) :
    mutualInformation ρ ≤ log2 (Fintype.card X : ℝ) := by
  have hS_joint : E.averageState.vonNeumann ≤ ρ.vonNeumann := by
    calc
      E.averageState.vonNeumann ≤ E.cqState.vonNeumann := cqState_marginalB_vonNeumann_le E
      _ = (ρ.reindex (transcriptRegroupEquiv M X EB)).vonNeumann := by rw [hre]
      _ = ρ.vonNeumann := State.vonNeumann_reindex ρ (transcriptRegroupEquiv M X EB)
  have hS_prod : E.averageState.vonNeumann =
      ρ.marginalA.vonNeumann + ρ.marginalB.marginalB.vonNeumann := by
    rw [hprod, State.vonNeumann_prod]
  have hsub : 0 ≤ mutualInformation ρ.marginalB :=
    State.mutualInformation_nonneg ρ.marginalB
  have hS_X : ρ.marginalB.marginalA.vonNeumann ≤ log2 (Fintype.card X : ℝ) :=
    State.vonNeumann_le_log_card ρ.marginalB.marginalA
  unfold mutualInformation at hsub ⊢
  linarith

/-! ## Completely dephasing channel `Δ_X` -/

/-- The computational-basis projective POVM on a finite register `X`. -/
def computationalBasisPOVM (X : Type u) [Fintype X] [DecidableEq X] : POVM X X where
  effects x := Matrix.single x x (1 : ℂ)
  pos x := posSemidef_single x
  sum_eq_one := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      simp
    · have hzero : ∀ x : X, ¬(x = i ∧ x = j) := fun x hx => h (hx.1.symm.trans hx.2)
      simp [h, hzero]

/-- The completely dephasing (ideal classical) channel `Δ_X` on a finite
register `X`, sending `A ↦ diag(A_{x,x})`. -/
def Channel.completelyDephasing (X : Type u) [Fintype X] [DecidableEq X] :
    Channel X X :=
  Channel.measure (computationalBasisPOVM X)

/-- The entanglement-assisted mutual information of the ideal classical
(completely dephasing) channel `Δ_X` is at most `log₂ |X|`. -/
theorem Channel.completelyDephasing_entanglementAssistedInformation_le_log_card
    (X : Type u) [Fintype X] [DecidableEq X] [Nonempty X] :
    (Channel.completelyDephasing X).entanglementAssistedInformation ≤
      log2 (Fintype.card X : ℝ) := by
  unfold Channel.entanglementAssistedInformation
  refine csSup_le ⟨_, ⟨PureVector.maximallyEntangled (Equiv.refl X), rfl⟩⟩ ?_
  rintro _ ⟨ψ, rfl⟩
  unfold Channel.entanglementAssistedMutualInformation
  let ρ : State (Prod X X) := (Channel.completelyDephasing X).entanglementAssistedOutputState ψ
  let ρSwap : State (Prod X X) := ρ.reindex (Equiv.prodComm X X)
  have hdiag : ∀ x₁ x₂ r₁ r₂, x₁ ≠ x₂ → ρSwap.matrix (x₁, r₁) (x₂, r₂) = 0 := by
    intro x₁ x₂ r₁ r₂ hne
    change (((Channel.idChannel X).prod (Channel.completelyDephasing X)).map ψ.state.matrix)
      (r₁, x₁) (r₂, x₂) = 0
    simp only [Channel.completelyDephasing, Channel.prod, MatrixMap.kron,
      Channel.measure_map, Matrix.sum_apply, Matrix.smul_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    have hzero : ∀ x : X, ¬(x = x₁ ∧ x = x₂) := fun x h => hne (h.1.symm.trans h.2)
    simp [hzero]
  obtain ⟨E, hE⟩ := exists_ensemble_cqState_eq_of_blockDiagonal ρSwap hdiag
  have hmarg : E.averageState = ρ.marginalA := by
    have h1 : E.averageState = ρSwap.marginalB := by
      rw [← Ensemble.cqState_marginalB_eq_averageState E, hE]
    rw [h1]
    apply State.ext
    ext r₁ r₂
    simp [ρSwap, State.marginalA, State.marginalB, State.reindex,
      QIT.partialTraceA, QIT.partialTraceB]
  have hS_le : ρ.marginalA.vonNeumann ≤ ρ.vonNeumann := by
    calc
      ρ.marginalA.vonNeumann = E.averageState.vonNeumann := by rw [hmarg]
      _ ≤ E.cqState.vonNeumann := cqState_marginalB_vonNeumann_le E
      _ = ρSwap.vonNeumann := by rw [hE]
      _ = ρ.vonNeumann := State.vonNeumann_reindex ρ (Equiv.prodComm X X)
  have hS_X : ρ.marginalB.vonNeumann ≤ log2 (Fintype.card X : ℝ) :=
    State.vonNeumann_le_log_card ρ.marginalB
  change ρ.marginalA.vonNeumann + ρ.marginalB.vonNeumann - ρ.vonNeumann ≤
    log2 (Fintype.card X : ℝ)
  linarith

/-! ## Forward classical-transcript protocol with shared entanglement -/

/-- A one-way entanglement-assisted classical communication protocol over a
finite classical transcript register `X`.

Alice and Bob share a message-independent bipartite state `sharedState` on
`EA × EB`.  To send message `m : M`, Alice applies the POVM `encoder m` to her
share `EA` and transmits the classical outcome `x : X` to Bob, who decodes
using an outcome-conditioned POVM `decoder x` on `EB`. -/
structure ClassicalTranscriptCode
    (M : Type u) [Fintype M] [DecidableEq M] [Nonempty M]
    (X : Type v) [Fintype X] [DecidableEq X] [Nonempty X]
    (EA : Type w) [Fintype EA] [DecidableEq EA]
    (EB : Type z) [Fintype EB] [DecidableEq EB] where
  sharedState : State (Prod EA EB)
  encoder : M → POVM X EA
  decoder : X → POVM M EB

namespace ClassicalTranscriptCode

variable {M : Type u} [Fintype M] [DecidableEq M] [Nonempty M]
variable {X : Type v} [Fintype X] [DecidableEq X] [Nonempty X]
variable {EA : Type w} [Fintype EA] [DecidableEq EA]
variable {EB : Type z} [Fintype EB] [DecidableEq EB]

/-- The post-encoding bipartite state on `X × EB` for a fixed message `m : M`,
obtained by applying Alice's measurement channel `Channel.measure (C.encoder m)`
to `EA` and leaving `EB` untouched. -/
def messageTranscriptState (C : ClassicalTranscriptCode M X EA EB) (m : M) :
    State (Prod X EB) :=
  ((Channel.measure (C.encoder m)).prod (Channel.idChannel EB)).applyState C.sharedState

/-- The tripartite CQ state `ρ_{M (X E_B)}` induced by a uniform message
distribution and Alice's classical-transcript encoding. -/
def transcriptState (C : ClassicalTranscriptCode M X EA EB) :
    State (Prod M (Prod X EB)) :=
  (uniformEnsemble M C.messageTranscriptState).cqState

/-- Bob's outcome-conditioned decoding POVM on `X × EB`, with block-diagonal
effects `∑_x |x⟩⟨x| ⊗ D_x(m̂)`. -/
def bobDecoderPOVM (C : ClassicalTranscriptCode M X EA EB) :
    POVM M (Prod X EB) where
  effects mhat :=
    ∑ x : X, Matrix.kronecker (Matrix.single x x (1 : ℂ)) ((C.decoder x).effects mhat)
  pos mhat :=
    Matrix.posSemidef_sum Finset.univ fun x _ =>
      (posSemidef_single x).kronecker ((C.decoder x).pos mhat)
  sum_eq_one := by
    rw [Finset.sum_comm]
    ext ⟨x₁, e₁⟩ ⟨x₂, e₂⟩
    simp only [Matrix.sum_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
      Matrix.single_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hx : x₁ = x₂
    · subst hx
      have hsum_x :
          (∑ x : X, ∑ mhat : M,
            (if x = x₁ ∧ x = x₁ then (1 : ℂ) else 0) * (C.decoder x).effects mhat e₁ e₂) =
          ∑ mhat : M, (C.decoder x₁).effects mhat e₁ e₂ := by
        rw [Finset.sum_eq_single x₁]
        · simp
        · intro x _ hne
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ x₁) h
      rw [hsum_x]
      have h := congrArg (fun K : CMatrix EB => K e₁ e₂) (C.decoder x₁).sum_eq_one
      simpa [Matrix.sum_apply, Matrix.one_apply] using h
    · have hzero : ∀ x : X, ¬(x = x₁ ∧ x = x₂) := fun x h => hx (h.1.symm.trans h.2)
      simp [hx, hzero]

/-- Bob's local decoding channel `X × EB → M`, applying `bobDecoderPOVM`. -/
def bobDecodeChannel (C : ClassicalTranscriptCode M X EA EB) :
    Channel (Prod X EB) M :=
  Channel.measure C.bobDecoderPOVM

/-- The message-independent marginal on `EB` of `messageTranscriptState C m`
equals `C.sharedState.marginalB`. -/
theorem messageTranscriptState_marginalB (C : ClassicalTranscriptCode M X EA EB) (m : M) :
    (C.messageTranscriptState m).marginalB = C.sharedState.marginalB := by
  apply State.ext
  ext b₁ b₂
  show (∑ x : X, ∑ j₁ : EB, ∑ j₂ : EB, ∑ i₁ : EA, ∑ i₂ : EA,
    C.sharedState.matrix (i₁, j₁) (i₂, j₂) *
      (Channel.measure (C.encoder m)).map (Matrix.single i₁ i₂ 1) x x *
      (MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix EB))) (Matrix.single j₁ j₂ 1) b₁ b₂) =
    ∑ i : EA, C.sharedState.matrix (i, b₁) (i, b₂)
  calc
    (∑ x : X, ∑ j₁ : EB, ∑ j₂ : EB, ∑ i₁ : EA, ∑ i₂ : EA,
      C.sharedState.matrix (i₁, j₁) (i₂, j₂) *
        (Channel.measure (C.encoder m)).map (Matrix.single i₁ i₂ 1) x x *
        (MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix EB))) (Matrix.single j₁ j₂ 1) b₁ b₂)
      = ∑ j₁ : EB, ∑ j₂ : EB, ∑ i₁ : EA, ∑ i₂ : EA,
          C.sharedState.matrix (i₁, j₁) (i₂, j₂) *
            (∑ x : X, (Channel.measure (C.encoder m)).map (Matrix.single i₁ i₂ 1) x x) *
            (MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix EB))) (Matrix.single j₁ j₂ 1) b₁ b₂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = ∑ j₁ : EB, ∑ j₂ : EB, ∑ i₁ : EA, ∑ i₂ : EA,
          C.sharedState.matrix (i₁, j₁) (i₂, j₂) *
            (if i₁ = i₂ then (1 : ℂ) else 0) *
            (MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix EB))) (Matrix.single j₁ j₂ 1) b₁ b₂ := by
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ =>
          Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
        have htr :
            ∑ x : X, (Channel.measure (C.encoder m)).map (Matrix.single i₁ i₂ 1) x x =
              (Matrix.single i₁ i₂ (1 : ℂ)).trace :=
          (Channel.measure (C.encoder m)).tracePreserving (Matrix.single i₁ i₂ 1)
        rw [htr, trace_single_one]
    _ = ∑ i : EA, C.sharedState.matrix (i, b₁) (i, b₂) := by
        simp [MatrixMap.ofKraus, Matrix.single_apply, ite_and]

/-- The tripartite transcript state `ρ_{M (X E_B)}` has mutual information at
most `log₂ |X|`, even with arbitrary message-independent shared entanglement. -/
theorem mutualInformation_transcript_le_log_card
    (C : ClassicalTranscriptCode M X EA EB) :
    mutualInformation C.transcriptState ≤ log2 (Fintype.card X : ℝ) := by
  let ρ := C.transcriptState
  let ρX := ρ.reindex (transcriptRegroupEquiv M X EB)
  have hdiag : ∀ x₁ x₂ me₁ me₂, x₁ ≠ x₂ → ρX.matrix (x₁, me₁) (x₂, me₂) = 0 := by
    intro x₁ x₂ ⟨m₁, e₁⟩ ⟨m₂, e₂⟩ hne
    change C.transcriptState.matrix (m₁, (x₁, e₁)) (m₂, (x₂, e₂)) = 0
    simp only [transcriptState, uniformEnsemble, Ensemble.cqState_matrix, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.single_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hmeas : (C.messageTranscriptState m).matrix (x₁, e₁) (x₂, e₂) = 0 := by
      simp only [messageTranscriptState, Channel.applyState, Channel.prod, MatrixMap.kron,
        Channel.measure_map, Matrix.sum_apply, Matrix.smul_apply]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      have hzero : ∀ x : X, ¬(x = x₁ ∧ x = x₂) := fun x h => hne (h.1.symm.trans h.2)
      simp [hzero]
    simp [hmeas]
  obtain ⟨E, hE⟩ := exists_ensemble_cqState_eq_of_blockDiagonal ρX hdiag
  have hprod : E.averageState = ρ.marginalA.prod ρ.marginalB.marginalB := by
    have hEavg : E.averageState = ρX.marginalB := by
      rw [← Ensemble.cqState_marginalB_eq_averageState E, hE]
    rw [hEavg]
    apply State.ext
    ext ⟨m₁, e₁⟩ ⟨m₂, e₂⟩
    have hmargB : ρ.marginalB.marginalB = C.sharedState.marginalB := by
      have h1 : ρ.marginalB = (uniformEnsemble M C.messageTranscriptState).averageState := by
        simpa [ρ, transcriptState] using
          Ensemble.cqState_marginalB_eq_averageState (uniformEnsemble M C.messageTranscriptState)
      rw [h1]
      apply State.ext
      ext b₁ b₂
      simp only [State.marginalB, uniformEnsemble, Ensemble.averageState_matrix, QIT.partialTraceA,
        Matrix.sum_apply, Matrix.smul_apply]
      have hcomm :
          ∑ x : X, ∑ m : M,
            uniformProbs M m • (C.messageTranscriptState m).matrix (x, b₁) (x, b₂) =
          ∑ m : M, uniformProbs M m •
            ((C.messageTranscriptState m).marginalB.matrix b₁ b₂) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [State.marginalB, QIT.partialTraceA, Finset.smul_sum]
      rw [hcomm]
      simp_rw [C.messageTranscriptState_marginalB]
      rw [← Finset.sum_smul, uniformProbs_sum_eq_one M, one_smul]
      rfl
    rw [hmargB]
    have hmargA : ρ.marginalA.matrix = Matrix.diagonal (fun m : M => ((uniformProbs M m : ℝ) : ℂ)) := by
      simpa [ρ, transcriptState, uniformEnsemble] using
        Ensemble.partialTraceB_cqState (uniformEnsemble M C.messageTranscriptState)
    simp only [State.prod, Matrix.kronecker, Matrix.kroneckerMap_apply, hmargA,
      Matrix.diagonal_apply]
    show (∑ x : X, C.transcriptState.matrix (m₁, (x, e₁)) (m₂, (x, e₂))) = _
    simp only [transcriptState, uniformEnsemble, Ensemble.cqState_matrix, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.single_apply]
    by_cases hm : m₁ = m₂
    · subst hm
      simp only [ite_true]
      have hsum_m :
          ∀ x : X,
            (∑ m : M,
              uniformProbs M m •
                ((if m = m₁ ∧ m = m₁ then (1 : ℂ) else 0) *
                  (C.messageTranscriptState m).matrix (x, e₁) (x, e₂))) =
            uniformProbs M m₁ • (C.messageTranscriptState m₁).matrix (x, e₁) (x, e₂) := by
        intro x
        rw [Finset.sum_eq_single m₁]
        · simp
        · intro m _ hne
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ m₁) h
      simp_rw [hsum_m]
      rw [← Finset.smul_sum]
      have htrX :
          (∑ x : X, (C.messageTranscriptState m₁).matrix (x, e₁) (x, e₂)) =
            C.sharedState.marginalB.matrix e₁ e₂ := by
        have h := congrArg (fun S : State EB => S.matrix e₁ e₂) (C.messageTranscriptState_marginalB m₁)
        simpa [State.marginalB, QIT.partialTraceA] using h
      rw [htrX]
      simp [NNReal.smul_def]
    · simp only [hm, ite_false, zero_mul]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
      have hne : ¬(m = m₁ ∧ m = m₂) := fun h => hm (h.1.symm.trans h.2)
      simp [hne]
  exact mutualInformation_le_log_card_of_cqTranscript ρ E hE.symm hprod

/-- Joint probability distribution `p(m, m̂)` of the uniform transmitted message
`m` and Bob's decoded message `m̂`. -/
def decodedProb (C : ClassicalTranscriptCode M X EA EB) (pair : Prod M M) : ℝ≥0 :=
  uniformMessageProb (M := M) pair.1 *
    C.bobDecoderPOVM.prob (C.messageTranscriptState pair.1) pair.2

/-- The decoded joint distribution sums to `1`. -/
theorem decodedProb_sum (C : ClassicalTranscriptCode M X EA EB) :
    ∑ pair : Prod M M, C.decodedProb pair = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ m : M,
      ∑ mhat : M, C.decodedProb (m, mhat) = uniformMessageProb (M := M) m := by
    intro m
    unfold decodedProb
    dsimp only
    rw [← Finset.mul_sum, C.bobDecoderPOVM.sum_prob, mul_one]
  simp_rw [hinner]
  exact uniformProbs_sum_eq_one M

/-- The classical joint state `ρ_{M M'}` of transmitted and decoded messages. -/
def decodedState (C : ClassicalTranscriptCode M X EA EB) : State (Prod M M) :=
  Classical.diagonalState C.decodedProb C.decodedProb_sum

/-- Bob's local decoding channel maps `C.transcriptState` to `C.decodedState`. -/
theorem decodedState_eq_local_channel (C : ClassicalTranscriptCode M X EA EB) :
    C.decodedState =
      ((Channel.idChannel M).prod C.bobDecodeChannel).applyState C.transcriptState := by
  apply State.ext
  have hcq := applyState_id_prod_cqState_matrix (uniformEnsemble M C.messageTranscriptState)
    C.bobDecodeChannel
  rw [show (((Channel.idChannel M).prod C.bobDecodeChannel).applyState C.transcriptState).matrix =
      (uniformEnsemble M fun m => C.bobDecodeChannel.applyState (C.messageTranscriptState m)).cqState.matrix from hcq]
  ext ⟨m₁, mhat₁⟩ ⟨m₂, mhat₂⟩
  simp only [decodedState, Classical.diagonalState_matrix, Matrix.diagonal_apply, Prod.mk.injEq,
    uniformEnsemble, Ensemble.cqState_matrix, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.single_apply, bobDecodeChannel,
    Channel.applyState, Channel.measure_map]
  by_cases hm : m₁ = m₂
  · subst hm
    rw [Finset.sum_eq_single m₁]
    · simp only [and_self, ite_true, one_mul]
      by_cases hhat : mhat₁ = mhat₂
      · subst hhat
        simp only [decodedProb, uniformMessageProb, POVM.prob]
        rw [NNReal.smul_def, Complex.real_smul]
        apply Complex.ext
        · simp [uniformProbs, Channel.applyState, Channel.measure_map,
            Matrix.sum_apply, Matrix.single_apply]
          rfl
        · simp [trace_mul_posSemidef_im_eq_zero (C.messageTranscriptState m₁).pos
            (C.bobDecoderPOVM.pos mhat₁)]
      · simp only [hhat]
        symm
        have hzero : ∀ x : M, ¬(x = mhat₁ ∧ x = mhat₂) := fun x h => hhat (h.1.symm.trans h.2)
        simp [hzero]
    · intro m _ hne
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ m₁) h
  · simp only [hm, false_and, ite_false]
    symm
    refine Finset.sum_eq_zero fun m _ => ?_
    have hne : ¬(m = m₁ ∧ m = m₂) := fun h => hm (h.1.symm.trans h.2)
    simp [hne]

/-- By data processing, the decoded mutual information `I(M : M')` is at most
`log₂ |X|`. -/
theorem mutualInformation_decoded_le_log_card
    (C : ClassicalTranscriptCode M X EA EB) :
    mutualInformation C.decodedState ≤ log2 (Fintype.card X : ℝ) := by
  rw [C.decodedState_eq_local_channel]
  exact (mutualInformation_dataProcessing_local_channels_ge C.transcriptState
    (Channel.idChannel M) C.bobDecodeChannel).trans
    C.mutualInformation_transcript_le_log_card

/-- Per-message decoding success probability. -/
def successProbability (C : ClassicalTranscriptCode M X EA EB) (m : M) : ℝ :=
  (C.bobDecoderPOVM.prob (C.messageTranscriptState m) m : ℝ)

/-- Per-message decoding error probability. -/
def error (C : ClassicalTranscriptCode M X EA EB) (m : M) : ℝ :=
  1 - C.successProbability m

/-- Maximal error at most `ε`. -/
def maxErrorAtMost (C : ClassicalTranscriptCode M X EA EB) (ε : ℝ) : Prop :=
  ∀ m : M, C.error m ≤ ε

/-- Finite-code Fano bound: any `ClassicalTranscriptCode` with maximal error at
most `ε ∈ [0, 1]` satisfies
`(1 - ε) * log₂ |M| - h₂(ε) ≤ log₂ |X|`. -/
theorem fano_log_card_le_transcript
    (C : ClassicalTranscriptCode M X EA EB) {ε : ℝ}
    (hC : C.maxErrorAtMost ε) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - ε) * log2 (Fintype.card M : ℝ) - binaryEntropyBits ε ≤
      log2 (Fintype.card X : ℝ) := by
  have hmargA : decodedPairMarginalAProb M C.decodedProb = uniformMessageProb (M := M) := by
    funext m
    unfold decodedPairMarginalAProb decodedProb
    dsimp only
    rw [← Finset.mul_sum, C.bobDecoderPOVM.sum_prob, mul_one]
  have herr : (decodedPairErrorProb M C.decodedProb : ℝ) ≤ ε := by
    have hsucc_add := decodedPairSuccessProb_add_errorProb M C.decodedProb
    rw [C.decodedProb_sum] at hsucc_add
    have hsucc_ge : 1 - ε ≤ (decodedPairSuccessProb M C.decodedProb : ℝ) := by
      unfold decodedPairSuccessProb decodedProb
      have hcard_pos : (0 : ℝ) < (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos
      have hterm : ∀ m : M, (1 - ε) * (Fintype.card M : ℝ)⁻¹ ≤
          ((uniformMessageProb (M := M) m *
            C.bobDecoderPOVM.prob (C.messageTranscriptState m) m : ℝ≥0) : ℝ) := by
        intro m
        have hm : 1 - ε ≤ C.successProbability m := by
          have := hC m
          unfold error at this
          linarith
        have hprob : ((uniformMessageProb (M := M) m *
            C.bobDecoderPOVM.prob (C.messageTranscriptState m) m : ℝ≥0) : ℝ) =
            (Fintype.card M : ℝ)⁻¹ * C.successProbability m := by
          simp [uniformMessageProb, successProbability]
        rw [hprob, mul_comm]
        exact mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hcard_pos.le)
      calc
        1 - ε = ∑ _m : M, (1 - ε) * (Fintype.card M : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm,
            mul_inv_cancel₀ hcard_pos.ne', mul_one]
        _ ≤ ∑ m : M,
            ((uniformMessageProb (M := M) m *
              C.bobDecoderPOVM.prob (C.messageTranscriptState m) m : ℝ≥0) : ℝ) :=
          Finset.sum_le_sum fun m _ => hterm m
        _ = (∑ m : M, uniformMessageProb (M := M) m *
              C.bobDecoderPOVM.prob (C.messageTranscriptState m) m : ℝ≥0) := by
          push_cast; rfl
    have hsum_real : (decodedPairSuccessProb M C.decodedProb : ℝ) +
        (decodedPairErrorProb M C.decodedProb : ℝ) = 1 := by
      exact_mod_cast hsucc_add
    linarith
  have hfano := decodedMessageFano M C.decodedProb C.decodedProb_sum ε hmargA herr hε0 hε1
  have hMI := C.mutualInformation_decoded_le_log_card
  unfold decodedState at hMI
  unfold binaryEntropyBits
  linarith

/-- Divided rate form of the Fano bound for `0 ≤ ε < 1`:
`log₂ |M| ≤ (log₂ |X| + h₂(ε)) / (1 - ε)`. -/
theorem log_card_le_div_one_sub
    (C : ClassicalTranscriptCode M X EA EB) {ε : ℝ}
    (hC : C.maxErrorAtMost ε) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    log2 (Fintype.card M : ℝ) ≤
      (log2 (Fintype.card X : ℝ) + binaryEntropyBits ε) / (1 - ε) := by
  have h1 : 0 < 1 - ε := sub_pos.mpr hε1
  have hf := C.fano_log_card_le_transcript hC hε0 hε1.le
  rw [le_div_iff₀ h1]
  linarith

end ClassicalTranscriptCode

end
end QIT
