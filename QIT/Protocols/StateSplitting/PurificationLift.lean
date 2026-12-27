/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.OneShot.MaxInformation.Basic
public import QIT.Protocols.StateSplitting.SpectralBinning
public import QIT.OneShot.Smooth
public import QIT.Channels.DiamondNorm
public import QIT.Protocols.StateSplitting.SmoothingBall

/-!
# Purifying a nearby transmitted-reference marginal on a padded kept register
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT.SplittingSmoothing

open QIT
open QIT.SubnormalizedState

universe u v w x

noncomputable section

/-! ## Pure-source assembly through a hatted purification -/

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

/-- Compress the failure/success flag on the first factor of a bipartite
matrix, leaving the purifying register untouched. -/
def hatSuccessSourceMap (R : Type x) [Fintype R] [DecidableEq R] :
    MatrixMap (Prod (ABHat a b) R) (Prod (Prod a b) R) :=
  MatrixMap.kron (MatrixMap.sumInrCompression (α := Prod a b))
    (Channel.idChannel R).map

/-- The success-block compression is trace-nonincreasing and completely
positive. -/
theorem hatSuccessSourceMap_traceNonincreasingCP
    (R : Type x) [Fintype R] [DecidableEq R] :
    MatrixMap.TraceNonincreasingCP (hatSuccessSourceMap (a := a) (b := b) R) :=
  MatrixMap.traceNonincreasingCP_kron_id
    (a := R) MatrixMap.sumInrCompression_traceNonincreasingCP

/-- The successful part of a hatted pure vector, viewed as a subnormalized
source on the original target and its full purifying register. -/
def hatSuccessSource {R : Type x} [Fintype R] [DecidableEq R]
    (Φ : PureVector (Prod R (ABHat a b))) :
    SubnormalizedState (Prod (Prod a b) R) :=
  (Φ.state.reindex (Equiv.prodComm R (ABHat a b))).toSubnormalized.applyTraceNonincreasingCP
    (hatSuccessSourceMap (a := a) (b := b) R)
    (hatSuccessSourceMap_traceNonincreasingCP (a := a) (b := b) R)

/-- Amplitudes obtained by restricting a hatted pure vector to its successful
branch. -/
def hatSuccessAmplitude {R : Type x} [Fintype R] [DecidableEq R]
    (Φ : PureVector (Prod R (ABHat a b))) : Prod (Prod a b) R → ℂ :=
  fun y => Φ.amp (y.2, Sum.inr y.1)

/-- Success-block compression of a pure state is exactly the rank-one kernel of
its restricted amplitudes. -/
theorem hatSuccessSource_matrix {R : Type x} [Fintype R] [DecidableEq R]
    (Φ : PureVector (Prod R (ABHat a b))) :
    (hatSuccessSource (a := a) (b := b) Φ).matrix =
      rankOneMatrix (hatSuccessAmplitude (a := a) (b := b) Φ) := by
  classical
  ext y z
  rcases y with ⟨yab, yr⟩
  rcases z with ⟨zab, zr⟩
  change (hatSuccessSourceMap (a := a) (b := b) R)
    (Φ.state.reindex (Equiv.prodComm R (ABHat a b))).matrix
      (yab, yr) (zab, zr) = _
  rw [hatSuccessSourceMap, MatrixMap.kron_idChannel_apply_slice]
  simp [State.reindex_matrix, PureVector.state_matrix, rankOneMatrix_apply,
    hatSuccessAmplitude]
  rfl

/-- Discarding the purifying register of the successful source gives the
successful target block of the original hatted pure state. -/
theorem hatSuccessSource_marginalA {R : Type x} [Fintype R] [DecidableEq R]
    (Φ : PureVector (Prod R (ABHat a b))) :
    (hatSuccessSource (a := a) (b := b) Φ).marginalA =
      Φ.state.marginalB.successBlockOfHatState := by
  classical
  apply SubnormalizedState.ext
  ext y z
  simp [SubnormalizedState.marginalA, partialTraceB, hatSuccessSource_matrix,
    rankOneMatrix_apply, hatSuccessAmplitude, State.successBlockOfHatState,
    State.marginalB, partialTraceA,
    State.toSubnormalized_matrix, PureVector.state_matrix]

/-- A purification of a hatted candidate has the candidate itself as the
marginal of its successful source. -/
theorem hatSuccessSource_marginalA_of_purifies
    {R : Type x} [Fintype R] [DecidableEq R]
    {ρ : SubnormalizedState (Prod a b)} {Φ : PureVector (Prod R (ABHat a b))}
    (hΦ : Φ.Purifies ρ.hatExtension) :
    (hatSuccessSource (a := a) (b := b) Φ).marginalA = ρ := by
  rw [hatSuccessSource_marginalA]
  rw [PureVector.purifies_iff] at hΦ
  apply SubnormalizedState.ext
  rw [State.successBlockOfHatState_matrix]
  change (MatrixMap.sumInrCompression (α := Prod a b)) (partialTraceA Φ.state.matrix) =
    ρ.matrix
  rw [hΦ]
  exact congrArg SubnormalizedState.matrix
    (SubnormalizedState.successBlockOf_hatExtension_eq ρ)

/-- The successful amplitude mass is the trace of the hatted candidate. -/
theorem hatSuccessAmplitude_trace_re_of_purifies
    {R : Type x} [Fintype R] [DecidableEq R]
    {ρ : SubnormalizedState (Prod a b)} {Φ : PureVector (Prod R (ABHat a b))}
    (hΦ : Φ.Purifies ρ.hatExtension) :
    (rankOneMatrix (hatSuccessAmplitude (a := a) (b := b) Φ)).trace.re =
      ρ.matrix.trace.re := by
  rw [← hatSuccessSource_matrix]
  have h := congrArg (fun σ : SubnormalizedState (Prod a b) => σ.matrix.trace.re)
    (hatSuccessSource_marginalA_of_purifies (a := a) (b := b) hΦ)
  simpa [SubnormalizedState.marginalA_matrix, partialTraceB_trace] using h

/-- Scaling a normalized amplitude back by its rank-one trace recovers the
original rank-one kernel. -/
theorem ofStateScale_normalize_matrix_eq
    {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → ℂ) {t : ℝ} (ht : (rankOneMatrix v).trace.re = t)
    (htpos : 0 < t) (ht1 : t ≤ 1) :
    (SubnormalizedState.ofStateScale
      (PureVector.normalize v (by rwa [ht])).state t htpos.le ht1).matrix =
        rankOneMatrix v := by
  rw [SubnormalizedState.ofStateScale_matrix, PureVector.normalize_state_matrix, ht]
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, rankOneMatrix_apply]
  have htne : t ≠ 0 := ne_of_gt htpos
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast htne
  change (t : ℂ) * (((t⁻¹ : ℝ) : ℂ) * (v i * star (v j))) = v i * star (v j)
  rw [← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ htne, Complex.ofReal_one, one_mul]

/-- The canonical hatted purification of a scaled pure source compresses to
exactly that source after right-summand padding of its purifying register. -/
theorem hatSuccessSource_abHatCanonicalScaledPure
    (ψ : PureVector (Prod (Prod a b) c)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    hatSuccessSource (a := a) (b := b)
        (abHatCanonicalScaledPure (a := a) (b := b) (c := c) ψ t ht0 ht1) =
      SubnormalizedState.ofStateScale
        ((ReferenceIsometry.sumInr (ABHat a b) c).applyPureVectorRight ψ).state
        t ht0 ht1 := by
  classical
  apply SubnormalizedState.ext
  rw [hatSuccessSource_matrix]
  ext y z
  rcases y with ⟨yab, yr⟩
  rcases z with ⟨zab, zr⟩
  cases yr with
  | inl yextra =>
      cases zr with
      | inl zextra =>
          simp [hatSuccessAmplitude, abHatCanonicalScaledPure,
            abHatCanonicalScaledPureAmp, SubnormalizedState.ofStateScale_matrix,
            PureVector.state_matrix, rankOneMatrix_apply,
            ReferenceIsometry.applyPureVectorRight_amp, ReferenceIsometry.applyAmpRight,
            Matrix.mulVec, dotProduct, ReferenceIsometry.sumInr]
      | inr zc =>
          simp [hatSuccessAmplitude, abHatCanonicalScaledPure,
            abHatCanonicalScaledPureAmp, SubnormalizedState.ofStateScale_matrix,
            PureVector.state_matrix, rankOneMatrix_apply,
            ReferenceIsometry.applyPureVectorRight_amp, ReferenceIsometry.applyAmpRight,
            Matrix.mulVec, dotProduct, ReferenceIsometry.sumInr]
  | inr yc =>
      cases zr with
      | inl zextra =>
          simp [hatSuccessAmplitude, abHatCanonicalScaledPure,
            abHatCanonicalScaledPureAmp, SubnormalizedState.ofStateScale_matrix,
            PureVector.state_matrix, rankOneMatrix_apply,
            ReferenceIsometry.applyPureVectorRight_amp, ReferenceIsometry.applyAmpRight,
            Matrix.mulVec, dotProduct, ReferenceIsometry.sumInr]
      | inr zc =>
          simp only [hatSuccessAmplitude, abHatCanonicalScaledPure,
            abHatCanonicalScaledPureAmp, SubnormalizedState.ofStateScale_matrix,
            PureVector.state_matrix, rankOneMatrix_apply, Matrix.smul_apply,
            Complex.real_smul]
          have hy : ((ReferenceIsometry.sumInr (ABHat a b) c).applyPureVectorRight ψ).amp
              (yab, Sum.inr yc) = ψ.amp (yab, yc) := by
            simp [ReferenceIsometry.applyPureVectorRight_amp,
              ReferenceIsometry.applyAmpRight, Matrix.mulVec, dotProduct,
              ReferenceIsometry.sumInr]
          have hz : ((ReferenceIsometry.sumInr (ABHat a b) c).applyPureVectorRight ψ).amp
              (zab, Sum.inr zc) = ψ.amp (zab, zc) := by
            simp [ReferenceIsometry.applyPureVectorRight_amp,
              ReferenceIsometry.applyAmpRight, Matrix.mulVec, dotProduct,
              ReferenceIsometry.sumInr]
          rw [hy, hz]
          simp only [map_mul, Complex.star_def, Complex.conj_ofReal, Prod.mk.eta]
          calc
            ((Real.sqrt t : ℂ) * ψ.amp (yab, yc)) *
                ((Real.sqrt t : ℂ) * star (ψ.amp (zab, zc))) =
              ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) *
                (ψ.amp (yab, yc) * star (ψ.amp (zab, zc))) := by ring
            _ = (t : ℂ) * (ψ.amp (yab, yc) * star (ψ.amp (zab, zc))) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht0]

/-- A mixed subnormalized smoothing candidate for the `AB` marginal of a scaled
pure source lifts to a nearby scaled pure source.  The new purifying register
is `ACPlusReference a b c = ABHat a b ⊕ c`; the original source is padded into
the right summand.  The candidate `AB` marginal is preserved exactly, and its
weight is exactly the candidate trace. -/
theorem exists_padded_scaledPureSource_of_purifiedBall
    (ψ : PureVector (Prod (Prod a b) c)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {τ : SubnormalizedState (Prod a b)} {ε : ℝ}
    (hball :
      (abMarginalFromScaledTripartitePure (a := a) (b := b) (c := c)
        ψ t ht0 ht1).purifiedBall ε τ)
    (hτ : 0 < τ.matrix.trace.re) :
    ∃ φ : PureVector (Prod (Prod a b) (ACPlusReference a b c)),
      (SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re hτ.le
          τ.trace_le_one).marginalA = τ ∧
      (SubnormalizedState.ofStateScale
        ((ReferenceIsometry.sumInr (ABHat a b) c).applyPureVectorRight ψ).state
        t ht0 ht1).purifiedBall ε
        (SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re hτ.le
          τ.trace_le_one) := by
  classical
  let ρAB := abMarginalFromScaledTripartitePure (a := a) (b := b) (c := c)
    ψ t ht0 ht1
  let Ψbase := abHatCanonicalScaledPure (a := a) (b := b) (c := c) ψ t ht0 ht1
  have hΨ : Ψbase.Purifies ρAB.hatExtension := by
    simpa [ρAB, Ψbase] using
      abHatCanonicalScaledPure_purifies (a := a) (b := b) (c := c) ψ t ht0 ht1
  have hhat : ρAB.hatExtension.purifiedBall ε τ.hatExtension := by
    exact (SubnormalizedState.purifiedBall_iff_hatExtension_purifiedBall
      ρAB τ ε).mp hball
  have hcard : Fintype.card (ABHat a b) ≤ Fintype.card (ACPlusReference a b c) :=
    card_abHat_le_acPlusReference (a := a) (b := b) (c := c)
  obtain ⟨Φ, hΦ, hoverlap⟩ :=
    PureVector.exists_purification_with_overlapSq_eq_squaredFidelity
      (Ψ := Ψbase) (ρ := ρAB.hatExtension) (σ := τ.hatExtension) hΨ hcard
  have hF : ρAB.hatExtension.squaredFidelity τ.hatExtension ≤
      Ψbase.state.squaredFidelity Φ.state := by
    have hbound := PureVector.overlapSq_le_state_squaredFidelity Ψbase Φ
    rwa [hoverlap] at hbound
  have hfull : Ψbase.state.purifiedBall ε Φ.state :=
    State.purifiedBall_of_squaredFidelity_le hF hhat
  have hsub : Ψbase.state.toSubnormalized.purifiedBall ε Φ.state.toSubnormalized :=
    (State.purifiedBall_iff_toSubnormalized_purifiedBall Ψbase.state Φ.state ε).mp hfull
  have hreindex :
      (State.toSubnormalized
        (Ψbase.state.reindex (Equiv.prodComm (ACPlusReference a b c) (ABHat a b)))).purifiedBall ε
        (State.toSubnormalized
          (Φ.state.reindex (Equiv.prodComm (ACPlusReference a b c) (ABHat a b)))) :=
    State.toSubnormalized_purifiedBall_reindex
      (Equiv.prodComm (ACPlusReference a b c) (ABHat a b)) hsub
  have hout : (hatSuccessSource (a := a) (b := b) Ψbase).purifiedBall ε
      (hatSuccessSource (a := a) (b := b) Φ) := by
    exact SubnormalizedState.purifiedBall_of_traceNonincreasingCP
      (hatSuccessSourceMap (a := a) (b := b) (ACPlusReference a b c))
      (hatSuccessSourceMap_traceNonincreasingCP
        (a := a) (b := b) (ACPlusReference a b c)) hreindex
  have htrace :
      (rankOneMatrix (hatSuccessAmplitude (a := a) (b := b) Φ)).trace.re =
        τ.matrix.trace.re :=
    hatSuccessAmplitude_trace_re_of_purifies (a := a) (b := b) hΦ
  have hpos : 0 < (rankOneMatrix (hatSuccessAmplitude (a := a) (b := b) Φ)).trace.re := by
    rw [htrace]
    exact hτ
  let φ : PureVector (Prod (Prod a b) (ACPlusReference a b c)) :=
    PureVector.normalize (hatSuccessAmplitude (a := a) (b := b) Φ) hpos
  have hcandidate :
      SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re hτ.le τ.trace_le_one =
        hatSuccessSource (a := a) (b := b) Φ := by
    apply SubnormalizedState.ext
    rw [hatSuccessSource_matrix]
    simpa [φ] using
      ofStateScale_normalize_matrix_eq
        (hatSuccessAmplitude (a := a) (b := b) Φ) htrace hτ τ.trace_le_one
  refine ⟨φ, ?_, ?_⟩
  · rw [hcandidate]
    exact hatSuccessSource_marginalA_of_purifies (a := a) (b := b) hΦ
  · rw [hcandidate, ← hatSuccessSource_abHatCanonicalScaledPure
      (a := a) (b := b) (c := c) ψ t ht0 ht1]
    exact hout

/-! ## QRST register orientation -/

/-- Purified-distance balls are preserved by a finite basis relabeling of
subnormalized states. -/
theorem purifiedBall_reindex
    {α : Type u} {β : Type v} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (ρ σ : SubnormalizedState α) (e : α ≃ β) {ε : ℝ}
    (h : ρ.purifiedBall ε σ) :
    (ρ.reindex e).purifiedBall ε (σ.reindex e) := by
  have hmap := SubnormalizedState.purifiedBall_of_traceNonincreasingCP
    (ρ := ρ) (σ := σ) (ε := ε) (Channel.reindex e).map
    (Channel.reindex e).traceNonincreasingCP_map h
  have hρ : ρ.applyTraceNonincreasingCP (Channel.reindex e).map
      (Channel.reindex e).traceNonincreasingCP_map = ρ.reindex e := by
    apply SubnormalizedState.ext
    exact Channel.reindex_map_submatrix e ρ.matrix
  have hσ : σ.applyTraceNonincreasingCP (Channel.reindex e).map
      (Channel.reindex e).traceNonincreasingCP_map = σ.reindex e := by
    apply SubnormalizedState.ext
    exact Channel.reindex_map_submatrix e σ.matrix
  rwa [hρ, hσ] at hmap

/-- Reindexing a normalized pure vector commutes with scaling its state. -/
theorem ofStateScale_pure_reindex
    {α : Type u} {β : Type v} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (φ : PureVector α) (e : α ≃ β) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    SubnormalizedState.ofStateScale (φ.reindex e).state t ht0 ht1 =
      (SubnormalizedState.ofStateScale φ.state t ht0 ht1).reindex e := by
  apply SubnormalizedState.ext
  rw [SubnormalizedState.ofStateScale_matrix, PureVector.reindex_state,
    State.reindex_matrix, SubnormalizedState.reindex_matrix,
    SubnormalizedState.ofStateScale_matrix]
  rfl

/-- Move a QRST source from `((A × A') × R)` to `((A' × R) × A)`, making
`A'R` the target marginal and the original kept register the purifier. -/
def qrstAssemblyInputEquiv (A : Type u) (A' : Type v) (R : Type w) :
    Prod (Prod A A') R ≃ Prod (Prod A' R) A where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun x := ((x.2, x.1.1), x.1.2)
  left_inv x := by rcases x with ⟨⟨a, a'⟩, r⟩; rfl
  right_inv x := by rcases x with ⟨⟨a', r⟩, a⟩; rfl

/-- Move the assembled pure source from `((A' × R) × Aplus)` to QRST's
`((Aplus × A') × R)` register order. -/
def qrstAssemblyOutputEquiv (A' : Type v) (R : Type w) (Aplus : Type x) :
    Prod (Prod A' R) Aplus ≃ Prod (Prod Aplus A') R where
  toFun x := ((x.2, x.1.1), x.1.2)
  invFun x := ((x.1.2, x.2), x.1.1)
  left_inv x := by rcases x with ⟨⟨a', r⟩, a⟩; rfl
  right_inv x := by rcases x with ⟨⟨a, a'⟩, r⟩; rfl

/-- After the input permutation, the scaled `AB` marginal used by the general
assembly is precisely QRST's `A'R` marginal. -/
theorem qrstScaledAPrimeRMarginal_reindex
    {A : Type u} {A' : Type v} {R : Type w}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype R] [DecidableEq R]
    (ψ : PureVector (Prod (Prod A A') R)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    abMarginalFromScaledTripartitePure (a := A') (b := R) (c := A)
        (ψ.reindex (qrstAssemblyInputEquiv A A' R)) t ht0 ht1 =
      SpectralBinning.stateSplittingAPrimeRMarginal
        (SubnormalizedState.ofStateScale ψ.state t ht0 ht1) := by
  classical
  apply SubnormalizedState.ext
  ext y z
  rcases y with ⟨a', r⟩
  rcases z with ⟨a'', s⟩
  rw [SpectralBinning.stateSplittingAPrimeRMarginal_matrix_apply]
  simp [abMarginalFromScaledTripartitePure, SubnormalizedState.ofStateScale_matrix,
    State.marginalAB, State.marginalA, partialTraceB, PureVector.reindex_state,
    State.reindex_matrix, PureVector.state_matrix, rankOneMatrix_apply,
    qrstAssemblyInputEquiv, Complex.real_smul, Finset.mul_sum]

/-- QRST's `A'R` marginal after the output permutation is just the first
marginal before that permutation. -/
theorem qrstAPrimeRMarginal_reindex_output
    {A' : Type v} {R : Type w} {Aplus : Type x}
    [Fintype A'] [DecidableEq A'] [Fintype R] [DecidableEq R]
    [Fintype Aplus] [DecidableEq Aplus]
    (φ : PureVector (Prod (Prod A' R) Aplus))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    SpectralBinning.stateSplittingAPrimeRMarginal
        (SubnormalizedState.ofStateScale
          (φ.reindex (qrstAssemblyOutputEquiv A' R Aplus)).state t ht0 ht1) =
      (SubnormalizedState.ofStateScale φ.state t ht0 ht1).marginalA := by
  classical
  apply SubnormalizedState.ext
  ext y z
  rcases y with ⟨a', r⟩
  rcases z with ⟨a'', s⟩
  rw [SpectralBinning.stateSplittingAPrimeRMarginal_matrix_apply]
  simp [SubnormalizedState.marginalA, partialTraceB,
    SubnormalizedState.ofStateScale_matrix, PureVector.reindex_state,
    State.reindex_matrix, PureVector.state_matrix, rankOneMatrix_apply,
    qrstAssemblyOutputEquiv, Complex.real_smul]

/-- QRST form of the pure-source assembly.  The enlarged kept register is
`ACPlusReference A' R A`, the original source is embedded in its right `A`
summand, and the constructed source has exactly the prescribed `A'R`
marginal. -/
theorem exists_qrst_scaledPureSource_of_purifiedBall
    {A : Type u} {A' : Type v} {R : Type w}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype R] [DecidableEq R]
    (ψ : PureVector (Prod (Prod A A') R)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {τ : SubnormalizedState (Prod A' R)} {ε : ℝ}
    (hball :
      (SpectralBinning.stateSplittingAPrimeRMarginal
        (SubnormalizedState.ofStateScale ψ.state t ht0 ht1)).purifiedBall ε τ)
    (hτ : 0 < τ.matrix.trace.re) :
    ∃ φ : PureVector
        (Prod (Prod (ACPlusReference A' R A) A') R),
      SpectralBinning.stateSplittingAPrimeRMarginal
        (SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re hτ.le
          τ.trace_le_one) = τ ∧
      (SubnormalizedState.ofStateScale
        (((ReferenceIsometry.sumInr (ABHat A' R) A).applyPureVectorRight
          (ψ.reindex (qrstAssemblyInputEquiv A A' R))).reindex
            (qrstAssemblyOutputEquiv A' R (ACPlusReference A' R A))).state
        t ht0 ht1).purifiedBall ε
        (SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re hτ.le
          τ.trace_le_one) := by
  classical
  let ψbar := ψ.reindex (qrstAssemblyInputEquiv A A' R)
  have hbar :
      (abMarginalFromScaledTripartitePure (a := A') (b := R) (c := A)
        ψbar t ht0 ht1).purifiedBall ε τ := by
    rw [qrstScaledAPrimeRMarginal_reindex]
    exact hball
  obtain ⟨φ, hmarg, hsource⟩ :=
    exists_padded_scaledPureSource_of_purifiedBall
      (a := A') (b := R) (c := A) ψbar t ht0 ht1 hbar hτ
  let φout := φ.reindex (qrstAssemblyOutputEquiv A' R (ACPlusReference A' R A))
  refine ⟨φout, ?_, ?_⟩
  · rw [qrstAPrimeRMarginal_reindex_output]
    exact hmarg
  · have hreindexed := purifiedBall_reindex
      (SubnormalizedState.ofStateScale
        ((ReferenceIsometry.sumInr (ABHat A' R) A).applyPureVectorRight ψbar).state
        t ht0 ht1)
      (SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re hτ.le τ.trace_le_one)
      (qrstAssemblyOutputEquiv A' R (ACPlusReference A' R A)) hsource
    simpa only [φout, ψbar, ofStateScale_pure_reindex] using hreindexed

/-- The original QRST pure vector after input permutation, right-summand
padding, and return to the standard state-splitting register order. -/
def qrstPaddedOriginalPure
    {A : Type u} {A' : Type v} {R : Type w}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype R] [DecidableEq R]
    (ψ : PureVector (Prod (Prod A A') R)) :
    PureVector (Prod (Prod (ACPlusReference A' R A) A') R) :=
  (((ReferenceIsometry.sumInr (ABHat A' R) A).applyPureVectorRight
    (ψ.reindex (qrstAssemblyInputEquiv A A' R))).reindex
      (qrstAssemblyOutputEquiv A' R (ACPlusReference A' R A)))

/-- Full-radius smooth pure-source assembly with an explicit approximate-cost
bound and the honest `η + 2 * radius` transfer estimate.

The candidate is chosen from the infimum definition, so attainment is not
assumed.  Its weight is its positive trace, its `A'R` marginal is exact, and
its computed spectral communication cost is bounded by the full-radius smooth
max-information plus the explicit `δ / 2` approximation slack. -/
theorem exists_qrst_smoothPureSource_fullRadius
    {A : Type u} {A' : Type v} {R : Type w}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype R] [DecidableEq R] [Nonempty A'] [Nonempty R]
    (ψ : PureVector (Prod (Prod A A') R)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {radius : ℝ} (hradius0 : 0 ≤ radius)
    (hradius : radius < Real.sqrt
      (SubnormalizedState.ofStateScale ψ.state t ht0 ht1).matrix.trace.re)
    {δ : ℝ} (hδ : 0 < δ)
    {epsilon : ℝ} (hepsilon0 : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) :
    ∃ (τ : SubnormalizedState (Prod A' R)),
      ∃ (hτ : 0 < τ.matrix.trace.re),
      ∃ (φ : PureVector (Prod (Prod (ACPlusReference A' R A) A') R)),
      SpectralBinning.stateSplittingAPrimeRMarginal
        (SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re hτ.le
          τ.trace_le_one) = τ ∧
      (SubnormalizedState.ofStateScale (qrstPaddedOriginalPure ψ).state
        t ht0 ht1).purifiedBall radius
        (SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re hτ.le
          τ.trace_le_one) ∧
      τ.maxInformationReal ≤
        SpectralBinning.smoothMaxInformationReal
          (SpectralBinning.stateSplittingAPrimeRMarginal
            (SubnormalizedState.ofStateScale ψ.state t ht0 ht1)) radius hradius0 + δ ∧
      SpectralBinning.spectralCommunicationCost
        (SpectralBinning.stateSplittingAPrimeRMarginal
          (SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re hτ.le
            τ.trace_le_one)) epsilon ≤
        SpectralBinning.smoothMaxInformationReal
          (SpectralBinning.stateSplittingAPrimeRMarginal
            (SubnormalizedState.ofStateScale ψ.state t ht0 ht1)) radius hradius0 / 2 +
          δ / 2 + 2 * log2 (1 / epsilon) + 4 +
            SpectralBinning.spectralLogLogOverhead (Fintype.card A') ∧
      ∀ (E : MatrixMap (Prod (Prod (ACPlusReference A' R A) A') R)
          (Prod (Prod (ACPlusReference A' R A) A') R))
        (hE : MatrixMap.TraceNonincreasingCP E) {η : ℝ},
        ((SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re hτ.le
          τ.trace_le_one).applyTraceNonincreasingCP E hE).purifiedDistance
          (SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re hτ.le
            τ.trace_le_one) ≤ η →
        ((SubnormalizedState.ofStateScale (qrstPaddedOriginalPure ψ).state
          t ht0 ht1).applyTraceNonincreasingCP E hE).purifiedDistance
          (SubnormalizedState.ofStateScale (qrstPaddedOriginalPure ψ).state
            t ht0 ht1) ≤ η + 2 * radius := by
  classical
  let ρ0 := SubnormalizedState.ofStateScale ψ.state t ht0 ht1
  let μ0 := SpectralBinning.stateSplittingAPrimeRMarginal ρ0
  have htrace : μ0.matrix.trace.re = ρ0.matrix.trace.re := by
    exact congrArg Complex.re (SpectralBinning.stateSplittingAPrimeRMarginal_trace ρ0)
  have hdomain : radius < Real.sqrt μ0.matrix.trace.re := by
    rwa [htrace]
  have hbot : μ0.smoothMaxInformationE radius hradius0 ≠ ⊥ :=
    SpectralBinning.smoothMaxInformationE_ne_bot_of_radius_lt_sqrt_trace
      μ0 hradius0 hdomain
  obtain ⟨τ, hball, hmax⟩ :=
    exists_purifiedBall_maxInformationReal_le_smooth_add
      μ0 hradius0 hbot hδ
  have hτ : 0 < τ.matrix.trace.re :=
    SubnormalizedState.purifiedBall_trace_pos_of_lt_sqrt_trace μ0 τ hdomain hball
  obtain ⟨φ, hmarg, hsource⟩ :=
    exists_qrst_scaledPureSource_of_purifiedBall
      (A := A) (A' := A') (R := R) ψ t ht0 ht1 hball hτ
  have hsource' :
      (SubnormalizedState.ofStateScale (qrstPaddedOriginalPure ψ).state
        t ht0 ht1).purifiedBall radius
        (SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re hτ.le
          τ.trace_le_one) := by
    simpa only [qrstPaddedOriginalPure] using hsource
  refine ⟨τ, hτ, φ, hmarg, hsource', ?_, ?_, ?_⟩
  · exact hmax
  · let ρcandidate := SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re
      hτ.le τ.trace_le_one
    have hne : ρcandidate.matrix ≠ 0 := by
      intro hzero
      have hzeroTrace := congrArg (fun M : CMatrix (Prod (Prod (ACPlusReference A' R A) A') R) =>
        M.trace.re) hzero
      have hscale := SubnormalizedState.ofStateScale_trace_re φ.state
        τ.matrix.trace.re hτ.le τ.trace_le_one
      simp only [Matrix.trace_zero, Complex.zero_re] at hzeroTrace
      change ρcandidate.matrix.trace.re = 0 at hzeroTrace
      rw [hscale] at hzeroTrace
      exact hτ.ne' hzeroTrace
    have hcost := SpectralBinning.stateSplittingAPrimeRMarginal_communicationCost_le
      ρcandidate hne hepsilon0 hepsilon1
    change SpectralBinning.stateSplittingAPrimeRMarginal ρcandidate = τ at hmarg
    rw [hmarg] at hcost ⊢
    change τ.maxInformationReal ≤
      SpectralBinning.smoothMaxInformationReal μ0 radius hradius0 + δ at hmax
    linarith
  · intro E hE η hη
    exact purifiedDistance_transfer_le _ _ E hE hsource' hη

/-- Half-radius alternative: the transfer error is `η + ε'`, while the
communication bound deliberately remains in terms of
`smoothMaxInformationReal` at radius `ε' / 2`. -/
theorem exists_qrst_smoothPureSource_halfRadius
    {A : Type u} {A' : Type v} {R : Type w}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype R] [DecidableEq R] [Nonempty A'] [Nonempty R]
    (ψ : PureVector (Prod (Prod A A') R)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {ε' : ℝ} (hε'0 : 0 ≤ ε')
    (hradius : ε' / 2 < Real.sqrt
      (SubnormalizedState.ofStateScale ψ.state t ht0 ht1).matrix.trace.re)
    {δ : ℝ} (hδ : 0 < δ)
    {epsilon : ℝ} (hepsilon0 : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) :
    ∃ (τ : SubnormalizedState (Prod A' R)),
      ∃ (hτ : 0 < τ.matrix.trace.re),
      ∃ (φ : PureVector (Prod (Prod (ACPlusReference A' R A) A') R)),
      SpectralBinning.stateSplittingAPrimeRMarginal
        (SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re hτ.le
          τ.trace_le_one) = τ ∧
      (SubnormalizedState.ofStateScale (qrstPaddedOriginalPure ψ).state
        t ht0 ht1).purifiedBall (ε' / 2)
        (SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re hτ.le
          τ.trace_le_one) ∧
      SpectralBinning.spectralCommunicationCost
        (SpectralBinning.stateSplittingAPrimeRMarginal
          (SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re hτ.le
            τ.trace_le_one)) epsilon ≤
        SpectralBinning.smoothMaxInformationReal
          (SpectralBinning.stateSplittingAPrimeRMarginal
            (SubnormalizedState.ofStateScale ψ.state t ht0 ht1))
          (ε' / 2) (div_nonneg hε'0 (by norm_num)) / 2 +
          δ / 2 + 2 * log2 (1 / epsilon) + 4 +
            SpectralBinning.spectralLogLogOverhead (Fintype.card A') ∧
      ∀ (E : MatrixMap (Prod (Prod (ACPlusReference A' R A) A') R)
          (Prod (Prod (ACPlusReference A' R A) A') R))
        (hE : MatrixMap.TraceNonincreasingCP E) {η : ℝ},
        ((SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re hτ.le
          τ.trace_le_one).applyTraceNonincreasingCP E hE).purifiedDistance
          (SubnormalizedState.ofStateScale φ.state τ.matrix.trace.re hτ.le
            τ.trace_le_one) ≤ η →
        ((SubnormalizedState.ofStateScale (qrstPaddedOriginalPure ψ).state
          t ht0 ht1).applyTraceNonincreasingCP E hE).purifiedDistance
          (SubnormalizedState.ofStateScale (qrstPaddedOriginalPure ψ).state
            t ht0 ht1) ≤ η + ε' := by
  classical
  obtain ⟨τ, hτ, φ, hmarg, hsource, _hmax, hcost, _herror⟩ :=
    exists_qrst_smoothPureSource_fullRadius
      (A := A) (A' := A') (R := R) ψ t ht0 ht1
      (radius := ε' / 2) (div_nonneg hε'0 (by norm_num)) hradius hδ
      hepsilon0 hepsilon1
  refine ⟨τ, hτ, φ, hmarg, hsource, hcost, ?_⟩
  intro E hE η hη
  exact purifiedDistance_transfer_half_radius_le _ _ E hE hsource hη

end

end QIT.SplittingSmoothing
