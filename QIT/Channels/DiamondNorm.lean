/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Channels.Diamond

/-!
# Unhalved source-shaped diamond value

The unhalved trace-norm diamond value between channels: the supremum of the
trace-norm distance of the outputs over the same input-reference family as
`Channel.diamondTraceDistance`, with no `1 / 2` normalization applied.  The
two conventions differ exactly by the factor two, which is recorded by a
proved bridge.  The reference system is a copy of the input system, matching
the finite-dimensional source convention recorded by `diamondTraceDistance`.

The module also records the matrix action of the relabeling channel
`Channel.reindex`, a foundational property of that channel that is consumed by
the reverse Shannon modules and the finite-block entropy estimates.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section

namespace Channel

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The unhalved trace-norm distance between the two channel outputs is at
most two on the input-reference family. -/
private theorem diamondOutputTraceNormDistance_le_two (Φ Ψ : Channel a b)
    (ω : State (Prod a a)) :
    traceNormDistance ((Φ.prod (idChannel a)).applyState ω).matrix
      ((Ψ.prod (idChannel a)).applyState ω).matrix ≤ 2 := by
  have hΦ : ((Φ.prod (idChannel a)).applyState ω).matrix.PosSemidef :=
    ((Φ.prod (idChannel a)).applyState ω).pos
  have hΨ : ((Ψ.prod (idChannel a)).applyState ω).matrix.PosSemidef :=
    ((Ψ.prod (idChannel a)).applyState ω).pos
  calc traceNormDistance ((Φ.prod (idChannel a)).applyState ω).matrix
        ((Ψ.prod (idChannel a)).applyState ω).matrix
      = traceNorm (((Φ.prod (idChannel a)).applyState ω).matrix -
          ((Ψ.prod (idChannel a)).applyState ω).matrix) := rfl
    _ ≤ traceNorm ((Φ.prod (idChannel a)).applyState ω).matrix +
        traceNorm (-((Ψ.prod (idChannel a)).applyState ω).matrix) := by
          rw [sub_eq_add_neg]
          exact traceNorm_add_le ((Φ.prod (idChannel a)).applyState ω).matrix
            (-((Ψ.prod (idChannel a)).applyState ω).matrix)
    _ = ((Φ.prod (idChannel a)).applyState ω).matrix.trace.re +
        ((Ψ.prod (idChannel a)).applyState ω).matrix.trace.re := by
          rw [traceNorm_posSemidef_eq_trace_re _ hΦ, traceNorm_neg,
            traceNorm_posSemidef_eq_trace_re _ hΨ]
    _ = 1 + 1 := by
          rw [State.trace_re_eq_one ((Φ.prod (idChannel a)).applyState ω),
            State.trace_re_eq_one ((Ψ.prod (idChannel a)).applyState ω)]
    _ = 2 := by norm_num

/-- The unhalved source-shaped diamond value between channels. -/
def diamondNorm [Nonempty a] (Φ Ψ : Channel a b) : ℝ :=
  sSup (Set.range fun ω : State (Prod a a) =>
    traceNormDistance ((Φ.prod (idChannel a)).applyState ω).matrix
      ((Ψ.prod (idChannel a)).applyState ω).matrix)

/-- The unhalved diamond value is nonnegative. -/
theorem diamondNorm_nonneg [Nonempty a] (Φ Ψ : Channel a b) :
    0 ≤ diamondNorm Φ Ψ := by
  have hne : Nonempty (State (Prod a a)) :=
    ⟨Classical.basisState (Classical.choice (inferInstance : Nonempty (Prod a a)))⟩
  have hbdd : BddAbove (Set.range fun ω : State (Prod a a) =>
      traceNormDistance ((Φ.prod (idChannel a)).applyState ω).matrix
        ((Ψ.prod (idChannel a)).applyState ω).matrix) :=
    ⟨2, by
      rintro _ ⟨ω, rfl⟩
      exact diamondOutputTraceNormDistance_le_two Φ Ψ ω⟩
  obtain ⟨ω₀⟩ := hne
  calc 0 ≤ traceNormDistance ((Φ.prod (idChannel a)).applyState ω₀).matrix
        ((Ψ.prod (idChannel a)).applyState ω₀).matrix :=
      traceNormDistance_nonneg _ _
    _ ≤ diamondNorm Φ Ψ :=
        le_csSup hbdd ⟨ω₀, rfl⟩

/-- A pointwise bound on the unhalved input-reference trace-norm distance
bounds the unhalved diamond value. -/
theorem diamondNorm_le_of_inputReferenceBound [Nonempty a]
    {Φ Ψ : Channel a b} {ε : ℝ}
    (h : ∀ ω : State (Prod a a),
      traceNormDistance ((Φ.prod (idChannel a)).applyState ω).matrix
        ((Ψ.prod (idChannel a)).applyState ω).matrix ≤ ε) :
    diamondNorm Φ Ψ ≤ ε := by
  have hne : Nonempty (State (Prod a a)) :=
    ⟨Classical.basisState (Classical.choice (inferInstance : Nonempty (Prod a a)))⟩
  unfold diamondNorm
  exact csSup_le (Set.range_nonempty _) fun y hy => by
    rcases hy with ⟨ω, rfl⟩
    exact h ω

/-- The unhalved diamond value is exactly twice the normalized
`diamondTraceDistance`: the two conventions differ by the factor `1 / 2`
pointwise, and the supremum families coincide. -/
theorem diamondNorm_eq_two_mul_diamondTraceDistance [Nonempty a]
    (Φ Ψ : Channel a b) :
    diamondNorm Φ Ψ = 2 * diamondTraceDistance Φ Ψ := by
  have hne : Nonempty (State (Prod a a)) :=
    ⟨Classical.basisState (Classical.choice (inferInstance : Nonempty (Prod a a)))⟩
  have hkey : ∀ ω : State (Prod a a),
      traceNormDistance ((Φ.prod (idChannel a)).applyState ω).matrix
        ((Ψ.prod (idChannel a)).applyState ω).matrix
      = 2 * ((Φ.prod (idChannel a)).applyState ω).normalizedTraceDistance
          ((Ψ.prod (idChannel a)).applyState ω) := by
    intro ω
    rw [State.normalizedTraceDistance_eq_matrix, normalizedTraceDistance_eq]
    ring
  have hbdd : BddAbove (Set.range fun ω : State (Prod a a) =>
      traceNormDistance ((Φ.prod (idChannel a)).applyState ω).matrix
        ((Ψ.prod (idChannel a)).applyState ω).matrix) :=
    ⟨2, by
      rintro _ ⟨ω, rfl⟩
      exact diamondOutputTraceNormDistance_le_two Φ Ψ ω⟩
  have hbdd' : BddAbove (Set.range fun ω : State (Prod a a) =>
      ((Φ.prod (idChannel a)).applyState ω).normalizedTraceDistance
        ((Ψ.prod (idChannel a)).applyState ω)) :=
    ⟨1, by
      rintro _ ⟨ω, rfl⟩
      show ((Φ.prod (idChannel a)).applyState ω).normalizedTraceDistance
          ((Ψ.prod (idChannel a)).applyState ω) ≤ 1
      have h := diamondOutputTraceNormDistance_le_two Φ Ψ ω
      rw [State.normalizedTraceDistance_eq_matrix, normalizedTraceDistance_eq]
      linarith⟩
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ω, rfl⟩
    show traceNormDistance ((Φ.prod (idChannel a)).applyState ω).matrix
        ((Ψ.prod (idChannel a)).applyState ω).matrix ≤
      2 * diamondTraceDistance Φ Ψ
    rw [hkey ω]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd' ⟨ω, rfl⟩) zero_le_two
  · show 2 * sSup (Set.range fun ω : State (Prod a a) =>
        ((Φ.prod (idChannel a)).applyState ω).normalizedTraceDistance
          ((Ψ.prod (idChannel a)).applyState ω)) ≤
      sSup (Set.range fun ω : State (Prod a a) =>
        traceNormDistance ((Φ.prod (idChannel a)).applyState ω).matrix
          ((Ψ.prod (idChannel a)).applyState ω).matrix)
    have hmono : ∀ ω : State (Prod a a),
        ((Φ.prod (idChannel a)).applyState ω).normalizedTraceDistance
            ((Ψ.prod (idChannel a)).applyState ω) ≤
        (1 / 2 : ℝ) * sSup (Set.range fun ω' : State (Prod a a) =>
          traceNormDistance ((Φ.prod (idChannel a)).applyState ω').matrix
            ((Ψ.prod (idChannel a)).applyState ω').matrix) := by
      intro ω
      have h : traceNormDistance ((Φ.prod (idChannel a)).applyState ω).matrix
            ((Ψ.prod (idChannel a)).applyState ω).matrix ≤
          sSup (Set.range fun ω' : State (Prod a a) =>
            traceNormDistance ((Φ.prod (idChannel a)).applyState ω').matrix
              ((Ψ.prod (idChannel a)).applyState ω').matrix) :=
        le_csSup hbdd ⟨ω, rfl⟩
      rw [hkey ω] at h
      linarith
    have hsup : sSup (Set.range fun ω : State (Prod a a) =>
        ((Φ.prod (idChannel a)).applyState ω).normalizedTraceDistance
          ((Ψ.prod (idChannel a)).applyState ω)) ≤
      (1 / 2 : ℝ) * sSup (Set.range fun ω' : State (Prod a a) =>
        traceNormDistance ((Φ.prod (idChannel a)).applyState ω').matrix
          ((Ψ.prod (idChannel a)).applyState ω').matrix) :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨ω, rfl⟩; exact hmono ω)
    linarith

/-- A reindex channel acts on matrices by double submatrix relabeling along the
inverse equivalence. -/
theorem reindex_map_submatrix (e : a ≃ b) (X : CMatrix a) :
    (Channel.reindex e).map X = X.submatrix e.symm e.symm := by
  ext i j
  have hmap : ((Channel.reindex e).map X) i j =
      ((ReferenceIsometry.ofEquiv e).matrix * X *
        Matrix.conjTranspose (ReferenceIsometry.ofEquiv e).matrix) i j :=
    congrFun (congrFun (MatrixMap.ofReferenceIsometry_apply
      (ReferenceIsometry.ofEquiv e) X) i) j
  refine hmap.trans ?_
  show (∑ y : a, (∑ x : a,
        (if i = e x then (1 : ℂ) else 0) * X x y) *
      (starRingEnd ℂ) (if j = e y then 1 else 0)) =
    X (e.symm i) (e.symm j)
  rw [Finset.sum_eq_single (e.symm j)]
  · rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro x _ hx
      have hne : i ≠ e x := by
        intro hi
        apply hx
        simp [hi]
      simp [hne]
    · simp
  · intro x _ hx
    have hne : j ≠ e x := by
      intro hj
      apply hx
      simp [hj]
    simp [hne]
  · simp

end Channel

end

end QIT
