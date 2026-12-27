/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.States.MaximallyEntangled
public import QIT.States.Subnormalized
public import QIT.States.Purification.ReferenceIsometry
public import QIT.States.Purification.ReferenceUnitary
public import QIT.States.Purification.PureGeometry
public import QIT.States.Geometry.PurifiedDistance
public import QIT.States.Geometry.PureTargetFidelity
public import QIT.Util.TensorPower
public import QIT.Channels.Diamond

/-!
# Embezzling resources

A shared bipartite resource state from which the two parties can locally
extract one ebit without communication, perturbing the resource only within a
purified-distance accuracy.  The extracted register is pinned to Schmidt rank
two, the ebit convention of the source definition
[BertaChristandlRenner2009Qrst, QRST_v18.tex:349-386].  The embezzling-resource structure itself carries no
existence field; the cyclic-shift family below provides the explicit
finite existence theorem.

This module additionally constructs the finite cyclic-shift embezzling family
of the same source remark: the resource register is a `TensorPower (Fin 2) m`
qubit pair stack, the resource state is the normalized superposition
`C · Σ_{j < m} |0 0⟩^{⊗ j} ⊗ |Φ⟩^{⊗ (m - j)}`, the extraction isometry is the
local cyclic shift with a fresh qubit, and the purified-distance accuracy is
at most `sqrt (2 / m)` for `m ≥ 1` [BertaChristandlRenner2009Qrst,
QRST_v18.tex:349-386].  Repeated extraction of `2 ^ e` ebit dimensions is
provided as `EmbezzlingResource.tensorPowerExtractionOutput`, with error at
most `e` times the single-extraction accuracy
[BertaChristandlRenner2009Qrst, QRST_v18.tex:349-386].
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w x

noncomputable section

/-- Regroup `(A × B) × (P × Q)` as `(A × P) × (B × Q)` so each locally
extracted register sits on the same side as its host system. -/
def embezzlingTargetEquiv (ea : Type u) (eb : Type v) (pa : Type w) (pb : Type x) :
    Prod (Prod ea eb) (Prod pa pb) ≃ Prod (Prod ea pa) (Prod eb pb) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

variable {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Fintype pb] [DecidableEq pb]

/-- The joint pure vector obtained by applying both local extraction
isometries to a bipartite pure vector: Alice's isometry acts first, the
registers are commuted, and Bob's isometry completes the extraction. -/
def embezzlingExtractionVector (μ : PureVector (Prod ea eb))
    (VA : ReferenceIsometry ea (Prod ea pa))
    (VB : ReferenceIsometry eb (Prod eb pb)) :
    PureVector (Prod (Prod ea pa) (Prod eb pb)) :=
  ((VB.applyPureVector
      ((VA.applyPureVector μ).reindex (Equiv.prodComm (Prod ea pa) eb))).reindex
    (Equiv.prodComm (Prod eb pb) (Prod ea pa)))

/-- A shared embezzling resource: a bipartite pure state on `ea × eb` together
with local extraction isometries and a purified-distance accuracy bound for
extracting one rank-two maximally entangled register.  All operational
quantities are computed from the data; none is a field of this structure. -/
structure EmbezzlingResource (ea : Type u) (eb : Type v) (pa : Type w) (pb : Type x)
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb] where
  state : PureVector (Prod ea eb)
  accuracy : ℝ
  accuracy_pos : 0 < accuracy
  aliceExtraction : ReferenceIsometry ea (Prod ea pa)
  bobExtraction : ReferenceIsometry eb (Prod eb pb)
  ebitPairing : pa ≃ pb
  ebitRankTwo : Fintype.card pa = 2
  extraction_purifiedDistance_le :
    (embezzlingExtractionVector state aliceExtraction bobExtraction).state.toSubnormalized.purifiedDistance
      ((state.prod (PureVector.maximallyEntangled ebitPairing)).state.reindex
        (embezzlingTargetEquiv ea eb pa pb)).toSubnormalized ≤ accuracy

namespace EmbezzlingResource

variable [Nonempty pa]
variable (R : EmbezzlingResource ea eb pa pb)

/-- The resource state as a density state. -/
def resourceState : State (Prod ea eb) := R.state.state

/-- The extracted rank-two maximally entangled register. -/
def ebitVector : PureVector (Prod pa pb) :=
  PureVector.maximallyEntangled R.ebitPairing

/-- The joint state after both local extraction isometries. -/
def extractionOutputState : State (Prod (Prod ea pa) (Prod eb pb)) :=
  (embezzlingExtractionVector R.state R.aliceExtraction R.bobExtraction).state

/-- The target joint state: the resource with the extracted register attached
and regrouped to the output system. -/
def extractionTargetState : State (Prod (Prod ea pa) (Prod eb pb)) :=
  (R.state.prod R.ebitVector).state.reindex (embezzlingTargetEquiv ea eb pa pb)

/-- The purified-distance extraction error of the resource. -/
def purifiedExtractionError : ℝ :=
  R.extractionOutputState.toSubnormalized.purifiedDistance
    R.extractionTargetState.toSubnormalized

/-- The extraction error of an embezzling resource is at most its accuracy. -/
theorem purifiedExtractionError_le :
    R.purifiedExtractionError ≤ R.accuracy :=
  R.extraction_purifiedDistance_le

end EmbezzlingResource

/-! ## Pure-state purified distance machinery -/

section PureDistance

variable {a : Type u} [Fintype a] [DecidableEq a]
variable {β : Type v} [Fintype β] [DecidableEq β]

/-- Between pure vectors, the subnormalized purified distance of the induced
states is the sine distance `sqrt (1 - |⟨Ψ|Φ⟩|²)`. -/
theorem PureVector.toSub_purifiedDistance_eq (ψ φ : PureVector a) :
    ψ.state.toSubnormalized.purifiedDistance φ.state.toSubnormalized
      = Real.sqrt (1 - ψ.overlapSq φ) := by
  rw [State.toSubnormalized_purifiedDistance_eq, State.purifiedDistance_eq,
    State.squaredFidelity_pure_right_eq_trace, PureVector.state_matrix,
    PureVector.state_matrix, rankOneMatrix_mul_trace_re_eq_overlapSq]

/-- The subnormalized purified distance between two pure states is bounded by
one, since squared overlaps are nonnegative. -/
theorem PureVector.toSub_purifiedDistance_le_one (ψ φ : PureVector a) :
    ψ.state.toSubnormalized.purifiedDistance φ.state.toSubnormalized ≤ 1 := by
  rw [PureVector.toSub_purifiedDistance_eq]
  exact (Real.sqrt_le_one).mpr (by linarith [PureVector.overlapSq_nonneg ψ φ])

/-- The squared overlap of a pure vector with itself is one. -/
theorem PureVector.overlapSq_self (ψ : PureVector a) : ψ.overlapSq ψ = 1 := by
  have h : ψ.overlap ψ = 1 := by
    have htrace : (rankOneMatrix ψ.amp).trace
        = ∑ i, star (ψ.amp i) * ψ.amp i := by
      simp [rankOneMatrix_trace, dotProduct, mul_comm]
    rw [PureVector.overlap_eq_sum, ← htrace, ψ.trace_rankOne_eq_one]
  rw [PureVector.overlapSq_eq_normSq, h]
  simp

/-- The subnormalized purified distance between a pure state and itself, or
between two equal pure vectors, is zero. -/
theorem PureVector.toSub_purifiedDistance_self (ψ : PureVector a) :
    ψ.state.toSubnormalized.purifiedDistance ψ.state.toSubnormalized = 0 := by
  rw [PureVector.toSub_purifiedDistance_eq, PureVector.overlapSq_self]
  simp

/-- The overlap of product pure vectors factors as the product of the factor
overlaps. -/
theorem PureVector.overlap_prod {b : Type v} [Fintype b] [DecidableEq b]
    (ψ₁ φ₁ : PureVector a) (ψ₂ φ₂ : PureVector b) :
    (ψ₁.prod ψ₂).overlap (φ₁.prod φ₂) = ψ₁.overlap φ₁ * ψ₂.overlap φ₂ := by
  rw [PureVector.overlap_eq_sum, PureVector.overlap_eq_sum,
    PureVector.overlap_eq_sum, Fintype.sum_prod_type]
  simp only [PureVector.prod_amp, star_mul, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The squared overlap of product pure vectors factors as the product of the
squared factor overlaps. -/
theorem PureVector.overlapSq_prod {b : Type v} [Fintype b] [DecidableEq b]
    (ψ₁ φ₁ : PureVector a) (ψ₂ φ₂ : PureVector b) :
    (ψ₁.prod ψ₂).overlapSq (φ₁.prod φ₂) = ψ₁.overlapSq φ₁ * ψ₂.overlapSq φ₂ := by
  rw [PureVector.overlapSq_eq_normSq, PureVector.overlapSq_eq_normSq,
    PureVector.overlapSq_eq_normSq, PureVector.overlap_prod, Complex.normSq_mul]

end PureDistance

/-! ## Entry form of the joint extraction vector -/

section ExtractionVector

variable {ra : Type u} {rb : Type v} {rc : Type w} {rd : Type x}
variable [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb]
variable [Fintype rc] [DecidableEq rc] [Fintype rd] [DecidableEq rd]

/-- Entry form of the joint extraction vector: Alice's isometry contributes a
row factor indexed by the Alice output, Bob's a column factor, and the
resource amplitude is read at the corresponding input pair. -/
theorem embezzlingExtractionVector_amp (μ : PureVector (Prod ra rb))
    (VA : ReferenceIsometry ra (Prod ra rc))
    (VB : ReferenceIsometry rb (Prod rb rd))
    (z : Prod (Prod ra rc) (Prod rb rd)) :
    (embezzlingExtractionVector μ VA VB).amp z =
      ∑ b' : rb, VB.matrix z.2 b' *
        (∑ a' : ra, VA.matrix z.1 a' * μ.amp (a', b')) := by
  simp only [embezzlingExtractionVector, ReferenceIsometry.applyPureVector_amp,
    PureVector.reindex_amp, Equiv.prodComm_symm, Equiv.prodComm_apply,
    ReferenceIsometry.applyAmp, Matrix.mulVec, dotProduct, Prod.fst_swap,
    Prod.snd_swap]

/-- Conjugated entrywise orthonormality of an isometry's columns. -/
theorem ReferenceIsometry.sum_star_mul (V : ReferenceIsometry ra rb) (i j : ra) :
    (∑ k : rb, star (V.matrix k i) * V.matrix k j) =
      if i = j then 1 else 0 := by
  have h : (∑ k : rb, star (V.matrix k i) * V.matrix k j)
      = star (∑ k : rb, V.matrix k i * star (V.matrix k j)) := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun k _ => by simp [star_mul, mul_comm]
  rw [h, V.sum_mul_star]
  by_cases hij : i = j <;> simp [hij]

/-- The joint extraction map preserves overlaps: it is an isometric embedding
at the amplitude level. -/
theorem embezzlingExtractionVector_overlap (ψ φ : PureVector (Prod ra rb))
    (VA : ReferenceIsometry ra (Prod ra rc))
    (VB : ReferenceIsometry rb (Prod rb rd)) :
    (embezzlingExtractionVector ψ VA VB).overlap (embezzlingExtractionVector φ VA VB)
      = ψ.overlap φ := by
  rw [embezzlingExtractionVector, embezzlingExtractionVector,
    PureVector.overlap_reindex, VB.overlap_applyPureVector,
    PureVector.overlap_reindex, VA.overlap_applyPureVector]

end ExtractionVector

/-! ## Slot vectors and the embezzling amplitude -/

section EmbezzlingWord

/-- The amplitude constant `1 / sqrt 2`: the overlap between the product slot
vector and the ebit slot vector. -/
private def gam : ℝ := (Real.sqrt 2)⁻¹

private theorem gam_nonneg : 0 ≤ gam := by
  unfold gam
  exact inv_nonneg.mpr (Real.sqrt_nonneg 2)

private theorem gamC_star : star (((gam : ℝ) : ℂ)) = ((gam : ℝ) : ℂ) :=
  Complex.conj_ofReal gam

private theorem gam_sq : gam * gam = 1 / 2 := by
  unfold gam
  rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem gam_two : (2 : ℂ) * (((gam : ℝ) : ℂ) * ((gam : ℝ) : ℂ)) = 1 := by
  have h : ((gam : ℝ) : ℂ) * ((gam : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, gam_sq]
  rw [h]
  norm_num

/-- The product slot vector `|0⟩ ⊗ |0⟩` of the cyclic-shift family. -/
def phiSlot : PureVector (Prod (Fin 2) (Fin 2)) where
  amp := fun u => if u = (0, 0) then 1 else 0
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    simp [dotProduct, star]
    rfl

/-- The ebit slot vector: the canonical maximally entangled qubit pair. -/
def meSlot : PureVector (Prod (Fin 2) (Fin 2)) :=
  PureVector.maximallyEntangled (Equiv.refl (Fin 2))

private theorem phiSlot_amp_zero_zero : phiSlot.amp ((0 : Fin 2), 0) = 1 := rfl

private theorem phiSlot_amp_zero_one : phiSlot.amp ((0 : Fin 2), 1) = 0 := rfl

private theorem phiSlot_amp_one_zero : phiSlot.amp ((1 : Fin 2), 0) = 0 := rfl

private theorem phiSlot_amp_one_one : phiSlot.amp ((1 : Fin 2), 1) = 0 := rfl

private theorem meSlot_amp_zero_zero :
    meSlot.amp ((0 : Fin 2), 0) = ((gam : ℝ) : ℂ) := by
  simp [meSlot, PureVector.maximallyEntangled_amp, Fintype.card_fin, gam,
    ← Complex.ofReal_inv]

private theorem meSlot_amp_one_one :
    meSlot.amp ((1 : Fin 2), 1) = ((gam : ℝ) : ℂ) := by
  simp [meSlot, PureVector.maximallyEntangled_amp, Fintype.card_fin, gam,
    ← Complex.ofReal_inv]

private theorem meSlot_amp_zero_one : meSlot.amp ((0 : Fin 2), 1) = 0 := by
  simp [meSlot, PureVector.maximallyEntangled_amp]

private theorem meSlot_amp_one_zero : meSlot.amp ((1 : Fin 2), 0) = 0 := by
  simp [meSlot, PureVector.maximallyEntangled_amp]

/-- The per-slot amplitude of a slot-vector family member: the product vector
`isPhi = true` or the ebit vector `isPhi = false`. -/
def slotFun (isPhi : Bool) (u : Prod (Fin 2) (Fin 2)) : ℂ :=
  if isPhi then phiSlot.amp u else meSlot.amp u

/-- The four-point evaluation shape of sums over the slot system. -/
private theorem sum_slot_eval (F : Prod (Fin 2) (Fin 2) → ℂ) :
    ∑ u : Prod (Fin 2) (Fin 2), F u
      = F (0, 0) + F (0, 1) + F (1, 0) + F (1, 1) := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, add_assoc]

/-- The per-slot inner products of the two slot vectors: one on the diagonal
and the constant `1 / sqrt 2` off the diagonal. -/
private theorem slot_inner (c c' : Bool) :
    ∑ u : Prod (Fin 2) (Fin 2), slotFun c u * star (slotFun c' u) =
      if c = c' then (1 : ℂ) else ((gam : ℝ) : ℂ) := by
  rcases c with true | false <;> rcases c' with true | false <;>
    simp [slotFun, sum_slot_eval, phiSlot_amp_zero_zero, phiSlot_amp_zero_one,
      phiSlot_amp_one_zero, phiSlot_amp_one_one, meSlot_amp_zero_zero,
      meSlot_amp_zero_one, meSlot_amp_one_zero, meSlot_amp_one_one]
  rw [← two_mul, gam_two]

/-- Head/tail splitting of sums over `Fin (n + 1)`-indexed words. -/
private def finConsEquiv (α : Type u) (n : ℕ) :
    (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := by simp

private theorem sum_fin_cons {α : Type u} {M : Type v} [AddCommMonoid M] (n : ℕ)
    (F : (Fin (n + 1) → α) → M) [Fintype α] [DecidableEq α] :
    ∑ s : (Fin (n + 1) → α), F s
      = ∑ u : α, ∑ t : (Fin n → α), F (Fin.cases u t) := by
  rw [Fintype.sum_equiv (finConsEquiv α n) F (fun p => F (Fin.cases p.1 p.2))
    (fun s => by
      show F s = F (Fin.cons (s 0) (Fin.tail s))
      rw [Fin.cons_self_tail s]), Fintype.sum_prod_type]

/-- Conjugated per-slot inner products: one on the diagonal and the constant
`1 / sqrt 2` off the diagonal. -/
private theorem slot_inner_star (c c' : Bool) :
    ∑ u : Prod (Fin 2) (Fin 2), star (slotFun c u) * slotFun c' u =
      if c = c' then (1 : ℂ) else ((gam : ℝ) : ℂ) := by
  have h : (∑ u : Prod (Fin 2) (Fin 2), star (slotFun c u) * slotFun c' u)
      = star (∑ u : Prod (Fin 2) (Fin 2), slotFun c u * star (slotFun c' u)) := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun u _ => by
      rw [star_mul, star_star, mul_comm]
  rw [h, slot_inner c c']
  by_cases hcc : c = c' <;> simp [hcc, gamC_star]

/-- Sums of products over slot words factor as products of per-slot sums. -/
private theorem sum_word_prod {m : ℕ} (g : Fin m → Prod (Fin 2) (Fin 2) → ℂ) :
    ∑ s : (Fin m → Prod (Fin 2) (Fin 2)), ∏ k : Fin m, g k (s k)
      = ∏ k : Fin m, ∑ u : Prod (Fin 2) (Fin 2), g k u := by
  induction m with
  | zero =>
      rw [Finset.sum_eq_single (fun i : Fin 0 => (Fin.elim0 i : Prod (Fin 2) (Fin 2)))]
      · rw [Fin.prod_univ_zero, Fin.prod_univ_zero]
      · intro b _ hb; exact (hb (Subsingleton.elim b _)).elim
      · intro hnot
        exact absurd (Finset.mem_univ (fun i : Fin 0 => Fin.elim0 i)) hnot
  | succ n ih =>
      have hterm : ∀ (u : Prod (Fin 2) (Fin 2)) (t : Fin n → Prod (Fin 2) (Fin 2)),
          ∏ k : Fin (n + 1), g k (Fin.cases u t k)
            = g 0 u * ∏ k : Fin n, g k.succ (t k) := by
        intro u t
        rw [Fin.prod_univ_succ, show Fin.cases u t 0 = u from rfl]
        exact congrArg (fun x => g 0 u * x)
          (Finset.prod_congr rfl fun k _ =>
            congrArg (g k.succ) (show Fin.cases u t k.succ = t k from rfl))
      calc ∑ s : (Fin (n + 1) → Prod (Fin 2) (Fin 2)), ∏ k : Fin (n + 1), g k (s k)
          = ∑ u : Prod (Fin 2) (Fin 2),
              ∑ t : (Fin n → Prod (Fin 2) (Fin 2)),
                g 0 u * ∏ k : Fin n, g k.succ (t k) := by
            rw [sum_fin_cons, Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun t _ => hterm u t]
        _ = ((∑ u : Prod (Fin 2) (Fin 2), g 0 u) *
              ∑ t : (Fin n → Prod (Fin 2) (Fin 2)), ∏ k : Fin n, g k.succ (t k)) := by
            have hin : ∀ u : Prod (Fin 2) (Fin 2),
                (∑ t : (Fin n → Prod (Fin 2) (Fin 2)),
                    g 0 u * ∏ k : Fin n, g k.succ (t k))
                  = g 0 u * (∑ t : (Fin n → Prod (Fin 2) (Fin 2)),
                      ∏ k : Fin n, g k.succ (t k)) := fun u =>
                (Finset.mul_sum Finset.univ
                  (fun (t : Fin n → Prod (Fin 2) (Fin 2)) =>
                    ∏ k : Fin n, g k.succ (t k)) (g 0 u)).symm
            rw [Finset.sum_congr rfl fun u _ => hin u, Finset.sum_mul]
        _ = ((∑ u : Prod (Fin 2) (Fin 2), g 0 u) *
              ∏ k : Fin n, ∑ u : Prod (Fin 2) (Fin 2), g k.succ u) := by
            rw [ih (fun k => g k.succ)]
        _ = ∏ k : Fin (n + 1), ∑ u : Prod (Fin 2) (Fin 2), g k u := by
            rw [Fin.prod_univ_succ]

/-- The unnormalized embezzling amplitude on slot words: the sum over `j < m`
of the products with `j` product-vector slots followed by `m - j` ebit
slots. -/
def emuWord (m : ℕ) (s : Fin m → Prod (Fin 2) (Fin 2)) : ℂ :=
  ∑ j ∈ Finset.range m, ∏ k : Fin m, slotFun (decide ((k : ℕ) < j)) (s k)

/-- The Gram sum of the unnormalized embezzling amplitude. -/
private def Tword (m : ℕ) : ℂ :=
  ∑ s : (Fin m → Prod (Fin 2) (Fin 2)), emuWord m s * star (emuWord m s)

/-- Expansion of the Gram sum into per-slot constant products. -/
private theorem Tword_eq (m : ℕ) : Tword m =
    ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m,
      ∏ k : Fin m,
        (if decide ((k : ℕ) < j) = decide ((k : ℕ) < j')
          then (1 : ℂ) else ((gam : ℝ) : ℂ)) := by
  have hstar : ∀ s : (Fin m → Prod (Fin 2) (Fin 2)),
      star (emuWord m s) =
        ∑ j' ∈ Finset.range m,
          ∏ k : Fin m, star (slotFun (decide ((k : ℕ) < j')) (s k)) := by
    intro s
    rw [emuWord, star_sum]
    exact Finset.sum_congr rfl fun j _ => star_prod _ _
  have hterm : ∀ (s : Fin m → Prod (Fin 2) (Fin 2)) (j j' : ℕ),
      (∏ k : Fin m, slotFun (decide ((k : ℕ) < j)) (s k)) *
          ∏ k : Fin m, star (slotFun (decide ((k : ℕ) < j')) (s k))
        = ∏ k : Fin m,
            slotFun (decide ((k : ℕ) < j)) (s k)
              * star (slotFun (decide ((k : ℕ) < j')) (s k)) :=
    fun _ _ _ => Finset.prod_mul_distrib.symm
  calc Tword m = ∑ s : (Fin m → Prod (Fin 2) (Fin 2)),
        ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m,
          ∏ k : Fin m,
            slotFun (decide ((k : ℕ) < j)) (s k)
              * star (slotFun (decide ((k : ℕ) < j')) (s k)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hstar, emuWord, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun j' _ => hterm s j j'
    _ = ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m,
          ∑ s : (Fin m → Prod (Fin 2) (Fin 2)),
            ∏ k : Fin m,
              slotFun (decide ((k : ℕ) < j)) (s k)
                * star (slotFun (decide ((k : ℕ) < j')) (s k)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m,
          ∏ k : Fin m,
            ∑ u : Prod (Fin 2) (Fin 2),
              slotFun (decide ((k : ℕ) < j)) u
                * star (slotFun (decide ((k : ℕ) < j')) u) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ =>
          sum_word_prod
            (fun k => slotFun (decide ((k : ℕ) < j))
              * star (slotFun (decide ((k : ℕ) < j'))))
    _ = ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m,
          ∏ k : Fin m,
            (if decide ((k : ℕ) < j) = decide ((k : ℕ) < j')
              then (1 : ℂ) else ((gam : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ =>
          Finset.prod_congr rfl fun k _ =>
            slot_inner (decide ((k : ℕ) < j)) (decide ((k : ℕ) < j'))

/-- The real Gram sum of the embezzling amplitude. -/
private def Tre (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, gam ^ (Int.natAbs ((j : ℤ) - j'))

/-- The shifted Gram sum governing the extraction overlap. -/
private def Gre (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m,
    gam ^ (Int.natAbs (((j : ℤ) + 1) - j'))

/-- The geometric sum of the slot overlap constant. -/
private def Dre (m : ℕ) : ℝ := ∑ k ∈ Finset.range m, gam ^ k

private theorem prodFin_mismatch_comm (m x y : ℕ) :
    ∏ k : Fin m,
        (if decide ((k : ℕ) < y) = decide ((k : ℕ) < x)
          then (1 : ℂ) else ((gam : ℝ) : ℂ))
      = ∏ k : Fin m,
          (if decide ((k : ℕ) < x) = decide ((k : ℕ) < y)
            then (1 : ℂ) else ((gam : ℝ) : ℂ)) :=
  Finset.prod_congr rfl fun k _ => by
    cases h1 : decide ((k : ℕ) < y) <;> cases h2 : decide ((k : ℕ) < x) <;> rfl

private theorem prodFin_mismatch_of_le (m x y : ℕ) (hxy : x ≤ y) (hy : y ≤ m) :
    ∏ k : Fin m,
        (if decide ((k : ℕ) < x) = decide ((k : ℕ) < y)
          then (1 : ℂ) else ((gam : ℝ) : ℂ))
      = ((gam : ℝ) : ℂ) ^ (y - x) := by
  have hper : ∀ k : Fin m,
      (if decide ((k : ℕ) < x) = decide ((k : ℕ) < y)
          then (1 : ℂ) else ((gam : ℝ) : ℂ))
        = if x ≤ (k : ℕ) ∧ (k : ℕ) < y then ((gam : ℝ) : ℂ) else 1 := by
    intro k
    rcases lt_or_ge (k : ℕ) x with h1 | h1
    · have hy' : (k : ℕ) < y := by omega
      simp [h1, hy']
    · rcases lt_or_ge (k : ℕ) y with h2 | h2
      · simp [Nat.not_lt.mpr h1, h2]
      · simp [Nat.not_lt.mpr h1, Nat.not_lt.mpr h2]
  have hrange : (∏ k : Fin m,
          (if x ≤ (k : ℕ) ∧ (k : ℕ) < y then ((gam : ℝ) : ℂ) else 1))
      = ∏ k ∈ Finset.range m,
          (if x ≤ k ∧ k < y then ((gam : ℝ) : ℂ) else 1) := by
    rw [Finset.prod_fin_eq_prod_range]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkm : k < m := Finset.mem_range.mp hk
    simp only [dite_eq_left hkm]
  have hfil : (Finset.range m).filter (fun k => x ≤ k ∧ k < y) = Finset.Ico x y := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [Finset.prod_congr rfl fun k _ => hper k, hrange, ← Finset.prod_filter
    (fun k : ℕ => x ≤ k ∧ k < y) (fun _ => ((gam : ℝ) : ℂ)), Finset.prod_const, hfil,
    Nat.card_Ico]

/-- The mismatch-count product in symmetric form: over a full slot range, the
number of slots on which two cutoffs disagree is their distance. -/
private theorem prodFin_mismatch (m x y : ℕ) (hx : x ≤ m) (hy : y ≤ m) :
    ∏ k : Fin m,
        (if decide ((k : ℕ) < x) = decide ((k : ℕ) < y)
          then (1 : ℂ) else ((gam : ℝ) : ℂ))
      = ((gam : ℝ) : ℂ) ^ (Int.natAbs ((x : ℤ) - y)) := by
  rcases le_total x y with h | h
  · rw [prodFin_mismatch_of_le m x y h hy]
    congr 1
    omega
  · rw [prodFin_mismatch_comm, prodFin_mismatch_of_le m y x h hx]
    congr 1
    omega

/-- The Gram sum of the embezzling amplitude is the real Gram sum. -/
private theorem Tword_eq_real (m : ℕ) : Tword m = ((Tre m : ℝ) : ℂ) := by
  have key : ∀ j ∈ Finset.range m, ∀ j' ∈ Finset.range m,
      (∏ k : Fin m,
          (if decide ((k : ℕ) < j) = decide ((k : ℕ) < j')
            then (1 : ℂ) else ((gam : ℝ) : ℂ)))
        = ((gam ^ (Int.natAbs ((j : ℤ) - j')) : ℝ) : ℂ) := by
    intro j hj j' hj'
    have h1 : j ≤ m := Nat.le_of_lt (Finset.mem_range.mp hj)
    have h2 : j' ≤ m := Nat.le_of_lt (Finset.mem_range.mp hj')
    rw [prodFin_mismatch m j j' h1 h2]
    exact (Complex.ofReal_pow gam _).symm
  calc Tword m = ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m,
          ∏ k : Fin m, (if decide ((k : ℕ) < j) = decide ((k : ℕ) < j')
            then (1 : ℂ) else ((gam : ℝ) : ℂ)) := Tword_eq m
    _ = ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m,
          ((gam ^ (Int.natAbs ((j : ℤ) - j')) : ℝ) : ℂ) := by
          exact Finset.sum_congr rfl fun j hj =>
            Finset.sum_congr rfl fun j' hj' => key j hj j' hj'
    _ = ((Tre m : ℝ) : ℂ) := by
          rw [Tre]
          simp only [Complex.ofReal_sum]

/-- The real Gram sum is at least the number of terms, by the diagonal. -/
private theorem le_Tre (m : ℕ) : (m : ℝ) ≤ Tre m := by
  have hdiag : ((Finset.range m) ×ˢ (Finset.range m)).filter (fun p => p.1 = p.2)
      = (Finset.range m).image (fun j : ℕ => (j, j)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨p.1, by omega, by simp [Prod.ext_iff, h3]⟩
    · rintro ⟨j, hj, hjj⟩
      rw [Prod.ext_iff] at hjj
      omega
  have hone : ∑ p ∈ ((Finset.range m) ×ˢ (Finset.range m)).filter (fun p => p.1 = p.2),
        (1 : ℝ)
      = ((((Finset.range m) ×ˢ (Finset.range m)).filter (fun p => p.1 = p.2)).card : ℝ) := by
    simp [Finset.sum_const]
  have hgamma : ∑ p ∈ ((Finset.range m) ×ˢ (Finset.range m)).filter (fun p => p.1 = p.2),
        (1 : ℝ)
      = ∑ p ∈ ((Finset.range m) ×ˢ (Finset.range m)).filter (fun p => p.1 = p.2),
          gam ^ (Int.natAbs ((p.1 : ℤ) - p.2)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    have hpp : p.1 = p.2 := hp.2
    rw [hpp, sub_self, Int.natAbs_zero, pow_zero]
  have hprod : ∑ p ∈ (Finset.range m) ×ˢ (Finset.range m),
        gam ^ (Int.natAbs ((p.1 : ℤ) - p.2))
      = Tre m := by
    rw [Tre, Finset.sum_product]
  calc (m : ℝ) = ((((Finset.range m) ×ˢ (Finset.range m)).filter
        (fun p => p.1 = p.2)).card : ℝ) := by
          rw [hdiag, Finset.card_image_of_injOn
            (fun a _ b _ h => by simpa using congrArg Prod.fst h), Finset.card_range]
    _ = ∑ p ∈ ((Finset.range m) ×ˢ (Finset.range m)).filter (fun p => p.1 = p.2),
          (1 : ℝ) := hone.symm
    _ = ∑ p ∈ ((Finset.range m) ×ˢ (Finset.range m)).filter (fun p => p.1 = p.2),
          gam ^ (Int.natAbs ((p.1 : ℤ) - p.2)) := hgamma
    _ ≤ ∑ p ∈ (Finset.range m) ×ˢ (Finset.range m),
          gam ^ (Int.natAbs ((p.1 : ℤ) - p.2)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          exact (Finset.mem_filter.mp hp).1
        · intro p _ _
          exact pow_nonneg gam_nonneg _
    _ = Tre m := hprod


private theorem sum_range_telescope {M : Type v} [AddCommGroup M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f i - f (i + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; abel

/-- The geometric sum identity for the slot overlap constant. -/
private theorem one_sub_gam_mul_Dre (m : ℕ) : (1 - gam) * Dre m = 1 - gam ^ m := by
  have hgeo : (∑ k ∈ Finset.range m, gam ^ k) * (gam - 1) + 1 = gam ^ m := by
    have h := geom_sum_mul_add (gam - 1) m
    rw [show gam - 1 + 1 = gam from by ring] at h
    exact h
  rw [Dre]
  nlinarith [hgeo]

/-- The row-sum function shared by the two Gram sums. -/
private def embRow (m i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, gam ^ (Int.natAbs ((i : ℤ) - k))

private theorem sum_range_reflect' (m : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range m, f (m - 1 - k) = ∑ k ∈ Finset.range m, f k :=
  Finset.sum_range_reflect f m

private theorem Tre_sub_Gre (m : ℕ) : Tre m - Gre m = 1 - gam ^ m := by
  have hTre : Tre m = ∑ j ∈ Finset.range m, embRow m j := by
    rw [Tre]
    exact Finset.sum_congr rfl fun j _ => rfl
  have hGre : Gre m = ∑ j ∈ Finset.range m, embRow m (j + 1) := by
    rw [Gre]
    exact Finset.sum_congr rfl fun j _ => rfl
  have hR0 : embRow m 0 = Dre m := by
    rw [Dre]
    exact Finset.sum_congr rfl fun k _ => by
      rw [show (((0 : ℕ) : ℤ) - ((k : ℕ) : ℤ)).natAbs = ((k : ℕ)) from by omega]
  have hRm : embRow m m = gam * Dre m := by
    have hterm : ∀ k ∈ Finset.range m,
        gam ^ (Int.natAbs (((m : ℤ)) - (k : ℤ))) = gam * gam ^ (m - 1 - k) := by
      intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      rw [show ((m : ℤ) - ((k : ℕ) : ℤ)).natAbs = ((m - k : ℕ)) from by omega,
        show (m - k : ℕ) = (m - 1 - k) + 1 from by omega, pow_add, pow_one]
      ring
    rw [embRow, Dre, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_range_reflect' m (fun k => gam ^ k)]
  rw [hTre, hGre, ← Finset.sum_sub_distrib, sum_range_telescope (embRow m) m, hR0, hRm]
  rw [show Dre m - gam * Dre m = (1 - gam) * Dre m from by ring,
    one_sub_gam_mul_Dre m]

private def finSnocEquiv (α : Type u) (n : ℕ) :
    (Fin (n + 1) → α) ≃ (Fin n → α) × α where
  toFun f := (Fin.init f, f (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := Fin.snoc_init_self f
  right_inv p := by simp

private theorem sum_fin_snoc {α : Type u} {M : Type v} [AddCommMonoid M] (n : ℕ)
    (F : (Fin (n + 1) → α) → M) [Fintype α] [DecidableEq α] :
    ∑ s : (Fin (n + 1) → α), F s
      = ∑ t : (Fin n → α), ∑ u : α, F (Fin.snoc t u) := by
  rw [Fintype.sum_equiv (finSnocEquiv α n) F (fun p => F (Fin.snoc p.1 p.2))
    (fun s => by
      show F s = F (Fin.snoc (Fin.init s) (s (Fin.last n)))
      rw [Fin.snoc_init_self s]), Fintype.sum_prod_type]

private def consVec {n : ℕ} (u : Prod (Fin 2) (Fin 2))
    (t : Fin n → Prod (Fin 2) (Fin 2)) : Fin (n + 1) → Prod (Fin 2) (Fin 2) :=
  Fin.cons u t

private theorem consVec_zero {n : ℕ} (u : Prod (Fin 2) (Fin 2))
    (t : Fin n → Prod (Fin 2) (Fin 2)) : consVec u t 0 = u := rfl

private theorem consVec_succ {n : ℕ} (u : Prod (Fin 2) (Fin 2))
    (t : Fin n → Prod (Fin 2) (Fin 2)) (k : Fin n) : consVec u t k.succ = t k := rfl

private def snocVec {n : ℕ} (t : Fin n → Prod (Fin 2) (Fin 2))
    (u : Prod (Fin 2) (Fin 2)) : Fin (n + 1) → Prod (Fin 2) (Fin 2) := fun i =>
  if h : (i : ℕ) < n then t ⟨(i : ℕ), h⟩ else u

private theorem snocVec_castSucc {n : ℕ} (t : Fin n → Prod (Fin 2) (Fin 2))
    (u : Prod (Fin 2) (Fin 2)) (k : Fin n) : snocVec t u k.castSucc = t k := by
  have h : ((k.castSucc : Fin (n + 1)) : ℕ) < n := by simp
  show (if h' : ((k.castSucc : Fin (n + 1)) : ℕ) < n then t ⟨_, h'⟩ else u) = t k
  simp only [h, dite_true]
  exact congrArg t (Fin.ext (by simp))

private theorem snocVec_last {n : ℕ} (t : Fin n → Prod (Fin 2) (Fin 2))
    (u : Prod (Fin 2) (Fin 2)) : snocVec t u (Fin.last n) = u := by
  have h : ¬(((Fin.last n : Fin (n + 1)) : ℕ) < n) := by simp
  show (if h' : ((Fin.last n : Fin (n + 1)) : ℕ) < n then t ⟨_, h'⟩ else u) = u
  simp only [h, dite_false]

private theorem init_snocVec {n : ℕ} (t : Fin n → Prod (Fin 2) (Fin 2))
    (u : Prod (Fin 2) (Fin 2)) : Fin.init (snocVec t u) = t := by
  funext k
  show snocVec t u k.castSucc = t k
  exact snocVec_castSucc t u k

set_option maxHeartbeats 1000000 in
private theorem sum4_reorder {m : ℕ}
    (F : (Fin m → Prod (Fin 2) (Fin 2)) → Prod (Fin 2) (Fin 2) → ℕ → ℕ → ℂ) :
    (∑ t : (Fin m → Prod (Fin 2) (Fin 2)), ∑ u : Prod (Fin 2) (Fin 2),
      ∑ j ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 1), F t u j j')
      = (∑ j ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 1),
          ∑ t : (Fin m → Prod (Fin 2) (Fin 2)), ∑ u : Prod (Fin 2) (Fin 2),
            F t u j j') := by
  calc (∑ t : (Fin m → Prod (Fin 2) (Fin 2)), ∑ u : Prod (Fin 2) (Fin 2),
        ∑ j ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 1), F t u j j')
      = (∑ t : (Fin m → Prod (Fin 2) (Fin 2)), ∑ j ∈ Finset.range (m + 1),
        ∑ u : Prod (Fin 2) (Fin 2),
        ∑ j' ∈ Finset.range (m + 1), F t u j j') := by
        exact Finset.sum_congr (M := ℂ) rfl fun t _ =>
          Finset.sum_comm (s := Finset.univ) (t := Finset.range (m + 1))
            (f := fun (u : Prod (Fin 2) (Fin 2)) (j : ℕ) =>
              ∑ j' ∈ Finset.range (m + 1), F t u j j')
    _ = (∑ t : (Fin m → Prod (Fin 2) (Fin 2)), ∑ j ∈ Finset.range (m + 1),
        ∑ j' ∈ Finset.range (m + 1), ∑ u : Prod (Fin 2) (Fin 2), F t u j j') := by
        exact Finset.sum_congr (M := ℂ) rfl fun t _ =>
          Finset.sum_congr (M := ℂ) rfl fun j _ =>
            Finset.sum_comm (s := Finset.univ) (t := Finset.range (m + 1))
              (f := fun (u : Prod (Fin 2) (Fin 2)) (j' : ℕ) => F t u j j')
    _ = (∑ j ∈ Finset.range (m + 1), ∑ t : (Fin m → Prod (Fin 2) (Fin 2)),
        ∑ j' ∈ Finset.range (m + 1), ∑ u : Prod (Fin 2) (Fin 2), F t u j j') := by
        exact Finset.sum_comm (s := Finset.univ) (t := Finset.range (m + 1))
          (f := fun (t : Fin m → Prod (Fin 2) (Fin 2)) (j : ℕ) =>
            ∑ j' ∈ Finset.range (m + 1), ∑ u : Prod (Fin 2) (Fin 2), F t u j j')
    _ = (∑ j ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 1),
        ∑ t : (Fin m → Prod (Fin 2) (Fin 2)), ∑ u : Prod (Fin 2) (Fin 2),
          F t u j j') := by
        exact Finset.sum_congr (M := ℂ) rfl fun j _ =>
          Finset.sum_comm (s := Finset.univ) (t := Finset.range (m + 1))
            (f := fun (t : Fin m → Prod (Fin 2) (Fin 2)) (j' : ℕ) =>
              ∑ u : Prod (Fin 2) (Fin 2), F t u j j')

private theorem sum_t_u_factor_const {m : ℕ} (c : ℂ)
    (F : (Fin m → Prod (Fin 2) (Fin 2)) → ℂ) (G : Prod (Fin 2) (Fin 2) → ℂ) :
    ∑ t : (Fin m → Prod (Fin 2) (Fin 2)), ∑ u : Prod (Fin 2) (Fin 2), c * F t * G u
      = c * (∑ t : (Fin m → Prod (Fin 2) (Fin 2)), F t)
          * (∑ u : Prod (Fin 2) (Fin 2), G u) := by
  calc ∑ t : (Fin m → Prod (Fin 2) (Fin 2)), ∑ u : Prod (Fin 2) (Fin 2), c * F t * G u
      = ∑ t : (Fin m → Prod (Fin 2) (Fin 2)),
          c * F t * (∑ u : Prod (Fin 2) (Fin 2), G u) := by
        exact Finset.sum_congr (M := ℂ) rfl fun t _ =>
          (Finset.mul_sum Finset.univ G (c * F t)).symm
    _ = c * (∑ t : (Fin m → Prod (Fin 2) (Fin 2)), F t)
          * (∑ u : Prod (Fin 2) (Fin 2), G u) := by
        rw [Finset.sum_congr (M := ℂ) rfl fun t _ =>
          (show c * F t * (∑ u : Prod (Fin 2) (Fin 2), G u)
              = F t * (c * (∑ u : Prod (Fin 2) (Fin 2), G u)) from by ring),
          ← Finset.sum_mul]
        ring

/-- The pulled-back overlap sum of the cyclic-shift extraction. -/
private def Gword (m : ℕ) : ℂ :=
  ∑ s : (Fin (m + 1) → Prod (Fin 2) (Fin 2)),
    star (emuWord (m + 1) s)
      * emuWord (m + 1) (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2)) (Fin.init s))
      * meSlot.amp (s (Fin.last m))

set_option maxHeartbeats 4000000 in
/-- Expansion of the pulled-back overlap sum into per-slot constant products. -/
private theorem Gword_eq (m : ℕ) : Gword m =
    ∑ j ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 1),
      slotFun (decide (0 < j')) ((0, 0) : Prod (Fin 2) (Fin 2))
      * (∏ k : Fin m,
          (if decide ((k : ℕ) < j) = decide ((k : ℕ) + 1 < j')
            then (1 : ℂ) else ((gam : ℝ) : ℂ)))
      * (if decide (m < j) = false then (1 : ℂ) else ((gam : ℝ) : ℂ)) := by
  have hsnoc : ∀ (t : Fin m → Prod (Fin 2) (Fin 2)) (u : Prod (Fin 2) (Fin 2)) (j : ℕ),
      (∏ k : Fin (m + 1), slotFun (decide ((k : ℕ) < j)) (snocVec t u k))
          = (∏ k : Fin m, slotFun (decide ((k : ℕ) < j)) (t k))
            * slotFun (decide (m < j)) u := by
    intro t u j
    rw [Fin.prod_univ_castSucc, snocVec_last t u]
    refine congrArg (fun x => x * slotFun (decide (m < j)) u) ?_
    exact Finset.prod_congr rfl fun k _ =>
      congrArg (slotFun (decide ((k : ℕ) < j))) (snocVec_castSucc t u k)
  have hcons : ∀ (t : Fin m → Prod (Fin 2) (Fin 2)) (j' : ℕ),
      (∏ k : Fin (m + 1),
          slotFun (decide ((k : ℕ) < j')) (consVec ((0, 0) : Prod (Fin 2) (Fin 2)) t k))
          = slotFun (decide (0 < j')) ((0, 0) : Prod (Fin 2) (Fin 2))
            * ∏ k : Fin m, slotFun (decide ((k : ℕ) + 1 < j')) (t k) := by
    intro t j'
    rw [Fin.prod_univ_succ, consVec_zero ((0, 0) : Prod (Fin 2) (Fin 2)) t]
    refine congrArg
      (fun x => slotFun (decide (0 < j')) ((0, 0) : Prod (Fin 2) (Fin 2)) * x) ?_
    exact Finset.prod_congr rfl fun k _ => by
      rw [show ((k.succ : Fin (m + 1)) : ℕ) = ((k : ℕ) + 1) from rfl,
        consVec_succ ((0, 0) : Prod (Fin 2) (Fin 2)) t k]
  have hstar : ∀ (t : Fin m → Prod (Fin 2) (Fin 2)) (u : Prod (Fin 2) (Fin 2)),
      star (emuWord (m + 1) (snocVec t u))
          * emuWord (m + 1) (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2)) (Fin.init (snocVec t u)))
          * meSlot.amp (snocVec t u (Fin.last m))
        = ∑ j ∈ Finset.range (m + 1),
            ∑ j' ∈ Finset.range (m + 1),
              slotFun (decide (0 < j')) ((0, 0) : Prod (Fin 2) (Fin 2))
              * (∏ k : Fin m,
                  star (slotFun (decide ((k : ℕ) < j)) (t k))
                    * slotFun (decide ((k : ℕ) + 1 < j')) (t k))
              * (star (slotFun (decide (m < j)) u) * meSlot.amp u) := by
    intro t u
    have hfix : Fin.init (snocVec t u) = t := init_snocVec t u
    calc star (emuWord (m + 1) (snocVec t u))
            * emuWord (m + 1)
                (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2)) (Fin.init (snocVec t u)))
            * meSlot.amp (snocVec t u (Fin.last m))
        = (∑ j ∈ Finset.range (m + 1),
              star (∏ k : Fin (m + 1), slotFun (decide ((k : ℕ) < j)) (snocVec t u k)))
            * (∑ j' ∈ Finset.range (m + 1),
                ∏ k : Fin (m + 1),
                  slotFun (decide ((k : ℕ) < j'))
                    (consVec ((0, 0) : Prod (Fin 2) (Fin 2))
                      (Fin.init (snocVec t u)) k))
            * meSlot.amp (snocVec t u (Fin.last m)) := by
              have he1 : emuWord (m + 1) (snocVec t u)
                  = ∑ j ∈ Finset.range (m + 1),
                      ∏ k : Fin (m + 1), slotFun (decide ((k : ℕ) < j)) (snocVec t u k) := rfl
              have he2 : emuWord (m + 1)
                    (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2)) (Fin.init (snocVec t u)))
                  = ∑ j' ∈ Finset.range (m + 1),
                      ∏ k : Fin (m + 1),
                        slotFun (decide ((k : ℕ) < j'))
                          (consVec ((0, 0) : Prod (Fin 2) (Fin 2))
                            (Fin.init (snocVec t u)) k) := rfl
              rw [he1, he2, star_sum]
      _ = ∑ j ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 1),
            (star (∏ k : Fin (m + 1), slotFun (decide ((k : ℕ) < j)) (snocVec t u k))
              * ∏ k : Fin (m + 1),
                  slotFun (decide ((k : ℕ) < j'))
                    (consVec ((0, 0) : Prod (Fin 2) (Fin 2))
                      (Fin.init (snocVec t u)) k))
            * meSlot.amp (snocVec t u (Fin.last m)) := by
              rw [Finset.sum_mul_sum, Finset.sum_mul]
              exact Finset.sum_congr (M := ℂ) rfl fun i _ =>
                Finset.sum_mul (Finset.range (m + 1))
                  (fun j => star (∏ k : Fin (m + 1),
                        slotFun (decide ((k : ℕ) < i)) (snocVec t u k))
                    * ∏ k : Fin (m + 1),
                        slotFun (decide ((k : ℕ) < j))
                          (consVec ((0, 0) : Prod (Fin 2) (Fin 2))
                            (Fin.init (snocVec t u)) k))
                  (meSlot.amp (snocVec t u (Fin.last m)))
      _ = ∑ j ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 1),
            slotFun (decide (0 < j')) ((0, 0) : Prod (Fin 2) (Fin 2))
            * (∏ k : Fin m,
                star (slotFun (decide ((k : ℕ) < j)) (t k))
                  * slotFun (decide ((k : ℕ) + 1 < j')) (t k))
            * (star (slotFun (decide (m < j)) u) * meSlot.amp u) := by
              refine Finset.sum_congr (M := ℂ) rfl fun j _ => ?_
              refine Finset.sum_congr (M := ℂ) rfl fun j' _ => ?_
              rw [hsnoc t u j, hfix, hcons t j', star_mul, star_prod,
                Finset.prod_mul_distrib, snocVec_last t u]
              ring
  calc Gword m = ∑ t : (Fin m → Prod (Fin 2) (Fin 2)),
          ∑ u : Prod (Fin 2) (Fin 2),
            ∑ j ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 1),
              slotFun (decide (0 < j')) ((0, 0) : Prod (Fin 2) (Fin 2))
              * (∏ k : Fin m,
                  star (slotFun (decide ((k : ℕ) < j)) (t k))
                    * slotFun (decide ((k : ℕ) + 1 < j')) (t k))
              * (star (slotFun (decide (m < j)) u) * meSlot.amp u) := by
        rw [Gword, sum_fin_snoc]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => hstar t u
    _ = ∑ j ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 1),
          ∑ t : (Fin m → Prod (Fin 2) (Fin 2)),
            ∑ u : Prod (Fin 2) (Fin 2),
              slotFun (decide (0 < j')) ((0, 0) : Prod (Fin 2) (Fin 2))
              * (∏ k : Fin m,
                  star (slotFun (decide ((k : ℕ) < j)) (t k))
                    * slotFun (decide ((k : ℕ) + 1 < j')) (t k))
              * (star (slotFun (decide (m < j)) u) * meSlot.amp u) := by
        exact sum4_reorder (m := m)
          (fun (t : Fin m → Prod (Fin 2) (Fin 2)) (u : Prod (Fin 2) (Fin 2)) (j j' : ℕ) =>
            slotFun (decide (0 < j')) ((0, 0) : Prod (Fin 2) (Fin 2))
            * (∏ k : Fin m,
                star (slotFun (decide ((k : ℕ) < j)) (t k))
                  * slotFun (decide ((k : ℕ) + 1 < j')) (t k))
            * (star (slotFun (decide (m < j)) u) * meSlot.amp u))
    _ = ∑ j ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 1),
          slotFun (decide (0 < j')) ((0, 0) : Prod (Fin 2) (Fin 2))
          * (∑ t : (Fin m → Prod (Fin 2) (Fin 2)),
              ∏ k : Fin m,
                star (slotFun (decide ((k : ℕ) < j)) (t k))
                  * slotFun (decide ((k : ℕ) + 1 < j')) (t k))
          * (∑ u : Prod (Fin 2) (Fin 2),
              star (slotFun (decide (m < j)) u) * meSlot.amp u) := by
        refine Finset.sum_congr (M := ℂ) rfl fun j _ => ?_
        refine Finset.sum_congr (M := ℂ) rfl fun j' _ => ?_
        exact sum_t_u_factor_const
          (slotFun (decide (0 < j')) ((0, 0) : Prod (Fin 2) (Fin 2)))
          (fun t => ∏ k : Fin m,
              star (slotFun (decide ((k : ℕ) < j)) (t k))
                * slotFun (decide ((k : ℕ) + 1 < j')) (t k))
          (fun u => star (slotFun (decide (m < j)) u) * meSlot.amp u)
    _ = ∑ j ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 1),
          slotFun (decide (0 < j')) ((0, 0) : Prod (Fin 2) (Fin 2))
          * (∏ k : Fin m,
              (if decide ((k : ℕ) < j) = decide ((k : ℕ) + 1 < j')
                then (1 : ℂ) else ((gam : ℝ) : ℂ)))
          * (if decide (m < j) = false then (1 : ℂ) else ((gam : ℝ) : ℂ)) := by
        have h1 : ∀ j j' : ℕ,
            (∑ t : (Fin m → Prod (Fin 2) (Fin 2)),
                ∏ k : Fin m,
                  star (slotFun (decide ((k : ℕ) < j)) (t k))
                    * slotFun (decide ((k : ℕ) + 1 < j')) (t k))
              = ∏ k : Fin m,
                  (if decide ((k : ℕ) < j) = decide ((k : ℕ) + 1 < j')
                    then (1 : ℂ) else ((gam : ℝ) : ℂ)) := by
          intro j j'
          rw [show (∑ t : (Fin m → Prod (Fin 2) (Fin 2)),
                ∏ k : Fin m,
                  star (slotFun (decide ((k : ℕ) < j)) (t k))
                    * slotFun (decide ((k : ℕ) + 1 < j')) (t k))
              = ∏ k : Fin m,
                  ∑ u : Prod (Fin 2) (Fin 2),
                    star (slotFun (decide ((k : ℕ) < j)) u)
                      * slotFun (decide ((k : ℕ) + 1 < j')) u
              from sum_word_prod
                (fun k => star (slotFun (decide ((k : ℕ) < j)))
                  * slotFun (decide ((k : ℕ) + 1 < j')))]
          exact Finset.prod_congr rfl fun k _ =>
            slot_inner_star (decide ((k : ℕ) < j)) (decide ((k : ℕ) + 1 < j'))
        have h2 : ∀ j : ℕ,
            (∑ u : Prod (Fin 2) (Fin 2),
                star (slotFun (decide (m < j)) u) * meSlot.amp u)
              = if decide (m < j) = false then (1 : ℂ) else ((gam : ℝ) : ℂ) :=
          fun j => slot_inner_star (decide (m < j)) false
        refine Finset.sum_congr (M := ℂ) rfl fun j _ => ?_
        refine Finset.sum_congr (M := ℂ) rfl fun j' _ => ?_
        rw [h1 j j', h2 j]

set_option maxHeartbeats 2000000 in
/-- The pulled-back overlap sum is the shifted real Gram sum. -/
private theorem Gword_eq_real (m : ℕ) : Gword m = ((Gre (m + 1) : ℝ) : ℂ) := by
  have key : ∀ j ∈ Finset.range (m + 1), ∀ j' ∈ Finset.range (m + 1),
      (slotFun (decide (0 < j')) ((0, 0) : Prod (Fin 2) (Fin 2))
        * (∏ k : Fin m,
            (if decide ((k : ℕ) < j) = decide ((k : ℕ) + 1 < j')
              then (1 : ℂ) else ((gam : ℝ) : ℂ)))
        * (if decide (m < j) = false then (1 : ℂ) else ((gam : ℝ) : ℂ)))
      = ((gam ^ (Int.natAbs (((j : ℤ) + 1) - (j' : ℤ))) : ℝ) : ℂ) := by
    intro j hj j' hj'
    have hjm : j ≤ m := by
      have h1 := Finset.mem_range.mp hj
      omega
    have hQ : (if decide (m < j) = false then (1 : ℂ) else ((gam : ℝ) : ℂ)) = 1 := by
      have hf : decide (m < j) = false := by simp; omega
      rw [hf]
      simp
    have hC : slotFun (decide (0 < j')) ((0, 0) : Prod (Fin 2) (Fin 2))
        = (if decide (0 < (1 : ℕ)) = decide (0 < j') then (1 : ℂ) else ((gam : ℝ) : ℂ)) := by
      cases h0 : decide (0 < j')
      · show meSlot.amp ((0 : Fin 2), (0 : Fin 2))
            = (if decide (0 < (1 : ℕ)) = false then (1 : ℂ) else ((gam : ℝ) : ℂ))
        rw [meSlot_amp_zero_zero]
        simp
      · show phiSlot.amp ((0 : Fin 2), (0 : Fin 2))
            = (if decide (0 < (1 : ℕ)) = true then (1 : ℂ) else ((gam : ℝ) : ℂ))
        rw [phiSlot_amp_zero_zero]
        simp
    have hper : ∀ k : Fin m,
        (if decide ((k : ℕ) < j) = decide ((k : ℕ) + 1 < j')
            then (1 : ℂ) else ((gam : ℝ) : ℂ))
        = (if decide (((k : ℕ) + 1) < (j + 1)) = decide ((k : ℕ) + 1 < j')
            then (1 : ℂ) else ((gam : ℝ) : ℂ)) := by
      intro k
      congr 1
      simp
    calc (slotFun (decide (0 < j')) ((0, 0) : Prod (Fin 2) (Fin 2))
          * (∏ k : Fin m,
              (if decide ((k : ℕ) < j) = decide ((k : ℕ) + 1 < j')
                then (1 : ℂ) else ((gam : ℝ) : ℂ)))
          * (if decide (m < j) = false then (1 : ℂ) else ((gam : ℝ) : ℂ)))
        = ((if decide (0 < (1 : ℕ)) = decide (0 < j') then (1 : ℂ) else ((gam : ℝ) : ℂ))
          * ∏ k : Fin m,
              (if decide (((k : ℕ) + 1) < (j + 1)) = decide ((k : ℕ) + 1 < j')
                then (1 : ℂ) else ((gam : ℝ) : ℂ))) * 1 := by
          rw [hC, Finset.prod_congr rfl fun k _ => hper k, hQ]
      _ = ∏ k : Fin (m + 1),
            (if decide ((k : ℕ) < j + 1) = decide ((k : ℕ) < j')
              then (1 : ℂ) else ((gam : ℝ) : ℂ)) := by
          have hshift : ∀ k : Fin m,
              (if decide (((k : ℕ) + 1) < (j + 1)) = decide (((k : ℕ) + 1) < j')
                  then (1 : ℂ) else ((gam : ℝ) : ℂ))
              = (if decide (((Fin.succ k : Fin (m + 1)) : ℕ) < (j + 1))
                    = decide (((Fin.succ k : Fin (m + 1)) : ℕ) < j')
                  then (1 : ℂ) else ((gam : ℝ) : ℂ)) := fun _ => rfl
          have hhead : (if decide (0 < (1 : ℕ)) = decide (0 < j')
                then (1 : ℂ) else ((gam : ℝ) : ℂ))
              = (if decide (((0 : Fin (m + 1)) : ℕ) < (j + 1)) = decide (0 < j')
                  then (1 : ℂ) else ((gam : ℝ) : ℂ)) := by
            cases decide (0 < j') <;> simp
          rw [Fin.prod_univ_succ, hhead,
            Finset.prod_congr (M := ℂ) rfl fun k _ => hshift k, mul_one]
          rfl
      _ = ((gam : ℝ) : ℂ) ^ (Int.natAbs (((j : ℤ) + 1) - (j' : ℤ))) :=
          prodFin_mismatch (m + 1) (j + 1) j'
            (by have := Finset.mem_range.mp hj; omega)
            (by have := Finset.mem_range.mp hj'; omega)
      _ = ((gam ^ (Int.natAbs (((j : ℤ) + 1) - (j' : ℤ))) : ℝ) : ℂ) :=
          (Complex.ofReal_pow _ _).symm
  calc Gword m = ∑ j ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m + 1),
        ((gam ^ (Int.natAbs (((j : ℤ) + 1) - (j' : ℤ))) : ℝ) : ℂ) := by
        rw [Gword_eq]
        exact Finset.sum_congr (M := ℂ) rfl fun j hj =>
          Finset.sum_congr (M := ℂ) rfl fun j' hj' => key j hj j' hj'
    _ = ((Gre (m + 1) : ℝ) : ℂ) := by
        rw [Gre]
        simp only [Complex.ofReal_sum]

end EmbezzlingWord

/-! ## The cyclic-shift embezzling resource family -/

section CyclicFamily

/-- The slot-major to party-major regrouping of the qubit-pair stack. -/
def wordView (m : ℕ) :
    TensorPower (Prod (Fin 2) (Fin 2)) m
      ≃ Prod (TensorPower (Fin 2) m) (TensorPower (Fin 2) m) :=
  tensorPowerProdEquiv (Fin 2) (Fin 2) m

private theorem wordView_symm_apply (m : ℕ)
    (x y : TensorPower (Fin 2) m) (k : Fin m) :
    tensorPowerEquiv m ((wordView m).symm (x, y)) k
      = (tensorPowerEquiv m x k, tensorPowerEquiv m y k) := by
  have hz : tensorPowerProdEquiv (Fin 2) (Fin 2) m ((wordView m).symm (x, y)) = (x, y) := by
    simp [wordView]
  have h := TensorPower.tensorPowerProdEquiv_fst m ((wordView m).symm (x, y)) k
  have h2 := TensorPower.tensorPowerProdEquiv_snd m ((wordView m).symm (x, y)) k
  rw [hz] at h h2
  exact Prod.ext h.symm h2.symm

/-- The unnormalized embezzling amplitude on the slot-major stack. -/
def emuTp (m : ℕ) : TensorPower (Prod (Fin 2) (Fin 2)) m → ℂ :=
  fun w => emuWord m (tensorPowerEquiv m w)

private theorem emuTp_trace (n : ℕ) :
    (rankOneMatrix (emuTp n)).trace = Tword n := by
  rw [rankOneMatrix_trace, dotProduct, Tword]
  exact Fintype.sum_equiv (tensorPowerEquiv n)
    (fun w => emuTp n w * star (emuTp n w))
    (fun s => emuWord n s * star (emuWord n s)) (fun w => by simp only [emuTp])

private theorem Tre_pos (m : ℕ) : 0 < Tre (m + 1) := by
  have h1 : (1 : ℝ) ≤ Tre (m + 1) := le_trans (by norm_num) (le_Tre (m + 1))
  linarith

private theorem emuTp_trace_real (n : ℕ) :
    (rankOneMatrix (emuTp n)).trace = ((Tre n : ℝ) : ℂ) := by
  rw [emuTp_trace n, Tword_eq_real]

/-- The cyclic-shift embezzling resource state: the normalized superposition of
`j` product slots followed by `m - j` ebit slots, regrouped to the two parties.
The degenerate `m = 0` case carries no embezzling power and is set to the
unique pure vector. -/
def embezzlingMu : (m : ℕ) →
    PureVector (Prod (TensorPower (Fin 2) m) (TensorPower (Fin 2) m))
  | 0 => { amp := fun _ => 1
           trace_rankOne_eq_one := by
             rw [rankOneMatrix_trace]
             simp [dotProduct, tensorPower_card] }
  | m + 1 =>
      (PureVector.normalize (emuTp (m + 1))
        (by
          rw [emuTp_trace_real (m + 1)]
          simpa using Tre_pos m)).reindex (wordView (m + 1))

private theorem embezzlingMu_amp_succ (m : ℕ)
    (z : Prod (TensorPower (Fin 2) (m + 1)) (TensorPower (Fin 2) (m + 1))) :
    (embezzlingMu (m + 1)).amp z
      = (((Real.sqrt (Tre (m + 1)))⁻¹ : ℝ) : ℂ)
          * emuWord (m + 1) (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm z)) := by
  have hdef : (embezzlingMu (m + 1)).amp z
      = (((Real.sqrt ((rankOneMatrix (emuTp (m + 1))).trace.re)⁻¹ : ℝ) : ℂ)
          * emuTp (m + 1) ((wordView (m + 1)).symm z)) := by
    rw [embezzlingMu]
    simp only [PureVector.reindex, PureVector.normalize]
    rw [Complex.ofReal_inv]
    norm_num
  rw [hdef, emuTp_trace_real (m + 1)]
  simp only [emuTp, Complex.ofReal_re]
  rw [Complex.ofReal_inv]
  norm_num



/-- The cyclic shift of a qubit word: prepend a fresh `0` and drop the last. -/
def shiftStackWord (m : ℕ) (w : Fin (m + 1) → Fin 2) : Fin (m + 1) → Fin 2 :=
  Fin.cons 0 (Fin.init w)

/-- The last qubit of a word, extracted by the cyclic shift. -/
def shiftFresh (m : ℕ) (w : Fin (m + 1) → Fin 2) : Fin 2 := w (Fin.last m)

/-- The cyclic-shift word is injective: the shifted stack and the extracted
fresh qubit determine the input word. -/
private theorem shiftStack_injective (m : ℕ) :
    Function.Injective
      (fun w : Fin (m + 1) → Fin 2 => (shiftStackWord m w, shiftFresh m w)) := by
  intro a b hab
  have h1 : shiftStackWord m a = shiftStackWord m b := congrArg Prod.fst hab
  have h2 : shiftFresh m a = shiftFresh m b := congrArg Prod.snd hab
  have hinit : Fin.init a = Fin.init b := by
    have ht : Fin.tail (shiftStackWord m a) = Fin.tail (shiftStackWord m b) := by rw [h1]
    rw [shiftStackWord, shiftStackWord] at ht
    simpa using ht
  funext k
  rcases eq_or_ne k (Fin.last m) with hk | hk
  · rw [hk]; exact h2
  · have hkl : (k : ℕ) ≠ m := fun h => hk (Fin.ext h)
    have hklt : (k : ℕ) < m := by
      have h1 := k.isLt
      omega
    have hj : k = (Fin.castLT k hklt).castSucc := Fin.ext rfl
    rw [hj]
    exact congrFun hinit (Fin.castLT k hklt)

/-- The cyclic-shift extraction isometry of the family: prepend a fresh qubit
in the product state and cyclically shift the stack, outputting the displaced
last qubit as the fresh register. -/
def cyclicShiftWord (m : ℕ) (x : TensorPower (Fin 2) (m + 1)) :
    Prod (TensorPower (Fin 2) (m + 1)) (Fin 2) :=
  ((tensorPowerEquiv (m + 1)).symm (shiftStackWord m (tensorPowerEquiv (m + 1) x)),
    shiftFresh m (tensorPowerEquiv (m + 1) x))

/-- The cyclic-shift word map is injective. -/
theorem cyclicShiftWord_injective (m : ℕ) :
    Function.Injective (cyclicShiftWord m) := by
  intro x y h
  apply (tensorPowerEquiv (m + 1)).injective
  have he1 : tensorPowerEquiv (m + 1) (cyclicShiftWord m x).1
      = shiftStackWord m (tensorPowerEquiv (m + 1) x) := by
    rw [cyclicShiftWord]
    exact (tensorPowerEquiv (m + 1)).apply_symm_apply _
  have he2 : tensorPowerEquiv (m + 1) (cyclicShiftWord m y).1
      = shiftStackWord m (tensorPowerEquiv (m + 1) y) := by
    rw [cyclicShiftWord]
    exact (tensorPowerEquiv (m + 1)).apply_symm_apply _
  have hpair : (shiftStackWord m (tensorPowerEquiv (m + 1) x),
        shiftFresh m (tensorPowerEquiv (m + 1) x))
      = (shiftStackWord m (tensorPowerEquiv (m + 1) y),
        shiftFresh m (tensorPowerEquiv (m + 1) y)) := by
    refine Prod.ext ?_ ?_
    · rw [← he1, ← he2]
      exact congrArg (fun p => tensorPowerEquiv (m + 1) p.1) h
    · exact congrArg (fun p => p.2) h
  exact shiftStack_injective m hpair

/-- The cyclic-shift local extraction isometry: the stack is shifted with a
fresh qubit and the last stack qubit becomes the extracted register. -/
def cyclicShiftExtraction : (m : ℕ) → ReferenceIsometry (TensorPower (Fin 2) m)
    (Prod (TensorPower (Fin 2) m) (Fin 2))
  | 0 => ReferenceIsometry.ofInjective (fun x => (x, 0))
      (fun _ _ h => congrArg Prod.fst h)
  | m + 1 => ReferenceIsometry.ofInjective (cyclicShiftWord m) (cyclicShiftWord_injective m)

private theorem cyclicShiftExtraction_matrix_succ (m : ℕ)
    (y : Prod (TensorPower (Fin 2) (m + 1)) (Fin 2)) (x : TensorPower (Fin 2) (m + 1)) :
    (cyclicShiftExtraction (m + 1)).matrix y x
      = if y = cyclicShiftWord m x then 1 else 0 := rfl

private theorem emuTp_stack (m : ℕ)
    (x y : TensorPower (Fin 2) (m + 1)) :
    emuWord (m + 1)
        (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm
          ((cyclicShiftWord m x).1, (cyclicShiftWord m y).1)))
      = emuWord (m + 1)
          (consVec ((0, 0) : Prod (Fin 2) (Fin 2))
            (Fin.init (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm (x, y))))) := by
  have hL : ∀ k : Fin (m + 1),
      tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm
        ((cyclicShiftWord m x).1, (cyclicShiftWord m y).1)) k
        = (shiftStackWord m (tensorPowerEquiv (m + 1) x) k,
           shiftStackWord m (tensorPowerEquiv (m + 1) y) k) := by
    intro k
    rw [wordView_symm_apply, show (cyclicShiftWord m x).1
          = (tensorPowerEquiv (m + 1)).symm
              (shiftStackWord m (tensorPowerEquiv (m + 1) x)) from rfl,
        show (cyclicShiftWord m y).1
          = (tensorPowerEquiv (m + 1)).symm
              (shiftStackWord m (tensorPowerEquiv (m + 1) y)) from rfl,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hR : ∀ k : Fin (m + 1),
      consVec ((0, 0) : Prod (Fin 2) (Fin 2))
        (Fin.init (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm (x, y)))) k
        = (shiftStackWord m (tensorPowerEquiv (m + 1) x) k,
           shiftStackWord m (tensorPowerEquiv (m + 1) y) k) := by
    intro k
    cases k using Fin.cases
    · rfl
    · next j =>
      rw [consVec_succ, shiftStackWord, shiftStackWord, Fin.cons_succ,
        show Fin.init (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm (x, y))) j
          = tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm (x, y)) (Fin.castSucc j)
            from rfl,
        wordView_symm_apply (m + 1) x y (Fin.castSucc j)]
      rfl
  have hfun : tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm
        ((cyclicShiftWord m x).1, (cyclicShiftWord m y).1))
      = consVec ((0, 0) : Prod (Fin 2) (Fin 2))
          (Fin.init (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm (x, y)))) := by
    funext k
    rw [hL k, hR k]
  rw [hfun]

private theorem emuTp_fresh (m : ℕ)
    (x y : TensorPower (Fin 2) (m + 1)) :
    meSlot.amp
        ((cyclicShiftWord m x).2, (cyclicShiftWord m y).2)
      = meSlot.amp
          (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm (x, y)) (Fin.last m)) := by
  rw [show ((cyclicShiftWord m x).2, (cyclicShiftWord m y).2)
      = (shiftFresh m (tensorPowerEquiv (m + 1) x),
          shiftFresh m (tensorPowerEquiv (m + 1) y)) from rfl,
    wordView_symm_apply]
  rfl

/-! ### The master extraction overlap -/

/-- Evaluation of an indicator-weighted finite sum at the indicated point. -/
private theorem sum_indicator_apply {α : Type u} [Fintype α] [DecidableEq α]
    (g : α → ℂ) (w : α) :
    ∑ p : α, (if p = w then (1 : ℂ) else 0) * g p = g w := by
  have hterm : ∀ p : α,
      (if p = w then (1 : ℂ) else 0) * g p = if p = w then g p else 0 := by
    intro p
    by_cases hw : p = w <;> simp [hw]
  rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_ite_eq' Finset.univ w g]
  simp

/-- The complex star fixes the zero-one indicator. -/
private theorem star_ite_one_zero {c : Prop} [Decidable c] :
    star (if c then (1 : ℂ) else 0) = if c then (1 : ℂ) else 0 := by
  by_cases hc : c <;> simp [hc]

/-- Reordering a triple finite sum: first and last index swap. -/
private theorem sum_comm3 {α : Type u} {β : Type v} {γ : Type w}
    [Fintype α] [Fintype β] [Fintype γ] {M : Type x} [AddCommMonoid M]
    (f : α → β → γ → M) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = (∑ c : γ, ∑ b : β, ∑ a : α, f a b c) := by
  calc (∑ a : α, ∑ b : β, ∑ c : γ, f a b c)
      = ∑ b : β, ∑ a : α, ∑ c : γ, f a b c := Finset.sum_comm
    _ = ∑ b : β, ∑ c : γ, ∑ a : α, f a b c :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ c : γ, ∑ b : β, ∑ a : α, f a b c := Finset.sum_comm

/-- Collapse of a double-indicator sum over the extraction output system: the
two cyclic-shift indicators select the unique preimages. -/
private theorem sum_pair_indicator_two (m : ℕ)
    (F : Prod (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2))
        (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2)) → ℂ)
    (x y : TensorPower (Fin 2) (m + 1)) :
    (∑ z : Prod (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2))
        (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2)),
      (if z.2 = cyclicShiftWord m y then (1 : ℂ) else 0) *
        ((if z.1 = cyclicShiftWord m x then (1 : ℂ) else 0) * F z))
      = F (cyclicShiftWord m x, cyclicShiftWord m y) := by
  calc (∑ z : Prod (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2))
          (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2)),
        (if z.2 = cyclicShiftWord m y then (1 : ℂ) else 0) *
          ((if z.1 = cyclicShiftWord m x then (1 : ℂ) else 0) * F z))
      = ∑ p : Prod (TensorPower (Fin 2) (m + 1)) (Fin 2),
          ∑ q : Prod (TensorPower (Fin 2) (m + 1)) (Fin 2),
            (if q = cyclicShiftWord m y then (1 : ℂ) else 0) *
              ((if p = cyclicShiftWord m x then (1 : ℂ) else 0) * F (p, q)) :=
        Fintype.sum_prod_type (fun z =>
          (if z.2 = cyclicShiftWord m y then (1 : ℂ) else 0) *
            ((if z.1 = cyclicShiftWord m x then (1 : ℂ) else 0) * F z))
    _ = ∑ p : Prod (TensorPower (Fin 2) (m + 1)) (Fin 2),
          (if p = cyclicShiftWord m x then (1 : ℂ) else 0)
            * F (p, cyclicShiftWord m y) :=
        Finset.sum_congr rfl fun p _ =>
          sum_indicator_apply
            (fun q => (if p = cyclicShiftWord m x then (1 : ℂ) else 0) * F (p, q))
            (cyclicShiftWord m y)
    _ = F (cyclicShiftWord m x, cyclicShiftWord m y) :=
        sum_indicator_apply (fun p => F (p, cyclicShiftWord m y)) (cyclicShiftWord m x)

set_option maxHeartbeats 4000000 in
/-- Master overlap identity of the cyclic-shift family: the extraction output
meets the target with overlap `Gre (m + 1) / Tre (m + 1)`, the shifted Gram sum
divided by the Gram sum. -/
private theorem cyclicShiftExtraction_overlap (m : ℕ) :
    (embezzlingExtractionVector (embezzlingMu (m + 1))
        (cyclicShiftExtraction (m + 1)) (cyclicShiftExtraction (m + 1))).overlap
      (((embezzlingMu (m + 1)).prod
        (PureVector.maximallyEntangled (Equiv.refl (Fin 2)))).reindex
        (embezzlingTargetEquiv (TensorPower (Fin 2) (m + 1))
          (TensorPower (Fin 2) (m + 1)) (Fin 2) (Fin 2)))
      = (((Tre (m + 1))⁻¹ * Gre (m + 1) : ℝ) : ℂ) := by
  classical
  have hout : ∀ z : Prod (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2))
        (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2)),
      (embezzlingExtractionVector (embezzlingMu (m + 1))
          (cyclicShiftExtraction (m + 1)) (cyclicShiftExtraction (m + 1))).amp z
        = ∑ y : TensorPower (Fin 2) (m + 1),
            (if z.2 = cyclicShiftWord m y then (1 : ℂ) else 0) *
              (∑ x : TensorPower (Fin 2) (m + 1),
                (if z.1 = cyclicShiftWord m x then (1 : ℂ) else 0)
                  * (embezzlingMu (m + 1)).amp (x, y)) := by
    intro z
    rw [embezzlingExtractionVector_amp]
    refine Finset.sum_congr (M := ℂ) rfl fun y _ => ?_
    rw [cyclicShiftExtraction_matrix_succ m z.2 y]
    refine congrArg (fun t => (if z.2 = cyclicShiftWord m y then (1 : ℂ) else 0) * t) ?_
    exact Finset.sum_congr (M := ℂ) rfl fun x _ =>
      by rw [cyclicShiftExtraction_matrix_succ m z.1 x]
  have hterm : ∀ (z : Prod (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2))
          (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2))),
      star ((embezzlingExtractionVector (embezzlingMu (m + 1))
            (cyclicShiftExtraction (m + 1)) (cyclicShiftExtraction (m + 1))).amp z)
          * ((embezzlingMu (m + 1)).amp (z.1.1, z.2.1) * meSlot.amp (z.1.2, z.2.2))
        = ∑ y : TensorPower (Fin 2) (m + 1), ∑ x : TensorPower (Fin 2) (m + 1),
            (if z.2 = cyclicShiftWord m y then (1 : ℂ) else 0) *
              ((if z.1 = cyclicShiftWord m x then (1 : ℂ) else 0) *
                (star ((embezzlingMu (m + 1)).amp (x, y)) *
                  ((embezzlingMu (m + 1)).amp (z.1.1, z.2.1)
                    * meSlot.amp (z.1.2, z.2.2)))) := by
    intro z
    rw [hout z, star_sum, Finset.sum_mul]
    refine Finset.sum_congr (M := ℂ) rfl fun y _ => ?_
    rw [star_mul, star_sum, star_ite_one_zero]
    have hinner : ∀ x : TensorPower (Fin 2) (m + 1),
        star ((if z.1 = cyclicShiftWord m x then (1 : ℂ) else 0)
            * (embezzlingMu (m + 1)).amp (x, y))
          = (if z.1 = cyclicShiftWord m x then (1 : ℂ) else 0)
              * star ((embezzlingMu (m + 1)).amp (x, y)) := by
      intro x
      rw [star_mul, star_ite_one_zero, mul_comm]
    rw [Finset.sum_congr (M := ℂ) rfl fun x _ => hinner x, mul_assoc, Finset.sum_mul]
    exact Finset.sum_congr (M := ℂ) rfl fun x _ => by ring
  -- reordering the three sums: output system, Bob word, Alice word
  have horder : (∑ z : Prod (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2))
          (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2)),
        ∑ y : TensorPower (Fin 2) (m + 1), ∑ x : TensorPower (Fin 2) (m + 1),
          (if z.2 = cyclicShiftWord m y then (1 : ℂ) else 0) *
            ((if z.1 = cyclicShiftWord m x then (1 : ℂ) else 0) *
              (star ((embezzlingMu (m + 1)).amp (x, y)) *
                ((embezzlingMu (m + 1)).amp (z.1.1, z.2.1)
                  * meSlot.amp (z.1.2, z.2.2)))))
      = ∑ x : TensorPower (Fin 2) (m + 1), ∑ y : TensorPower (Fin 2) (m + 1),
          ∑ z : Prod (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2))
            (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2)),
          (if z.2 = cyclicShiftWord m y then (1 : ℂ) else 0) *
            ((if z.1 = cyclicShiftWord m x then (1 : ℂ) else 0) *
              (star ((embezzlingMu (m + 1)).amp (x, y)) *
                ((embezzlingMu (m + 1)).amp (z.1.1, z.2.1)
                  * meSlot.amp (z.1.2, z.2.2)))) := by
    let T : Prod (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2))
          (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2)) → TensorPower (Fin 2) (m + 1)
        → TensorPower (Fin 2) (m + 1) → ℂ :=
      fun z y x =>
        (if z.2 = cyclicShiftWord m y then (1 : ℂ) else 0) *
          ((if z.1 = cyclicShiftWord m x then (1 : ℂ) else 0) *
            (star ((embezzlingMu (m + 1)).amp (x, y)) *
              ((embezzlingMu (m + 1)).amp (z.1.1, z.2.1) * meSlot.amp (z.1.2, z.2.2))))
    exact sum_comm3 T
  -- collapsing the output-system indicators
  have hcollapse : ∀ x y : TensorPower (Fin 2) (m + 1),
      (∑ z : Prod (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2))
          (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2)),
        (if z.2 = cyclicShiftWord m y then (1 : ℂ) else 0) *
          ((if z.1 = cyclicShiftWord m x then (1 : ℂ) else 0) *
            (star ((embezzlingMu (m + 1)).amp (x, y)) *
              ((embezzlingMu (m + 1)).amp (z.1.1, z.2.1)
                * meSlot.amp (z.1.2, z.2.2)))))
      = star ((embezzlingMu (m + 1)).amp (x, y))
          * ((embezzlingMu (m + 1)).amp ((cyclicShiftWord m x).1, (cyclicShiftWord m y).1)
            * meSlot.amp ((cyclicShiftWord m x).2, (cyclicShiftWord m y).2)) := by
    intro x y
    exact sum_pair_indicator_two m (fun z =>
      star ((embezzlingMu (m + 1)).amp (x, y)) *
        ((embezzlingMu (m + 1)).amp (z.1.1, z.2.1) * meSlot.amp (z.1.2, z.2.2))) x y
  -- substituting the embezzling amplitude formulas
  have hcc : (((Real.sqrt (Tre (m + 1)))⁻¹ : ℝ) : ℂ)
      * (((Real.sqrt (Tre (m + 1)))⁻¹ : ℝ) : ℂ) = (((Tre (m + 1))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, inv_pow, Real.sq_sqrt (Tre_pos m).le]
  have hsubst : ∀ x y : TensorPower (Fin 2) (m + 1),
      star ((embezzlingMu (m + 1)).amp (x, y))
          * ((embezzlingMu (m + 1)).amp ((cyclicShiftWord m x).1, (cyclicShiftWord m y).1)
            * meSlot.amp ((cyclicShiftWord m x).2, (cyclicShiftWord m y).2))
        = (((Tre (m + 1))⁻¹ : ℝ) : ℂ)
            * (star (emuWord (m + 1)
                  (tensorPowerEquiv (m + 1)
                    ((wordView (m + 1)).symm (x, y))))
                * emuWord (m + 1)
                    (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2))
                      (Fin.init (tensorPowerEquiv (m + 1)
                        ((wordView (m + 1)).symm (x, y)))))
              * meSlot.amp (tensorPowerEquiv (m + 1)
                  ((wordView (m + 1)).symm (x, y)) (Fin.last m))) := by
    intro x y
    rw [embezzlingMu_amp_succ m (x, y), embezzlingMu_amp_succ m
        ((cyclicShiftWord m x).1, (cyclicShiftWord m y).1), emuTp_stack m x y,
      emuTp_fresh m x y, star_mul]
    rw [show star (((Real.sqrt (Tre (m + 1)))⁻¹ : ℝ) : ℂ)
          = (((Real.sqrt (Tre (m + 1)))⁻¹ : ℝ) : ℂ) from
        Complex.conj_ofReal _]
    have hr : ∀ (e e' w : ℂ),
        (e * (((Real.sqrt (Tre (m + 1)))⁻¹ : ℝ) : ℂ))
            * ((((Real.sqrt (Tre (m + 1)))⁻¹ : ℝ) : ℂ) * e' * w)
          = ((((Real.sqrt (Tre (m + 1)))⁻¹ : ℝ) : ℂ)
              * (((Real.sqrt (Tre (m + 1)))⁻¹ : ℝ) : ℂ))
            * (e * e' * w) := by
      intro e e' w
      ring
    rw [hr, hcc]
    rfl
  -- reindexing the word pair sum along the slot view
  have hreindex :
      (∑ x : TensorPower (Fin 2) (m + 1), ∑ y : TensorPower (Fin 2) (m + 1),
        (star (emuWord (m + 1) (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm (x, y))))
          * emuWord (m + 1)
              (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2))
                (Fin.init (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm (x, y)))))
          * meSlot.amp (tensorPowerEquiv (m + 1)
              ((wordView (m + 1)).symm (x, y)) (Fin.last m))))
      = Gword m := by
    have hpair : (∑ x : TensorPower (Fin 2) (m + 1), ∑ y : TensorPower (Fin 2) (m + 1),
          (star (emuWord (m + 1)
              (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm (x, y))))
            * emuWord (m + 1)
                (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2))
                  (Fin.init (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm (x, y)))))
            * meSlot.amp (tensorPowerEquiv (m + 1)
                ((wordView (m + 1)).symm (x, y)) (Fin.last m))))
        = ∑ w : TensorPower (Prod (Fin 2) (Fin 2)) (m + 1),
          (star (emuWord (m + 1) (tensorPowerEquiv (m + 1) w))
            * emuWord (m + 1)
                (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2))
                  (Fin.init (tensorPowerEquiv (m + 1) w)))
            * meSlot.amp (tensorPowerEquiv (m + 1) w (Fin.last m))) := by
      calc (∑ x : TensorPower (Fin 2) (m + 1),
              ∑ y : TensorPower (Fin 2) (m + 1),
              (star (emuWord (m + 1)
                  (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm (x, y))))
                * emuWord (m + 1)
                    (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2))
                      (Fin.init (tensorPowerEquiv (m + 1)
                        ((wordView (m + 1)).symm (x, y)))))
                * meSlot.amp (tensorPowerEquiv (m + 1)
                    ((wordView (m + 1)).symm (x, y)) (Fin.last m))))
          = ∑ p : Prod (TensorPower (Fin 2) (m + 1)) (TensorPower (Fin 2) (m + 1)),
              (star (emuWord (m + 1)
                  (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm (p.1, p.2))))
                * emuWord (m + 1)
                    (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2))
                      (Fin.init (tensorPowerEquiv (m + 1)
                        ((wordView (m + 1)).symm (p.1, p.2)))))
                * meSlot.amp (tensorPowerEquiv (m + 1)
                    ((wordView (m + 1)).symm (p.1, p.2)) (Fin.last m))) :=
            (Fintype.sum_prod_type (fun p : Prod (TensorPower (Fin 2) (m + 1))
                (TensorPower (Fin 2) (m + 1)) =>
              (star (emuWord (m + 1)
                  (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm (p.1, p.2))))
                * emuWord (m + 1)
                    (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2))
                      (Fin.init (tensorPowerEquiv (m + 1)
                        ((wordView (m + 1)).symm (p.1, p.2)))))
                * meSlot.amp (tensorPowerEquiv (m + 1)
                    ((wordView (m + 1)).symm (p.1, p.2)) (Fin.last m))))).symm
        _ = ∑ w : TensorPower (Prod (Fin 2) (Fin 2)) (m + 1),
              (star (emuWord (m + 1) (tensorPowerEquiv (m + 1) w))
                * emuWord (m + 1)
                    (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2))
                      (Fin.init (tensorPowerEquiv (m + 1) w)))
                * meSlot.amp (tensorPowerEquiv (m + 1) w (Fin.last m))) :=
            Fintype.sum_equiv ((wordView (m + 1)).symm)
              (fun p : Prod (TensorPower (Fin 2) (m + 1)) (TensorPower (Fin 2) (m + 1)) =>
                (star (emuWord (m + 1)
                    (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm (p.1, p.2))))
                  * emuWord (m + 1)
                      (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2))
                        (Fin.init (tensorPowerEquiv (m + 1)
                          ((wordView (m + 1)).symm (p.1, p.2)))))
                  * meSlot.amp (tensorPowerEquiv (m + 1)
                      ((wordView (m + 1)).symm (p.1, p.2)) (Fin.last m))))
              (fun w => (star (emuWord (m + 1) (tensorPowerEquiv (m + 1) w))
                  * emuWord (m + 1)
                      (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2))
                        (Fin.init (tensorPowerEquiv (m + 1) w)))
                  * meSlot.amp (tensorPowerEquiv (m + 1) w (Fin.last m))))
              (fun _ => rfl)
    calc (∑ x : TensorPower (Fin 2) (m + 1), ∑ y : TensorPower (Fin 2) (m + 1),
            (star (emuWord (m + 1) (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm (x, y))))
              * emuWord (m + 1)
                  (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2))
                    (Fin.init (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm (x, y)))))
              * meSlot.amp (tensorPowerEquiv (m + 1)
                  ((wordView (m + 1)).symm (x, y)) (Fin.last m))))
        = ∑ w : TensorPower (Prod (Fin 2) (Fin 2)) (m + 1),
            (star (emuWord (m + 1) (tensorPowerEquiv (m + 1) w))
              * emuWord (m + 1)
                  (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2))
                    (Fin.init (tensorPowerEquiv (m + 1) w)))
              * meSlot.amp (tensorPowerEquiv (m + 1) w (Fin.last m))) := hpair
      _ = Gword m :=
          Fintype.sum_equiv (tensorPowerEquiv (m + 1))
            (fun w => (star (emuWord (m + 1) (tensorPowerEquiv (m + 1) w))
                * emuWord (m + 1)
                    (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2))
                      (Fin.init (tensorPowerEquiv (m + 1) w)))
                * meSlot.amp (tensorPowerEquiv (m + 1) w (Fin.last m))))
            (fun s => (star (emuWord (m + 1) s)
                * emuWord (m + 1)
                    (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2)) (Fin.init s))
                * meSlot.amp (s (Fin.last m))))
            (fun _ => rfl)
  calc (embezzlingExtractionVector (embezzlingMu (m + 1))
          (cyclicShiftExtraction (m + 1)) (cyclicShiftExtraction (m + 1))).overlap
          (((embezzlingMu (m + 1)).prod
            (PureVector.maximallyEntangled (Equiv.refl (Fin 2)))).reindex
            (embezzlingTargetEquiv (TensorPower (Fin 2) (m + 1))
              (TensorPower (Fin 2) (m + 1)) (Fin 2) (Fin 2)))
      = ∑ z : Prod (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2))
            (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2)),
          ∑ y : TensorPower (Fin 2) (m + 1), ∑ x : TensorPower (Fin 2) (m + 1),
            (if z.2 = cyclicShiftWord m y then (1 : ℂ) else 0) *
              ((if z.1 = cyclicShiftWord m x then (1 : ℂ) else 0) *
                (star ((embezzlingMu (m + 1)).amp (x, y)) *
                  ((embezzlingMu (m + 1)).amp (z.1.1, z.2.1)
                    * meSlot.amp (z.1.2, z.2.2)))) := by
        rw [PureVector.overlap_eq_sum]
        exact Finset.sum_congr (M := ℂ) rfl fun z _ => hterm z
    _ = ∑ x : TensorPower (Fin 2) (m + 1), ∑ y : TensorPower (Fin 2) (m + 1),
          ∑ z : Prod (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2))
            (Prod (TensorPower (Fin 2) (m + 1)) (Fin 2)),
            (if z.2 = cyclicShiftWord m y then (1 : ℂ) else 0) *
              ((if z.1 = cyclicShiftWord m x then (1 : ℂ) else 0) *
                (star ((embezzlingMu (m + 1)).amp (x, y)) *
                  ((embezzlingMu (m + 1)).amp (z.1.1, z.2.1)
                    * meSlot.amp (z.1.2, z.2.2)))) := horder
    _ = ∑ x : TensorPower (Fin 2) (m + 1), ∑ y : TensorPower (Fin 2) (m + 1),
          star ((embezzlingMu (m + 1)).amp (x, y))
            * ((embezzlingMu (m + 1)).amp ((cyclicShiftWord m x).1, (cyclicShiftWord m y).1)
              * meSlot.amp ((cyclicShiftWord m x).2, (cyclicShiftWord m y).2)) := by
        exact Finset.sum_congr (M := ℂ) rfl fun x _ =>
          Finset.sum_congr (M := ℂ) rfl fun y _ => hcollapse x y
    _ = (((Tre (m + 1))⁻¹ : ℝ) : ℂ)
          * ∑ x : TensorPower (Fin 2) (m + 1), ∑ y : TensorPower (Fin 2) (m + 1),
            (star (emuWord (m + 1) (tensorPowerEquiv (m + 1)
                  ((wordView (m + 1)).symm (x, y))))
              * emuWord (m + 1)
                  (Fin.cons ((0, 0) : Prod (Fin 2) (Fin 2))
                    (Fin.init (tensorPowerEquiv (m + 1) ((wordView (m + 1)).symm (x, y)))))
              * meSlot.amp (tensorPowerEquiv (m + 1)
                  ((wordView (m + 1)).symm (x, y)) (Fin.last m))) := by
        rw [Finset.sum_congr (M := ℂ) rfl fun x _ =>
          Finset.sum_congr (M := ℂ) rfl fun y _ => hsubst x y]
        simp only [Finset.mul_sum]
    _ = (((Tre (m + 1))⁻¹ : ℝ) : ℂ) * Gword m := by
        rw [hreindex]
    _ = (((Tre (m + 1))⁻¹ * Gre (m + 1) : ℝ) : ℂ) := by
        rw [Gword_eq_real m, ← Complex.ofReal_mul]

private theorem gam_le_one : gam ≤ 1 := by
  unfold gam
  exact (inv_le_one₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
    (Real.one_le_sqrt.mpr (by norm_num))

private theorem gam_pow_le_one (m : ℕ) : gam ^ m ≤ 1 :=
  pow_le_one₀ gam_nonneg gam_le_one

private theorem Gre_nonneg (m : ℕ) : 0 ≤ Gre m := by
  unfold Gre
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun j' _ =>
    pow_nonneg gam_nonneg _

set_option maxHeartbeats 4000000 in
/-- Degenerate-case accuracy bound: with no embezzling slots the extraction
error is at most one, which the `m = 0` accuracy `sqrt 2` dominates. -/
private theorem cyclicShiftExtraction_purifiedDistance_le_zero :
    (embezzlingExtractionVector (embezzlingMu 0)
        (cyclicShiftExtraction 0) (cyclicShiftExtraction 0)).state.toSubnormalized.purifiedDistance
      (((embezzlingMu 0).prod
        (PureVector.maximallyEntangled (Equiv.refl (Fin 2)))).state.reindex
        (embezzlingTargetEquiv (TensorPower (Fin 2) 0) (TensorPower (Fin 2) 0)
          (Fin 2) (Fin 2))).toSubnormalized
      ≤ Real.sqrt (2 / ((max 1 0 : ℕ) : ℝ)) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (2 / ((max 1 0 : ℕ) : ℝ)) := by
    rw [show (max 1 0 : ℕ) = 1 from by omega, Real.one_le_sqrt]
    norm_num
  exact le_trans (PureVector.toSub_purifiedDistance_le_one
    (embezzlingExtractionVector (embezzlingMu 0) (cyclicShiftExtraction 0)
      (cyclicShiftExtraction 0))
    (((embezzlingMu 0).prod (PureVector.maximallyEntangled (Equiv.refl (Fin 2)))).reindex
      (embezzlingTargetEquiv (TensorPower (Fin 2) 0) (TensorPower (Fin 2) 0)
        (Fin 2) (Fin 2)))) h1

set_option maxHeartbeats 4000000 in
/-- Slot-case accuracy bound: with `k + 1 ≥ 1` embezzling slots the extraction
error is at most `sqrt (2 / (k + 1))`. -/
private theorem cyclicShiftExtraction_purifiedDistance_le_succ (k : ℕ) :
    (embezzlingExtractionVector (embezzlingMu (k + 1))
        (cyclicShiftExtraction (k + 1)) (cyclicShiftExtraction (k + 1))).state.toSubnormalized.purifiedDistance
      (((embezzlingMu (k + 1)).prod
        (PureVector.maximallyEntangled (Equiv.refl (Fin 2)))).state.reindex
        (embezzlingTargetEquiv (TensorPower (Fin 2) (k + 1))
          (TensorPower (Fin 2) (k + 1)) (Fin 2) (Fin 2))).toSubnormalized
      ≤ Real.sqrt (2 / ((max 1 (k + 1) : ℕ) : ℝ)) := by
  have hT : 0 < Tre (k + 1) := Tre_pos k
  have hG : 0 ≤ Gre (k + 1) := Gre_nonneg (k + 1)
  have hGam : gam ^ (k + 1) ≤ 1 := gam_pow_le_one (k + 1)
  have hGamnn : 0 ≤ gam ^ (k + 1) := pow_nonneg gam_nonneg _
  have hsub : Tre (k + 1) - Gre (k + 1) = 1 - gam ^ (k + 1) := Tre_sub_Gre (k + 1)
  have hFle : ((Tre (k + 1))⁻¹ * Gre (k + 1) : ℝ) ≤ 1 := by
    rw [inv_mul_le_one₀ hT]
    linarith
  have hFnn : 0 ≤ ((Tre (k + 1))⁻¹ * Gre (k + 1) : ℝ) :=
    mul_nonneg (inv_nonneg.mpr hT.le) hG
  have hle1 : (1 : ℝ) - ((Tre (k + 1))⁻¹ * Gre (k + 1))
      ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    have hGdef : Gre (k + 1) = Tre (k + 1) - (1 - gam ^ (k + 1)) := by linarith
    have hred : (1 : ℝ) - ((Tre (k + 1))⁻¹ * Gre (k + 1))
        = (1 - gam ^ (k + 1)) * (1 / Tre (k + 1)) := by
      rw [hGdef]
      field_simp
      ring
    have hdiv : (1 - gam ^ (k + 1)) * (1 / Tre (k + 1)) ≤ 1 / Tre (k + 1) := by
      rw [mul_comm]
      exact mul_le_of_le_one_right (one_div_nonneg.mpr hT.le) (by linarith)
    rw [hred]
    exact le_trans hdiv (one_div_le_one_div_of_le (by exact_mod_cast Nat.succ_pos k)
      (le_Tre (k + 1)))
  have hgoal : (1 : ℝ) - ((Tre (k + 1))⁻¹ * Gre (k + 1))
        * ((Tre (k + 1))⁻¹ * Gre (k + 1))
      ≤ 2 / ((k + 1 : ℕ) : ℝ) := by
    have hsplit : (1 : ℝ) - ((Tre (k + 1))⁻¹ * Gre (k + 1))
        * ((Tre (k + 1))⁻¹ * Gre (k + 1))
        = (1 - ((Tre (k + 1))⁻¹ * Gre (k + 1)))
          * (1 + ((Tre (k + 1))⁻¹ * Gre (k + 1))) := by ring
    have hA : (1 - ((Tre (k + 1))⁻¹ * Gre (k + 1)))
        * (1 + ((Tre (k + 1))⁻¹ * Gre (k + 1)))
        ≤ (1 - ((Tre (k + 1))⁻¹ * Gre (k + 1))) * 2 := by nlinarith
    have hB : (1 - ((Tre (k + 1))⁻¹ * Gre (k + 1))) * 2
        ≤ (1 / ((k + 1 : ℕ) : ℝ)) * 2 :=
      mul_le_mul_of_nonneg_right hle1 (by norm_num : (0 : ℝ) ≤ 2)
    have hEq : (1 / ((k + 1 : ℕ) : ℝ)) * 2 = 2 / ((k + 1 : ℕ) : ℝ) := by
      ring
    rw [hsplit]
    linarith
  rw [← PureVector.reindex_state, PureVector.toSub_purifiedDistance_eq,
    PureVector.overlapSq_eq_normSq, cyclicShiftExtraction_overlap k,
    Complex.normSq_ofReal, Nat.max_eq_right (by omega)]
  exact Real.sqrt_le_sqrt hgoal

/-- Purified-distance accuracy of the cyclic-shift family: extracting one ebit
from the `m`-slot cyclic-shift resource state perturbs the joint state by at
most `sqrt (2 / m)` when `m ≥ 1`, and by at most one in the degenerate `m = 0`
case. -/
theorem cyclicShiftExtraction_purifiedDistance_le (m : ℕ) :
    (embezzlingExtractionVector (embezzlingMu m)
        (cyclicShiftExtraction m) (cyclicShiftExtraction m)).state.toSubnormalized.purifiedDistance
      (((embezzlingMu m).prod
        (PureVector.maximallyEntangled (Equiv.refl (Fin 2)))).state.reindex
        (embezzlingTargetEquiv (TensorPower (Fin 2) m) (TensorPower (Fin 2) m)
          (Fin 2) (Fin 2))).toSubnormalized
      ≤ Real.sqrt (2 / ((max 1 m : ℕ) : ℝ)) := by
  rcases m with _ | k
  · exact cyclicShiftExtraction_purifiedDistance_le_zero
  · exact cyclicShiftExtraction_purifiedDistance_le_succ k

/-- The cyclic-shift embezzling resource on `m` shared slot pairs: the
normalized embezzling superposition with the local cyclic-shift extraction on
both sides.  The accuracy is `sqrt (2 / m)` for `m ≥ 1`; the degenerate `m = 0`
case carries no embezzling power and has accuracy `sqrt 2`. -/
def cyclicShiftEmbezzlingResource (m : ℕ) :
    EmbezzlingResource (TensorPower (Fin 2) m) (TensorPower (Fin 2) m) (Fin 2) (Fin 2) where
  state := embezzlingMu m
  accuracy := Real.sqrt (2 / ((max 1 m : ℕ) : ℝ))
  accuracy_pos := by
    refine Real.sqrt_pos.mpr (div_pos (by norm_num) ?_)
    exact_mod_cast Nat.lt_of_lt_of_le zero_lt_one (le_max_left 1 m)
  aliceExtraction := cyclicShiftExtraction m
  bobExtraction := cyclicShiftExtraction m
  ebitPairing := Equiv.refl (Fin 2)
  ebitRankTwo := rfl
  extraction_purifiedDistance_le := cyclicShiftExtraction_purifiedDistance_le m

/-- For `m ≥ 1` the cyclic-shift resource accuracy is `sqrt (2 / m)`. -/
theorem cyclicShiftEmbezzlingResource_accuracy {m : ℕ} (hm : 1 ≤ m) :
    (cyclicShiftEmbezzlingResource m).accuracy = Real.sqrt (2 / ((m : ℕ) : ℝ)) := by
  show Real.sqrt (2 / ((max 1 m : ℕ) : ℝ)) = Real.sqrt (2 / ((m : ℕ) : ℝ))
  rw [Nat.max_eq_right hm]

/-- A length for which the canonical cyclic shift itself meets the accuracy bound. -/
theorem exists_cyclicShift_accuracy_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ, (cyclicShiftEmbezzlingResource m).accuracy ≤ δ := by
  refine ⟨max 1 (Nat.ceil (2 / δ ^ 2)), ?_⟩
  have hm : 1 ≤ max 1 (Nat.ceil (2 / δ ^ 2)) := le_max_left _ _
  have hmpos : (0 : ℝ) < ((max 1 (Nat.ceil (2 / δ ^ 2)) : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmceil : (2 / δ ^ 2 : ℝ) ≤ ((max 1 (Nat.ceil (2 / δ ^ 2)) : ℕ) : ℝ) := by
    refine le_trans (Nat.le_ceil (2 / δ ^ 2)) ?_
    exact_mod_cast le_max_right _ _
  rw [cyclicShiftEmbezzlingResource_accuracy hm]
  have hkey : δ ^ 2 * (2 / δ ^ 2) ≤ δ ^ 2 * ((max 1 (Nat.ceil (2 / δ ^ 2)) : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hmceil (sq_nonneg δ)
  field_simp at hkey
  rw [Real.sqrt_le_iff, and_iff_right hδ.le, div_le_iff₀ hmpos]
  linarith

/-- Existence of embezzling resources at any purified-distance accuracy: for
every `δ > 0` some cyclic-shift embezzling resource has accuracy at most
`δ`. -/
theorem exists_cyclicShiftEmbezzlingResource (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (R : EmbezzlingResource (TensorPower (Fin 2) m)
        (TensorPower (Fin 2) m) (Fin 2) (Fin 2)), R.accuracy ≤ δ := by
  obtain ⟨m, hm⟩ := exists_cyclicShift_accuracy_le δ hδ
  exact ⟨m, cyclicShiftEmbezzlingResource m, hm⟩

end CyclicFamily

/-! ## Repeated extraction machinery -/

section RepeatedExtraction

/-- Extensionality of pure vectors along amplitudes. -/
private theorem pureVector_eq_of_amp {a : Type u} [Fintype a] [DecidableEq a]
    {ψ φ : PureVector a} (h : ∀ x, ψ.amp x = φ.amp x) : ψ = φ := by
  cases ψ with
  | mk amp₁ _ =>
    cases φ with
    | mk amp₂ _ =>
      have hamp : amp₁ = amp₂ := funext h
      subst hamp
      rfl

/-- The identity reference isometry. -/
def ReferenceIsometry.idIso (r : Type u) [Fintype r] [DecidableEq r] :
    ReferenceIsometry r r :=
  ReferenceIsometry.ofInjective id Function.injective_id

/-- Apply independent local isometries to the two factors of a bipartite pure
vector: Alice's isometry acts on the first factor, the factors commute, and
Bob's isometry completes the local action. -/
def bipartiteLocalApply {ra : Type u} {rb : Type v} {ra' : Type w} {rb' : Type x}
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb]
    [Fintype ra'] [DecidableEq ra'] [Fintype rb'] [DecidableEq rb']
    (VA : ReferenceIsometry ra ra') (VB : ReferenceIsometry rb rb')
    (ψ : PureVector (Prod ra rb)) : PureVector (Prod ra' rb') :=
  ((VB.applyPureVector
      ((VA.applyPureVector ψ).reindex (Equiv.prodComm ra' rb))).reindex
    (Equiv.prodComm rb' ra'))

/-- The general local action specializes to the joint extraction vector. -/
theorem embezzlingExtractionVector_eq
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Fintype pb] [DecidableEq pb]
    (μ : PureVector (Prod ea eb)) (VA : ReferenceIsometry ea (Prod ea pa))
    (VB : ReferenceIsometry eb (Prod eb pb)) :
    embezzlingExtractionVector μ VA VB = bipartiteLocalApply VA VB μ :=
  rfl

/-- Entry form of the joint local action: Alice's isometry contributes a row
factor indexed by the Alice output, Bob's a column factor, and the input
amplitude is read at the corresponding input pair. -/
theorem bipartiteLocalApply_amp
    {ra : Type u} {rb : Type v} {ra' : Type w} {rb' : Type x}
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb]
    [Fintype ra'] [DecidableEq ra'] [Fintype rb'] [DecidableEq rb']
    (VA : ReferenceIsometry ra ra') (VB : ReferenceIsometry rb rb')
    (ψ : PureVector (Prod ra rb)) (z : Prod ra' rb') :
    (bipartiteLocalApply VA VB ψ).amp z =
      ∑ b' : rb, VB.matrix z.2 b' *
        (∑ a' : ra, VA.matrix z.1 a' * ψ.amp (a', b')) := by
  simp only [bipartiteLocalApply, ReferenceIsometry.applyPureVector_amp,
    PureVector.reindex_amp, Equiv.prodComm_symm, Equiv.prodComm_apply,
    ReferenceIsometry.applyAmp, Matrix.mulVec, dotProduct, Prod.fst_swap,
    Prod.snd_swap]

/-- The joint local action preserves pure-vector overlaps. -/
theorem bipartiteLocalApply_overlap
    {ra : Type u} {rb : Type v} {ra' : Type w} {rb' : Type x}
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb]
    [Fintype ra'] [DecidableEq ra'] [Fintype rb'] [DecidableEq rb']
    (VA : ReferenceIsometry ra ra') (VB : ReferenceIsometry rb rb')
    (ψ φ : PureVector (Prod ra rb)) :
    (bipartiteLocalApply VA VB ψ).overlap (bipartiteLocalApply VA VB φ)
      = ψ.overlap φ := by
  rw [bipartiteLocalApply, bipartiteLocalApply, PureVector.overlap_reindex,
    VB.overlap_applyPureVector, PureVector.overlap_reindex,
    VA.overlap_applyPureVector]

/-- The joint local action preserves the pure-state purified distance. -/
theorem bipartiteLocalApply_toSub_purifiedDistance
    {ra : Type u} {rb : Type v} {ra' : Type w} {rb' : Type x}
    [Fintype ra] [DecidableEq ra] [Fintype rb] [DecidableEq rb]
    [Fintype ra'] [DecidableEq ra'] [Fintype rb'] [DecidableEq rb']
    (VA : ReferenceIsometry ra ra') (VB : ReferenceIsometry rb rb')
    (ψ φ : PureVector (Prod ra rb)) :
    (bipartiteLocalApply VA VB ψ).state.toSubnormalized.purifiedDistance
      (bipartiteLocalApply VA VB φ).state.toSubnormalized
      = ψ.state.toSubnormalized.purifiedDistance φ.state.toSubnormalized := by
  rw [PureVector.toSub_purifiedDistance_eq,
    PureVector.toSub_purifiedDistance_eq, PureVector.overlapSq_eq_normSq,
    PureVector.overlapSq_eq_normSq, bipartiteLocalApply_overlap]

/-- Relabeling both pure states leaves the pure-state purified distance
unchanged. -/
theorem PureVector.toSub_purifiedDistance_reindex {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (e : a ≃ b) (ψ φ : PureVector a) :
    (ψ.reindex e).state.toSubnormalized.purifiedDistance
      (φ.reindex e).state.toSubnormalized
      = ψ.state.toSubnormalized.purifiedDistance φ.state.toSubnormalized := by
  rw [PureVector.toSub_purifiedDistance_eq,
    PureVector.toSub_purifiedDistance_eq, PureVector.overlapSq_reindex]

/-- A shared pure tensor factor leaves the pure-state purified distance
unchanged. -/
theorem PureVector.toSub_purifiedDistance_prod_right {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ φ : PureVector a) (ω : PureVector b) :
    (ψ.prod ω).state.toSubnormalized.purifiedDistance
      (φ.prod ω).state.toSubnormalized
      = ψ.state.toSubnormalized.purifiedDistance φ.state.toSubnormalized := by
  rw [PureVector.toSub_purifiedDistance_eq,
    PureVector.toSub_purifiedDistance_eq, PureVector.overlapSq_prod,
    PureVector.overlapSq_self, mul_one]

/-- Entry form of a product isometry with an identity factor. -/
private theorem prod_idIso_matrix {r₁ : Type u} {r₂ : Type v} {t : Type w}
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]
    [Fintype t] [DecidableEq t] (V : ReferenceIsometry r₁ r₂)
    (i : r₂) (j : r₁) (u u' : t) :
    (V.prod (ReferenceIsometry.idIso t)).matrix (i, u) (j, u') =
      if u = u' then V.matrix i j else 0 := by
  have h : ∀ u u' : t,
      (V.prod (ReferenceIsometry.idIso t)).matrix (i, u) (j, u')
        = V.matrix i j * (if u = u' then (1 : ℂ) else 0) := fun _ _ => rfl
  rw [h]
  by_cases h' : u = u' <;> simp [h']

/-- Collapse of an indicator-weighted sum onto its marked index. -/
private theorem sum_ite_mul_eq {γ : Type u} [Fintype γ] [DecidableEq γ]
    (u0 : γ) (c : ℂ) (f : γ → ℂ) :
    ∑ u', (if u0 = u' then c else 0) * f u' = c * f u0 := by
  rw [Finset.sum_eq_single u0]
  · simp
  · intro b _ hb
    by_cases hh : u0 = b
    · exact absurd hh (fun h => hb h.symm)
    · simp [hh]
  · intro hnot
    exact absurd (Finset.mem_univ u0) hnot

/-- The regrouping that moves a freshly extracted register to the front of the
extracted stack on both sides. -/
def embezzlingStepEquiv (ea : Type u) (eb : Type v) (pa : Type w) (pb : Type x)
    (s : Type w) (t : Type x) :
    Prod (Prod (Prod ea pa) s) (Prod (Prod eb pb) t) ≃
      Prod (Prod ea (Prod pa s)) (Prod eb (Prod pb t)) :=
  (Equiv.prodAssoc ea pa s).prodCongr (Equiv.prodAssoc eb pb t)

/-- Local action on a regrouped product: the isometries act only on the first
factor's parties, and the shared second factor is carried through with the
target-system regrouping. -/
theorem bipartiteLocalApply_prod_reindex
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
    {s : Type w} {t : Type x}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Fintype pb] [DecidableEq pb]
    [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    (VA : ReferenceIsometry ea (Prod ea pa))
    (VB : ReferenceIsometry eb (Prod eb pb))
    (ψ : PureVector (Prod ea eb)) (ν : PureVector (Prod s t)) :
    (bipartiteLocalApply (VA.prod (ReferenceIsometry.idIso s))
        (VB.prod (ReferenceIsometry.idIso t))
        ((ψ.prod ν).reindex (embezzlingTargetEquiv ea eb s t))).reindex
      (embezzlingStepEquiv ea eb pa pb s t)
      = (((bipartiteLocalApply VA VB ψ).prod ν).reindex
          (embezzlingTargetEquiv (Prod ea pa) (Prod eb pb) s t)).reindex
        (embezzlingStepEquiv ea eb pa pb s t) := by
  apply pureVector_eq_of_amp
  intro z
  obtain ⟨⟨a0, p0, u0⟩, ⟨b0, q0, v0⟩⟩ := z
  have hG : (embezzlingStepEquiv ea eb pa pb s t).symm
      ((a0, (p0, u0)), (b0, (q0, v0)))
      = (((a0, p0), u0), ((b0, q0), v0)) := rfl
  have hT1 : (embezzlingTargetEquiv (Prod ea pa) (Prod eb pb) s t).symm
      (((a0, p0), u0), ((b0, q0), v0))
      = (((a0, p0), (b0, q0)), (u0, v0)) := rfl
  have hT2 : ∀ (a' : ea) (s' : s) (b' : eb) (t' : t),
      (embezzlingTargetEquiv ea eb s t).symm ((a', s'), (b', t'))
        = ((a', b'), (s', t')) := fun _ _ _ _ => rfl
  have hL : ((bipartiteLocalApply (VA.prod (ReferenceIsometry.idIso s))
      (VB.prod (ReferenceIsometry.idIso t))
      ((ψ.prod ν).reindex (embezzlingTargetEquiv ea eb s t))).reindex
      (embezzlingStepEquiv ea eb pa pb s t)).amp
      ((a0, (p0, u0)), (b0, (q0, v0)))
      = ∑ b' : eb, ∑ t' : t, (if v0 = t' then VB.matrix (b0, q0) b' else 0) *
          ∑ a' : ea, ∑ s' : s, (if u0 = s' then VA.matrix (a0, p0) a' else 0) *
            (ψ.amp (a', b') * ν.amp (s', t')) := by
    rw [PureVector.reindex_amp, hG, bipartiteLocalApply_amp]
    simp only [Fintype.sum_prod_type, prod_idIso_matrix, PureVector.reindex_amp,
      hT2, PureVector.prod_amp]
  have hR : ((((bipartiteLocalApply VA VB ψ).prod ν).reindex
      (embezzlingTargetEquiv (Prod ea pa) (Prod eb pb) s t)).reindex
      (embezzlingStepEquiv ea eb pa pb s t)).amp
      ((a0, (p0, u0)), (b0, (q0, v0)))
      = (∑ (b' : eb), VB.matrix (b0, q0) b' *
          ∑ (a' : ea), VA.matrix (a0, p0) a' * ψ.amp (a', b'))
        * ν.amp (u0, v0) := by
    rw [PureVector.reindex_amp, hG, PureVector.reindex_amp, hT1,
      PureVector.prod_amp, bipartiteLocalApply_amp]
  rw [hL, hR]
  simp only [sum_ite_mul_eq]
  simp only [← mul_assoc, ← Finset.sum_mul]

/-- A product of maximally entangled registers is the maximally entangled
register of the product pairing, up to the target regrouping. -/
theorem PureVector.maximallyEntangled_prodCongr
    {a : Type u} {b : Type v} {c : Type w} {d : Type x}
    [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Nonempty c] [Fintype d] [DecidableEq d]
    (e : a ≃ b) (f : c ≃ d) :
    PureVector.maximallyEntangled (e.prodCongr f)
      = ((PureVector.maximallyEntangled e).prod
          (PureVector.maximallyEntangled f)).reindex
        (embezzlingTargetEquiv a b c d) := by
  apply pureVector_eq_of_amp
  intro x
  obtain ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ := x
  have hS : (embezzlingTargetEquiv a b c d).symm ((x₁, x₂), (y₁, y₂))
      = ((x₁, y₁), (x₂, y₂)) := rfl
  have hcard : ((Real.sqrt (Fintype.card (Prod a c) : ℝ)) : ℂ)⁻¹
      = ((Real.sqrt (Fintype.card a : ℝ)) : ℂ)⁻¹ *
          ((Real.sqrt (Fintype.card c : ℝ)) : ℂ)⁻¹ := by
    rw [Fintype.card_prod, Nat.cast_mul,
      Real.sqrt_mul (by exact_mod_cast Nat.zero_le _ : (0 : ℝ) ≤
        Fintype.card a), Complex.ofReal_mul, mul_inv]
  rw [PureVector.reindex_amp, hS, PureVector.prod_amp,
    PureVector.maximallyEntangled_amp, PureVector.maximallyEntangled_amp,
    PureVector.maximallyEntangled_amp, hcard]
  by_cases h1 : e x₁ = y₁ <;> by_cases h2 : f x₂ = y₂
  all_goals simp [h1, h2, Equiv.prodCongr_apply]

/-- Regrouping coherence of the repeated-extraction target: attaching a
further shared register commutes with the target-system regrouping. -/
theorem PureVector.prod_reindex_embezzlingTarget
    {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
    {s : Type w} {t : Type x}
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    [Fintype pa] [DecidableEq pa] [Fintype pb] [DecidableEq pb]
    [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    (ψ : PureVector (Prod ea eb)) (χ : PureVector (Prod pa pb))
    (ν : PureVector (Prod s t)) :
    (ψ.prod ((χ.prod ν).reindex (embezzlingTargetEquiv pa pb s t))).reindex
        (embezzlingTargetEquiv ea eb (Prod pa s) (Prod pb t))
      = ((((ψ.prod χ).reindex (embezzlingTargetEquiv ea eb pa pb)).prod
          ν).reindex
          (embezzlingTargetEquiv (Prod ea pa) (Prod eb pb) s t)).reindex
        (embezzlingStepEquiv ea eb pa pb s t) := by
  apply pureVector_eq_of_amp
  intro z
  obtain ⟨⟨a0, p0, u0⟩, ⟨b0, q0, v0⟩⟩ := z
  have hA : (embezzlingTargetEquiv ea eb (Prod pa s) (Prod pb t)).symm
      ((a0, (p0, u0)), (b0, (q0, v0)))
      = ((a0, b0), ((p0, u0), (q0, v0))) := rfl
  have hB : (embezzlingTargetEquiv pa pb s t).symm ((p0, u0), (q0, v0))
      = ((p0, q0), (u0, v0)) := rfl
  have hC : (embezzlingStepEquiv ea eb pa pb s t).symm
      ((a0, (p0, u0)), (b0, (q0, v0)))
      = (((a0, p0), u0), ((b0, q0), v0)) := rfl
  have hD : (embezzlingTargetEquiv (Prod ea pa) (Prod eb pb) s t).symm
      (((a0, p0), u0), ((b0, q0), v0))
      = (((a0, p0), (b0, q0)), (u0, v0)) := rfl
  have hE : (embezzlingTargetEquiv ea eb pa pb).symm ((a0, p0), (b0, q0))
      = ((a0, b0), (p0, q0)) := rfl
  rw [PureVector.reindex_amp, hA, PureVector.prod_amp, PureVector.reindex_amp,
    hB, PureVector.prod_amp, PureVector.reindex_amp, hC,
    PureVector.reindex_amp, hD, PureVector.prod_amp, PureVector.reindex_amp,
    hE, PureVector.prod_amp]
  ring

end RepeatedExtraction

/-! ## Repeated extraction of an embezzling resource -/

/-- The extracted register of `e` repeated extractions carries `2 ^ e` ebit
dimensions. -/
theorem EmbezzlingResource.tensorPowerRegister_card {ea : Type u}
    {eb : Type v} {pa : Type w} {pb : Type x} [Fintype ea] [DecidableEq ea]
    [Fintype eb] [DecidableEq eb] [Fintype pa] [DecidableEq pa] [Nonempty pa]
    [Fintype pb] [DecidableEq pb] [Nonempty pb]
    (R : EmbezzlingResource ea eb pa pb) (e : ℕ) :
    Fintype.card (TensorPower pa e) = 2 ^ e := by
  rw [tensorPower_card, R.ebitRankTwo]

section TensorPowerExtraction

variable {ea : Type u} {eb : Type v} {pa : Type w} {pb : Type x}
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa]
variable [Fintype pb] [DecidableEq pb] [Nonempty pb]

/-- The iterated ebit pairing of the repeated-extraction target: fresh
registers pair first. -/
def EmbezzlingResource.tensorPowerPairing (R : EmbezzlingResource ea eb pa pb) :
    (e : ℕ) → TensorPower pa e ≃ TensorPower pb e
  | 0 =>
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  | e + 1 => R.ebitPairing.prodCongr (EmbezzlingResource.tensorPowerPairing R e)

/-- The repeated-extraction target vector: the resource state with the
iterated maximally entangled register attached. -/
def EmbezzlingResource.tensorPowerTargetVector
    (R : EmbezzlingResource ea eb pa pb) (e : ℕ) :
    PureVector (Prod (Prod ea (TensorPower pa e))
      (Prod eb (TensorPower pb e))) :=
  (R.state.prod (PureVector.maximallyEntangled (R.tensorPowerPairing e))).reindex
    (embezzlingTargetEquiv ea eb (TensorPower pa e) (TensorPower pb e))

/-- The joint pure vector produced by `e` repeated local extractions, defined
recursively: each step applies one fresh extraction round to both parties of
the previous extraction output, regrouping the fresh register to the front of
the extracted stack.  The zeroth output is the target with zero extracted
registers. -/
def EmbezzlingResource.tensorPowerExtractionOutput
    (R : EmbezzlingResource ea eb pa pb) :
    (e : ℕ) → PureVector (Prod (Prod ea (TensorPower pa e))
      (Prod eb (TensorPower pb e)))
  | 0 => EmbezzlingResource.tensorPowerTargetVector R 0
  | e + 1 =>
      (bipartiteLocalApply
        (R.aliceExtraction.prod (ReferenceIsometry.idIso (TensorPower pa e)))
        (R.bobExtraction.prod (ReferenceIsometry.idIso (TensorPower pb e)))
        (EmbezzlingResource.tensorPowerExtractionOutput R e)).reindex
        (embezzlingStepEquiv ea eb pa pb (TensorPower pa e) (TensorPower pb e))

omit [Nonempty pb] in
/-- Repeated-extraction accuracy: `e` successive local extractions of the
rank-two register perturb the joint state within `e` times the
single-extraction accuracy
[BertaChristandlRenner2009Qrst, QRST_v18.tex:349-386]. -/
theorem EmbezzlingResource.extraction_purifiedDistance_le_mul
    (R : EmbezzlingResource ea eb pa pb) (e : ℕ) :
    (R.tensorPowerExtractionOutput e).state.toSubnormalized.purifiedDistance
      (R.tensorPowerTargetVector e).state.toSubnormalized
      ≤ (e : ℝ) * R.accuracy := by
  induction e with
  | zero =>
      have h : R.tensorPowerExtractionOutput 0
          = R.tensorPowerTargetVector 0 := rfl
      rw [h, PureVector.toSub_purifiedDistance_self]
      simp
  | succ e ih =>
      have hOut : R.tensorPowerExtractionOutput (e + 1)
          = (bipartiteLocalApply
              (R.aliceExtraction.prod (ReferenceIsometry.idIso (TensorPower pa e)))
              (R.bobExtraction.prod (ReferenceIsometry.idIso (TensorPower pb e)))
              (R.tensorPowerExtractionOutput e)).reindex
            (embezzlingStepEquiv ea eb pa pb (TensorPower pa e)
              (TensorPower pb e)) := rfl
      have hStep : (bipartiteLocalApply
              (R.aliceExtraction.prod (ReferenceIsometry.idIso (TensorPower pa e)))
              (R.bobExtraction.prod (ReferenceIsometry.idIso (TensorPower pb e)))
              (R.tensorPowerTargetVector e)).reindex
            (embezzlingStepEquiv ea eb pa pb (TensorPower pa e)
              (TensorPower pb e))
          = (((embezzlingExtractionVector R.state R.aliceExtraction
              R.bobExtraction).prod
            (PureVector.maximallyEntangled (R.tensorPowerPairing e))).reindex
            (embezzlingTargetEquiv (Prod ea pa) (Prod eb pb)
              (TensorPower pa e) (TensorPower pb e))).reindex
            (embezzlingStepEquiv ea eb pa pb (TensorPower pa e)
              (TensorPower pb e)) :=
          bipartiteLocalApply_prod_reindex R.aliceExtraction R.bobExtraction
            R.state (PureVector.maximallyEntangled (R.tensorPowerPairing e))
      have hTgt : R.tensorPowerTargetVector (e + 1)
          = ((((R.state.prod (PureVector.maximallyEntangled R.ebitPairing)).reindex
              (embezzlingTargetEquiv ea eb pa pb)).prod
            (PureVector.maximallyEntangled (R.tensorPowerPairing e))).reindex
            (embezzlingTargetEquiv (Prod ea pa) (Prod eb pb)
              (TensorPower pa e) (TensorPower pb e))).reindex
            (embezzlingStepEquiv ea eb pa pb (TensorPower pa e)
              (TensorPower pb e)) := by
        show (R.state.prod (PureVector.maximallyEntangled
            (R.ebitPairing.prodCongr (R.tensorPowerPairing e)))).reindex
          (embezzlingTargetEquiv ea eb (Prod pa (TensorPower pa e))
            (Prod pb (TensorPower pb e)))
          = ((((R.state.prod (PureVector.maximallyEntangled R.ebitPairing)).reindex
              (embezzlingTargetEquiv ea eb pa pb)).prod
            (PureVector.maximallyEntangled (R.tensorPowerPairing e))).reindex
            (embezzlingTargetEquiv (Prod ea pa) (Prod eb pb)
              (TensorPower pa e) (TensorPower pb e))).reindex
            (embezzlingStepEquiv ea eb pa pb (TensorPower pa e)
              (TensorPower pb e))
        rw [PureVector.maximallyEntangled_prodCongr,
          PureVector.prod_reindex_embezzlingTarget]
      have key1 : ((bipartiteLocalApply
              (R.aliceExtraction.prod (ReferenceIsometry.idIso (TensorPower pa e)))
              (R.bobExtraction.prod (ReferenceIsometry.idIso (TensorPower pb e)))
              (R.tensorPowerExtractionOutput e)).reindex
            (embezzlingStepEquiv ea eb pa pb (TensorPower pa e)
              (TensorPower pb e))).state.toSubnormalized.purifiedDistance
          ((bipartiteLocalApply
              (R.aliceExtraction.prod (ReferenceIsometry.idIso (TensorPower pa e)))
              (R.bobExtraction.prod (ReferenceIsometry.idIso (TensorPower pb e)))
              (R.tensorPowerTargetVector e)).reindex
            (embezzlingStepEquiv ea eb pa pb (TensorPower pa e)
              (TensorPower pb e))).state.toSubnormalized
          = (R.tensorPowerExtractionOutput e).state.toSubnormalized.purifiedDistance
            (R.tensorPowerTargetVector e).state.toSubnormalized := by
        rw [PureVector.toSub_purifiedDistance_reindex,
          bipartiteLocalApply_toSub_purifiedDistance]
      have key2 : ((bipartiteLocalApply
              (R.aliceExtraction.prod (ReferenceIsometry.idIso (TensorPower pa e)))
              (R.bobExtraction.prod (ReferenceIsometry.idIso (TensorPower pb e)))
              (R.tensorPowerTargetVector e)).reindex
            (embezzlingStepEquiv ea eb pa pb (TensorPower pa e)
              (TensorPower pb e))).state.toSubnormalized.purifiedDistance
          (((((R.state.prod (PureVector.maximallyEntangled R.ebitPairing)).reindex
              (embezzlingTargetEquiv ea eb pa pb)).prod
            (PureVector.maximallyEntangled (R.tensorPowerPairing e))).reindex
            (embezzlingTargetEquiv (Prod ea pa) (Prod eb pb)
              (TensorPower pa e) (TensorPower pb e))).reindex
            (embezzlingStepEquiv ea eb pa pb (TensorPower pa e)
              (TensorPower pb e))).state.toSubnormalized
          ≤ R.accuracy := by
        rw [hStep, PureVector.toSub_purifiedDistance_reindex,
          PureVector.toSub_purifiedDistance_reindex,
          PureVector.toSub_purifiedDistance_prod_right,
          PureVector.reindex_state]
        exact R.extraction_purifiedDistance_le
      have hcast : (((e + 1 : ℕ) : ℝ) * R.accuracy)
          = (e : ℝ) * R.accuracy + R.accuracy := by
        rw [Nat.cast_succ, add_mul, one_mul]
      rw [hOut, hTgt, hcast]
      show ((bipartiteLocalApply
          (R.aliceExtraction.prod (ReferenceIsometry.idIso (TensorPower pa e)))
          (R.bobExtraction.prod (ReferenceIsometry.idIso (TensorPower pb e)))
          (R.tensorPowerExtractionOutput e)).reindex
          (embezzlingStepEquiv ea eb pa pb (TensorPower pa e)
            (TensorPower pb e))).state.toSubnormalized.purifiedDistance
          (((((R.state.prod (PureVector.maximallyEntangled R.ebitPairing)).reindex
            (embezzlingTargetEquiv ea eb pa pb)).prod
            (PureVector.maximallyEntangled (R.tensorPowerPairing e))).reindex
            (embezzlingTargetEquiv (Prod ea pa) (Prod eb pb)
              (TensorPower pa e) (TensorPower pb e))).reindex
            (embezzlingStepEquiv ea eb pa pb (TensorPower pa e)
              (TensorPower pb e))).state.toSubnormalized
        ≤ (e : ℝ) * R.accuracy + R.accuracy
      refine le_trans (SubnormalizedState.purifiedDistance_triangle _
        ((bipartiteLocalApply
          (R.aliceExtraction.prod (ReferenceIsometry.idIso (TensorPower pa e)))
          (R.bobExtraction.prod (ReferenceIsometry.idIso (TensorPower pb e)))
          (R.tensorPowerTargetVector e)).reindex
          (embezzlingStepEquiv ea eb pa pb (TensorPower pa e)
            (TensorPower pb e))).state.toSubnormalized _) ?_
      rw [key1]
      exact add_le_add ih key2

end TensorPowerExtraction

end

end QIT
