/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.BranchIsometries

/-!
# Local readout before a pure branch circuit

The readout acts on each half of the shared state before the branch operations.
The readout tags stay local. They do not add a register to the transmitted payload.
-/

@[expose] public section

namespace QIT.SplittingReversal

open CorePackaging

noncomputable section

variable {x y ca cb a ap r ao bo q ga gb : Type}
variable [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
variable [Fintype ca] [DecidableEq ca] [Fintype cb] [DecidableEq cb]
variable [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap]
variable [Fintype r] [DecidableEq r] [Fintype ao] [DecidableEq ao]
variable [Fintype bo] [DecidableEq bo] [Fintype q] [DecidableEq q]
variable [Fintype ga] [DecidableEq ga] [Fintype gb] [DecidableEq gb]

/-- Move the extracted tag out of the input to the branch. -/
def readoutEquiv (c t s : Type) : Prod (Prod c t) s ≃ Prod (Prod c s) t where
  toFun z := ((z.1.1, z.2), z.1.2)
  invFun z := ((z.1.1, z.2), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Read the local resource, then perform the branch operation and retain the tag. -/
def withReadout (R : ReferenceIsometry x (Prod ca ga))
    (V : ReferenceIsometry (Prod ca a) ao) :
    ReferenceIsometry (Prod x a) (Prod ao ga) :=
  (V.prod (ReferenceIsometry.idIso ga)).comp
    ((ReferenceIsometry.ofEquiv (readoutEquiv ca ga a)).comp (R.prod (ReferenceIsometry.idIso a)))

private theorem withReadout_amp (R : ReferenceIsometry x (Prod ca ga))
    (V : ReferenceIsometry (Prod ca a) ao) (ψ : PureVector (Prod (Prod x a) r))
    (u : ao) (k : ga) (l : r) :
    ((withReadout R V).applyPureVector ψ).amp ((u, k), l) =
      ∑ z : Prod ca a, V.matrix u z * ∑ i, R.matrix (z.1, k) i * ψ.amp ((i, z.2), l) := by
  simp only [withReadout, ReferenceIsometry.applyPureVector_comp, ofEquiv_applyPureVector]
  rw [← applyToPureVector_prod_id (R.prod (ReferenceIsometry.idIso a)), applyToPureVector_prod_id2,
    ← applyToPureVector_prod_id, applyToPureVector_prod_id2]
  rfl

variable (RA : ReferenceIsometry x (Prod ca ga)) (RB : ReferenceIsometry y (Prod cb gb))
variable (A : ReferenceIsometry (Prod ca (Prod a ap)) (Prod ao q))
variable (B : ReferenceIsometry (Prod cb q) bo)

/-- The payload remains in the final factor on Alice's side. -/
def withAliceReadout : ReferenceIsometry (Prod x (Prod a ap)) (Prod (Prod ao ga) q) :=
  (ReferenceIsometry.ofEquiv (readoutEquiv ao q ga)).comp (withReadout RA A)

/-- Entry formula with the two local summations left in circuit order. -/
theorem branchCoreOutput_amp (χ : PureVector (Prod ca cb))
    (ψ : PureVector (Prod (Prod a ap) r)) (u : ao) (v : bo) (l : r) :
    (branchCoreOutput A B χ ψ).amp ((u, v), l) =
      ∑ z : Prod cb q, B.matrix v z *
        ∑ w : Prod ca (Prod a ap), A.matrix (u, z.2) w *
          (χ.amp (w.1, z.1) * ψ.amp (w.2, l)) := by
  simp only [branchCoreOutput, branchCoreIsometry, applyToPureVector_comp,
    applyToPureVector_ofEquiv, applyToPureVector_prod_id]
  rfl

private theorem readout_sum (χ : PureVector (Prod x y)) (k : ga) (h : gb)
    (i : ca) (j : cb) (t : ℂ) :
    (∑ b, RB.matrix (j, h) b * ∑ s, RA.matrix (i, k) s * (χ.amp (s, b) * t)) =
      ((RA.prod RB).applyToPureVector χ).amp ((i, k), (j, h)) * t := by
  rw [applyToPureVector_prod_amp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Resource readout acts independently of the source, including its reference. -/
theorem branchCoreOutput_readout_amp (χ : PureVector (Prod x y))
    (ψ : PureVector (Prod (Prod a ap) r)) (u : ao) (k : ga) (v : bo) (h : gb) (l : r) :
    (branchCoreOutput (withAliceReadout RA A) (withReadout RB B) χ ψ).amp
        (((u, k), (v, h)), l) =
      ∑ z : Prod cb q, B.matrix v z * ∑ w : Prod ca (Prod a ap), A.matrix (u, z.2) w *
        (((RA.prod RB).applyToPureVector χ).amp ((w.1, k), (z.1, h)) * ψ.amp (w.2, l)) := by
  simp only [branchCoreOutput, branchCoreIsometry, applyToPureVector_comp,
    applyToPureVector_ofEquiv, applyToPureVector_prod_id, withAliceReadout,
    ReferenceIsometry.applyPureVector_comp, ofEquiv_applyPureVector]
  simp only [PureVector.reindex_amp, branchCoreOutputEquiv, branchCoreMidEquiv,
    branchCoreInputEquiv, readoutEquiv, Equiv.coe_fn_symm_mk, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm, Equiv.refl_apply, withReadout_amp, PureVector.prod_amp]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (_ * ·) ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← readout_sum, Finset.mul_sum]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end

end QIT.SplittingReversal
