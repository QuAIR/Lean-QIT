/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.BranchIsometries
public import QIT.Symmetry.DeFinetti.RennerRepresentation

/-!
# Common environments for coherent splitting branches

Each local environment has a designated basis vector in the pure ideal output.
Map that vector to the same vacuum in every branch and embed its orthogonal
complement in a branch-indexed summand. The message register stays unchanged.
The pure error against the ideal output is preserved exactly.
-/

@[expose] public section

namespace QIT.SplittingReversal

open CorePackaging

noncomputable section

universe u v w x y z p s t k l

section Embedding

variable {ι : Type u} (G : ι → Type v)

/-- The vacuum is shared across branches. Only non-vacuum coordinates need a label. -/
abbrev CommonEnvironment := Option (Σ i, G i)

variable [∀ i, DecidableEq (G i)]

/-- Include a branch's local environment, identifying its distinguished vector with the vacuum. -/
def environmentEmbedding (i : ι) (g : G i) : G i ↪ CommonEnvironment G where
  toFun x := if x = g then none else some ⟨i, x⟩
  inj' := by
    intro x y h
    by_cases hx : x = g <;> by_cases hy : y = g <;> simp_all

@[simp]
theorem environmentEmbedding_vacuum (i : ι) (g : G i) :
    environmentEmbedding G i g g = none := by
  simp [environmentEmbedding]

/-- The corresponding local isometry on the environment alone. -/
def environmentIsometry [Fintype ι] [DecidableEq ι] [∀ i, Fintype (G i)]
    (i : ι) (g : G i) : ReferenceIsometry (G i) (CommonEnvironment G) :=
  ReferenceIsometry.ofInjective (environmentEmbedding G i g) (environmentEmbedding G i g).injective

end Embedding

section Tags

variable {a : Type u} {ap : Type v} {r : Type w} {ga : Type x} {gb : Type y}
variable [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
variable [Fintype ga] [DecidableEq ga] [Fintype gb] [DecidableEq gb]

/-- Pure branch target with fixed basis vectors in both local environments. -/
def taggedBranchTarget (g : ga) (h : gb) (ψ : PureVector (Prod (Prod a ap) r)) :
    PureVector (Prod (Prod (Prod a ga) (Prod ap gb)) r) :=
  (((basisPureVectorAt g).prod (basisPureVectorAt h)).prod ψ).reindex
    (reversalTargetEquiv a ap r ga gb)

/-- Amplitudes of the ideal output in the common layout. -/
theorem taggedBranchTarget_amp (g : ga) (h : gb) (ψ : PureVector (Prod (Prod a ap) r))
    (i : a) (x : ga) (j : ap) (y : gb) (s : r) :
    (taggedBranchTarget g h ψ).amp (((i, x), (j, y)), s) =
      (basisPureVectorAt g).amp x * (basisPureVectorAt h).amp y * ψ.amp ((i, j), s) := rfl

/-- Overlap with a tagged pure target depends only on the two distinguished coordinates. -/
theorem overlap_taggedBranchTarget (g : ga) (h : gb) (ψ : PureVector (Prod (Prod a ap) r))
    (X : PureVector (Prod (Prod (Prod a ga) (Prod ap gb)) r)) :
    X.overlap (taggedBranchTarget g h ψ) =
      ∑ i : a, ∑ j : ap, ∑ s : r, star (X.amp (((i, g), (j, h)), s)) * ψ.amp ((i, j), s) := by
  rw [PureVector.overlap_eq_sum]
  simp only [Fintype.sum_prod_type, taggedBranchTarget_amp, basisPureVectorAt_amp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single g]
  · simp only [ite_true, one_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single h]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  · intro x _ hx
    simp [hx]
  · simp

end Tags

private theorem injective_applyPureVector_amp {a : Type u} {b : Type v} {s : Type w}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype s] [DecidableEq s]
    (f : a ↪ b) (ψ : PureVector (Prod a s)) (i : a) (j : s) :
    ((ReferenceIsometry.ofInjective f f.injective).applyPureVector ψ).amp (f i, j) =
      ψ.amp (i, j) := by
  simp [ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp, Matrix.mulVec,
    dotProduct, ReferenceIsometry.ofInjective]

section LocalLift

variable {a : Type u} {ap : Type v} {r : Type w} {ca : Type x} {cb : Type y} {q : Type z}
variable [Fintype a] [DecidableEq a] [Fintype ap] [DecidableEq ap] [Fintype r] [DecidableEq r]
variable [Fintype ca] [DecidableEq ca] [Fintype cb] [DecidableEq cb] [Fintype q] [DecidableEq q]

/-- Extend the output basis of an isometry by an injection. -/
def embedOutput {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (f : Y ↪ Z) (V : ReferenceIsometry X Y) :
    ReferenceIsometry X Z :=
  (ReferenceIsometry.ofInjective f f.injective).comp V

private theorem embedOutput_amp {X Y Z S : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S]
    (f : Y ↪ Z) (V : ReferenceIsometry X Y) (χ : PureVector (Prod X S)) (y : Y) (s : S) :
    ((embedOutput f V).applyPureVector χ).amp (f y, s) = (V.applyPureVector χ).amp (y, s) := by
  rw [embedOutput, ReferenceIsometry.applyPureVector_comp, injective_applyPureVector_amp]

/-- Embedding either local output commutes with the two-step branch circuit at every
coordinate of the original output space. Alice's message is untouched. -/
theorem branchCoreOutput_embedOutput_amp
    {ao bo ao' bo' : Type*} [Fintype ao] [DecidableEq ao] [Fintype bo] [DecidableEq bo]
    [Fintype ao'] [DecidableEq ao'] [Fintype bo'] [DecidableEq bo']
    (f : ao ↪ ao') (g : bo ↪ bo')
    (A : ReferenceIsometry (Prod ca (Prod a ap)) (Prod ao q))
    (B : ReferenceIsometry (Prod cb q) bo)
    (χ : PureVector (Prod ca cb)) (ψ : PureVector (Prod (Prod a ap) r))
    (i : ao) (j : bo) (s : r) :
    (branchCoreOutput (embedOutput (f.prodMap (Function.Embedding.refl q)) A)
      (embedOutput g B) χ ψ).amp ((f i, g j), s) =
      (branchCoreOutput A B χ ψ).amp ((i, j), s) := by
  let V := (χ.prod ψ).reindex (branchCoreInputEquiv ca cb a ap r)
  let A' := embedOutput (f.prodMap (Function.Embedding.refl q)) A
  let U := (A.applyPureVector V).reindex (branchCoreMidEquiv ao q cb r)
  let U' := (A'.applyPureVector V).reindex (branchCoreMidEquiv ao' q cb r)
  simp only [branchCoreOutput, branchCoreIsometry, applyToPureVector_comp,
    applyToPureVector_ofEquiv, applyToPureVector_prod_id]
  change ((embedOutput g B).applyPureVector U').amp (g j, (f i, s)) =
    (B.applyPureVector U).amp (j, (i, s))
  rw [embedOutput_amp]
  change (∑ b, B.matrix j b * U'.amp (b, (f i, s))) =
    ∑ b, B.matrix j b * U.amp (b, (i, s))
  refine Finset.sum_congr rfl fun b _ ↦ congrArg (B.matrix j b * ·) ?_
  exact embedOutput_amp (f.prodMap (Function.Embedding.refl q)) A V (i, b.2) (b.1, s)

variable {ga : Type p} {gb : Type s} {ga' : Type t} {gb' : Type k}
variable [Fintype ga] [DecidableEq ga] [Fintype gb] [DecidableEq gb]
variable [Fintype ga'] [DecidableEq ga'] [Fintype gb'] [DecidableEq gb']

/-- Lift only Alice's local environment, preserving her kept system and the wire. -/
def liftAliceEnvironment (f : ga ↪ ga')
    (A : ReferenceIsometry (Prod ca (Prod a ap)) (Prod (Prod a ga) q)) :
    ReferenceIsometry (Prod ca (Prod a ap)) (Prod (Prod a ga') q) :=
  embedOutput (((Function.Embedding.refl a).prodMap f).prodMap (Function.Embedding.refl q)) A

/-- Lift only Bob's local environment, preserving the transferred system. -/
def liftBobEnvironment (g : gb ↪ gb')
    (B : ReferenceIsometry (Prod cb q) (Prod ap gb)) :
    ReferenceIsometry (Prod cb q) (Prod ap gb') :=
  embedOutput ((Function.Embedding.refl ap).prodMap g) B

/-- The two lifted branch operations preserve the exact pure error against the lifted tag. -/
theorem liftEnvironment_purifiedDistance (f : ga ↪ ga') (g : gb ↪ gb')
    (A : ReferenceIsometry (Prod ca (Prod a ap)) (Prod (Prod a ga) q))
    (B : ReferenceIsometry (Prod cb q) (Prod ap gb))
    (χ : PureVector (Prod ca cb)) (ψ : PureVector (Prod (Prod a ap) r)) (x : ga) (y : gb) :
    (branchCoreOutput (liftAliceEnvironment f A) (liftBobEnvironment g B) χ ψ).state.toSubnormalized.purifiedDistance
        (taggedBranchTarget (f x) (g y) ψ).state.toSubnormalized =
      (branchCoreOutput A B χ ψ).state.toSubnormalized.purifiedDistance
        (taggedBranchTarget x y ψ).state.toSubnormalized := by
  simp only [PureVector.toSub_purifiedDistance_eq, PureVector.overlapSq_eq_normSq,
    overlap_taggedBranchTarget]
  suffices h : ∀ (i : a) (j : ap) (l : r),
      (branchCoreOutput (liftAliceEnvironment f A) (liftBobEnvironment g B) χ ψ).amp
        (((i, f x), (j, g y)), l) = (branchCoreOutput A B χ ψ).amp (((i, x), (j, y)), l) by
    simp only [h]
  intro i j l
  exact branchCoreOutput_embedOutput_amp ((Function.Embedding.refl a).prodMap f)
    ((Function.Embedding.refl ap).prodMap g) A B χ ψ (i, x) (j, y) l

set_option synthInstance.maxSize 512 in
/-- A single pair of environment spaces and a single vacuum vector suffice for the
entire family, even when the original spaces and designated indices depend on the branch. -/
theorem commonEnvironment_purifiedDistance
    {ι : Type l} [Fintype ι] [DecidableEq ι]
    (GA : ι → Type p) (GB : ι → Type s)
    [∀ i, Fintype (GA i)] [∀ i, DecidableEq (GA i)]
    [∀ i, Fintype (GB i)] [∀ i, DecidableEq (GB i)]
    (i : ι) (x : GA i) (y : GB i)
    (A : ReferenceIsometry (Prod ca (Prod a ap)) (Prod (Prod a (GA i)) q))
    (B : ReferenceIsometry (Prod cb q) (Prod ap (GB i)))
    (χ : PureVector (Prod ca cb)) (ψ : PureVector (Prod (Prod a ap) r)) :
    (branchCoreOutput (liftAliceEnvironment (environmentEmbedding GA i x) A)
      (liftBobEnvironment (environmentEmbedding GB i y) B) χ ψ).state.toSubnormalized.purifiedDistance
        (taggedBranchTarget none none ψ).state.toSubnormalized =
      (branchCoreOutput A B χ ψ).state.toSubnormalized.purifiedDistance
        (taggedBranchTarget x y ψ).state.toSubnormalized := by
  simpa only [environmentEmbedding_vacuum] using liftEnvironment_purifiedDistance
    (environmentEmbedding GA i x) (environmentEmbedding GB i y) A B χ ψ x y

/-- Bundle an extra readout tag into Alice's local environment while leaving her wire intact. -/
def regroupAliceEnvironment
    (A : ReferenceIsometry (Prod ca (Prod a ap)) (Prod (Prod (Prod a ga) ga') q)) :
    ReferenceIsometry (Prod ca (Prod a ap)) (Prod (Prod a (Prod ga ga')) q) :=
  embedOutput (((Equiv.prodAssoc a ga ga').toEmbedding).prodMap (Function.Embedding.refl q)) A

/-- Bundle the second readout tag into Bob's local environment. -/
def regroupBobEnvironment (B : ReferenceIsometry (Prod cb q) (Prod (Prod ap gb) gb')) :
    ReferenceIsometry (Prod cb q) (Prod ap (Prod gb gb')) :=
  embedOutput (Equiv.prodAssoc ap gb gb').toEmbedding B

/-- Amplitude identity after absorbing the extra local tags on both sides. -/
theorem branchCoreOutput_regroup_amp
    (A : ReferenceIsometry (Prod ca (Prod a ap)) (Prod (Prod (Prod a ga) ga') q))
    (B : ReferenceIsometry (Prod cb q) (Prod (Prod ap gb) gb'))
    (χ : PureVector (Prod ca cb)) (ψ : PureVector (Prod (Prod a ap) r))
    (i : a) (x : ga) (k : ga') (j : ap) (y : gb) (l : gb') (s : r) :
    (branchCoreOutput (regroupAliceEnvironment A) (regroupBobEnvironment B) χ ψ).amp
      (((i, (x, k)), (j, (y, l))), s) =
      (branchCoreOutput A B χ ψ).amp ((((i, x), k), ((j, y), l)), s) :=
  branchCoreOutput_embedOutput_amp (Equiv.prodAssoc a ga ga').toEmbedding
    (Equiv.prodAssoc ap gb gb').toEmbedding A B χ ψ ((i, x), k) ((j, y), l) s

/-- The overlap sees only the tagged coordinates. Thus agreement on those coordinates
suffices to compare the readout circuit with its original untagged output. -/
theorem regroup_purifiedDistance
    (A : ReferenceIsometry (Prod ca (Prod a ap)) (Prod (Prod (Prod a ga) ga') q))
    (B : ReferenceIsometry (Prod cb q) (Prod (Prod ap gb) gb'))
    (χ : PureVector (Prod ca cb)) (ψ : PureVector (Prod (Prod a ap) r))
    (X : PureVector (Prod (Prod (Prod a ga) (Prod ap gb)) r))
    (x : ga) (k : ga') (y : gb) (l : gb')
    (h : ∀ i j s, (branchCoreOutput A B χ ψ).amp ((((i, x), k), ((j, y), l)), s) =
      X.amp (((i, x), (j, y)), s)) :
    (branchCoreOutput (regroupAliceEnvironment A)
      (regroupBobEnvironment B) χ ψ).state.toSubnormalized.purifiedDistance
        (taggedBranchTarget (x, k) (y, l) ψ).state.toSubnormalized =
      X.state.toSubnormalized.purifiedDistance (taggedBranchTarget x y ψ).state.toSubnormalized := by
  simp only [PureVector.toSub_purifiedDistance_eq, PureVector.overlapSq_eq_normSq,
    overlap_taggedBranchTarget, branchCoreOutput_regroup_amp, h]

end LocalLift

end

end QIT.SplittingReversal
