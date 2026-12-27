/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Simulation.ForwardCircuit
public import QIT.Protocols.ReverseShannon.Simulation.SeedResource
public import QIT.Protocols.LOCC.ReferenceLift

/-!
# Reverse Shannon simulation — Augmented Resource
-/

@[expose] public section

open QIT
open scoped ComplexOrder MatrixOrder BigOperators

noncomputable section

universe u v w x y z s t m n o p u₁ u₂

namespace QIT.ReverseShannonSimulation

open TeleportationSimulation

section AugmentedResource

variable {ea : Type t} {eb : Type m} {pa : Type o} {pb : Type p}
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable {q : Type x} [Fintype q] [DecidableEq q] [Nonempty q]

/-- Adjoin the maximally entangled pair needed for teleportation, using the same
construction as for an arbitrary coherent permutation seed. -/
def idealAugmentedResource (R : EmbezzlingResource ea eb pa pb) (q : Type x)
    [Fintype q] [DecidableEq q] [Nonempty q] :
    EmbezzlingResource (Prod ea q) (Prod eb q) pa pb :=
  ReverseShannonPermutation.seedAugmentedResource R
    (PureVector.maximallyEntangled (Equiv.refl q))

@[simp] theorem idealAugmentedResource_state (R : EmbezzlingResource ea eb pa pb) :
    (idealAugmentedResource R q).state =
      (R.state.prod (PureVector.maximallyEntangled (Equiv.refl q))).reindex
        (embezzlingTargetEquiv ea eb q q) := rfl

@[simp] theorem idealAugmentedResource_accuracy (R : EmbezzlingResource ea eb pa pb) :
    (idealAugmentedResource R q).accuracy = R.accuracy := rfl

end AugmentedResource
end QIT.ReverseShannonSimulation
