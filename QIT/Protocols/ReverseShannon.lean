/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.Basic
public import QIT.Protocols.ReverseShannon.DiamondAncilla
public import QIT.Protocols.ReverseShannon.Symmetrization
public import QIT.Protocols.ReverseShannon.Pullback
public import QIT.Protocols.ReverseShannon.ConverseGadget
public import QIT.Protocols.ReverseShannon.Converse
public import QIT.Protocols.ReverseShannon.Teleportation
public import QIT.Protocols.ReverseShannon.FiniteBlock
public import QIT.Protocols.ReverseShannon.Direct
public import QIT.Protocols.ReverseShannon.Simulation.DiagonalError

/-!
# Reverse Shannon simulation

One-way channel simulation, post-selection, teleportation and the asymptotic
direct and converse theorems. `QIT.ReverseShannonCapacity.capacity` identifies
the attained classical simulation cost with entanglement-assisted capacity and
optimized mutual information. `QIT.ReverseShannonRate.finiteBlock` gives an
input-independent simulator with an explicit full-diamond error budget.
-/
