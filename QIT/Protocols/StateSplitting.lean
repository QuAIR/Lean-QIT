/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.Core
public import QIT.Protocols.StateSplitting.MaximallyEntangled
public import QIT.Protocols.StateSplitting.Converse
public import QIT.Protocols.StateSplitting.SpectralBinning
public import QIT.Protocols.StateSplitting.QuaternaryBinning
public import QIT.Protocols.StateSplitting.ExtractedReadout
public import QIT.Protocols.StateSplitting.Direct
public import QIT.Protocols.StateSplitting.Achievability
public import QIT.Protocols.Embezzling
public import QIT.Channels.Diamond
public import QIT.States.Subnormalized
public import QIT.Information.Entropy.Entropy

/-!
# Quantum state splitting circuits

The circuit shape of quantum state splitting with an embezzling state: local
operations at Alice's and Bob's sides, a quantum transmission wire counted in
qubits, and a shared embezzling resource, applied to a subnormalized pure
source with an explicit reference.  The output error is the computed purified
distance between the realized output and the target
[BertaChristandlRenner2009Qrst, QRST_v18.tex:392-411].

The protocol structure and its basic computed quantities live in
`QIT.Protocols.StateSplitting.Core`.  The one-shot splitting protocol with
maximally entangled states is in
`QIT.Protocols.StateSplitting.MaximallyEntangled`; the coherent dyadic
spectral bins, charged support truncation, and computed communication-cost
bounds are in `QIT.Protocols.StateSplitting.SpectralBinning`; the radix-4
spectral bins, their entropy spread two, and the two-radius truncation transfer
are in `QIT.Protocols.StateSplitting.QuaternaryBinning`. The explicit reversed merging
circuit and its readout are in `QIT.Protocols.StateSplitting.ExtractedReadout`.
`QIT.Protocols.StateSplitting.Smoothing` transfers a family of actual circuits to a
padded source. `QIT.Protocols.StateSplitting.Transport` removes the padding.
`QIT.Protocols.StateSplitting.Direct` transfers the normalized guarantee to
arbitrary positive source weight, preserving the resource accuracy.
`QIT.Protocols.StateSplitting.Boundary` covers zero weight and dimension one.
`QIT.Protocols.StateSplitting.SpectralEnsemble` constructs the normalized circuit
in every nontrivial dimension. `QIT.Protocols.StateSplitting.Achievability`
gives the fixed-reference and unrestricted smoothing bounds.
The one-shot converse in the `R : A'` target-marginal orientation is in
`QIT.Protocols.StateSplitting.Converse`.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w x y z m n o p

noncomputable section

end

end QIT
