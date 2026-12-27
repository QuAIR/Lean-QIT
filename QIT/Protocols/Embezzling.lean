/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.Embezzling.Basic
public import QIT.Protocols.Embezzling.Controlled

/-!
# Embezzling resources

A shared bipartite resource state from which the two parties can locally
extract one ebit without communication, perturbing the resource only within a
purified-distance accuracy.  The extracted register is pinned to Schmidt rank
two, the ebit convention of the source definition
[BertaChristandlRenner2009Qrst, QRST_v18.tex:349-386].  The embezzling-resource structure itself carries no
existence field; the cyclic-shift family below provides the explicit
finite existence theorem.
-/
