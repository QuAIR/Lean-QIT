/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Symmetry.DeFinetti.ProfilesMixtures
public import QIT.Symmetry.DeFinetti.Domination
public import QIT.Symmetry.DeFinetti.Twirling
public import QIT.Symmetry.DeFinetti.RennerProjectors
public import QIT.Symmetry.DeFinetti.RennerBarycenter
public import QIT.Symmetry.DeFinetti.RennerRepresentation
public import QIT.Symmetry.DeFinetti.Postselection
public import QIT.Symmetry.DeFinetti.FiniteReference

/-!
# Quantum de Finetti representation

Permutation-invariant states are approximated by mixtures of i.i.d. states
(renner-2007-symmetry-independence, sub.tex:618 thm:main;
christandl-koenig-renner-2008-postselection, .tex:291 thm:main).

The Renner modules include the finite supported-subnormalized representation,
its explicit exponential trace-norm estimate, and the rank-at-most-one companion.
The separate CKR post-selection route is also exposed here; the Renner
representation module itself does not import it.

The finite reference module exposes the polynomial-size CKR reference package
(berta-christandl-renner-2009-qrst, QRST_v18.tex:1426-1448 mario): the CKR
reference state is an exact convex combination of polynomially many pure
product states, its purified form has a polynomially sized purifying register,
and the post-selection bound is available with the polynomial factor.
-/
