module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudemir Fidelis, Plamen Koshlukov,
   "Z-graded identities of the Lie algebras U_1 in characteristic 2", arXiv:2112.15048,
   https://arxiv.org/abs/2112.15048, DOI: https://doi.org/10.1017/s0305004122000123. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2112_15048.IdentitiesU1
public import Papers.arxiv_2112_15048.Independence
public import Papers.arxiv_2112_15048.FiniteFieldCounterexample
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Minimal Bases of $\mathbb{Z}$-Graded Identities for $U_1$ and $W_1$

This module combines the Section 3 basis theorems (`IdentitiesU1`) and Section 4 independence
theorems (`Independence`) to obtain the minimal basis characterizations for the $\mathbb{Z}$-graded
Lie algebras $U_1 = \mathrm{Der}(K[t, t^{-1}])$ and $W_1 = \mathrm{Der}(K[t])$ over infinite fields
of characteristic $2$, together with concrete intended-domain inhabitation checks over the
infinite characteristic-$2$ field `AlgebraicClosure (ZMod 2)`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2112_15048`:

* `isMinimalBasisOfTZIdeal_u1MinimalBasisSet_laurentWitt`: over any infinite field `K` of
  characteristic `2`, `u1MinimalBasisSet K = {[x_1^a, x_2^b] | a ≤ b ∧ a ≡ b [ZMOD 2]}` is a
  minimal basis of `zGradedIdentities K (laurentWittGrade K)` (repaired Theorem
  ).
* `isMinimalBasisOfTZIdeal_w1MinimalBasisSet_polyWitt`: over any infinite field `K` of
  characteristic `2`, `w1MinimalBasisSet K` (`x_1^c` for `c ≤ -2` and `[x_1^a, x_2^b]` for
  `-1 ≤ a ≤ b`, `a ≡ b [ZMOD 2]`, `(a, b) ≠ (-1, -1)`) is a minimal basis of
  `zGradedIdentities K (polyWittGrade K)` (repaired Section 4 minimal basis theorem for $W_1$).
* `algClosureZMod2_isMinimalBasis_u1`, `algClosureZMod2_isMinimalBasis_w1`,
  `algClosureZMod2_not_finite_basis_u1`, `algClosureZMod2_not_finite_basis_w1`: concrete
  non-vacuity witnesses over `AlgebraicClosure (ZMod 2)` confirming that the hypothesis bundle
  `[Field K] [CharP K 2] [Infinite K]` is inhabited on an authentic infinite characteristic-$2$
  field.

## Source correspondence

In Section 4 (`Independence of graded identities`) of `arXiv:2112.15048`:

* Lines 271–277 (Theorem ):
  `isMinimalBasisOfTZIdeal_u1MinimalBasisSet_laurentWitt` (requires `[Infinite K]`; finite-field
  counterexample in `FiniteFieldCounterexample.lean`).
* Lines 292–295 (minimal basis theorem for $W_1$):
  `isMinimalBasisOfTZIdeal_w1MinimalBasisSet_polyWitt` (requires `[Infinite K]` and the repaired
  range `-1 ≤ a ≤ b` with `(a, b) ≠ (-1, -1)`; counterexamples in `Independence.lean` and
  `FiniteFieldCounterexample.lean`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_15048

/-- Repaired Theorem  (Section 4, lines 271–277): over any infinite field
`K` of characteristic `2`, the graded identities `[x_1^a, x_2^b]` with `a ≤ b` and
`a ≡ b [ZMOD 2]` form a minimal basis for the $\mathbb{Z}$-graded identities of `LaurentWitt K`.
-/
theorem isMinimalBasisOfTZIdeal_u1MinimalBasisSet_laurentWitt {K : Type*} [Field K] [CharP K 2]
    [Infinite K] :
    IsMinimalBasisOfTZIdeal K (u1MinimalBasisSet K)
      (zGradedIdentities K (laurentWittGrade K)) := by
  refine isMinimalBasisOfTZIdeal_iff.mpr ⟨?_, isIndependentZGradedSet_u1MinimalBasisSet⟩
  rw [isBasisOfTZIdeal_iff, tzIdealClosure_u1MinimalBasisSet,
    u1Ideal_eq_zGradedIdentities_laurentWitt]

/-- Repaired Section 4 minimal basis theorem for $W_1$ (lines 292–295): over any infinite field `K`
of characteristic `2`, the graded identities `x_1^c` (`c ≤ -2`) together with `[x_1^a, x_2^b]`
(`-1 ≤ a ≤ b`, `a ≡ b [ZMOD 2]`, `(a, b) ≠ (-1, -1)`) form a minimal basis for the
$\mathbb{Z}$-graded identities of `PolyWitt K`. -/
theorem isMinimalBasisOfTZIdeal_w1MinimalBasisSet_polyWitt {K : Type*} [Field K] [CharP K 2]
    [Infinite K] :
    IsMinimalBasisOfTZIdeal K (w1MinimalBasisSet K)
      (zGradedIdentities K (polyWittGrade K)) := by
  refine isMinimalBasisOfTZIdeal_iff.mpr ⟨?_, isIndependentZGradedSet_w1MinimalBasisSet⟩
  rw [isBasisOfTZIdeal_iff, tzIdealClosure_w1MinimalBasisSet,
    w1Ideal_eq_zGradedIdentities_polyWitt]

/-! ### Non-vacuity witnesses over `AlgebraicClosure (ZMod 2)` -/

section NonVacuityWitnesses

private lemma charP_algClosure_zmod2 : CharP (AlgebraicClosure (ZMod 2)) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective 2

/-- Concrete intended-domain witness: over `AlgebraicClosure (ZMod 2)`, `u1MinimalBasisSet` is a
minimal basis for the $\mathbb{Z}$-graded identities of
`LaurentWitt (AlgebraicClosure (ZMod 2))`. -/
theorem algClosureZMod2_isMinimalBasis_u1 :
    IsMinimalBasisOfTZIdeal (AlgebraicClosure (ZMod 2))
      (u1MinimalBasisSet (AlgebraicClosure (ZMod 2)))
      (zGradedIdentities (AlgebraicClosure (ZMod 2))
        (laurentWittGrade (AlgebraicClosure (ZMod 2)))) := by
  have : CharP (AlgebraicClosure (ZMod 2)) 2 := charP_algClosure_zmod2
  exact isMinimalBasisOfTZIdeal_u1MinimalBasisSet_laurentWitt

/-- Concrete intended-domain witness: over `AlgebraicClosure (ZMod 2)`, `w1MinimalBasisSet` is a
minimal basis for the $\mathbb{Z}$-graded identities of `PolyWitt (AlgebraicClosure (ZMod 2))`. -/
theorem algClosureZMod2_isMinimalBasis_w1 :
    IsMinimalBasisOfTZIdeal (AlgebraicClosure (ZMod 2))
      (w1MinimalBasisSet (AlgebraicClosure (ZMod 2)))
      (zGradedIdentities (AlgebraicClosure (ZMod 2))
        (polyWittGrade (AlgebraicClosure (ZMod 2)))) := by
  have : CharP (AlgebraicClosure (ZMod 2)) 2 := charP_algClosure_zmod2
  exact isMinimalBasisOfTZIdeal_w1MinimalBasisSet_polyWitt

/-- Concrete intended-domain witness: over `AlgebraicClosure (ZMod 2)`, the $\mathbb{Z}$-graded
identities of `LaurentWitt (AlgebraicClosure (ZMod 2))` admit no finite basis. -/
theorem algClosureZMod2_not_finite_basis_u1
    {F : Set (FreeZGradedLie (AlgebraicClosure (ZMod 2)))}
    (hF : IsBasisOfTZIdeal (AlgebraicClosure (ZMod 2)) F
      (zGradedIdentities (AlgebraicClosure (ZMod 2))
        (laurentWittGrade (AlgebraicClosure (ZMod 2))))) :
    ¬ F.Finite := by
  have : CharP (AlgebraicClosure (ZMod 2)) 2 := charP_algClosure_zmod2
  exact not_finite_basis_zGradedIdentities_laurentWitt hF

/-- Concrete intended-domain witness: over `AlgebraicClosure (ZMod 2)`, the $\mathbb{Z}$-graded
identities of `PolyWitt (AlgebraicClosure (ZMod 2))` admit no finite basis. -/
theorem algClosureZMod2_not_finite_basis_w1
    {F : Set (FreeZGradedLie (AlgebraicClosure (ZMod 2)))}
    (hF : IsBasisOfTZIdeal (AlgebraicClosure (ZMod 2)) F
      (zGradedIdentities (AlgebraicClosure (ZMod 2))
        (polyWittGrade (AlgebraicClosure (ZMod 2))))) :
    ¬ F.Finite := by
  have : CharP (AlgebraicClosure (ZMod 2)) 2 := charP_algClosure_zmod2
  exact not_finite_basis_zGradedIdentities_polyWitt hF

end NonVacuityWitnesses

end Papers.arxiv_2112_15048
