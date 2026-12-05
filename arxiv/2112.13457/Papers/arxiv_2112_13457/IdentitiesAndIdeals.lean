module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaisar Tulenbaev, Ualbai Umirbaev, Viktor
   Zhelyabin, "On the Lie-solvability of Novikov algebras", arXiv:2112.13457,
   https://arxiv.org/abs/2112.13457, DOI: https://doi.org/10.1142/s0219498823501177. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.Novikov
public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.TwoDimAlgebra.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Identities, Ideals, and Nilpotency Series for Novikov Algebras

This module formalizes Section 2 of Tulenbaev, Umirbaev, and Zhelyabin,
*"On the Lie-solvability of Novikov algebras"* (`arXiv:2112.13457`), under standard Lean axioms:

1. **Core Novikov and non-associative identities**: cyclic Jacobi, commutator-product, and
   product-commutator identities (`jacobi_comm`, `comm_mul_cyclic`, `mul_comm_cyclic`),
   associator-commutator identities (`mul_comm_eq_associator_sub`,
   `associator_eq_comm_mul_sub`), left and middle associator multiplication rules
   (`associator_mul_left`, `associator_mul_mid`), the Teichmüller identity
   (`teichmuller_identity`), and the right associator expansion (`associator_mul_right`).
2. **Ideals and the associator ideal**: preservation of right and two-sided ideals under
   product submodules (`mulSubmodule_isRightIdeal`, `mulSubmodule_isTwoSidedIdeal`), the
   associator submodule `associatorSubmodule`, the theorem that `(N, N, N)` is a two-sided
   ideal (`isTwoSidedIdealSubmodule_associatorSubmodule`), and the non-unital subalgebra
   `associatorSubalgebra`.
3. **Characteristic `≠ 2` bracket formulas**: integral `2 • -` identities
   (`two_nsmul_associator_eq`, `two_nsmul_comm_mul_eq`, `two_nsmul_mul_comm_eq`) over arbitrary
   left Novikov rings, together with their `(2 : K)⁻¹ • -` forms over fields of characteristic
   distinct from `2` (`associator_eq_half_sub_comm`, `comm_mul_eq_half_add_comm`,
   `mul_comm_eq_jacobi_add_half`).
4. **Commutator submodules and subalgebras**: `commSubmodule` with monotonicity and order
   characterization, closure under right and two-sided ideals when `(2 : K) ≠ 0`
   (`commSubmodule_isRightIdeal`, `commSubmodule_isTwoSidedIdeal`,
   `commSubmodule_top_isTwoSidedIdeal`), and the non-unital commutator subalgebra `commSubalgebra`.
5. **Zelmanov's two-dimensional Novikov algebra**: `ZelmanovTwoDim K` with product
   `(x₁, x₂) * (y₁, y₂) = (0, x₁ * y₂)`, instantiating `LeftNovikovRing` and
   `LeftNovikovAlgebra K`, proving `Module.finrank K (ZelmanovTwoDim K) = 2` and
   right-nilpotency of index `3` (`zelmanovTwoDim_isRightNilpotent`), while refuting nilpotency
   (`zelmanovTwoDim_not_isNilpotent`).

## Main declarations

- `jacobi_comm`, `comm_mul_cyclic`, `mul_comm_cyclic`, `mul_comm_eq_associator_sub`,
  `nonassoc_lie_mul_left_sub`, `associator_eq_comm_mul_sub`, `associator_mul_left`,
  `associator_mul_mid`, `teichmuller_identity`, `associator_mul_right`
- `mulSubmodule_isRightIdeal`, `mulSubmodule_isTwoSidedIdeal`, `associatorSubmodule`,
  `associatorSubmodule_def`, `associator_mem_associatorSubmodule`, `associatorSubmodule_le_iff`,
  `mul_comm_mem_associatorSubmodule`, `isTwoSidedIdealSubmodule_associatorSubmodule`,
  `associatorSubalgebra`, `associatorSubalgebra_toSubmodule`, `mem_associatorSubalgebra_iff`
- `two_nsmul_associator_eq`, `two_nsmul_comm_mul_eq`, `two_nsmul_mul_comm_eq`,
  `associator_eq_half_sub_comm`, `comm_mul_eq_half_add_comm`, `mul_comm_eq_jacobi_add_half`
- `commSubmodule`, `commSubmodule_def`, `lie_mem_commSubmodule`, `commSubmodule_mono`,
  `commSubmodule_le_iff`, `commSubmodule_isRightIdeal`, `commSubmodule_isTwoSidedIdeal`,
  `commSubmodule_top_isTwoSidedIdeal`, `commSubalgebra`, `commSubalgebra_toSubmodule`,
  `mem_commSubalgebra_iff`
- `ZelmanovTwoDim`, `ZelmanovTwoDim.elemA`, `ZelmanovTwoDim.elemB`, `finrank_zelmanovTwoDim`,
  `rightPower_three_zelmanovTwoDim`, `zelmanovTwoDim_isRightNilpotent`,
  `elemB_mem_lowerPower_zelmanovTwoDim`, `zelmanovTwoDim_not_isNilpotent`

## Source correspondence

- `main.tex` (Section 2):
  -  — `jacobi_comm`
  -  — `comm_mul_cyclic`
  -  — `mul_comm_cyclic`
  -  — `mul_comm_eq_associator_sub`
  -  — `associator_eq_comm_mul_sub`
  -  — `associator_mul_left`
  -  — `associator_mul_mid`
  -  — `teichmuller_identity`
  -  — `associator_mul_right`
  -  — `isTwoSidedIdealSubmodule_associatorSubmodule`
  - , , ,  — `two_nsmul_associator_eq`,
    `two_nsmul_comm_mul_eq`, `two_nsmul_mul_comm_eq`, `associator_eq_half_sub_comm`,
    `comm_mul_eq_half_add_comm`, `mul_comm_eq_jacobi_add_half`
  -  — `commSubmodule_isRightIdeal`, `commSubmodule_isTwoSidedIdeal`,
    `commSubalgebra`
  - Example 1 — `ZelmanovTwoDim`, `finrank_zelmanovTwoDim`, `zelmanovTwoDim_isRightNilpotent`,
    `zelmanovTwoDim_not_isNilpotent`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_13457

open NonAssocAlgebra

/-! ### 1. Core Novikov and non-associative identities -/

section CoreIdentities

/-- The cyclic Jacobi identity holds for the commutator bracket in any left pre-Lie
(left-symmetric) ring. -/
theorem jacobi_comm {N : Type*} [LeftPreLieRing N] (x y z : N) :
    ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
  have h1 := LeftPreLieRing.assoc_symm x y z
  have h2 := LeftPreLieRing.assoc_symm y z x
  have h3 := LeftPreLieRing.assoc_symm z x y
  simp only [associator_apply, Ring.lie_def, sub_mul, mul_sub] at h1 h2 h3 ⊢
  grind

/-- In any left Novikov ring, right multiplication of cyclic commutators sums to zero:
`⁅x, y⁆ * z + ⁅y, z⁆ * x + ⁅z, x⁆ * y = 0`. -/
theorem comm_mul_cyclic {N : Type*} [LeftNovikovRing N] (x y z : N) :
    ⁅x, y⁆ * z + ⁅y, z⁆ * x + ⁅z, x⁆ * y = 0 := by
  have h1 := LeftNovikovRing.mul_right_comm x y z
  have h2 := LeftNovikovRing.mul_right_comm y z x
  have h3 := LeftNovikovRing.mul_right_comm z x y
  simp only [Ring.lie_def, sub_mul]
  grind

/-- In any left Novikov ring, left multiplication by cyclic commutators sums to zero:
`x * ⁅y, z⁆ + y * ⁅z, x⁆ + z * ⁅x, y⁆ = 0`. -/
theorem mul_comm_cyclic {N : Type*} [LeftNovikovRing N] (x y z : N) :
    x * ⁅y, z⁆ + y * ⁅z, x⁆ + z * ⁅x, y⁆ = 0 := by
  have h3 := jacobi_comm x y z
  have h4 := comm_mul_cyclic x y z
  simp only [Ring.lie_def] at h3 h4 ⊢
  grind

/-- In any left Novikov ring, left multiplication by a commutator is the difference of swapped
associators: `x * ⁅y, z⁆ = associator x z y - associator x y z`. -/
theorem mul_comm_eq_associator_sub {N : Type*} [LeftNovikovRing N] (x y z : N) :
    x * ⁅y, z⁆ = associator x z y - associator x y z :=
  (LeftNovikovRing.associator_swap_right_sub x y z).symm

/-- In any non-unital non-associative ring,
`⁅x * y, z⁆ - x * ⁅y, z⁆ - ⁅x, z⁆ * y = associator x y z - associator x z y + associator z x y`. -/
theorem nonassoc_lie_mul_left_sub {R : Type*} [NonUnitalNonAssocRing R] (x y z : R) :
    ⁅x * y, z⁆ - x * ⁅y, z⁆ - ⁅x, z⁆ * y =
      associator x y z - associator x z y + associator z x y := by
  simp only [Ring.lie_def, associator_apply, mul_sub, sub_mul]
  abel

/-- In any left Novikov ring, `associator z x y = ⁅x * y, z⁆ - ⁅x, z⁆ * y`. -/
theorem associator_eq_comm_mul_sub {N : Type*} [LeftNovikovRing N] (x y z : N) :
    associator z x y = ⁅x * y, z⁆ - ⁅x, z⁆ * y := by
  have h1 := nonassoc_lie_mul_left_sub x y z
  have h2 := mul_comm_eq_associator_sub x y z
  grind

/-- In any left Novikov ring, `associator (x * y) z t = associator x z t * y`. -/
theorem associator_mul_left {N : Type*} [LeftNovikovRing N] (x y z t : N) :
    associator (x * y) z t = associator x z t * y := by
  have h1 := LeftNovikovRing.mul_right_comm x y z
  have h2 := LeftNovikovRing.mul_right_comm (x * z) y t
  have h3 := LeftNovikovRing.mul_right_comm x y (z * t)
  simp only [associator_apply, sub_mul]
  grind

/-- In any left Novikov ring, `associator x (y * z) t = associator x y t * z`. -/
theorem associator_mul_mid {N : Type*} [LeftNovikovRing N] (x y z t : N) :
    associator x (y * z) t = associator x y t * z := by
  calc
    associator x (y * z) t = associator (y * z) x t := LeftPreLieRing.assoc_symm x (y * z) t
    _ = associator y x t * z := associator_mul_left y z x t
    _ = associator x y t * z := by rw [LeftPreLieRing.assoc_symm y x t]

/-- The Teichmüller associator identity holds in any non-unital non-associative ring. -/
theorem teichmuller_identity {R : Type*} [NonUnitalNonAssocRing R] (x y z t : R) :
    associator x y (z * t) =
      associator x (y * z) t - associator (x * y) z t +
        x * associator y z t + associator x y z * t := by
  simp only [associator_apply, mul_sub, sub_mul]
  abel

/-- In any left Novikov ring, the associator expands in its third argument as
`associator x y (z * t) =
  associator x y t * z - associator x z t * y + x * associator y z t + associator x y z * t`. -/
theorem associator_mul_right {N : Type*} [LeftNovikovRing N] (x y z t : N) :
    associator x y (z * t) =
      associator x y t * z - associator x z t * y +
        x * associator y z t + associator x y z * t := by
  rw [teichmuller_identity, associator_mul_mid, associator_mul_left]

end CoreIdentities

/-! ### 2. Ideals and the associator ideal -/

section IdealsAndAssociator

/-- In a left Novikov algebra, the product `I * J` of a right ideal `I` with any submodule `J`
is again a right ideal. -/
theorem mulSubmodule_isRightIdeal {K N : Type*} [CommRing K] [LeftNovikovRing N]
    [LeftNovikovAlgebra K N] {I J : Submodule K N} (hI : IsRightIdealSubmodule K I) :
    IsRightIdealSubmodule K (mulSubmodule K I J) := by
  intro z hz a
  induction hz using Submodule.span_induction with
  | mem w hw =>
      rcases hw with ⟨x, hx, y, hy, rfl⟩
      rw [LeftNovikovRing.mul_right_comm]
      exact mul_mem_mulSubmodule (hI x hx a) hy
  | zero => rw [zero_mul]; exact (mulSubmodule K I J).zero_mem
  | add u v _ _ hu hv => rw [add_mul]; exact (mulSubmodule K I J).add_mem hu hv
  | smul c u _ hu => rw [smul_mul_assoc]; exact (mulSubmodule K I J).smul_mem c hu

/-- In a left Novikov algebra, the product `I * J` of two two-sided ideals `I` and `J` is a
two-sided ideal. -/
theorem mulSubmodule_isTwoSidedIdeal {K N : Type*} [CommRing K] [LeftNovikovRing N]
    [LeftNovikovAlgebra K N] {I J : Submodule K N}
    (hI : IsTwoSidedIdealSubmodule K I) (hJ : IsTwoSidedIdealSubmodule K J) :
    IsTwoSidedIdealSubmodule K (mulSubmodule K I J) := by
  refine ⟨?_, mulSubmodule_isRightIdeal hI.2⟩
  intro a z hz
  induction hz using Submodule.span_induction with
  | mem w hw =>
      rcases hw with ⟨x, hx, y, hy, rfl⟩
      have hassoc : associator a x y = associator x a y := LeftPreLieRing.assoc_symm a x y
      simp only [associator_apply] at hassoc
      have hdecomp : a * (x * y) = (a * x) * y - (x * a) * y + x * (a * y) := by grind
      rw [hdecomp]
      exact (mulSubmodule K I J).add_mem
        ((mulSubmodule K I J).sub_mem
          (mul_mem_mulSubmodule (hI.1 a x hx) hy)
          (mul_mem_mulSubmodule (hI.2 x hx a) hy))
        (mul_mem_mulSubmodule hx (hJ.1 a y hy))
  | zero => rw [mul_zero]; exact (mulSubmodule K I J).zero_mem
  | add u v _ _ hu hv => rw [mul_add]; exact (mulSubmodule K I J).add_mem hu hv
  | smul c u _ hu => rw [mul_smul_comm]; exact (mulSubmodule K I J).smul_mem c hu

/-- The associator submodule `(N, N, N)` spanned by all associators `associator a b c`. -/
def associatorSubmodule (K N : Type*) [CommRing K] [NonUnitalNonAssocRing N] [Module K N] :
    Submodule K N :=
  Submodule.span K {z : N | ∃ a b c : N, z = associator a b c}

/-- Definitional unfolding of `associatorSubmodule`. -/
theorem associatorSubmodule_def (K N : Type*) [CommRing K] [NonUnitalNonAssocRing N] [Module K N] :
    associatorSubmodule K N = Submodule.span K {z : N | ∃ a b c : N, z = associator a b c} := by
  rfl

/-- Every associator `associator a b c` belongs to `associatorSubmodule K N`. -/
theorem associator_mem_associatorSubmodule (K : Type*) {N : Type*} [CommRing K]
    [NonUnitalNonAssocRing N] [Module K N] (a b c : N) :
    associator a b c ∈ associatorSubmodule K N :=
  Submodule.subset_span ⟨a, b, c, rfl⟩

/-- Order characterization `associatorSubmodule K N ≤ L ↔ ∀ a b c : N, associator a b c ∈ L`. -/
theorem associatorSubmodule_le_iff {K N : Type*} [CommRing K] [NonUnitalNonAssocRing N]
    [Module K N] {L : Submodule K N} :
    associatorSubmodule K N ≤ L ↔ ∀ a b c : N, associator a b c ∈ L := by
  rw [associatorSubmodule_def, Submodule.span_le]
  exact ⟨fun h a b c ↦ h ⟨a, b, c, rfl⟩, fun h _ ⟨a, b, c, hz⟩ ↦ hz ▸ h a b c⟩

/-- In any left Novikov algebra `N`, `x * ⁅y, z⁆` belongs to the associator submodule
`associatorSubmodule K N`. -/
theorem mul_comm_mem_associatorSubmodule (K : Type*) {N : Type*} [CommRing K]
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (x y z : N) :
    x * ⁅y, z⁆ ∈ associatorSubmodule K N := by
  rw [mul_comm_eq_associator_sub]
  exact (associatorSubmodule K N).sub_mem
    (associator_mem_associatorSubmodule K x z y)
    (associator_mem_associatorSubmodule K x y z)

/-- In any left Novikov algebra `N`, the associator submodule `(N, N, N)` is a two-sided
ideal. -/
theorem isTwoSidedIdealSubmodule_associatorSubmodule (K N : Type*) [CommRing K]
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] :
    IsTwoSidedIdealSubmodule K (associatorSubmodule K N) := by
  have hright : IsRightIdealSubmodule K (associatorSubmodule K N) := by
    intro z hz t
    induction hz using Submodule.span_induction with
    | mem w hw =>
        rcases hw with ⟨a, b, c, rfl⟩
        rw [← associator_mul_left]
        exact associator_mem_associatorSubmodule K (a * t) b c
    | zero => rw [zero_mul]; exact (associatorSubmodule K N).zero_mem
    | add u v _ _ hu hv => rw [add_mul]; exact (associatorSubmodule K N).add_mem hu hv
    | smul c u _ hu => rw [smul_mul_assoc]; exact (associatorSubmodule K N).smul_mem c hu
  refine ⟨?_, hright⟩
  intro x w hw
  induction hw using Submodule.span_induction with
  | mem u hu =>
      rcases hu with ⟨y, z, t, rfl⟩
      have hteich := teichmuller_identity x y z t
      have hdecomp : x * associator y z t =
          associator x y (z * t) - associator x (y * z) t +
            associator (x * y) z t - associator x y z * t := by grind
      rw [hdecomp]
      exact (associatorSubmodule K N).sub_mem
        ((associatorSubmodule K N).add_mem
          ((associatorSubmodule K N).sub_mem
            (associator_mem_associatorSubmodule K x y (z * t))
            (associator_mem_associatorSubmodule K x (y * z) t))
          (associator_mem_associatorSubmodule K (x * y) z t))
        (hright (associator x y z) (associator_mem_associatorSubmodule K x y z) t)
  | zero => rw [mul_zero]; exact (associatorSubmodule K N).zero_mem
  | add u v _ _ hu hv => rw [mul_add]; exact (associatorSubmodule K N).add_mem hu hv
  | smul c u _ hu => rw [mul_smul_comm]; exact (associatorSubmodule K N).smul_mem c hu

/-- The associator ideal `(N, N, N)` as a non-unital subalgebra of `N`. -/
def associatorSubalgebra (K N : Type*) [CommRing K] [LeftNovikovRing N]
    [LeftNovikovAlgebra K N] : NonUnitalSubalgebra K N :=
  (associatorSubmodule K N).toNonUnitalSubalgebra fun {x y} hx _ ↦
    (isTwoSidedIdealSubmodule_associatorSubmodule K N).2 x hx y

/-- The underlying submodule of `associatorSubalgebra K N` is `associatorSubmodule K N`. -/
theorem associatorSubalgebra_toSubmodule (K N : Type*) [CommRing K] [LeftNovikovRing N]
    [LeftNovikovAlgebra K N] :
    (associatorSubalgebra K N).toSubmodule = associatorSubmodule K N := by
  rfl

/-- Membership in `associatorSubalgebra K N` coincides with membership in
`associatorSubmodule K N`. -/
@[simp, grind =]
theorem mem_associatorSubalgebra_iff {K N : Type*} [CommRing K] [LeftNovikovRing N]
    [LeftNovikovAlgebra K N] (x : N) :
    x ∈ associatorSubalgebra K N ↔ x ∈ associatorSubmodule K N :=
  Iff.rfl

end IdealsAndAssociator

/-! ### 3. Characteristic ≠ 2 identities -/

section CharNeTwoIdentities

private theorem associator_eq_comm_mul_sub_comm_right {N : Type*} [LeftNovikovRing N]
    (a b x : N) :
    associator a b x = ⁅a, b⁆ * x - ⁅a, b * x⁆ := by
  have hrc := LeftNovikovRing.mul_right_comm b x a
  simp only [associator_apply, Ring.lie_def, sub_mul]
  grind

/-- Integral characteristic-free form of the associator commutator formula in a left Novikov ring:
`2 • associator a b x = ⁅a * x, b⁆ - ⁅a, b * x⁆`. -/
theorem two_nsmul_associator_eq {N : Type*} [LeftNovikovRing N] (a b x : N) :
    2 • associator a b x = ⁅a * x, b⁆ - ⁅a, b * x⁆ := by
  have hab := associator_eq_comm_mul_sub_comm_right a b x
  have hba := associator_eq_comm_mul_sub_comm_right b a x
  have hsym := LeftPreLieRing.assoc_symm a b x
  have hskew1 : ⁅b, a⁆ = -⁅a, b⁆ := neg_eq_iff_eq_neg.mp (lie_skew a b)
  have hskew2 : ⁅b, a * x⁆ = -⁅a * x, b⁆ := neg_eq_iff_eq_neg.mp (lie_skew (a * x) b)
  have hneg : (-⁅a, b⁆) * x = -(⁅a, b⁆ * x) := neg_mul ⁅a, b⁆ x
  rw [two_nsmul]
  grind

/-- Integral characteristic-free form of right multiplication on a commutator in a left Novikov
ring: `2 • (⁅a, b⁆ * x) = ⁅a * x, b⁆ + ⁅a, b * x⁆`. -/
theorem two_nsmul_comm_mul_eq {N : Type*} [LeftNovikovRing N] (a b x : N) :
    2 • (⁅a, b⁆ * x) = ⁅a * x, b⁆ + ⁅a, b * x⁆ := by
  have hab := associator_eq_comm_mul_sub_comm_right a b x
  have hba := associator_eq_comm_mul_sub_comm_right b a x
  have hsym := LeftPreLieRing.assoc_symm a b x
  have hskew1 : ⁅b, a⁆ = -⁅a, b⁆ := neg_eq_iff_eq_neg.mp (lie_skew a b)
  have hskew2 : ⁅b, a * x⁆ = -⁅a * x, b⁆ := neg_eq_iff_eq_neg.mp (lie_skew (a * x) b)
  have hneg : (-⁅a, b⁆) * x = -(⁅a, b⁆ * x) := neg_mul ⁅a, b⁆ x
  rw [two_nsmul]
  grind

/-- Integral characteristic-free form of left multiplication on a commutator in a left Novikov
ring. -/
theorem two_nsmul_mul_comm_eq {N : Type*} [LeftNovikovRing N] (a b x : N) :
    2 • (x * ⁅a, b⁆) = 2 • (⁅⁅x, a⁆, b⁆ + ⁅a, ⁅x, b⁆⁆) + (⁅a * x, b⁆ + ⁅a, b * x⁆) := by
  have hlie : x * ⁅a, b⁆ = ⁅x, ⁅a, b⁆⁆ + ⁅a, b⁆ * x := by simp only [Ring.lie_def]; abel
  calc
    2 • (x * ⁅a, b⁆) = 2 • ⁅x, ⁅a, b⁆⁆ + 2 • (⁅a, b⁆ * x) := by rw [hlie, nsmul_add]
    _ = 2 • (⁅⁅x, a⁆, b⁆ + ⁅a, ⁅x, b⁆⁆) + (⁅a * x, b⁆ + ⁅a, b * x⁆) := by
        rw [lie_lie x a b, sub_add_cancel, two_nsmul_comm_mul_eq]

/-- Over a field of characteristic `≠ 2`, any associator in a left Novikov algebra equals
`(2 : K)⁻¹ • (⁅a * x, b⁆ - ⁅a, b * x⁆)`. -/
theorem associator_eq_half_sub_comm {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (a b x : N) :
    associator a b x = (2 : K)⁻¹ • (⁅a * x, b⁆ - ⁅a, b * x⁆) := by
  have h : (2 : K) • associator a b x = ⁅a * x, b⁆ - ⁅a, b * x⁆ := by
    rw [two_smul K, ← two_nsmul, two_nsmul_associator_eq]
  rw [← h, inv_smul_smul₀ h2]

/-- Over a field of characteristic `≠ 2`, right multiplication on a commutator satisfies
`⁅a, b⁆ * x = (2 : K)⁻¹ • (⁅a * x, b⁆ + ⁅a, b * x⁆)`. -/
theorem comm_mul_eq_half_add_comm {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (a b x : N) :
    ⁅a, b⁆ * x = (2 : K)⁻¹ • (⁅a * x, b⁆ + ⁅a, b * x⁆) := by
  have h : (2 : K) • (⁅a, b⁆ * x) = ⁅a * x, b⁆ + ⁅a, b * x⁆ := by
    rw [two_smul K, ← two_nsmul, two_nsmul_comm_mul_eq]
  rw [← h, inv_smul_smul₀ h2]

/-- Over a field of characteristic `≠ 2`, left multiplication on a commutator satisfies
`x * ⁅a, b⁆ = ⁅⁅x, a⁆, b⁆ + ⁅a, ⁅x, b⁆⁆ + (2 : K)⁻¹ • (⁅a * x, b⁆ + ⁅a, b * x⁆)`. -/
theorem mul_comm_eq_jacobi_add_half {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] (a b x : N) :
    x * ⁅a, b⁆ = ⁅⁅x, a⁆, b⁆ + ⁅a, ⁅x, b⁆⁆ + (2 : K)⁻¹ • (⁅a * x, b⁆ + ⁅a, b * x⁆) := by
  have hlie : x * ⁅a, b⁆ = ⁅x, ⁅a, b⁆⁆ + ⁅a, b⁆ * x := by simp only [Ring.lie_def]; abel
  calc
    x * ⁅a, b⁆ = ⁅x, ⁅a, b⁆⁆ + ⁅a, b⁆ * x := hlie
    _ = ⁅⁅x, a⁆, b⁆ + ⁅a, ⁅x, b⁆⁆ + (2 : K)⁻¹ • (⁅a * x, b⁆ + ⁅a, b * x⁆) := by
        rw [lie_lie x a b, sub_add_cancel, comm_mul_eq_half_add_comm h2]

end CharNeTwoIdentities

/-! ### 4. Commutator submodules and subalgebras -/

section CommutatorSubmodules

/-- The commutator submodule `[I, J]` spanned by `{⁅a, b⁆ | a ∈ I, b ∈ J}`. -/
def commSubmodule (K : Type*) {N : Type*} [CommRing K] [LeftNovikovRing N]
    [LeftNovikovAlgebra K N] (I J : Submodule K N) : Submodule K N :=
  Submodule.span K {z : N | ∃ a ∈ I, ∃ b ∈ J, z = ⁅a, b⁆}

/-- Definitional unfolding of `commSubmodule`. -/
theorem commSubmodule_def (K : Type*) {N : Type*} [CommRing K] [LeftNovikovRing N]
    [LeftNovikovAlgebra K N] (I J : Submodule K N) :
    commSubmodule K I J = Submodule.span K {z : N | ∃ a ∈ I, ∃ b ∈ J, z = ⁅a, b⁆} := by
  rfl

/-- If `a ∈ I` and `b ∈ J`, then `⁅a, b⁆ ∈ commSubmodule K I J`. -/
theorem lie_mem_commSubmodule {K N : Type*} [CommRing K] [LeftNovikovRing N]
    [LeftNovikovAlgebra K N] {I J : Submodule K N} {a b : N} (ha : a ∈ I) (hb : b ∈ J) :
    ⁅a, b⁆ ∈ commSubmodule K I J :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

/-- Monotonicity of `commSubmodule` in both arguments. -/
@[gcongr, mono]
theorem commSubmodule_mono {K N : Type*} [CommRing K] [LeftNovikovRing N]
    [LeftNovikovAlgebra K N] {I₁ I₂ J₁ J₂ : Submodule K N} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    commSubmodule K I₁ J₁ ≤ commSubmodule K I₂ J₂ :=
  Submodule.span_mono fun _ ⟨a, ha, b, hb, hz⟩ ↦ ⟨a, hI ha, b, hJ hb, hz⟩

/-- Order characterization `commSubmodule K I J ≤ L ↔ ∀ a ∈ I, ∀ b ∈ J, ⁅a, b⁆ ∈ L`. -/
theorem commSubmodule_le_iff {K N : Type*} [CommRing K] [LeftNovikovRing N]
    [LeftNovikovAlgebra K N] {I J L : Submodule K N} :
    commSubmodule K I J ≤ L ↔ ∀ a ∈ I, ∀ b ∈ J, ⁅a, b⁆ ∈ L := by
  rw [commSubmodule_def, Submodule.span_le]
  exact ⟨fun h a ha b hb ↦ h ⟨a, ha, b, hb, rfl⟩,
    fun h _ ⟨a, ha, b, hb, hz⟩ ↦ hz ▸ h a ha b hb⟩

/-- Over a field of characteristic `≠ 2`, if `I` and `J` are right ideals of a left Novikov
algebra `N`, then `commSubmodule K I J` is a right ideal of `N`. -/
theorem commSubmodule_isRightIdeal {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] {I J : Submodule K N}
    (hI : IsRightIdealSubmodule K I) (hJ : IsRightIdealSubmodule K J) :
    IsRightIdealSubmodule K (commSubmodule K I J) := by
  intro z hz x
  induction hz using Submodule.span_induction with
  | mem w hw =>
      rcases hw with ⟨a, ha, b, hb, rfl⟩
      rw [comm_mul_eq_half_add_comm h2]
      exact (commSubmodule K I J).smul_mem (2 : K)⁻¹
        ((commSubmodule K I J).add_mem
          (lie_mem_commSubmodule (hI a ha x) hb)
          (lie_mem_commSubmodule ha (hJ b hb x)))
  | zero => rw [zero_mul]; exact (commSubmodule K I J).zero_mem
  | add u v _ _ hu hv => rw [add_mul]; exact (commSubmodule K I J).add_mem hu hv
  | smul c u _ hu => rw [smul_mul_assoc]; exact (commSubmodule K I J).smul_mem c hu

/-- Over a field of characteristic `≠ 2`, if `I` and `J` are two-sided ideals of a left Novikov
algebra `N`, then `commSubmodule K I J` is a two-sided ideal of `N`. -/
theorem commSubmodule_isTwoSidedIdeal {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] {I J : Submodule K N}
    (hI : IsTwoSidedIdealSubmodule K I) (hJ : IsTwoSidedIdealSubmodule K J) :
    IsTwoSidedIdealSubmodule K (commSubmodule K I J) := by
  refine ⟨?_, commSubmodule_isRightIdeal h2 hI.2 hJ.2⟩
  intro x z hz
  induction hz using Submodule.span_induction with
  | mem w hw =>
      rcases hw with ⟨a, ha, b, hb, rfl⟩
      rw [mul_comm_eq_jacobi_add_half h2]
      have hxa : ⁅x, a⁆ ∈ I := by rw [Ring.lie_def]; exact I.sub_mem (hI.1 x a ha) (hI.2 a ha x)
      have hxb : ⁅x, b⁆ ∈ J := by rw [Ring.lie_def]; exact J.sub_mem (hJ.1 x b hb) (hJ.2 b hb x)
      exact (commSubmodule K I J).add_mem
        ((commSubmodule K I J).add_mem
          (lie_mem_commSubmodule hxa hb)
          (lie_mem_commSubmodule ha hxb))
        ((commSubmodule K I J).smul_mem (2 : K)⁻¹
          ((commSubmodule K I J).add_mem
            (lie_mem_commSubmodule (hI.2 a ha x) hb)
            (lie_mem_commSubmodule ha (hJ.2 b hb x))))
  | zero => rw [mul_zero]; exact (commSubmodule K I J).zero_mem
  | add u v _ _ hu hv => rw [mul_add]; exact (commSubmodule K I J).add_mem hu hv
  | smul c u _ hu => rw [mul_smul_comm]; exact (commSubmodule K I J).smul_mem c hu

/-- Over a field of characteristic `≠ 2`, the commutator space `commSubmodule K ⊤ ⊤` of a left
Novikov algebra `N` is a two-sided ideal of `N`. -/
theorem commSubmodule_top_isTwoSidedIdeal {K N : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    [LeftNovikovRing N] [LeftNovikovAlgebra K N] :
    IsTwoSidedIdealSubmodule K (commSubmodule K (⊤ : Submodule K N) ⊤) :=
  commSubmodule_isTwoSidedIdeal h2 (isTwoSidedIdealSubmodule_top K)
    (isTwoSidedIdealSubmodule_top K)

/-- Over a field of characteristic `≠ 2`, the commutator ideal `commSubmodule K ⊤ ⊤` as a
non-unital subalgebra of `N`. -/
def commSubalgebra (K N : Type*) [Field K] [LeftNovikovRing N] [LeftNovikovAlgebra K N]
    (h2 : (2 : K) ≠ 0) : NonUnitalSubalgebra K N where
  toSubmodule := commSubmodule K (⊤ : Submodule K N) ⊤
  mul_mem' {x y} _ hy := (commSubmodule_top_isTwoSidedIdeal h2).1 x y hy

/-- The underlying submodule of `commSubalgebra K N h2` is `commSubmodule K ⊤ ⊤`. -/
theorem commSubalgebra_toSubmodule (K N : Type*) [Field K] [LeftNovikovRing N]
    [LeftNovikovAlgebra K N] (h2 : (2 : K) ≠ 0) :
    (commSubalgebra K N h2).toSubmodule = commSubmodule K (⊤ : Submodule K N) ⊤ := by
  rfl

/-- Membership in `commSubalgebra K N h2` coincides with membership in `commSubmodule K ⊤ ⊤`. -/
@[simp, grind =]
theorem mem_commSubalgebra_iff {K N : Type*} [Field K] [LeftNovikovRing N]
    [LeftNovikovAlgebra K N] (h2 : (2 : K) ≠ 0) (x : N) :
    x ∈ commSubalgebra K N h2 ↔ x ∈ commSubmodule K (⊤ : Submodule K N) ⊤ :=
  Iff.rfl

end CommutatorSubmodules

/-! ### 5. Zelmanov's two-dimensional Novikov algebra -/

section ZelmanovExample

/-- Zelmanov's two-dimensional Novikov algebra over `K` with coordinates `(x₁, x₂)` and
multiplication `(x₁, x₂) * (y₁, y₂) = (0, x₁ * y₂)`. -/
@[ext]
structure ZelmanovTwoDim (K : Type*) where
  /-- First coordinate (coefficient of the first basis vector `a`). -/
  fst : K
  /-- Second coordinate (coefficient of the second basis vector `b`). -/
  snd : K

namespace ZelmanovTwoDim

section Basic

variable {K : Type*} [CommRing K]

instance instZero : Zero (ZelmanovTwoDim K) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (ZelmanovTwoDim K) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (ZelmanovTwoDim K) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (ZelmanovTwoDim K) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance instMul : Mul (ZelmanovTwoDim K) := ⟨fun x y ↦ ⟨0, x.fst * y.snd⟩⟩
instance instSMul : SMul K (ZelmanovTwoDim K) := ⟨fun c x ↦ ⟨c * x.fst, c * x.snd⟩⟩

@[simp, grind =] theorem zero_fst : (0 : ZelmanovTwoDim K).fst = 0 := rfl
@[simp, grind =] theorem zero_snd : (0 : ZelmanovTwoDim K).snd = 0 := rfl
@[simp, grind =] theorem add_fst (x y : ZelmanovTwoDim K) : (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] theorem add_snd (x y : ZelmanovTwoDim K) : (x + y).snd = x.snd + y.snd := rfl
@[simp, grind =] theorem neg_fst (x : ZelmanovTwoDim K) : (-x).fst = -x.fst := rfl
@[simp, grind =] theorem neg_snd (x : ZelmanovTwoDim K) : (-x).snd = -x.snd := rfl
@[simp, grind =] theorem sub_fst (x y : ZelmanovTwoDim K) : (x - y).fst = x.fst - y.fst := rfl
@[simp, grind =] theorem sub_snd (x y : ZelmanovTwoDim K) : (x - y).snd = x.snd - y.snd := rfl
@[simp, grind =] theorem smul_fst (c : K) (x : ZelmanovTwoDim K) :
    (c • x).fst = c * x.fst := rfl
@[simp, grind =] theorem smul_snd (c : K) (x : ZelmanovTwoDim K) :
    (c • x).snd = c * x.snd := rfl
@[simp, grind =] theorem mul_fst (x y : ZelmanovTwoDim K) : (x * y).fst = 0 := rfl
@[simp, grind =] theorem mul_snd (x y : ZelmanovTwoDim K) : (x * y).snd = x.fst * y.snd := rfl

instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (ZelmanovTwoDim K) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  left_distrib _ _ _ := by ext <;> simp; ring
  right_distrib _ _ _ := by ext <;> simp; ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp

instance instModule : Module K (ZelmanovTwoDim K) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

instance instLeftNovikovRing : LeftNovikovRing (ZelmanovTwoDim K) where
  assoc_symm' x y z := by ext <;> simp [associator_apply]; ring
  mul_right_comm' x y z := by ext <;> simp

instance instLeftNovikovAlgebra : LeftNovikovAlgebra K (ZelmanovTwoDim K) where
  smul_assoc _ _ _ := by ext <;> simp; ring
  smul_comm _ _ _ := by ext <;> simp; ring

instance instNontrivial [Nontrivial K] : Nontrivial (ZelmanovTwoDim K) :=
  ⟨⟨⟨1, 0⟩, 0, by simp [ZelmanovTwoDim.ext_iff]⟩⟩

/-- Every triple left-associated product `(x * y) * z` vanishes in `ZelmanovTwoDim K`. -/
@[simp, grind =]
theorem mul_mul_eq_zero (x y z : ZelmanovTwoDim K) : (x * y) * z = 0 := by
  ext <;> simp

/-- First standard basis element `a = (1, 0)` of `ZelmanovTwoDim K`. -/
def elemA : ZelmanovTwoDim K := ⟨1, 0⟩

/-- Second standard basis element `b = (0, 1)` of `ZelmanovTwoDim K`. -/
def elemB : ZelmanovTwoDim K := ⟨0, 1⟩

@[simp, grind =] theorem elemA_fst : (elemA : ZelmanovTwoDim K).fst = 1 := by rfl
@[simp, grind =] theorem elemA_snd : (elemA : ZelmanovTwoDim K).snd = 0 := by rfl
@[simp, grind =] theorem elemB_fst : (elemB : ZelmanovTwoDim K).fst = 0 := by rfl
@[simp, grind =] theorem elemB_snd : (elemB : ZelmanovTwoDim K).snd = 1 := by rfl

@[simp, grind =]
theorem elemA_mul_elemB : (elemA : ZelmanovTwoDim K) * elemB = elemB := by
  ext <;> simp

@[simp, grind =]
theorem elemA_mul_elemA : (elemA : ZelmanovTwoDim K) * elemA = 0 := by
  ext <;> simp

@[simp, grind =]
theorem elemB_mul_elemA : (elemB : ZelmanovTwoDim K) * elemA = 0 := by
  ext <;> simp

@[simp, grind =]
theorem elemB_mul_elemB : (elemB : ZelmanovTwoDim K) * elemB = 0 := by
  ext <;> simp

/-- Over any nontrivial commutative ring `K`, `ZelmanovTwoDim K` is non-commutative. -/
theorem elemA_mul_elemB_ne_elemB_mul_elemA [Nontrivial K] :
    (elemA : ZelmanovTwoDim K) * elemB ≠ elemB * elemA := by
  intro h
  have hsnd := congrArg ZelmanovTwoDim.snd h
  simp at hsnd

/-- Over any nontrivial commutative ring `K`, `ZelmanovTwoDim K` is non-associative. -/
theorem elemA_mul_elemA_mul_elemB_ne [Nontrivial K] :
    ((elemA : ZelmanovTwoDim K) * elemA) * elemB ≠ elemA * (elemA * elemB) := by
  intro h
  have hsnd := congrArg ZelmanovTwoDim.snd h
  simp at hsnd

end Basic

end ZelmanovTwoDim

/-- `ZelmanovTwoDim K` has dimension `2` over any field `K`. -/
theorem finrank_zelmanovTwoDim (K : Type*) [Field K] :
    Module.finrank K (ZelmanovTwoDim K) = 2 := by
  let b : Module.Basis (Fin 2) K (ZelmanovTwoDim K) :=
    Module.Basis.ofEquivFun
      { toFun := fun x ↦ ![x.fst, x.snd]
        invFun := fun f ↦ ⟨f 0, f 1⟩
        left_inv := fun _ ↦ by ext <;> simp
        right_inv := fun f ↦ by
          ext i
          match i with
          | 0 => simp
          | 1 => simp
        map_add' := fun x y ↦ by
          ext i
          match i with
          | 0 => simp
          | 1 => simp
        map_smul' := fun c x ↦ by
          ext i
          match i with
          | 0 => simp
          | 1 => simp }
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- The third right power of `ZelmanovTwoDim K` vanishes:
`rightPower K (ZelmanovTwoDim K) 3 = ⊥`. -/
theorem rightPower_three_zelmanovTwoDim (K : Type*) [Field K] :
    rightPower K (ZelmanovTwoDim K) 3 = ⊥ := by
  rw [eq_bot_iff, rightPower_succ K (ZelmanovTwoDim K) (by omega), mulSubmodule_le_iff]
  intro u hu z _
  rw [Submodule.mem_bot]
  induction hu using Submodule.span_induction with
  | mem w hw =>
      rcases hw with ⟨x, _, y, _, rfl⟩
      exact ZelmanovTwoDim.mul_mul_eq_zero x y z
  | zero => exact zero_mul z
  | add u₁ u₂ _ _ h₁ h₂ => rw [add_mul, h₁, h₂, add_zero]
  | smul c u _ h => rw [smul_mul_assoc, h, smul_zero]

/-- `ZelmanovTwoDim K` is right-nilpotent over any field `K`. -/
theorem zelmanovTwoDim_isRightNilpotent (K : Type*) [Field K] :
    IsRightNilpotent K (ZelmanovTwoDim K) :=
  ⟨3, by omega, rightPower_three_zelmanovTwoDim K⟩

/-- For every `m ≥ 1`, the basis element `elemB = (0, 1)` belongs to the `m`-th lower power
`lowerPower K (ZelmanovTwoDim K) m`. -/
theorem elemB_mem_lowerPower_zelmanovTwoDim (K : Type*) [Field K] (m : ℕ) (hm : 1 ≤ m) :
    (ZelmanovTwoDim.elemB : ZelmanovTwoDim K) ∈ lowerPower K (ZelmanovTwoDim K) m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      rcases m with _ | _ | k
      · omega
      · rw [lowerPower_one]
        exact Submodule.mem_top
      · have hprev := ih (k + 1) (by omega) (by omega)
        have hmul := mul_mem_lowerPower (x := ZelmanovTwoDim.elemA) (y := ZelmanovTwoDim.elemB)
          (i := 1) (j := k + 1) (by omega) (by omega)
          (by rw [lowerPower_one]; exact Submodule.mem_top) hprev
        rw [ZelmanovTwoDim.elemA_mul_elemB, show 1 + (k + 1) = k + 2 by omega] at hmul
        exact hmul

/-- `ZelmanovTwoDim K` is not nilpotent over any field `K`. -/
theorem zelmanovTwoDim_not_isNilpotent (K : Type*) [Field K] :
    ¬ IsNilpotent K (ZelmanovTwoDim K) := by
  rintro ⟨m, hm, hbot⟩
  have hmem := elemB_mem_lowerPower_zelmanovTwoDim K m hm
  rw [hbot, Submodule.mem_bot] at hmem
  have hsnd := congrArg ZelmanovTwoDim.snd hmem
  simp at hsnd

end ZelmanovExample

end Papers.arxiv_2112_13457
