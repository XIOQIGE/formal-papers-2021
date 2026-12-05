module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Leonardo Solanilla, Erick S. Barreto, and
Viviana Morales, "A Brief Account of Klein's Icosahedral Extensions", arXiv:2102.01019 (v1),
https://arxiv.org/abs/2102.01019. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.FieldTheory.GaloisGroups.Label
public import TauCeti.RingTheory.Polynomial.Tschirnhaus

import PaperLib.FieldTheory.Minpoly.Tschirnhaus
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.GaloisGroups.Depression
import TauCeti.FieldTheory.GaloisGroups.Quintic
import TauCeti.FieldTheory.GaloisGroups.Tschirnhaus
import TauCeti.FieldTheory.Separable.OfRootCount
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Tschirnhaus Reduction to Principal Quintics and Alternating-Five Splitting Extensions

This module formalizes the Galois-theoretic preliminaries, cyclotomic Gauss-sum identities,
Eulerian radical quintic exclusion, and linear and quadratic Tschirnhaus reductions from
Sections 1 and 3 of Leonardo Solanilla, Erick S. Barreto, and Viviana Morales,
"A Brief Account of Klein's Icosahedral Extensions", `arXiv:2102.01019v1`.

Given a quintic polynomial over a field `K` of characteristic zero whose splitting field `L` has
Galois group isomorphic to the alternating group `A₅`, linear translation eliminates the quartic
term (`z = x + c₄ / 5`) and a quadratic Tschirnhaus transformation (`y = z² - a z - b`, using a
square root `δ` of `9 q² / (4 p²) + 3 p / 5 - 2 r / p` when `p ≠ 0`) eliminates the cubic term to
produce an irreducible principal quintic `y⁵ + 5 α y² + 5 β y + γ` with the same splitting field
`L / K` (and, via a secondary `y ↦ y²` transform when `β = 0`, with `β ≠ 0`). Furthermore, any
pure Galois extension `L / K` in characteristic zero with `Gal(L / K) ≃* A₅` is realized as the
splitting field of an irreducible depressed quintic over `K`.

## Main declarations

* `isSolvable_gal_quintic_iff_hasGaloisLabel`, `isSolvable_gal_quintic_iff_natCard_mem`,
  `not_isSolvable_gal_of_hasGaloisLabel_five_three`,
  `not_mem_solvableByRad_of_hasGaloisLabel_five_three`: solvability dichotomy for irreducible
  quintics (`5T1`, `5T2`, `5T3` of orders `5`, `10`, `20`) versus unsolvability for the icosahedral
  label `5T4` (`A₅`, order `60`).
* `separable_of_isSplittingField_alternatingFive`,
  `irreducible_of_isSplittingField_alternatingFive`,
  `hasGaloisLabel_five_three_of_isSplittingField_alternatingFive`,
  `isSquare_discr_of_isSplittingField_alternatingFive`: a quintic whose splitting field has Galois
  group `A₅` is automatically separable and irreducible, carries label `5T4`, and has a square
  discriminant in the base field.
* `cyclotomic_five_gauss_sum_sq`, `cyclotomic_five_scaled_gauss_sum_sq`,
  `isSquare_five_of_isPrimitiveRoot_five`, `isSquare_3125_of_isPrimitiveRoot_five`,
  `isSquare_3125_mul_iff_of_isPrimitiveRoot_five`: the quadratic Gauss sum `ζ - ζ² - ζ³ + ζ⁴` of a
  primitive fifth root of unity squares to `5` (and `25` times it squares to `3125`).
* `eval_euler_principalQuintic`, `prod_X_sub_C_euler_eq_principalQuintic`,
  `euler_exclusion_of_isSplittingField_alternatingFive`: Euler's radical parameterization of
  principal quintics and the nonvanishing `α⁴ + α β γ - β³ ≠ 0` when `ζ₅ ∈ K` and
  `Gal(L / K) ≃* A₅`.
* `generalQuintic`, `depressedQuintic`, `depressedP`, `depressedQ`, `depressedR`, `depressedS`,
  `generalQuintic_comp_X_sub_C`: linear depression of a general monic quintic, preserving
  splitting fields, irreducibility, Galois groups, and transitive-group labels.
* `tschirnhausAdmissible_of_natDegree_prime`, `tschirnhausAdmissible_of_natDegree_eq_five`,
  `irreducible_tschirnhausPolynomial_of_natDegree_eq_five`,
  `isSplittingField_tschirnhausPolynomial_of_natDegree_eq_five`: automatic admissibility,
  irreducibility, and splitting-field preservation for every non-constant degree `< 5` Tschirnhaus
  transform of an irreducible separable quintic.
* `tschirnhausDeltaSq`, `depressedQuintic_tschirnhausPolynomial_quadratic`,
  `coeff_four_tschirnhausPolynomial_quadratic_eq_zero`,
  `coeff_three_tschirnhausPolynomial_quadratic_eq_zero`,
  `tschirnhausPolynomial_X_sq_of_beta_eq_zero`,
  `exists_principalQuintic_with_beta_ne_zero_isSplittingField`,
  `exists_depressedQuintic_isSplittingField_of_galois_alternatingFive`: quadratic Tschirnhaus
  reduction to a principal quintic with `β ≠ 0`, and realization of any `A₅`-Galois extension as
  the splitting field of an irreducible depressed quintic.

## Source correspondence

* Section 1 (Introduction, lines 45–47): `isSolvable_gal_quintic_iff_hasGaloisLabel`,
  `isSolvable_gal_quintic_iff_natCard_mem`, `not_isSolvable_gal_of_hasGaloisLabel_five_three`,
  `not_mem_solvableByRad_of_hasGaloisLabel_five_three`.
* Section 1 (Equation `\label{pri_qui}` and lines 50–62): `generalQuintic`, `depressedQuintic`,
  `generalQuintic_comp_X_sub_C`, `tschirnhausDeltaSq`,
  `coeff_four_tschirnhausPolynomial_quadratic_eq_zero`,
  `coeff_three_tschirnhausPolynomial_quadratic_eq_zero`,
  `exists_principalQuintic_with_beta_ne_zero_isSplittingField`,
  `exists_depressedQuintic_isSplittingField_of_galois_alternatingFive`.
* Section 3 (line 218, discriminant and fifth roots of unity):
  `isSquare_discr_of_isSplittingField_alternatingFive`, `cyclotomic_five_gauss_sum_sq`,
  `isSquare_3125_mul_iff_of_isPrimitiveRoot_five`.
* Section 3 (Eulerian resolvents, lines 275–281): `eval_euler_principalQuintic`,
  `prod_X_sub_C_euler_eq_principalQuintic`, `euler_exclusion_of_isSplittingField_alternatingFive`.

## Implementation notes

* In Section 1 (lines 50–56), the quadratic Tschirnhaus parameter formula
  `δ² = 9 q² / (4 p²) + 3 p / 5 - 2 r / p` is used when `p ≠ 0`; when `p = 0`, the depressed quintic
  `z⁵ + q z² + r z + s` is already in principal form without a quadratic transformation. Moreover,
  when a principal quintic has `β = 0`, the additional quadratic transformation `y ↦ y²`
  (`tschirnhausPolynomial_X_sq_of_beta_eq_zero`) restores `β ≠ 0` so that the linear relation
  `12 α r + 6 β s - γ = 0` in Section 3 can be solved for `s`. Both degenerate branches are handled
  explicitly in `exists_principalQuintic_with_beta_ne_zero_isSplittingField`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_01019

open IntermediateField Polynomial

/-! ### 1. Quintic Galois Solvability & Alternating-Five Splitting Properties -/

section QuinticSolvability

/-- Over a field of characteristic zero, the Galois group of an irreducible quintic `f : K[X]` is
solvable if and only if `f` carries one of the transitive-group labels `5T1` (cyclic of order `5`),
`5T2` (dihedral of order `10`), or `5T3` (Frobenius of order `20`). -/
theorem isSolvable_gal_quintic_iff_hasGaloisLabel {K : Type*} [Field K] [CharZero K] {f : K[X]}
    (hirr : Irreducible f) (hdeg : f.natDegree = 5) :
    Group.IsSolvable f.Gal ↔
      TauCeti.HasGaloisLabel f (⟨0, by simp⟩ : TauCeti.TransitiveGroupIndex 5) ∨
        TauCeti.HasGaloisLabel f (⟨1, by simp⟩ : TauCeti.TransitiveGroupIndex 5) ∨
        TauCeti.HasGaloisLabel f (⟨2, by simp⟩ : TauCeti.TransitiveGroupIndex 5) := by
  refine ⟨fun hsolv ↦ ?_, ?_⟩
  · obtain ⟨⟨j, hjlt⟩, hj, -⟩ := TauCeti.existsUnique_hasGaloisLabel_five hirr.separable hirr hdeg
    have hlt : j < 3 := hj.isSolvable_iff_five.mp hsolv
    interval_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hj)
  · rintro (h | h | h) <;> exact h.isSolvable_iff_five.mpr (by simp)

/-- Over a field of characteristic zero, the Galois group of an irreducible quintic `f : K[X]` is
solvable if and only if its order is `5`, `10`, or `20`. -/
theorem isSolvable_gal_quintic_iff_natCard_mem {K : Type*} [Field K] [CharZero K] {f : K[X]}
    (hirr : Irreducible f) (hdeg : f.natDegree = 5) :
    Group.IsSolvable f.Gal ↔
      Nat.card f.Gal = 5 ∨ Nat.card f.Gal = 10 ∨ Nat.card f.Gal = 20 := by
  rw [isSolvable_gal_quintic_iff_hasGaloisLabel hirr hdeg,
    TauCeti.hasGaloisLabel_five_iff_natCard_gal hirr.separable hirr hdeg,
    TauCeti.hasGaloisLabel_five_iff_natCard_gal hirr.separable hirr hdeg,
    TauCeti.hasGaloisLabel_five_iff_natCard_gal hirr.separable hirr hdeg,
    TauCeti.natCard_referenceSubgroup_five_zero,
    TauCeti.natCard_referenceSubgroup_five_one,
    TauCeti.natCard_referenceSubgroup_five_two]

/-- A quintic carrying transitive-group label `5T4` (`A₅`) has a non-solvable Galois group. -/
theorem not_isSolvable_gal_of_hasGaloisLabel_five_three {K : Type*} [Field K] {f : K[X]}
    (h : TauCeti.HasGaloisLabel f (⟨3, by simp⟩ : TauCeti.TransitiveGroupIndex 5)) :
    ¬ Group.IsSolvable f.Gal := by
  rw [h.isSolvable_iff_five]
  simp

/-- A quintic carrying transitive-group label `5T4` (`A₅`) has Galois group of order `60`. -/
theorem natCard_gal_of_hasGaloisLabel_five_three {K : Type*} [Field K] {f : K[X]}
    (h : TauCeti.HasGaloisLabel f (⟨3, by simp⟩ : TauCeti.TransitiveGroupIndex 5)) :
    Nat.card f.Gal = 60 := by
  rw [h.natCard_gal, TauCeti.natCard_referenceSubgroup_five_three]

/-- By the Abel-Ruffini theorem, no root `x` of a quintic carrying transitive-group label `5T4`
(`A₅`) in any field extension `E / K` lies in `solvableByRad K E`. -/
theorem not_mem_solvableByRad_of_hasGaloisLabel_five_three {K E : Type*} [Field K] [Field E]
    [Algebra K E] {f : K[X]}
    (h : TauCeti.HasGaloisLabel f (⟨3, by simp⟩ : TauCeti.TransitiveGroupIndex 5)) {x : E}
    (hx : aeval x f = 0) : x ∉ solvableByRad K E := fun hrad ↦
  not_isSolvable_gal_of_hasGaloisLabel_five_three h
    (isSolvable_gal_of_irreducible hrad h.irreducible hx)

end QuinticSolvability

section AlternatingFiveSplitting

private lemma natCard_alternatingGroup_five : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [← TauCeti.referenceSubgroup_five_three]
  exact TauCeti.natCard_referenceSubgroup_five_three

private lemma natCard_gal_eq_sixty_of_isSplittingField_alternatingFive {K L : Type*} [Field K]
    [Field L] [Algebra K L] {f : K[X]} [IsSplittingField K L f]
    (hgal : Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5))) :
    Nat.card f.Gal = 60 := by
  obtain ⟨e⟩ := hgal
  have heq : f.Gal ≃* alternatingGroup (Fin 5) :=
    (IsSplittingField.algEquiv L f).autCongr.symm.trans e
  rw [Nat.card_congr heq.toEquiv, natCard_alternatingGroup_five]

private lemma one_le_natDegree_of_ne_zero_of_not_isUnit {K : Type*} [Field K] {g : K[X]}
    (hg0 : g ≠ 0) (hgu : ¬ IsUnit g) : 1 ≤ g.natDegree :=
  Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hgu <| by
    have hEq := eq_C_of_natDegree_eq_zero h0
    have hc0 : g.coeff 0 ≠ 0 := fun hc ↦ hg0 (by rw [hEq, hc, C_0])
    rw [hEq]
    exact isUnit_C.mpr hc0.isUnit

/-- If `f : K[X]` has degree `5` and its splitting field `L / K` has Galois group isomorphic to
`alternatingGroup (Fin 5)`, then `f` is separable. -/
theorem separable_of_isSplittingField_alternatingFive {K L : Type*} [Field K] [Field L]
    [Algebra K L] {f : K[X]} (hdeg : f.natDegree = 5) [IsSplittingField K L f]
    (hgal : Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5))) :
    f.Separable := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hdeg
  have hcard : Nat.card f.Gal = 60 := natCard_gal_eq_sixty_of_isSplittingField_alternatingFive hgal
  have : Fact ((f.map (algebraMap K f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have hdvd := natCard_gal_dvd_factorial_card_rootSet f f.SplittingField
  rw [hcard] at hdvd
  set m := Fintype.card (f.rootSet f.SplittingField)
  have hm : 5 ≤ m := by
    by_contra! hlt
    have hle : 60 ≤ m.factorial := Nat.le_of_dvd (Nat.factorial_pos m) hdvd
    interval_cases m <;> simp [Nat.factorial] at hle
  exact separable_of_natDegree_le_card_rootSet (E := f.SplittingField) hf0 (hdeg ▸ hm)

/-- If `f : K[X]` has degree `5` and its splitting field `L / K` has Galois group isomorphic to
`alternatingGroup (Fin 5)`, then `f` is irreducible over `K`. -/
theorem irreducible_of_isSplittingField_alternatingFive {K L : Type*} [Field K] [Field L]
    [Algebra K L] {f : K[X]} (hdeg : f.natDegree = 5) [IsSplittingField K L f]
    (hgal : Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5))) :
    Irreducible f := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hdeg
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun g h hgh ↦ ?_⟩
  by_contra! hboth
  obtain ⟨hgu, hhu⟩ := hboth
  have hg0 : g ≠ 0 := left_ne_zero_of_mul (hgh ▸ hf0)
  have hh0 : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hf0)
  have hgd : 1 ≤ g.natDegree := one_le_natDegree_of_ne_zero_of_not_isUnit hg0 hgu
  have hhd : 1 ≤ h.natDegree := one_le_natDegree_of_ne_zero_of_not_isUnit hh0 hhu
  have hsum : g.natDegree + h.natDegree = 5 := by
    rw [← natDegree_mul hg0 hh0, ← hgh, hdeg]
  have hcard : Nat.card (g * h).Gal = 60 := by
    rw [← hgh]
    exact natCard_gal_eq_sixty_of_isSplittingField_alternatingFive hgal
  have hg_le : Nat.card g.Gal ≤ g.natDegree.factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (natCard_gal_dvd_factorial_natDegree g)
  have hh_le : Nat.card h.Gal ≤ h.natDegree.factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (natCard_gal_dvd_factorial_natDegree h)
  have : Finite g.Gal := Nat.finite_of_card_ne_zero fun hc ↦ by
    have := natCard_gal_dvd_factorial_natDegree g
    rw [hc, zero_dvd_iff] at this
    exact (Nat.factorial_pos _).ne' this
  have : Finite h.Gal := Nat.finite_of_card_ne_zero fun hc ↦ by
    have := natCard_gal_dvd_factorial_natDegree h
    rw [hc, zero_dvd_iff] at this
    exact (Nat.factorial_pos _).ne' this
  have hle_prod : Nat.card (g * h).Gal ≤ Nat.card g.Gal * Nat.card h.Gal := by
    rw [← Nat.card_prod]
    exact Nat.card_le_card_of_injective (Gal.restrictProd g h) (Gal.restrictProd_injective g h)
  rw [hcard] at hle_prod
  have hbound : 60 ≤ g.natDegree.factorial * h.natDegree.factorial :=
    hle_prod.trans (Nat.mul_le_mul hg_le hh_le)
  set d₁ := g.natDegree
  have hd₂ : h.natDegree = 5 - d₁ := by omega
  rw [hd₂] at hbound
  have hd₁_le : d₁ ≤ 4 := by omega
  interval_cases d₁ <;> simp [Nat.factorial] at hbound

/-- If `f : K[X]` has degree `5` and its splitting field `L / K` has Galois group isomorphic to
`alternatingGroup (Fin 5)`, then `f` carries transitive-group label `5T4`
(`(⟨3, by simp⟩ : TauCeti.TransitiveGroupIndex 5)`). -/
theorem hasGaloisLabel_five_three_of_isSplittingField_alternatingFive {K L : Type*} [Field K]
    [Field L] [Algebra K L] {f : K[X]} (hdeg : f.natDegree = 5) [IsSplittingField K L f]
    (hgal : Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5))) :
    TauCeti.HasGaloisLabel f (⟨3, by simp⟩ : TauCeti.TransitiveGroupIndex 5) := by
  have hsep := separable_of_isSplittingField_alternatingFive hdeg hgal
  have hirr := irreducible_of_isSplittingField_alternatingFive hdeg hgal
  rw [TauCeti.hasGaloisLabel_five_iff_natCard_gal hsep hirr hdeg,
    TauCeti.natCard_referenceSubgroup_five_three]
  exact natCard_gal_eq_sixty_of_isSplittingField_alternatingFive hgal

/-- If `f : K[X]` has degree `5` and its splitting field `L / K` has Galois group isomorphic to
`alternatingGroup (Fin 5)`, then the discriminant `f.discr` is a square in `K`. -/
theorem isSquare_discr_of_isSplittingField_alternatingFive {K L : Type*} [Field K] [Field L]
    [Algebra K L] {f : K[X]} (hdeg : f.natDegree = 5) [IsSplittingField K L f]
    (hgal : Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5))) :
    IsSquare f.discr := by
  by_cases hchar : ringChar K = 2
  · exact isSquare_discr_of_char_two hchar
  · have hlabel := hasGaloisLabel_five_three_of_isSplittingField_alternatingFive hdeg hgal
    exact (hlabel.isSquare_discr_iff_five hchar).mpr (Or.inr (Or.inr rfl))

end AlternatingFiveSplitting

/-! ### 2. Cyclotomic Gauss Sum for Fifth Roots of Unity -/

section CyclotomicGaussSum

/-- **Quadratic Gauss-sum identity for fifth roots of unity.** In any integral domain `R`, if
`ζ : R` is a primitive fifth root of unity, then `(ζ - ζ ^ 2 - ζ ^ 3 + ζ ^ 4) ^ 2 = 5`. -/
theorem cyclotomic_five_gauss_sum_sq {R : Type*} [CommRing R] [IsDomain R] {ζ : R}
    (hζ : IsPrimitiveRoot ζ 5) :
    (ζ - ζ ^ 2 - ζ ^ 3 + ζ ^ 4) ^ 2 = 5 := by
  have h5 : ζ ^ 5 = 1 := hζ.pow_eq_one
  have hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    simpa [Finset.sum_range_succ, add_assoc] using hζ.geom_sum_eq_zero (by decide : 1 < 5)
  linear_combination (ζ ^ 3 - 2 * ζ ^ 2 - ζ + 4) * h5 - hsum

/-- In any integral domain `R`, if `ζ : R` is a primitive fifth root of unity, then
`(25 * (ζ - ζ ^ 2 - ζ ^ 3 + ζ ^ 4)) ^ 2 = 3125`. -/
theorem cyclotomic_five_scaled_gauss_sum_sq {R : Type*} [CommRing R] [IsDomain R] {ζ : R}
    (hζ : IsPrimitiveRoot ζ 5) :
    (25 * (ζ - ζ ^ 2 - ζ ^ 3 + ζ ^ 4)) ^ 2 = 3125 := by
  rw [mul_pow, cyclotomic_five_gauss_sum_sq hζ]
  norm_num

/-- Any integral domain containing a primitive fifth root of unity contains a square root of
`5`. -/
theorem isSquare_five_of_isPrimitiveRoot_five {R : Type*} [CommRing R] [IsDomain R] {ζ : R}
    (hζ : IsPrimitiveRoot ζ 5) : IsSquare (5 : R) :=
  ⟨ζ - ζ ^ 2 - ζ ^ 3 + ζ ^ 4, by rw [← sq, cyclotomic_five_gauss_sum_sq hζ]⟩

/-- Any integral domain containing a primitive fifth root of unity contains a square root of
`3125 = 5 ^ 5`. -/
theorem isSquare_3125_of_isPrimitiveRoot_five {R : Type*} [CommRing R] [IsDomain R] {ζ : R}
    (hζ : IsPrimitiveRoot ζ 5) : IsSquare (3125 : R) :=
  ⟨25 * (ζ - ζ ^ 2 - ζ ^ 3 + ζ ^ 4), by rw [← sq, cyclotomic_five_scaled_gauss_sum_sq hζ]⟩

/-- Over a field `K` containing a primitive fifth root of unity `ζ`, `3125 * D` is a square in `K`
if and only if `D` is a square in `K`. -/
theorem isSquare_3125_mul_iff_of_isPrimitiveRoot_five {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 5) (D : K) :
    IsSquare (3125 * D) ↔ IsSquare D := by
  have h5_prod : (1 - ζ) * (1 - ζ ^ 2) * (1 - ζ ^ 3) * (1 - ζ ^ 4) = 5 := by
    have h5 : ζ ^ 5 = 1 := hζ.pow_eq_one
    have hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
      simpa [Finset.sum_range_succ, add_assoc] using hζ.geom_sum_eq_zero (by decide : 1 < 5)
    linear_combination (ζ ^ 5 - ζ ^ 4 - ζ ^ 3 + 3) * h5 - hsum
  have hne : ∀ k : ℕ, 0 < k → k < 5 → (1 : K) - ζ ^ k ≠ 0 := fun k hk0 hk5 hsub ↦ by
    have hdvd : 5 ∣ k := hζ.dvd_of_pow_eq_one k (sub_eq_zero.mp hsub).symm
    have := Nat.le_of_dvd hk0 hdvd
    omega
  have h5_ne : (5 : K) ≠ 0 := by
    rw [← h5_prod]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · simpa using hne 1 (by decide) (by decide)
    · exact hne 2 (by decide) (by decide)
    · exact hne 3 (by decide) (by decide)
    · exact hne 4 (by decide) (by decide)
  have h3125_ne : (3125 : K) ≠ 0 := by
    rw [show (3125 : K) = 5 ^ 5 by norm_num]
    exact pow_ne_zero 5 h5_ne
  have hsq : IsSquare (3125 : K) := isSquare_3125_of_isPrimitiveRoot_five hζ
  refine ⟨fun h ↦ ?_, fun h ↦ hsq.mul h⟩
  have heq : D = (3125 : K)⁻¹ * (3125 * D) := by field_simp [h3125_ne]
  rw [heq]
  exact hsq.inv.mul h

end CyclotomicGaussSum

/-! ### 3. Euler's Radical Quintic Identity & Alternating-Five Exclusion -/

section EulerRadicalQuintic

/-- **Euler's principal quintic root identity.** Over any commutative ring `R`, if `ε ^ 5 = 1`,
then `y = ε * z - ε ^ 2 * w` is a root of the principal quintic
`X ^ 5 + 5 (-z w²) X ^ 2 + 5 (z³ w) X - (z⁵ - w⁵)`. -/
theorem eval_euler_principalQuintic {R : Type*} [CommRing R] {ε : R} (hε : ε ^ 5 = 1)
    (z w : R) :
    (X ^ 5 + C (5 * (-z * w ^ 2)) * X ^ 2 + C (5 * (z ^ 3 * w)) * X +
        C (-(z ^ 5 - w ^ 5))).eval (ε * z - ε ^ 2 * w) = 0 := by
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination
    (z ^ 5 - 5 * ε * z ^ 4 * w + 10 * ε ^ 2 * z ^ 3 * w ^ 2 -
      10 * ε ^ 3 * z ^ 2 * w ^ 3 + 5 * ε ^ 4 * z * w ^ 4 - (ε ^ 5 + 1) * w ^ 5) * hε

/-- **Euler's principal quintic factorization.** Over any commutative ring `R`, if `ε` satisfies
the fifth cyclotomic relation `ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0`, then the five linear factors
`X - (ε ^ k z - ε ^ (2 k) w)` (`k = 0, 1, 2, 3, 4`) multiply to the principal quintic
`X ^ 5 + 5 (-z w²) X ^ 2 + 5 (z³ w) X - (z⁵ - w⁵)`. -/
theorem prod_X_sub_C_euler_eq_principalQuintic {R : Type*} [CommRing R] {ε : R}
    (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0) (z w : R) :
    ∏ k : Fin 5, (X - C (ε ^ k.val * z - ε ^ (2 * k.val) * w)) =
      X ^ 5 + C (5 * (-z * w ^ 2)) * X ^ 2 + C (5 * (z ^ 3 * w)) * X + C (-(z ^ 5 - w ^ 5)) := by
  have hε5 : ε ^ 5 = 1 := by linear_combination (ε - 1) * hε
  set u : R := ε + ε ^ 4
  set v : R := ε ^ 2 + ε ^ 3
  have huv_add : u + v = -1 := by dsimp only [u, v]; linear_combination hε
  have huv_mul : u * v = -1 := by dsimp only [u, v]; linear_combination (ε + ε ^ 2) * hε5 + hε
  have hr0 : ε ^ (0 : ℕ) * z - ε ^ (2 * 0) * w = z - w := by ring
  have hr1 : ε ^ (1 : ℕ) * z - ε ^ (2 * 1) * w = ε * z - ε ^ 2 * w := by ring
  have hr2 : ε ^ (2 : ℕ) * z - ε ^ (2 * 2) * w = ε ^ 2 * z - ε ^ 4 * w := by ring
  have hr3 : ε ^ (3 : ℕ) * z - ε ^ (2 * 3) * w = ε ^ 3 * z - ε * w := by
    linear_combination -ε * w * hε5
  have hr4 : ε ^ (4 : ℕ) * z - ε ^ (2 * 4) * w = ε ^ 4 * z - ε ^ 3 * w := by
    linear_combination -ε ^ 3 * w * hε5
  have hq14 : (X - C (ε * z - ε ^ 2 * w)) * (X - C (ε ^ 4 * z - ε ^ 3 * w)) =
      X ^ 2 - C (u * z - v * w) * X + C (z ^ 2 + w ^ 2 - u * z * w) := by
    have hc1 : (ε * z - ε ^ 2 * w) + (ε ^ 4 * z - ε ^ 3 * w) = u * z - v * w := by
      dsimp only [u, v]; ring
    have hc0 : (ε * z - ε ^ 2 * w) * (ε ^ 4 * z - ε ^ 3 * w) = z ^ 2 + w ^ 2 - u * z * w := by
      dsimp only [u]
      linear_combination (z ^ 2 + w ^ 2 - ε * z * w) * hε5
    have hpoly : (X - C (ε * z - ε ^ 2 * w)) * (X - C (ε ^ 4 * z - ε ^ 3 * w)) =
        X ^ 2 - C ((ε * z - ε ^ 2 * w) + (ε ^ 4 * z - ε ^ 3 * w)) * X +
          C ((ε * z - ε ^ 2 * w) * (ε ^ 4 * z - ε ^ 3 * w)) := by
      simp only [map_add, map_mul]; ring
    rw [hpoly, hc1, hc0]
  have hq23 : (X - C (ε ^ 2 * z - ε ^ 4 * w)) * (X - C (ε ^ 3 * z - ε * w)) =
      X ^ 2 - C (v * z - u * w) * X + C (z ^ 2 + w ^ 2 - v * z * w) := by
    have hc1 : (ε ^ 2 * z - ε ^ 4 * w) + (ε ^ 3 * z - ε * w) = v * z - u * w := by
      dsimp only [u, v]; ring
    have hc0 : (ε ^ 2 * z - ε ^ 4 * w) * (ε ^ 3 * z - ε * w) = z ^ 2 + w ^ 2 - v * z * w := by
      dsimp only [v]
      linear_combination (z ^ 2 + w ^ 2 - ε ^ 2 * z * w) * hε5
    have hpoly : (X - C (ε ^ 2 * z - ε ^ 4 * w)) * (X - C (ε ^ 3 * z - ε * w)) =
        X ^ 2 - C ((ε ^ 2 * z - ε ^ 4 * w) + (ε ^ 3 * z - ε * w)) * X +
          C ((ε ^ 2 * z - ε ^ 4 * w) * (ε ^ 3 * z - ε * w)) := by
      simp only [map_add, map_mul]; ring
    rw [hpoly, hc1, hc0]
  have hq1234 : (X ^ 2 - C (u * z - v * w) * X + C (z ^ 2 + w ^ 2 - u * z * w)) *
        (X ^ 2 - C (v * z - u * w) * X + C (z ^ 2 + w ^ 2 - v * z * w)) =
      X ^ 4 + C (z - w) * X ^ 3 + C ((z - w) ^ 2) * X ^ 2 +
        C (z ^ 3 - 3 * z ^ 2 * w - 2 * z * w ^ 2 - w ^ 3) * X +
        C (z ^ 4 + z ^ 3 * w + z ^ 2 * w ^ 2 + z * w ^ 3 + w ^ 4) := by
    set A₁ := u * z - v * w
    set B₁ := z ^ 2 + w ^ 2 - u * z * w
    set A₂ := v * z - u * w
    set B₂ := z ^ 2 + w ^ 2 - v * z * w
    have hk3 : -(A₁ + A₂) = z - w := by
      dsimp only [A₁, A₂]; linear_combination -(z - w) * huv_add
    have hk2 : B₁ + B₂ + A₁ * A₂ = (z - w) ^ 2 := by
      dsimp only [A₁, B₁, A₂, B₂]
      linear_combination (-(u + v) * z * w) * huv_add + (z + w) ^ 2 * huv_mul
    have hk1 : -(A₁ * B₂ + A₂ * B₁) = z ^ 3 - 3 * z ^ 2 * w - 2 * z * w ^ 2 - w ^ 3 := by
      dsimp only [A₁, B₁, A₂, B₂]
      linear_combination (-(z - w) * (z ^ 2 + w ^ 2) - (u + v - 1) * z * w ^ 2) * huv_add +
        2 * z * w * (z + w) * huv_mul
    have hk0 : B₁ * B₂ = z ^ 4 + z ^ 3 * w + z ^ 2 * w ^ 2 + z * w ^ 3 + w ^ 4 := by
      dsimp only [B₁, B₂]
      linear_combination (-z * w * (z ^ 2 + w ^ 2)) * huv_add + z ^ 2 * w ^ 2 * huv_mul
    have hmul : (X ^ 2 - C A₁ * X + C B₁) * (X ^ 2 - C A₂ * X + C B₂) =
        X ^ 4 + C (-(A₁ + A₂)) * X ^ 3 + C (B₁ + B₂ + A₁ * A₂) * X ^ 2 +
          C (-(A₁ * B₂ + A₂ * B₁)) * X + C (B₁ * B₂) := by
      simp only [map_add, map_neg, map_mul]; ring
    rw [hmul, hk3, hk2, hk1, hk0]
  rw [Fin.prod_univ_five]
  change (X - C (ε ^ (0 : ℕ) * z - ε ^ (2 * 0) * w)) *
    (X - C (ε ^ (1 : ℕ) * z - ε ^ (2 * 1) * w)) *
    (X - C (ε ^ (2 : ℕ) * z - ε ^ (2 * 2) * w)) *
    (X - C (ε ^ (3 : ℕ) * z - ε ^ (2 * 3) * w)) *
    (X - C (ε ^ (4 : ℕ) * z - ε ^ (2 * 4) * w)) = _
  rw [hr0, hr1, hr2, hr3, hr4]
  have hperm : (X - C (z - w)) * (X - C (ε * z - ε ^ 2 * w)) * (X - C (ε ^ 2 * z - ε ^ 4 * w)) *
      (X - C (ε ^ 3 * z - ε * w)) * (X - C (ε ^ 4 * z - ε ^ 3 * w)) =
      (X - C (z - w)) * (((X - C (ε * z - ε ^ 2 * w)) * (X - C (ε ^ 4 * z - ε ^ 3 * w))) *
        ((X - C (ε ^ 2 * z - ε ^ 4 * w)) * (X - C (ε ^ 3 * z - ε * w)))) := by ring
  rw [hperm, hq14, hq23, hq1234]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
  ring

private lemma cyclotomic_five_algebraMap_eq_zero {K M : Type*} [Field K] [CommRing M] [Algebra K M]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 5) :
    (algebraMap K M ζ) ^ 4 + (algebraMap K M ζ) ^ 3 + (algebraMap K M ζ) ^ 2 +
      algebraMap K M ζ + 1 = 0 := by
  have hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    simpa [Finset.sum_range_succ, add_assoc] using hζ.geom_sum_eq_zero (by decide : 1 < 5)
  have hm := congrArg (algebraMap K M) hsum
  simp only [map_add, map_pow, map_one, map_zero] at hm
  linear_combination hm

private lemma finrank_splittingField_X_pow_five_sub_C_le_five {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 5) (c : K) :
    Module.finrank K (X ^ 5 - C c).SplittingField ≤ 5 := by
  set g : K[X] := X ^ 5 - C c
  set M := g.SplittingField
  have hg_monic : g.Monic := monic_X_pow_sub_C c (by decide)
  have hg_deg : g.natDegree = 5 := by dsimp only [g]; compute_degree!
  have hsp : (g.map (algebraMap K M)).Splits := SplittingField.splits g
  have hdeg_map : (g.map (algebraMap K M)).degree ≠ 0 := by
    rw [degree_eq_natDegree (hg_monic.map _).ne_zero, hg_monic.natDegree_map, hg_deg]
    decide
  obtain ⟨z₀, hz₀⟩ := hsp.exists_eval_eq_zero hdeg_map
  have hz₀_aev : aeval z₀ g = 0 := by rwa [← eval_map_algebraMap]
  have hz₀_pow : z₀ ^ 5 = algebraMap K M c := by
    simpa only [g, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow,
      eval_X, eval_C, sub_eq_zero] using hz₀
  have hprod : g.map (algebraMap K M) =
      ∏ k : Fin 5, (X - C ((algebraMap K M ζ) ^ k.val * z₀)) := by
    have heul := prod_X_sub_C_euler_eq_principalQuintic (cyclotomic_five_algebraMap_eq_zero hζ) z₀ 0
    simpa [g, hz₀_pow, sub_eq_add_neg] using heul.symm
  have hsub : (g.rootSet M : Set M) ⊆ (K⟮z₀⟯ : Set M) := by
    intro r hr
    have hev : eval r (g.map (algebraMap K M)) = 0 := by
      rw [eval_map_algebraMap]
      exact (mem_rootSet.mp hr).2
    rw [hprod, eval_prod, Finset.prod_eq_zero_iff] at hev
    obtain ⟨k, -, hk⟩ := hev
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hk
    rw [hk]
    exact mul_mem (pow_mem (IntermediateField.algebraMap_mem K⟮z₀⟯ ζ) k.val)
      (IntermediateField.mem_adjoin_simple_self K z₀)
  have htop : K⟮z₀⟯ = (⊤ : IntermediateField K M) := by
    apply eq_top_iff.mpr
    have hadj : IntermediateField.adjoin K (g.rootSet M) = ⊤ :=
      IntermediateField.adjoin_eq_top_iff.mpr (IsSplittingField.adjoin_rootSet M g)
    rw [← hadj]
    exact IntermediateField.adjoin_le_iff.mpr hsub
  have hint : IsIntegral K z₀ := ⟨g, hg_monic, hz₀_aev⟩
  have hfin : Module.finrank K M = (minpoly K z₀).natDegree := by
    rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint]
  rw [hfin, ← hg_deg]
  exact natDegree_le_of_dvd (minpoly.dvd K z₀ hz₀_aev) hg_monic.ne_zero

/-- **Euler's radical quintic exclusion for alternating-five extensions.** Let `K` be a field
containing a primitive fifth root of unity `ζ`, and let `L` be a splitting field of the principal
quintic `f = X ^ 5 + 5 α X ^ 2 + 5 β X + γ : K[X]` with `Gal(L / K) ≃* A₅`. Then the quadratic
resolvent leading coefficient `α ^ 4 + α * β * γ - β ^ 3` is nonzero. -/
theorem euler_exclusion_of_isSplittingField_alternatingFive {K L : Type*} [Field K] [Field L]
    [Algebra K L] {ζ α β γ : K} (hζ : IsPrimitiveRoot ζ 5)
    [IsSplittingField K L (X ^ 5 + C (5 * α) * X ^ 2 + C (5 * β) * X + C γ)]
    (hgal : Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5))) :
    α ^ 4 + α * β * γ - β ^ 3 ≠ 0 := by
  set f : K[X] := X ^ 5 + C (5 * α) * X ^ 2 + C (5 * β) * X + C γ
  have hdeg : f.natDegree = 5 := by dsimp only [f]; compute_degree!
  have hsep : f.Separable := separable_of_isSplittingField_alternatingFive hdeg hgal
  have : FiniteDimensional K L := IsSplittingField.finiteDimensional L f
  have : IsGalois K L := IsGalois.of_separable_splitting_field hsep
  have hfinL : Module.finrank K L = 60 := by
    obtain ⟨e⟩ := hgal
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv, natCard_alternatingGroup_five]
  intro h0
  by_cases hα : α = 0
  · have hβ : β = 0 := by
      have : -β ^ 3 = 0 := by linear_combination h0 - (α ^ 3 + β * γ) * hα
      exact pow_eq_zero_iff (by decide : 3 ≠ 0) |>.mp (neg_eq_zero.mp this)
    have hf_eq : f = X ^ 5 - C (-γ) := by dsimp only [f]; rw [hα, hβ]; simp [sub_eq_add_neg]
    have hspM : ((f.map (algebraMap K (X ^ 5 - C (-γ)).SplittingField))).Splits := by
      rw [hf_eq]; exact SplittingField.splits _
    let ι : L →ₐ[K] (X ^ 5 - C (-γ)).SplittingField := IsSplittingField.lift L f hspM
    have : FiniteDimensional K (X ^ 5 - C (-γ)).SplittingField :=
      IsSplittingField.finiteDimensional (X ^ 5 - C (-γ)).SplittingField (X ^ 5 - C (-γ))
    have hle1 : Module.finrank K L ≤ Module.finrank K (X ^ 5 - C (-γ)).SplittingField :=
      LinearMap.finrank_le_finrank_of_injective (f := ι.toLinearMap) ι.injective
    have hle2 := finrank_splittingField_X_pow_five_sub_C_le_five hζ (-γ)
    omega
  · have hβ : β ≠ 0 := fun hβ0 ↦ hα <| by
      have : α ^ 4 = 0 := by linear_combination h0 + (β ^ 2 - α * γ) * hβ0
      exact pow_eq_zero_iff (by decide : 4 ≠ 0) |>.mp this
    set c : K := -β ^ 2 / α
    have hc_ne : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hβ)) hα
    set M := (X ^ 5 - C c).SplittingField
    have : FiniteDimensional K M := IsSplittingField.finiteDimensional M (X ^ 5 - C c)
    have hg_monic : (X ^ 5 - C c : K[X]).Monic := monic_X_pow_sub_C c (by decide)
    have hdeg_map : (((X ^ 5 - C c : K[X]).map (algebraMap K M))).degree ≠ 0 := by
      rw [degree_eq_natDegree (hg_monic.map _).ne_zero, hg_monic.natDegree_map,
        natDegree_X_pow_sub_C]
      decide
    obtain ⟨z₀, hz₀⟩ := (SplittingField.splits (X ^ 5 - C c)).exists_eval_eq_zero hdeg_map
    have hz₀_pow : z₀ ^ 5 = algebraMap K M c := by
      simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow,
        eval_X, eval_C, sub_eq_zero] using hz₀
    have hz₀_ne : z₀ ≠ 0 := fun hz ↦ by
      rw [hz, zero_pow (by decide : 5 ≠ 0)] at hz₀_pow
      exact hc_ne ((map_eq_zero_iff (algebraMap K M) (algebraMap K M).injective).mp hz₀_pow.symm)
    set w₀ : M := algebraMap K M β / z₀ ^ 3
    have hαM : algebraMap K M α ≠ 0 :=
      (map_ne_zero_iff (algebraMap K M) (algebraMap K M).injective).mpr hα
    have hβM : algebraMap K M β ≠ 0 :=
      (map_ne_zero_iff (algebraMap K M) (algebraMap K M).injective).mpr hβ
    have hz5 : z₀ ^ 5 = -algebraMap K M β ^ 2 / algebraMap K M α := by simpa [c] using hz₀_pow
    have heul_α : -z₀ * w₀ ^ 2 = algebraMap K M α := by
      have hz6 : (z₀ ^ 3) ^ 2 = z₀ * (-algebraMap K M β ^ 2 / algebraMap K M α) := by
        calc (z₀ ^ 3) ^ 2 = z₀ * z₀ ^ 5 := by ring
          _ = z₀ * (-algebraMap K M β ^ 2 / algebraMap K M α) := by rw [hz5]
      dsimp only [w₀]
      rw [div_pow, hz6]
      field_simp [hz₀_ne, hαM]
    have heul_β : z₀ ^ 3 * w₀ = algebraMap K M β :=
      mul_div_cancel₀ _ (pow_ne_zero 3 hz₀_ne)
    have heul_γ : -(z₀ ^ 5 - w₀ ^ 5) = algebraMap K M γ := by
      have hw5 : w₀ ^ 5 = -algebraMap K M α ^ 3 / algebraMap K M β := by
        dsimp only [w₀]
        have hz15 : (z₀ ^ 3) ^ 5 = (-algebraMap K M β ^ 2 / algebraMap K M α) ^ 3 := by
          rw [← pow_mul, show 3 * 5 = 5 * 3 by decide, pow_mul, hz5]
        rw [div_pow, hz15]
        field_simp [hαM, hβM]
      rw [hz5, hw5]
      have h0M : algebraMap K M α ^ 4 +
          algebraMap K M α * algebraMap K M β * algebraMap K M γ -
          algebraMap K M β ^ 3 = 0 := by simpa using congrArg (algebraMap K M) h0
      field_simp [hαM, hβM]
      linear_combination -h0M
    have hmap_eq : f.map (algebraMap K M) =
        ∏ k : Fin 5, (X - C ((algebraMap K M ζ) ^ k.val * z₀ -
          (algebraMap K M ζ) ^ (2 * k.val) * w₀)) := by
      rw [prod_X_sub_C_euler_eq_principalQuintic (cyclotomic_five_algebraMap_eq_zero hζ) z₀ w₀,
        heul_α, heul_β, heul_γ]
      simp [f, map_ofNat]
    have hspM : (f.map (algebraMap K M)).Splits := by
      rw [hmap_eq]
      exact Splits.prod fun _ _ ↦ Splits.X_sub_C _
    let ι : L →ₐ[K] M := IsSplittingField.lift L f hspM
    have hle1 : Module.finrank K L ≤ Module.finrank K M :=
      LinearMap.finrank_le_finrank_of_injective (f := ι.toLinearMap) ι.injective
    have hle2 : Module.finrank K M ≤ 5 := finrank_splittingField_X_pow_five_sub_C_le_five hζ c
    omega

end EulerRadicalQuintic

/-! ### 4. General & Depressed Quintics and Linear Depression -/

section LinearDepression

/-- The general monic quintic polynomial `X ^ 5 + c₄ X ^ 4 + c₃ X ^ 3 + c₂ X ^ 2 + c₁ X + c₀`
over a commutative ring `R`. -/
noncomputable def generalQuintic {R : Type*} [CommRing R] (c₄ c₃ c₂ c₁ c₀ : R) : R[X] :=
  X ^ 5 + C c₄ * X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀

/-- Explicit polynomial expansion of `generalQuintic`. -/
theorem generalQuintic_def {R : Type*} [CommRing R] (c₄ c₃ c₂ c₁ c₀ : R) :
    generalQuintic c₄ c₃ c₂ c₁ c₀ =
      X ^ 5 + C c₄ * X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ := by
  rfl

@[simp, grind =]
theorem eval_generalQuintic {R : Type*} [CommRing R] (c₄ c₃ c₂ c₁ c₀ x : R) :
    (generalQuintic c₄ c₃ c₂ c₁ c₀).eval x =
      x ^ 5 + c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀ := by
  simp [generalQuintic]

@[simp, grind =]
theorem aeval_generalQuintic {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (c₄ c₃ c₂ c₁ c₀ : R) (x : A) :
    aeval x (generalQuintic c₄ c₃ c₂ c₁ c₀) =
      x ^ 5 + algebraMap R A c₄ * x ^ 4 + algebraMap R A c₃ * x ^ 3 +
        algebraMap R A c₂ * x ^ 2 + algebraMap R A c₁ * x + algebraMap R A c₀ := by
  simp [generalQuintic]

/-- `generalQuintic c₄ c₃ c₂ c₁ c₀` is monic over every commutative ring. -/
theorem monic_generalQuintic {R : Type*} [CommRing R] (c₄ c₃ c₂ c₁ c₀ : R) :
    (generalQuintic c₄ c₃ c₂ c₁ c₀).Monic := by
  rw [generalQuintic_def]
  monicity!

@[simp, grind =]
theorem natDegree_generalQuintic {R : Type*} [CommRing R] [Nontrivial R] (c₄ c₃ c₂ c₁ c₀ : R) :
    (generalQuintic c₄ c₃ c₂ c₁ c₀).natDegree = 5 := by
  rw [generalQuintic_def]
  compute_degree!

@[simp, grind =]
theorem map_generalQuintic {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c₄ c₃ c₂ c₁ c₀ : R) :
    (generalQuintic c₄ c₃ c₂ c₁ c₀).map φ =
      generalQuintic (φ c₄) (φ c₃) (φ c₂) (φ c₁) (φ c₀) := by
  simp [generalQuintic]

/-- Every monic polynomial of degree `5` over a commutative ring is `generalQuintic` applied to
its coefficients `coeff 4`, `coeff 3`, `coeff 2`, `coeff 1`, `coeff 0`. -/
theorem eq_generalQuintic_of_monic_of_natDegree_eq_five {R : Type*} [CommRing R] {f : R[X]}
    (hf : f.Monic) (hdeg : f.natDegree = 5) :
    f = generalQuintic (f.coeff 4) (f.coeff 3) (f.coeff 2) (f.coeff 1) (f.coeff 0) := by
  nontriviality R
  ext n
  rcases lt_or_ge n 6 with hn | hn
  · rw [generalQuintic_def]
    have h5 : f.coeff 5 = 1 := by rw [← hdeg]; exact hf.leadingCoeff
    interval_cases n <;> simp [h5]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_generalQuintic]; omega)]

/-- The depressed monic quintic polynomial `X ^ 5 + p X ^ 3 + q X ^ 2 + r X + s` over a
commutative ring `R`. -/
noncomputable def depressedQuintic {R : Type*} [CommRing R] (p q r s : R) : R[X] :=
  X ^ 5 + C p * X ^ 3 + C q * X ^ 2 + C r * X + C s

/-- Explicit polynomial expansion of `depressedQuintic`. -/
theorem depressedQuintic_def {R : Type*} [CommRing R] (p q r s : R) :
    depressedQuintic p q r s = X ^ 5 + C p * X ^ 3 + C q * X ^ 2 + C r * X + C s := by
  rfl

@[simp, grind =]
theorem eval_depressedQuintic {R : Type*} [CommRing R] (p q r s x : R) :
    (depressedQuintic p q r s).eval x = x ^ 5 + p * x ^ 3 + q * x ^ 2 + r * x + s := by
  simp [depressedQuintic]

@[simp, grind =]
theorem aeval_depressedQuintic {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p q r s : R) (x : A) :
    aeval x (depressedQuintic p q r s) =
      x ^ 5 + algebraMap R A p * x ^ 3 + algebraMap R A q * x ^ 2 +
        algebraMap R A r * x + algebraMap R A s := by
  simp [depressedQuintic]

/-- `depressedQuintic p q r s` is monic over every commutative ring. -/
theorem monic_depressedQuintic {R : Type*} [CommRing R] (p q r s : R) :
    (depressedQuintic p q r s).Monic := by
  rw [depressedQuintic_def]
  monicity!

@[simp, grind =]
theorem natDegree_depressedQuintic {R : Type*} [CommRing R] [Nontrivial R] (p q r s : R) :
    (depressedQuintic p q r s).natDegree = 5 := by
  rw [depressedQuintic_def]
  compute_degree!

@[simp, grind =]
theorem map_depressedQuintic {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p q r s : R) :
    (depressedQuintic p q r s).map φ = depressedQuintic (φ p) (φ q) (φ r) (φ s) := by
  simp [depressedQuintic]

@[simp, grind =]
theorem coeff_depressedQuintic_four {R : Type*} [CommRing R] (p q r s : R) :
    (depressedQuintic p q r s).coeff 4 = 0 := by
  simp [depressedQuintic]

/-- Cubic coefficient `p = c₃ - 2 c₄² / 5` of the linearly depressed quintic obtained from
`generalQuintic c₄ c₃ c₂ c₁ c₀` under `X ↦ X - c₄ / 5`. -/
def depressedP {K : Type*} [Field K] (c₄ c₃ : K) : K :=
  c₃ - 2 * c₄ ^ 2 / 5

/-- Explicit formula for `depressedP`. -/
theorem depressedP_def {K : Type*} [Field K] (c₄ c₃ : K) :
    depressedP c₄ c₃ = c₃ - 2 * c₄ ^ 2 / 5 := by
  rfl

/-- Quadratic coefficient `q = c₂ - 3 c₄ c₃ / 5 + 4 c₄³ / 25` of the linearly depressed quintic
obtained from `generalQuintic c₄ c₃ c₂ c₁ c₀` under `X ↦ X - c₄ / 5`. -/
def depressedQ {K : Type*} [Field K] (c₄ c₃ c₂ : K) : K :=
  c₂ - 3 * c₄ * c₃ / 5 + 4 * c₄ ^ 3 / 25

/-- Explicit formula for `depressedQ`. -/
theorem depressedQ_def {K : Type*} [Field K] (c₄ c₃ c₂ : K) :
    depressedQ c₄ c₃ c₂ = c₂ - 3 * c₄ * c₃ / 5 + 4 * c₄ ^ 3 / 25 := by
  rfl

/-- Linear coefficient `r = c₁ - 2 c₄ c₂ / 5 + 3 c₄² c₃ / 25 - 3 c₄⁴ / 125` of the linearly
depressed quintic obtained from `generalQuintic c₄ c₃ c₂ c₁ c₀` under `X ↦ X - c₄ / 5`. -/
def depressedR {K : Type*} [Field K] (c₄ c₃ c₂ c₁ : K) : K :=
  c₁ - 2 * c₄ * c₂ / 5 + 3 * c₄ ^ 2 * c₃ / 25 - 3 * c₄ ^ 4 / 125

/-- Explicit formula for `depressedR`. -/
theorem depressedR_def {K : Type*} [Field K] (c₄ c₃ c₂ c₁ : K) :
    depressedR c₄ c₃ c₂ c₁ = c₁ - 2 * c₄ * c₂ / 5 + 3 * c₄ ^ 2 * c₃ / 25 - 3 * c₄ ^ 4 / 125 := by
  rfl

/-- Constant term `s = c₀ - c₄ c₁ / 5 + c₄² c₂ / 25 - c₄³ c₃ / 125 + 4 c₄⁵ / 3125` of the
linearly depressed quintic obtained from `generalQuintic c₄ c₃ c₂ c₁ c₀` under
`X ↦ X - c₄ / 5`. -/
def depressedS {K : Type*} [Field K] (c₄ c₃ c₂ c₁ c₀ : K) : K :=
  c₀ - c₄ * c₁ / 5 + c₄ ^ 2 * c₂ / 25 - c₄ ^ 3 * c₃ / 125 + 4 * c₄ ^ 5 / 3125

/-- Explicit formula for `depressedS`. -/
theorem depressedS_def {K : Type*} [Field K] (c₄ c₃ c₂ c₁ c₀ : K) :
    depressedS c₄ c₃ c₂ c₁ c₀ =
      c₀ - c₄ * c₁ / 5 + c₄ ^ 2 * c₂ / 25 - c₄ ^ 3 * c₃ / 125 + 4 * c₄ ^ 5 / 3125 := by
  rfl

/-- Over any commutative ring `R`, the Tschirnhaus transform of `f : R[X]` by the linear shift
`X + C t` coincides with `f.comp (X - C t)`. -/
theorem tschirnhausPolynomial_X_add_C {R : Type*} [CommRing R] (f : R[X]) (t : R) :
    f.tschirnhausPolynomial (X + C t) = f.comp (X - C t) := by
  nontriviality R
  have hrew : (C X - (X + C t).map C : R[X][X]) = C (X - C t) - X := by
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, map_sub]
    ring
  have hdeg : (C (X - C t) - X : R[X][X]).natDegree = 1 := by
    rw [show (C (X - C t) - X : R[X][X]) = -(X - C (X - C t)) by ring, natDegree_neg,
      natDegree_X_sub_C]
  rw [tschirnhausPolynomial_def, hrew, hdeg, resultant_C_sub_X_right _ _ _ le_rfl, eval_map,
    eval₂_eq_sum, ← comp_eq_sum_left]

/-- **Linear depression of a general quintic.** Over a field `K` of characteristic zero,
substituting `X - C (c₄ / 5)` into `generalQuintic c₄ c₃ c₂ c₁ c₀` eliminates the quartic term and
yields `depressedQuintic (depressedP c₄ c₃) (depressedQ c₄ c₃ c₂) (depressedR c₄ c₃ c₂ c₁)
(depressedS c₄ c₃ c₂ c₁ c₀)`. -/
theorem generalQuintic_comp_X_sub_C {K : Type*} [Field K] [CharZero K] (c₄ c₃ c₂ c₁ c₀ : K) :
    (generalQuintic c₄ c₃ c₂ c₁ c₀).comp (X - C (c₄ / 5)) =
      depressedQuintic (depressedP c₄ c₃) (depressedQ c₄ c₃ c₂) (depressedR c₄ c₃ c₂ c₁)
        (depressedS c₄ c₃ c₂ c₁ c₀) := by
  have hp : 10 * (c₄ / 5) ^ 2 - 4 * c₄ * (c₄ / 5) + c₃ = depressedP c₄ c₃ := by
    rw [depressedP_def]; ring
  have hq : -10 * (c₄ / 5) ^ 3 + 6 * c₄ * (c₄ / 5) ^ 2 - 3 * c₃ * (c₄ / 5) + c₂ =
      depressedQ c₄ c₃ c₂ := by
    rw [depressedQ_def]; ring
  have hr : 5 * (c₄ / 5) ^ 4 - 4 * c₄ * (c₄ / 5) ^ 3 + 3 * c₃ * (c₄ / 5) ^ 2 -
      2 * c₂ * (c₄ / 5) + c₁ = depressedR c₄ c₃ c₂ c₁ := by
    rw [depressedR_def]; ring
  have hs : -(c₄ / 5) ^ 5 + c₄ * (c₄ / 5) ^ 4 - c₃ * (c₄ / 5) ^ 3 +
      c₂ * (c₄ / 5) ^ 2 - c₁ * (c₄ / 5) + c₀ = depressedS c₄ c₃ c₂ c₁ c₀ := by
    rw [depressedS_def]; ring
  have hc4 : -5 * (c₄ / 5) + c₄ = 0 := by ring
  rw [generalQuintic_def, depressedQuintic_def, ← hp, ← hq, ← hr, ← hs]
  have hC0 : C (-5 * (c₄ / 5) + c₄) = (0 : K[X]) := by rw [hc4, C_0]
  simp only [add_comp, mul_comp, pow_comp, X_comp, C_comp, map_add, map_sub, map_neg, map_mul,
    map_pow, map_ofNat] at hC0 ⊢
  linear_combination hC0 * X ^ 4

/-- Over a field `K` of characteristic zero, the linear Tschirnhaus transform
`X + C (c₄ / 5)` carries `generalQuintic c₄ c₃ c₂ c₁ c₀` to its depressed quintic. -/
theorem generalQuintic_tschirnhausPolynomial_linear {K : Type*} [Field K] [CharZero K]
    (c₄ c₃ c₂ c₁ c₀ : K) :
    (generalQuintic c₄ c₃ c₂ c₁ c₀).tschirnhausPolynomial (X + C (c₄ / 5)) =
      depressedQuintic (depressedP c₄ c₃) (depressedQ c₄ c₃ c₂) (depressedR c₄ c₃ c₂ c₁)
        (depressedS c₄ c₃ c₂ c₁ c₀) := by
  rw [tschirnhausPolynomial_X_add_C, generalQuintic_comp_X_sub_C]

/-- Linear depression preserves splitting fields: `L` is a splitting field of the depressed
quintic if and only if `L` is a splitting field of `generalQuintic c₄ c₃ c₂ c₁ c₀`. -/
theorem isSplittingField_depressedQuintic_iff {K L : Type*} [Field K] [CharZero K] [Field L]
    [Algebra K L] (c₄ c₃ c₂ c₁ c₀ : K) :
    IsSplittingField K L
        (depressedQuintic (depressedP c₄ c₃) (depressedQ c₄ c₃ c₂)
          (depressedR c₄ c₃ c₂ c₁) (depressedS c₄ c₃ c₂ c₁ c₀)) ↔
      IsSplittingField K L (generalQuintic c₄ c₃ c₂ c₁ c₀) := by
  rw [← generalQuintic_comp_X_sub_C, sub_eq_add_neg, ← C_neg]
  exact isSplittingField_comp_X_add_C_iff

private lemma irreducible_comp_X_add_C_iff {K : Type*} [Field K] (f : K[X]) (t : K) :
    Irreducible (f.comp (X + C t)) ↔ Irreducible f := by
  let e : K[X] ≃+* K[X] :=
    { toFun := fun p ↦ p.comp (X + C t)
      invFun := fun p ↦ p.comp (X + C (-t))
      left_inv := fun p ↦ by simp [comp_assoc]
      right_inv := fun p ↦ by simp [comp_assoc]
      map_mul' := fun _ _ ↦ by simp
      map_add' := fun _ _ ↦ by simp }
  exact MulEquiv.irreducible_iff e.toMulEquiv

/-- Linear depression preserves irreducibility over `K`. -/
theorem irreducible_depressedQuintic_iff {K : Type*} [Field K] [CharZero K]
    (c₄ c₃ c₂ c₁ c₀ : K) :
    Irreducible
        (depressedQuintic (depressedP c₄ c₃) (depressedQ c₄ c₃ c₂)
          (depressedR c₄ c₃ c₂ c₁) (depressedS c₄ c₃ c₂ c₁ c₀)) ↔
      Irreducible (generalQuintic c₄ c₃ c₂ c₁ c₀) := by
  rw [← generalQuintic_comp_X_sub_C, sub_eq_add_neg, ← C_neg]
  exact irreducible_comp_X_add_C_iff _ _

/-- Linear depression preserves the polynomial Galois group up to isomorphism. -/
theorem nonempty_mulEquiv_gal_depressedQuintic {K : Type*} [Field K] [CharZero K]
    (c₄ c₃ c₂ c₁ c₀ : K) :
    Nonempty
      ((depressedQuintic (depressedP c₄ c₃) (depressedQ c₄ c₃ c₂)
          (depressedR c₄ c₃ c₂ c₁) (depressedS c₄ c₃ c₂ c₁ c₀)).Gal ≃*
        (generalQuintic c₄ c₃ c₂ c₁ c₀).Gal) := by
  rw [← generalQuintic_tschirnhausPolynomial_linear]
  have hadm : TschirnhausAdmissible (generalQuintic c₄ c₃ c₂ c₁ c₀) (X + C (c₄ / 5)) := by
    rw [tschirnhausAdmissible_iff_injOn (SplittingField.splits _)]
    intro a _ b _ hab
    simp only [map_add, aeval_X, aeval_C] at hab
    exact add_right_cancel hab
  exact hadm.nonempty_mulEquiv_gal

/-- Linear depression preserves transitive-group labels. -/
theorem hasGaloisLabel_depressedQuintic_iff {K : Type*} [Field K] [CharZero K]
    (c₄ c₃ c₂ c₁ c₀ : K) {j : TauCeti.TransitiveGroupIndex 5} :
    TauCeti.HasGaloisLabel
        (depressedQuintic (depressedP c₄ c₃) (depressedQ c₄ c₃ c₂)
          (depressedR c₄ c₃ c₂ c₁) (depressedS c₄ c₃ c₂ c₁ c₀)) j ↔
      TauCeti.HasGaloisLabel (generalQuintic c₄ c₃ c₂ c₁ c₀) j := by
  rw [← generalQuintic_comp_X_sub_C, sub_eq_add_neg, ← C_neg,
    TauCeti.hasGaloisLabel_comp_X_add_C_iff]

end LinearDepression

/-! ### 5. Automatic Admissibility of Non-Constant Prime-Degree Tschirnhaus Transforms -/

section PrimeDegreeTschirnhaus

private lemma aeval_mem_adjoin_simple {K E : Type*} [Field K] [Field E] [Algebra K E]
    (α : E) (T : K[X]) : aeval α T ∈ K⟮α⟯ := by
  let γ : K⟮α⟯ := aeval (AdjoinSimple.gen K α) T
  have hγ : (γ : E) = aeval α T := by
    change K⟮α⟯.val (aeval (AdjoinSimple.gen K α) T) = aeval α T
    rw [← aeval_algHom_apply, IntermediateField.coe_val, AdjoinSimple.coe_gen]
  exact hγ ▸ γ.2

private lemma exists_root_minpoly_tschirnhaus_prime {K : Type*} [Field K] {g T : K[X]}
    (hirr : Irreducible g) (hsep : g.Separable) (hprime : g.natDegree.Prime)
    (hT1 : 1 ≤ T.natDegree) (hTlt : T.natDegree < g.natDegree) :
    ∃ (u : Kˣ) (α : g.SplittingField),
      IsSeparable K α ∧ IsIntegral K (aeval α T) ∧
        (minpoly K α).natDegree = g.natDegree ∧
        K⟮aeval α T⟯ = K⟮α⟯ ∧
        TschirnhausAdmissible g T ∧
        g.tschirnhausPolynomial T = C (u : K) * minpoly K (aeval α T) := by
  set E := g.SplittingField
  have hg0 : g ≠ 0 := hirr.ne_zero
  have hsp : (g.map (algebraMap K E)).Splits := SplittingField.splits g
  have hdeg_map : (g.map (algebraMap K E)).degree ≠ 0 := by
    rw [degree_eq_natDegree (map_ne_zero hg0), natDegree_map]
    exact Nat.cast_ne_zero.mpr hprime.ne_zero
  obtain ⟨α, hα⟩ := hsp.exists_eval_eq_zero hdeg_map
  have haev : aeval α g = 0 := by rwa [← eval_map_algebraMap]
  have hmin : minpoly K α = g * C g.leadingCoeff⁻¹ := (minpoly.eq_of_irreducible hirr haev).symm
  have hlc_ne : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  have hg_eq : g = C g.leadingCoeff * minpoly K α := by
    rw [hmin, mul_comm g, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc_ne, C_1, one_mul]
  have hmin_sep : IsSeparable K α := by
    rw [IsSeparable, hmin]
    exact hsep.mul_unit (isUnit_C.mpr (inv_ne_zero hlc_ne).isUnit)
  have hmin_deg : (minpoly K α).natDegree = g.natDegree := by
    rw [hmin, natDegree_mul hg0 (C_ne_zero.mpr (inv_ne_zero hlc_ne)), natDegree_C, add_zero]
  have hint : IsIntegral K α := hmin_sep.isIntegral
  have : FiniteDimensional K K⟮α⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hmemT : aeval α T ∈ K⟮α⟯ := aeval_mem_adjoin_simple α T
  have hintT : IsIntegral K (aeval α T) :=
    (Algebra.IsIntegral.isIntegral (R := K) (⟨aeval α T, hmemT⟩ : K⟮α⟯)).map K⟮α⟯.val
  have hle : K⟮aeval α T⟯ ≤ K⟮α⟯ := IntermediateField.adjoin_simple_le_iff.mpr hmemT
  have hdvd : Module.finrank K K⟮aeval α T⟯ ∣ g.natDegree := by
    rw [← hmin_deg, ← IntermediateField.adjoin.finrank hint]
    refine ⟨K⟮aeval α T⟯.relfinrank K⟮α⟯, ?_⟩
    rw [← IntermediateField.relfinrank_bot_left K⟮aeval α T⟯,
      ← IntermediateField.relfinrank_bot_left K⟮α⟯]
    exact (IntermediateField.relfinrank_mul_relfinrank bot_le hle).symm
  have hne1 : Module.finrank K K⟮aeval α T⟯ ≠ 1 := by
    intro h1
    have hbot : K⟮aeval α T⟯ = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp
      (hbot ▸ IntermediateField.mem_adjoin_simple_self K (aeval α T))
    have hroot : aeval α (T - C c) = 0 := by simp [← hc]
    have hTc0 : T - C c ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero.mp h0, natDegree_C] at hT1
      omega
    have hdeg_le : (minpoly K α).natDegree ≤ (T - C c).natDegree :=
      natDegree_le_of_dvd (minpoly.dvd K α hroot) hTc0
    have hTc_le : (T - C c).natDegree ≤ T.natDegree :=
      (natDegree_sub_le T (C c)).trans (max_le le_rfl (by simp))
    omega
  have hfin_eq : Module.finrank K K⟮aeval α T⟯ = Module.finrank K K⟮α⟯ := by
    rw [IntermediateField.adjoin.finrank hint, hmin_deg]
    exact (hprime.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  have hadj_eq : K⟮aeval α T⟯ = K⟮α⟯ := IntermediateField.eq_of_le_of_finrank_eq hle hfin_eq
  have hadm_min : TschirnhausAdmissible (minpoly K α) T :=
    (hmin_sep.tschirnhausAdmissible_minpoly_iff_adjoin_eq T).mpr hadj_eq
  have hmin_sp : ((minpoly K α).map (algebraMap K E)).Splits := by
    rw [hmin, Polynomial.map_mul, Polynomial.map_C]
    exact Splits.mul hsp (Splits.C _)
  have hroot_eq : (minpoly K α).rootSet E = g.rootSet E := by
    ext x
    simp [hmin, mem_rootSet, hg0, hlc_ne]
  have hadm : TschirnhausAdmissible g T := by
    rw [tschirnhausAdmissible_iff_injOn hsp, ← hroot_eq]
    exact (tschirnhausAdmissible_iff_injOn hmin_sp).mp hadm_min
  have heq_min : (minpoly K α).tschirnhausPolynomial T = minpoly K (aeval α T) :=
    (hmin_sep.tschirnhausPolynomial_eq_minpoly_iff_tschirnhausAdmissible T).mpr hadm_min
  let m := (C X - T.map C : K[X][X]).natDegree
  let u : Kˣ := Units.mk0 (g.leadingCoeff ^ m) (pow_ne_zero m hlc_ne)
  refine ⟨u, α, hmin_sep, hintT, hmin_deg, hadj_eq, hadm, ?_⟩
  have hmapC : (C g.leadingCoeff * minpoly K α).map C =
      C (C g.leadingCoeff) * (minpoly K α).map C := by rw [Polynomial.map_mul, Polynomial.map_C]
  have hnd : ((C g.leadingCoeff * minpoly K α).map C).natDegree =
      ((minpoly K α).map C).natDegree := by
    rw [natDegree_map_eq_of_injective C_injective, natDegree_map_eq_of_injective C_injective,
      ← hg_eq, hmin_deg]
  rw [tschirnhausPolynomial_def, ← heq_min, tschirnhausPolynomial_def]
  conv_lhs => rw [hg_eq]
  rw [hnd, hmapC, resultant_C_mul_left, ← C_pow]
  rfl

/-- **Automatic admissibility for prime-degree irreducible separable polynomials.** Over any field
`K`, if `g : K[X]` is irreducible and separable of prime degree `g.natDegree.Prime` and `T : K[X]`
satisfies `1 ≤ T.natDegree` and `T.natDegree < g.natDegree`, then `T` separates the roots of `g`
(`Polynomial.TschirnhausAdmissible g T`). -/
theorem tschirnhausAdmissible_of_natDegree_prime {K : Type*} [Field K] {g T : K[X]}
    (hirr : Irreducible g) (hsep : g.Separable) (hprime : g.natDegree.Prime)
    (hT1 : 1 ≤ T.natDegree) (hTlt : T.natDegree < g.natDegree) :
    TschirnhausAdmissible g T := by
  obtain ⟨_, _, _, _, _, _, hadm, _⟩ :=
    exists_root_minpoly_tschirnhaus_prime hirr hsep hprime hT1 hTlt
  exact hadm

/-- Every non-constant degree `< 5` Tschirnhaus transform `T : K[X]` of an irreducible separable
quintic `g : K[X]` is admissible. -/
theorem tschirnhausAdmissible_of_natDegree_eq_five {K : Type*} [Field K] {g T : K[X]}
    (hirr : Irreducible g) (hsep : g.Separable) (hdeg : g.natDegree = 5)
    (hT1 : 1 ≤ T.natDegree) (hTlt : T.natDegree < 5) :
    TschirnhausAdmissible g T :=
  tschirnhausAdmissible_of_natDegree_prime hirr hsep (hdeg ▸ (by decide : Nat.Prime 5))
    hT1 (hdeg.symm ▸ hTlt)

/-- For an irreducible separable quintic `g : K[X]` and `T : K[X]` with `1 ≤ T.natDegree < 5`,
the Tschirnhaus transform `g.tschirnhausPolynomial T` is separable. -/
theorem separable_tschirnhausPolynomial_of_natDegree_eq_five {K : Type*} [Field K] {g T : K[X]}
    (hirr : Irreducible g) (hsep : g.Separable) (hdeg : g.natDegree = 5)
    (hT1 : 1 ≤ T.natDegree) (hTlt : T.natDegree < 5) :
    (g.tschirnhausPolynomial T).Separable :=
  (separable_tschirnhausPolynomial_iff hirr.ne_zero T).mpr
    ⟨hsep, tschirnhausAdmissible_of_natDegree_eq_five hirr hsep hdeg hT1 hTlt⟩

/-- For an irreducible separable quintic `g : K[X]` and `T : K[X]` with `1 ≤ T.natDegree < 5`,
the Tschirnhaus transform `g.tschirnhausPolynomial T` is irreducible over `K`. -/
theorem irreducible_tschirnhausPolynomial_of_natDegree_eq_five {K : Type*} [Field K] {g T : K[X]}
    (hirr : Irreducible g) (hsep : g.Separable) (hdeg : g.natDegree = 5)
    (hT1 : 1 ≤ T.natDegree) (hTlt : T.natDegree < 5) :
    Irreducible (g.tschirnhausPolynomial T) := by
  obtain ⟨u, α, -, hintT, -, -, -, hEq⟩ :=
    exists_root_minpoly_tschirnhaus_prime hirr hsep (hdeg ▸ (by decide : Nat.Prime 5))
      hT1 (hdeg.symm ▸ hTlt)
  rw [hEq]
  have hassoc : Associated (minpoly K (aeval α T)) (C (u : K) * minpoly K (aeval α T)) :=
    ⟨(isUnit_C.mpr u.isUnit).unit, by simp [mul_comm]⟩
  exact hassoc.irreducible (minpoly.irreducible hintT)

/-- For an irreducible separable quintic `g : K[X]` and `T : K[X]` with `1 ≤ T.natDegree < 5`,
the Tschirnhaus transform `g.tschirnhausPolynomial T` has degree `5`. -/
theorem natDegree_tschirnhausPolynomial_of_natDegree_eq_five {K : Type*} [Field K] {g T : K[X]}
    (hirr : Irreducible g) (hsep : g.Separable) (hdeg : g.natDegree = 5)
    (hT1 : 1 ≤ T.natDegree) (hTlt : T.natDegree < 5) :
    (g.tschirnhausPolynomial T).natDegree = 5 := by
  obtain ⟨u, α, hsepα, hintT, hmin_deg, hadj_eq, -, hEq⟩ :=
    exists_root_minpoly_tschirnhaus_prime hirr hsep (hdeg ▸ (by decide : Nat.Prime 5))
      hT1 (hdeg.symm ▸ hTlt)
  rw [hEq, natDegree_C_mul u.ne_zero, ← IntermediateField.adjoin.finrank hintT, hadj_eq,
    IntermediateField.adjoin.finrank hsepα.isIntegral, hmin_deg, hdeg]

/-- For an irreducible separable quintic `g : K[X]` and `T : K[X]` with `1 ≤ T.natDegree < 5`,
every splitting field `L / K` of `g` is also a splitting field of `g.tschirnhausPolynomial T`. -/
theorem isSplittingField_tschirnhausPolynomial_of_natDegree_eq_five {K L : Type*} [Field K]
    [Field L] [Algebra K L] {g T : K[X]} [IsSplittingField K L g]
    (hirr : Irreducible g) (hsep : g.Separable) (hdeg : g.natDegree = 5)
    (hT1 : 1 ≤ T.natDegree) (hTlt : T.natDegree < 5) :
    IsSplittingField K L (g.tschirnhausPolynomial T) :=
  (tschirnhausAdmissible_of_natDegree_eq_five hirr hsep hdeg hT1 hTlt).isSplittingField hsep

end PrimeDegreeTschirnhaus

/-! ### 6. Quadratic Tschirnhaus Principal Reduction & Pure Galois Realization -/

section QuadraticTschirnhaus

/-- The quadratic Tschirnhaus radicand `9 q² / (4 p²) + 3 p / 5 - 2 r / p` whose square root `δ`
eliminates the cubic term of the depressed quintic `X ^ 5 + p X ^ 3 + q X ^ 2 + r X + s` when
`p ≠ 0`. -/
def tschirnhausDeltaSq {K : Type*} [Field K] (p q r : K) : K :=
  9 * q ^ 2 / (4 * p ^ 2) + 3 * p / 5 - 2 * r / p

/-- Explicit formula for `tschirnhausDeltaSq`. -/
theorem tschirnhausDeltaSq_def {K : Type*} [Field K] (p q r : K) :
    tschirnhausDeltaSq p q r = 9 * q ^ 2 / (4 * p ^ 2) + 3 * p / 5 - 2 * r / p := by
  rfl

/-- **Explicit quadratic Tschirnhaus resultant formula for depressed quintics.** Over any
commutative ring `R`, the Tschirnhaus transform of `X ^ 5 + p X ^ 3 + q X ^ 2 + r X + s` by the
monic quadratic `X ^ 2 - a X - b` equals `(X + C b) * u₁ ^ 2 - C a * u₀ * u₁ - u₀ ^ 2`, where
`u₁` and `u₀` are the linear-remainder polynomials of `Z ^ 5 + p Z ^ 3 + q Z ^ 2 + r Z + s`
modulo `Z ^ 2 - a Z - (X + b)`. -/
theorem depressedQuintic_tschirnhausPolynomial_quadratic {R : Type*} [CommRing R]
    (p q r s a b : R) :
    (X ^ 5 + C p * X ^ 3 + C q * X ^ 2 + C r * X + C s).tschirnhausPolynomial
        (X ^ 2 - C a * X - C b) =
      let u : R[X] := X + C b
      let u₁ : R[X] := C a ^ 4 + 3 * C a ^ 2 * u + u ^ 2 + C p * (C a ^ 2 + u) + C q * C a + C r
      let u₀ : R[X] := C a ^ 3 * u + 2 * C a * u ^ 2 + C p * C a * u + C q * u + C s
      u * u₁ ^ 2 - C a * u₀ * u₁ - u₀ ^ 2 := by
  nontriviality R
  set f : R[X] := X ^ 5 + C p * X ^ 3 + C q * X ^ 2 + C r * X + C s
  set T : R[X] := X ^ 2 - C a * X - C b
  have hf_mon : f.Monic := monic_depressedQuintic p q r s
  have hf_deg : f.natDegree = 5 := natDegree_depressedQuintic p q r s
  have hT_deg : T.natDegree ≤ 2 := by dsimp only [T]; compute_degree!
  rw [tschirnhausPolynomial_eq_resultant hf_mon T hT_deg, hf_deg]
  set u : R[X] := X + C b
  set u₁ : R[X] := C a ^ 4 + 3 * C a ^ 2 * u + u ^ 2 + C p * (C a ^ 2 + u) + C q * C a + C r
  set u₀ : R[X] := C a ^ 3 * u + 2 * C a * u ^ 2 + C p * C a * u + C q * u + C s
  set B : R[X][X] := C X - T.map C
  have hB : B = C u + C (C a) * X - X ^ 2 := by
    simp only [B, T, u, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, map_add]
    ring
  have hB_deg : B.natDegree ≤ 2 := by rw [hB]; compute_degree!
  set Q : R[X][X] := -(X ^ 3 + C (C a) * X ^ 2 + C (C a ^ 2 + u + C p) * X +
    C (C a ^ 3 + 2 * C a * u + C p * C a + C q))
  have hQ_deg : Q.natDegree + 2 ≤ 5 := by
    dsimp only [Q]
    rw [natDegree_neg]
    have hle : (X ^ 3 + C (C a) * X ^ 2 + C (C a ^ 2 + u + C p) * X +
        C (C a ^ 3 + 2 * C a * u + C p * C a + C q) : R[X][X]).natDegree ≤ 3 := by
      compute_degree!
    omega
  set R_rem : R[X][X] := C u₁ * X + C u₀
  have hR_deg : R_rem.natDegree ≤ 1 := by dsimp only [R_rem]; compute_degree!
  have hdiv : f.map C = R_rem + B * Q := by
    simp only [f, R_rem, Q, hB, u₁, u₀, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_add,
      map_mul, map_pow, map_ofNat]
    ring
  rw [hdiv, resultant_add_mul_left _ _ _ _ _ hQ_deg hB_deg, show (5 : ℕ) = 1 + 4 by rfl,
    resultant_add_left_deg _ _ _ _ _ hR_deg]
  have hB2 : B.coeff 2 = -1 := by rw [hB]; simp
  rw [hB2]
  have hsign : (-1 : R[X]) ^ (2 * 4) * (-1 : R[X]) ^ 4 = 1 := by norm_num
  rw [hsign, one_mul, resultant, Matrix.det_fin_three]
  have hs00 : sylvester R_rem B 1 2 0 0 = u := by
    rw [sylvester_apply_of_lt R_rem B 0 0 (by decide)]; simp [hB]
  have hs01 : sylvester R_rem B 1 2 0 1 = u₀ := by
    rw [sylvester_apply_of_le R_rem B 0 1 (by decide)]; simp [R_rem]
  have hs02 : sylvester R_rem B 1 2 0 2 = 0 := by
    rw [sylvester_apply_of_le R_rem B 0 2 (by decide)]; simp
  have hs10 : sylvester R_rem B 1 2 1 0 = C a := by
    rw [sylvester_apply_of_lt R_rem B 1 0 (by decide)]; simp [hB]
  have hs11 : sylvester R_rem B 1 2 1 1 = u₁ := by
    rw [sylvester_apply_of_le R_rem B 1 1 (by decide)]; simp [R_rem]
  have hs12 : sylvester R_rem B 1 2 1 2 = u₀ := by
    rw [sylvester_apply_of_le R_rem B 1 2 (by decide)]; simp [R_rem]
  have hs20 : sylvester R_rem B 1 2 2 0 = -1 := by
    rw [sylvester_apply_of_lt R_rem B 2 0 (by decide)]; simp [hB]
  have hs21 : sylvester R_rem B 1 2 2 1 = 0 := by
    rw [sylvester_apply_of_le R_rem B 2 1 (by decide)]; simp
  have hs22 : sylvester R_rem B 1 2 2 2 = u₁ := by
    rw [sylvester_apply_of_le R_rem B 2 2 (by decide)]; simp [R_rem]
  rw [hs00, hs01, hs02, hs10, hs11, hs12, hs20, hs21, hs22]
  ring

private lemma quadratic_tschirnhaus_quintic_expand {R : Type*} [CommRing R]
    (p q r s a b : R) :
    (X ^ 5 + C p * X ^ 3 + C q * X ^ 2 + C r * X + C s).tschirnhausPolynomial
        (X ^ 2 - C a * X - C b) =
      let d₁ := 3 * a ^ 2 + 2 * b + p
      let w₁ := a ^ 4 + (3 * a ^ 2 + p) * b + b ^ 2 + p * a ^ 2 + q * a + r
      let d₀ := a ^ 3 + 4 * a * b + p * a + q
      let w₀ := (a ^ 3 + p * a + q) * b + 2 * a * b ^ 2 + s
      X ^ 5 + C (5 * b + 2 * p) * X ^ 4 +
        C (10 * b ^ 2 + 8 * p * b + p * a ^ 2 - 3 * q * a + p ^ 2 + 2 * r) * X ^ 3 +
        C (b * (d₁ ^ 2 + 2 * w₁) + 2 * d₁ * w₁ - a * (2 * a * w₁ + d₀ * d₁ + w₀) -
            (4 * a * w₀ + d₀ ^ 2)) * X ^ 2 +
        C (2 * b * d₁ * w₁ + w₁ ^ 2 - a * (d₀ * w₁ + d₁ * w₀) - 2 * d₀ * w₀) * X +
        C (b * w₁ ^ 2 - a * w₀ * w₁ - w₀ ^ 2) := by
  rw [depressedQuintic_tschirnhausPolynomial_quadratic]
  dsimp only
  set d₁ : R := 3 * a ^ 2 + 2 * b + p
  set w₁ : R := a ^ 4 + (3 * a ^ 2 + p) * b + b ^ 2 + p * a ^ 2 + q * a + r
  set d₀ : R := a ^ 3 + 4 * a * b + p * a + q
  set w₀ : R := (a ^ 3 + p * a + q) * b + 2 * a * b ^ 2 + s
  have hu₁ : C a ^ 4 + 3 * C a ^ 2 * (X + C b) + (X + C b) ^ 2 + C p * (C a ^ 2 + (X + C b)) +
      C q * C a + C r = X ^ 2 + C d₁ * X + C w₁ := by
    simp only [d₁, w₁, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hu₀ : C a ^ 3 * (X + C b) + 2 * C a * (X + C b) ^ 2 + C p * C a * (X + C b) +
      C q * (X + C b) + C s = C (2 * a) * X ^ 2 + C d₀ * X + C w₀ := by
    simp only [d₀, w₀, map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hu₁, hu₀]
  have hc3 : 2 * b * d₁ + d₁ ^ 2 + 2 * w₁ - a * (2 * a * d₁ + d₀) - 4 * a * d₀ =
      10 * b ^ 2 + 8 * p * b + p * a ^ 2 - 3 * q * a + p ^ 2 + 2 * r := by
    dsimp only [d₁, w₁, d₀]
    ring
  have hc4 : b + 2 * d₁ - 2 * a ^ 2 - 4 * a ^ 2 = 5 * b + 2 * p := by
    dsimp only [d₁]
    ring
  rw [← hc4, ← hc3]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

/-- **Square Tschirnhaus transform of a `β = 0` principal quintic.** Over any commutative ring `R`,
the Tschirnhaus transform of `X ^ 5 + 5 α X ^ 2 + γ` by `X ^ 2` is the principal quintic
`X ^ 5 - 25 α² X ^ 2 - 10 α γ X - γ²`. -/
theorem tschirnhausPolynomial_X_sq_of_beta_eq_zero {R : Type*} [CommRing R] (α γ : R) :
    (X ^ 5 + C (5 * α) * X ^ 2 + C γ).tschirnhausPolynomial (X ^ 2) =
      X ^ 5 + C (-25 * α ^ 2) * X ^ 2 + C (-10 * α * γ) * X + C (-γ ^ 2) := by
  have hf : (X ^ 5 + C (5 * α) * X ^ 2 + C γ : R[X]) =
      X ^ 5 + C 0 * X ^ 3 + C (5 * α) * X ^ 2 + C 0 * X + C γ := by simp
  have hT : (X ^ 2 : R[X]) = X ^ 2 - C 0 * X - C 0 := by simp
  conv_lhs =>
    rw [hf]
    arg 2
    rw [hT]
  rw [depressedQuintic_tschirnhausPolynomial_quadratic]
  dsimp only
  simp only [C_0, add_zero, zero_mul, mul_zero, zero_pow (by decide : 4 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), zero_add,
    map_neg, map_mul, map_pow, map_ofNat]
  ring

/-- Over a field `K` of characteristic zero, the quadratic Tschirnhaus transform
`T = X ^ 2 - C a * X - C (-2 * p / 5)` of `g = X ^ 5 + C p * X ^ 3 + C q * X ^ 2 + C r * X + C s`
has vanishing quartic coefficient `(g.tschirnhausPolynomial T).coeff 4 = 0` for every `a : K`. -/
theorem coeff_four_tschirnhausPolynomial_quadratic_eq_zero {K : Type*} [Field K] [CharZero K]
    (p q r s a : K) :
    ((X ^ 5 + C p * X ^ 3 + C q * X ^ 2 + C r * X + C s).tschirnhausPolynomial
      (X ^ 2 - C a * X - C (-2 * p / 5))).coeff 4 = 0 := by
  rw [quadratic_tschirnhaus_quintic_expand]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, OfNat.ofNat_ne_zero,
    ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, Nat.reduceEqDiff]
  ring

/-- Over a field `K` of characteristic zero, if `p ≠ 0` and `δ ^ 2 = tschirnhausDeltaSq p q r`,
setting `a = 3 * q / (2 * p) + δ` and `b = -2 * p / 5` makes the cubic coefficient
`((X ^ 5 + C p * X ^ 3 + C q * X ^ 2 + C r * X + C s).tschirnhausPolynomial
(X ^ 2 - C a * X - C b)).coeff 3` vanish. -/
theorem coeff_three_tschirnhausPolynomial_quadratic_eq_zero {K : Type*} [Field K] [CharZero K]
    {p q r s δ : K} (hp : p ≠ 0) (hδ : δ ^ 2 = tschirnhausDeltaSq p q r) :
    ((X ^ 5 + C p * X ^ 3 + C q * X ^ 2 + C r * X + C s).tschirnhausPolynomial
      (X ^ 2 - C (3 * q / (2 * p) + δ) * X - C (-2 * p / 5))).coeff 3 = 0 := by
  rw [quadratic_tschirnhaus_quintic_expand]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, OfNat.ofNat_ne_zero,
    ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, Nat.reduceEqDiff]
  rw [tschirnhausDeltaSq_def] at hδ
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h5 : (5 : K) ≠ 0 := by norm_num
  field_simp [hp, h2, h5] at hδ ⊢
  linear_combination 5 * hδ

private lemma eq_principalQuintic_of_coeff_four_three_eq_zero {K : Type*} [Field K] [CharZero K]
    {h : K[X]} (hmon : h.Monic) (hdeg : h.natDegree = 5) (hc4 : h.coeff 4 = 0)
    (hc3 : h.coeff 3 = 0) :
    h = X ^ 5 + C (5 * (h.coeff 2 / 5)) * X ^ 2 + C (5 * (h.coeff 1 / 5)) * X + C (h.coeff 0) := by
  have hgen := eq_generalQuintic_of_monic_of_natDegree_eq_five hmon hdeg
  rw [hc4, hc3, generalQuintic_def] at hgen
  have h2 : 5 * (h.coeff 2 / 5) = h.coeff 2 := by ring
  have h1 : 5 * (h.coeff 1 / 5) = h.coeff 1 := by ring
  rw [h2, h1]
  simpa using hgen

/-- Given a depressed quintic `g = X ^ 5 + p X ^ 3 + q X ^ 2 + r X + s : K[X]` over a field `K`
of characteristic zero containing a primitive fifth root of unity and an element `δ : K` satisfying
`p ≠ 0 → δ ^ 2 = tschirnhausDeltaSq p q r`, if `L / K` is a splitting field of `g` with
`Gal(L / K) ≃* A₅`, then there exist `α, β, γ : K` with `β ≠ 0` such that
`X ^ 5 + 5 α X ^ 2 + 5 β X + γ` is irreducible over `K` and has `L` as a splitting field over
`K`. -/
theorem exists_principalQuintic_with_beta_ne_zero_of_depressedQuintic {K L : Type*} [Field K]
    [CharZero K] [Field L] [Algebra K L] {p q r s : K}
    [IsSplittingField K L (X ^ 5 + C p * X ^ 3 + C q * X ^ 2 + C r * X + C s)]
    (hgal : Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5)))
    (hζ : ∃ ζ : K, IsPrimitiveRoot ζ 5) {δ : K}
    (hδ : p ≠ 0 → δ ^ 2 = tschirnhausDeltaSq p q r) :
    ∃ α β γ : K, β ≠ 0 ∧
      Irreducible (X ^ 5 + C (5 * α) * X ^ 2 + C (5 * β) * X + C γ) ∧
      IsSplittingField K L (X ^ 5 + C (5 * α) * X ^ 2 + C (5 * β) * X + C γ) := by
  obtain ⟨ζ, hζ5⟩ := hζ
  set g : K[X] := X ^ 5 + C p * X ^ 3 + C q * X ^ 2 + C r * X + C s
  have hg_mon : g.Monic := monic_depressedQuintic p q r s
  have hg_deg : g.natDegree = 5 := natDegree_depressedQuintic p q r s
  have hg_sep : g.Separable := separable_of_isSplittingField_alternatingFive hg_deg hgal
  have hg_irr : Irreducible g := irreducible_of_isSplittingField_alternatingFive hg_deg hgal
  have hprin : ∃ α₀ β₀ γ₀ : K,
      Irreducible (X ^ 5 + C (5 * α₀) * X ^ 2 + C (5 * β₀) * X + C γ₀) ∧
      IsSplittingField K L (X ^ 5 + C (5 * α₀) * X ^ 2 + C (5 * β₀) * X + C γ₀) := by
    by_cases hp : p = 0
    · refine ⟨q / 5, r / 5, s, ?_⟩
      have hg_eq : g = X ^ 5 + C (5 * (q / 5)) * X ^ 2 + C (5 * (r / 5)) * X + C s := by
        have hq5 : 5 * (q / 5) = q := by ring
        have hr5 : 5 * (r / 5) = r := by ring
        rw [hq5, hr5]
        simp [g, hp]
      rw [← hg_eq]
      exact ⟨hg_irr, inferInstance⟩
    · set a : K := 3 * q / (2 * p) + δ
      set b : K := -2 * p / 5
      set T : K[X] := X ^ 2 - C a * X - C b
      have hT_deg : T.natDegree = 2 := by dsimp only [T]; compute_degree!
      have hT1 : 1 ≤ T.natDegree := by omega
      have hTlt : T.natDegree < 5 := by omega
      set h : K[X] := g.tschirnhausPolynomial T
      have hh_mon : h.Monic := monic_tschirnhausPolynomial hg_mon T
      have hh_deg : h.natDegree = 5 := natDegree_tschirnhausPolynomial hg_mon T ▸ hg_deg
      have hh_irr : Irreducible h :=
        irreducible_tschirnhausPolynomial_of_natDegree_eq_five hg_irr hg_sep hg_deg hT1 hTlt
      have hh_sp : IsSplittingField K L h :=
        isSplittingField_tschirnhausPolynomial_of_natDegree_eq_five hg_irr hg_sep hg_deg hT1 hTlt
      have hc4 : h.coeff 4 = 0 := coeff_four_tschirnhausPolynomial_quadratic_eq_zero p q r s a
      have hc3 : h.coeff 3 = 0 := coeff_three_tschirnhausPolynomial_quadratic_eq_zero hp (hδ hp)
      have hh_eq := eq_principalQuintic_of_coeff_four_three_eq_zero hh_mon hh_deg hc4 hc3
      exact ⟨h.coeff 2 / 5, h.coeff 1 / 5, h.coeff 0, hh_eq ▸ hh_irr, hh_eq ▸ hh_sp⟩
  obtain ⟨α₀, β₀, γ₀, hh_irr, hh_sp⟩ := hprin
  by_cases hβ₀ : β₀ ≠ 0
  · exact ⟨α₀, β₀, γ₀, hβ₀, hh_irr, hh_sp⟩
  · push Not at hβ₀
    have : IsSplittingField K L (X ^ 5 + C (5 * α₀) * X ^ 2 + C (5 * β₀) * X + C γ₀) := hh_sp
    have hα₀ : α₀ ≠ 0 := by
      have heul := euler_exclusion_of_isSplittingField_alternatingFive (L := L)
        (α := α₀) (β := β₀) (γ := γ₀) hζ5 hgal
      rw [hβ₀] at heul
      intro h0
      apply heul
      rw [h0]; ring
    have h0_irr : Irreducible (X ^ 5 + C (5 * α₀) * X ^ 2 + C γ₀ : K[X]) := by
      simpa [hβ₀] using hh_irr
    have h0_sp : IsSplittingField K L (X ^ 5 + C (5 * α₀) * X ^ 2 + C γ₀) := by
      simpa [hβ₀] using hh_sp
    have hγ₀ : γ₀ ≠ 0 := fun hγ ↦ by
      rw [hγ, C_0, add_zero] at h0_irr
      have hfac : (X ^ 5 + C (5 * α₀) * X ^ 2 : K[X]) = X ^ 2 * (X ^ 3 + C (5 * α₀)) := by ring
      rcases h0_irr.isUnit_or_isUnit hfac with hu | hu
      · have := natDegree_eq_zero_of_isUnit hu; simp at this
      · have hd : (X ^ 3 + C (5 * α₀) : K[X]).natDegree = 3 := by compute_degree!
        have := natDegree_eq_zero_of_isUnit hu; omega
    set h₀ : K[X] := X ^ 5 + C (5 * α₀) * X ^ 2 + C γ₀
    have : IsSplittingField K L h₀ := h0_sp
    have hh₀_deg : h₀.natDegree = 5 := by dsimp only [h₀]; compute_degree!
    have hh₀_sep : h₀.Separable := h0_irr.separable
    have hX2_deg : (X ^ 2 : K[X]).natDegree = 2 := natDegree_X_pow 2
    have h2_irr : Irreducible (h₀.tschirnhausPolynomial (X ^ 2)) :=
      irreducible_tschirnhausPolynomial_of_natDegree_eq_five h0_irr hh₀_sep hh₀_deg
        (by omega) (by omega)
    have h2_sp : IsSplittingField K L (h₀.tschirnhausPolynomial (X ^ 2)) :=
      isSplittingField_tschirnhausPolynomial_of_natDegree_eq_five (L := L) h0_irr hh₀_sep hh₀_deg
        (by omega) (by omega)
    have hsq_eq : h₀.tschirnhausPolynomial (X ^ 2) =
        X ^ 5 + C (5 * (-5 * α₀ ^ 2)) * X ^ 2 + C (5 * (-2 * α₀ * γ₀)) * X + C (-γ₀ ^ 2) := by
      have h1 : -25 * α₀ ^ 2 = 5 * (-5 * α₀ ^ 2) := by ring
      have h2 : -10 * α₀ * γ₀ = 5 * (-2 * α₀ * γ₀) := by ring
      rw [tschirnhausPolynomial_X_sq_of_beta_eq_zero, h1, h2]
    refine ⟨-5 * α₀ ^ 2, -2 * α₀ * γ₀, -γ₀ ^ 2, ?_, hsq_eq ▸ h2_irr, hsq_eq ▸ h2_sp⟩
    exact mul_ne_zero (mul_ne_zero (by norm_num) hα₀) hγ₀

/-- **Principal quintic Tschirnhaus reduction with `β ≠ 0`.** Let `K` be a field of characteristic
zero containing a primitive fifth root of unity, let `f = generalQuintic c₄ c₃ c₂ c₁ c₀ : K[X]`,
let `L / K` be a splitting field of `f` with `Gal(L / K) ≃* A₅`, and let `δ : K` satisfy
`depressedP c₄ c₃ ≠ 0 → δ ^ 2 = tschirnhausDeltaSq (depressedP c₄ c₃) (depressedQ c₄ c₃ c₂)
(depressedR c₄ c₃ c₂ c₁)`. Then there exist `α, β, γ : K` with `β ≠ 0` such that the principal
quintic `X ^ 5 + 5 α X ^ 2 + 5 β X + γ` is irreducible over `K` and has `L` as a splitting field
over `K`. -/
theorem exists_principalQuintic_with_beta_ne_zero_isSplittingField {K L : Type*} [Field K]
    [CharZero K] [Field L] [Algebra K L] {c₄ c₃ c₂ c₁ c₀ : K}
    [IsSplittingField K L (generalQuintic c₄ c₃ c₂ c₁ c₀)]
    (hgal : Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5)))
    (hζ : ∃ ζ : K, IsPrimitiveRoot ζ 5) {δ : K}
    (hδ : depressedP c₄ c₃ ≠ 0 →
      δ ^ 2 = tschirnhausDeltaSq (depressedP c₄ c₃) (depressedQ c₄ c₃ c₂)
        (depressedR c₄ c₃ c₂ c₁)) :
    ∃ α β γ : K, β ≠ 0 ∧
      Irreducible (X ^ 5 + C (5 * α) * X ^ 2 + C (5 * β) * X + C γ) ∧
      IsSplittingField K L (X ^ 5 + C (5 * α) * X ^ 2 + C (5 * β) * X + C γ) := by
  have : IsSplittingField K L
      (X ^ 5 + C (depressedP c₄ c₃) * X ^ 3 + C (depressedQ c₄ c₃ c₂) * X ^ 2 +
        C (depressedR c₄ c₃ c₂ c₁) * X + C (depressedS c₄ c₃ c₂ c₁ c₀)) := by
    rw [← depressedQuintic_def]
    exact (isSplittingField_depressedQuintic_iff c₄ c₃ c₂ c₁ c₀).mpr inferInstance
  exact exists_principalQuintic_with_beta_ne_zero_of_depressedQuintic
    (s := depressedS c₄ c₃ c₂ c₁ c₀) hgal hζ hδ

end QuadraticTschirnhaus

/-! ### 7. Pure Galois-Extension Depressed Quintic Realization -/

section GaloisRealization

/-- **Depressed quintic realization of an `A₅`-Galois extension.** Let `L / K` be a Galois field
extension over a field `K` of characteristic zero with `Gal(L / K) ≃* alternatingGroup (Fin 5)`.
Then there exist `p, q, r, s : K` such that the depressed quintic
`X ^ 5 + p X ^ 3 + q X ^ 2 + r X + s` is irreducible over `K` and has `L` as a splitting field
over `K`. -/
theorem exists_depressedQuintic_isSplittingField_of_galois_alternatingFive {K L : Type*}
    [Field K] [CharZero K] [Field L] [Algebra K L] [IsGalois K L]
    (hgal : Nonempty (Gal(L/K) ≃* alternatingGroup (Fin 5))) :
    ∃ p q r s : K,
      Irreducible (X ^ 5 + C p * X ^ 3 + C q * X ^ 2 + C r * X + C s) ∧
      IsSplittingField K L (X ^ 5 + C p * X ^ 3 + C q * X ^ 2 + C r * X + C s) := by
  obtain ⟨e⟩ := hgal
  have : Finite Gal(L/K) := Finite.of_equiv _ e.symm.toEquiv
  have hF_eq : IntermediateField.fixedField (⊤ : Subgroup Gal(L/K)) = ⊥ := by
    rw [← IntermediateField.fixingSubgroup_bot, InfiniteGalois.fixedField_fixingSubgroup]
  have : FiniteDimensional K (IntermediateField.fixedField (⊤ : Subgroup Gal(L/K))) := by
    rw [hF_eq]; infer_instance
  have : FiniteDimensional K L :=
    Module.Finite.trans (IntermediateField.fixedField (⊤ : Subgroup Gal(L/K))) L
  set S₀ : Subgroup (alternatingGroup (Fin 5)) :=
    MulAction.stabilizer (alternatingGroup (Fin 5)) (0 : Fin 5)
  have htrans : MulAction.IsPretransitive (alternatingGroup (Fin 5)) (Fin 5) :=
    alternatingGroup.isPretransitive_of_three_le_card (Fin 5) (by simp)
  have horb : MulAction.orbit (alternatingGroup (Fin 5)) (0 : Fin 5) = Set.univ :=
    Set.eq_univ_of_forall fun i ↦ htrans.exists_smul_eq (0 : Fin 5) i
  have hS₀_idx : S₀.index = 5 := by
    rw [MulAction.index_stabilizer, horb, Set.ncard_univ, Nat.card_fin]
  set H : Subgroup Gal(L/K) := S₀.comap e.toMonoidHom
  let eH : H ≃ S₀ :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by simp [H, y.2]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  have hH_card : Nat.card H = 12 := by
    have hcard_eq : Nat.card H = Nat.card S₀ := Nat.card_congr eH
    have hS₀_mul : S₀.index * Nat.card S₀ = 60 := by
      rw [Subgroup.index_mul_card, natCard_alternatingGroup_five]
    rw [hS₀_idx] at hS₀_mul
    omega
  set E : IntermediateField K L := IntermediateField.fixedField H
  have hE_finrank : Module.finrank K E = 5 := by
    have hmul := Module.finrank_mul_finrank K E L
    have hEL : Module.finrank E L = Nat.card H := IntermediateField.finrank_fixedField_eq_card H
    have hKL : Module.finrank K L = 60 := by
      rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv, natCard_alternatingGroup_five]
    rw [hEL, hH_card, hKL] at hmul
    omega
  obtain ⟨x₀, hx₀⟩ := Field.exists_primitive_element K E
  set x : L := (x₀ : L)
  have hxE : K⟮x⟯ = E := by
    have hmap := congrArg (IntermediateField.map E.val) hx₀
    rwa [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.coe_val,
      ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val] at hmap
  have hx_int : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  set f₀ : K[X] := minpoly K x
  have hf₀_mon : f₀.Monic := minpoly.monic hx_int
  have hf₀_irr : Irreducible f₀ := minpoly.irreducible hx_int
  have hf₀_deg : f₀.natDegree = 5 := by
    rw [← IntermediateField.adjoin.finrank hx_int, hxE, hE_finrank]
  have hf₀_sp : (f₀.map (algebraMap K L)).Splits := Normal.splits inferInstance x
  have hL_sp : IsSplittingField K L f₀ := by
    refine ⟨hf₀_sp, ?_⟩
    rw [← IntermediateField.adjoin_eq_top_iff]
    set M : IntermediateField K L := IntermediateField.adjoin K (f₀.rootSet L)
    have hfix_bot : M.fixingSubgroup = ⊥ := by
      rw [eq_bot_iff]
      intro σ hσ
      rw [Subgroup.mem_bot]
      apply e.injective
      rw [map_one]
      apply Subtype.ext
      apply Equiv.Perm.ext
      intro i
      obtain ⟨g, rfl⟩ := htrans.exists_smul_eq (0 : Fin 5) i
      let τ : Gal(L/K) := e.symm g
      have hx_root : x ∈ f₀.rootSet L :=
        mem_rootSet.mpr ⟨hf₀_irr.ne_zero, minpoly.aeval K x⟩
      have hτx_mem : τ x ∈ M :=
        IntermediateField.subset_adjoin K (f₀.rootSet L) (rootSet_mapsTo τ.toAlgHom hx_root)
      have hσ_τx : σ (τ x) = τ x :=
        (mem_fixingSubgroup_iff Gal(L/K)).mp hσ (τ x) hτx_mem
      have hconj_fix : (τ⁻¹ * σ * τ) x = x := by simp [AlgEquiv.mul_apply, hσ_τx]
      have hconj_H : τ⁻¹ * σ * τ ∈ H := by
        have hE_fix : E.fixingSubgroup = H := IntermediateField.fixingSubgroup_fixedField H
        rw [← hE_fix, ← hxE, IntermediateField.fixingSubgroup_adjoin_simple,
          MulAction.mem_stabilizer_iff]
        exact hconj_fix
      have hconj_S₀ : g⁻¹ * e σ * g ∈ S₀ := by
        have hm : e (τ⁻¹ * σ * τ) ∈ S₀ := hconj_H
        simpa [τ, map_mul, map_inv] using hm
      have h0_fix : ((g⁻¹ * e σ * g : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) 0 = 0 :=
        hconj_S₀
      have hperm := congrArg (g : Equiv.Perm (Fin 5)) h0_fix
      simpa [Subgroup.coe_mul, Equiv.Perm.mul_apply, Subgroup.smul_def, Equiv.Perm.smul_def]
        using hperm
    rw [← IsGalois.fixedField_fixingSubgroup M, hfix_bot, IntermediateField.fixedField_bot]
  have hf₀_gen := eq_generalQuintic_of_monic_of_natDegree_eq_five hf₀_mon hf₀_deg
  set c₄ := f₀.coeff 4
  set c₃ := f₀.coeff 3
  set c₂ := f₀.coeff 2
  set c₁ := f₀.coeff 1
  set c₀ := f₀.coeff 0
  have hsp_gen : IsSplittingField K L (generalQuintic c₄ c₃ c₂ c₁ c₀) := hf₀_gen ▸ hL_sp
  have hirr_gen : Irreducible (generalQuintic c₄ c₃ c₂ c₁ c₀) := hf₀_gen ▸ hf₀_irr
  refine ⟨depressedP c₄ c₃, depressedQ c₄ c₃ c₂, depressedR c₄ c₃ c₂ c₁,
    depressedS c₄ c₃ c₂ c₁ c₀, ?_, ?_⟩
  · rw [← depressedQuintic_def]
    exact (irreducible_depressedQuintic_iff c₄ c₃ c₂ c₁ c₀).mpr hirr_gen
  · rw [← depressedQuintic_def]
    exact (isSplittingField_depressedQuintic_iff c₄ c₃ c₂ c₁ c₀).mpr hsp_gen

end GaloisRealization

end Papers.arxiv_2102_01019
