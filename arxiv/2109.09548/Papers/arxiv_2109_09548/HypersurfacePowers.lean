module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cristiano Bocci and Enrico Carlini, "Hadamard products of hypersurfaces", arXiv:2109.09548 (v2),
https://arxiv.org/abs/2109.09548 (DOI: 10.1016/j.jpaa.2022.107078). Original paper copyright (c)
2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_09548.HypersurfaceProducts
public import Papers.arxiv_2109_09548.VarietyPowers

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Hadamard Powers of Hypersurfaces

This module formalizes Hadamard powers of coordinate-hyperplane unions with multiplicities,
binomial hypersurfaces of type `(t, ε)` and their bridge to `IsBinomialVarietyOfType`, idempotency
and minimal-exponent criteria for irreducible and reducible hypersurfaces under Hadamard powers,
and the 6-component cyclic family of binomial hypersurfaces.

## Main declarations

All declarations live in `namespace Papers.arxiv_2109_09548`:

* **Coordinate hyperplane unions with multiplicities**: `hadamardPow_coordHyperplane`,
  `hadamardPow_biUnion_coordHyperplane`, `hypersurfaceLocus_prod_X_pow_eq_biUnion`,
  `hadamardPow_hypersurfaceLocus_prod_X_pow`.
* **Binomial hypersurfaces of type `(t, ε)` and idempotency**: `IsBinomialHypersurfaceOfType`,
  `isBinomialHypersurfaceOfType_def`, `isBinomialHypersurfaceOfType_iff`,
  `IsBinomialHypersurfaceOfType.two_le`,
  `IsBinomialHypersurfaceOfType.isBinomialHypersurface`,
  `IsBinomialHypersurfaceOfType.isIrreducibleHypersurface`,
  `IsBinomialHypersurfaceOfType.not_subset_coordHyperplaneUnion`,
  `IsBinomialHypersurfaceOfType.isBinomialVarietyOfType`,
  `hadamardPow_eq_self_of_isBinomialHypersurfaceOfType`,
  `dvd_sub_one_of_hadamardPow_eq_self_of_isBinomialHypersurfaceOfType`,
  `le_of_hadamardPow_eq_self_of_isBinomialHypersurfaceOfType`,
  `isBinomialHypersurfaceOfType_div_gcd`, `isBinomialHypersurfaceOfType_div_gcd_minimal`.
* **Converses for irreducible and reducible hypersurfaces**:
  `exists_isBinomialHypersurfaceOfType_of_hadamardPow_eq_self`,
  `exists_isBinomialHypersurfaceOfType_and_minimal_of_hadamardPow_eq_self`,
  `exists_isBinomialHypersurfaceOfType_of_hadamardPow_eq_self_coordStratum`,
  `hadamardPow_iUnion_eq_self_of_binomial_type`, `hadamardPow_iUnion_eq_self_iff`,
  `hypersurfaceLocus_prod_eq_iUnion`, `hadamardPow_hypersurfaceLocus_prod_eq_self_iff`.
* **Six-component cyclic example and exponent-one counterexample**: `binomialSixFamily`,
  `binomialSixFamily_def`, `hadamardProd_binomialSixFamily`,
  `hadamardPow_two_binomialSixFamily`, `hadamardPow_three_binomialSixFamily`,
  `example_six_family_complex`, `counterexample_powhyper_exponent_one_trinomial_complex`.

## Source correspondence

Corresponds to `main.tex`, Section `\label{powhyper}`
(lines 461–616):
* Lemma 5.1 (lines 466–472): `hadamardPow_coordHyperplane`,
  `hadamardPow_biUnion_coordHyperplane`, `hypersurfaceLocus_prod_X_pow_eq_biUnion`,
  `hadamardPow_hypersurfaceLocus_prod_X_pow`.
* Definition 5.2 (lines 475–480): `IsBinomialHypersurfaceOfType`,
  `IsBinomialHypersurfaceOfType.two_le`,
  `IsBinomialHypersurfaceOfType.isBinomialHypersurface`,
  `IsBinomialHypersurfaceOfType.isBinomialVarietyOfType`.
* Proposition 5.3 (`\label{propidem1}`, lines 483–508):
  `hadamardPow_eq_self_of_isBinomialHypersurfaceOfType`,
  `dvd_sub_one_of_hadamardPow_eq_self_of_isBinomialHypersurfaceOfType`,
  `le_of_hadamardPow_eq_self_of_isBinomialHypersurfaceOfType`,
  `isBinomialHypersurfaceOfType_div_gcd`,
  `isBinomialHypersurfaceOfType_div_gcd_minimal`.
* Proposition 5.4 (lines 511–532):
  `exists_isBinomialHypersurfaceOfType_of_hadamardPow_eq_self`,
  `exists_isBinomialHypersurfaceOfType_and_minimal_of_hadamardPow_eq_self`,
  `exists_isBinomialHypersurfaceOfType_of_hadamardPow_eq_self_coordStratum`.
* Proposition 5.5 (lines 536–569):
  `hadamardPow_iUnion_eq_self_of_binomial_type`,
  `hadamardPow_iUnion_eq_self_iff`,
  `hadamardPow_hypersurfaceLocus_prod_eq_self_iff`.
* Example 5.6 (lines 572–615): `binomialSixFamily`, `hadamardProd_binomialSixFamily`,
  `hadamardPow_two_binomialSixFamily`, `hadamardPow_three_binomialSixFamily`,
  `example_six_family_complex`.

## Formalization notes

* **Exponent-one edge case in Propositions 5.3, 5.4, and 5.5 (lines 483–569)**: Since
  Definition 2.3 (line 159) allows any positive integer exponent `r ≥ 1` and `V^{⋆ 1} = V` holds
  for every projective Zariski-closed variety `V` (`hadamardPow_one_of_isClosed`), the minimality
  claim in Proposition 5.3 (`\label{propidem1}`, line 483) and Proposition 5.4 (line 512) applies
  among nontrivial exponents `r ≥ 2`, while the converse directions of Propositions 5.4 (line 511)
  and 5.5 (line 536) require `2 ≤ t` and `2 ≤ r`, respectively. For `t = r = 1`, the trinomial
  lines `C₁ = Z(x_0 + x_1 + x_2)` and `C₂ = Z(x_0 + 2 x_1 + 3 x_2)` in `ℙ^2(ℂ)` are distinct
  irreducible hypersurfaces not contained in `Δ_1` satisfying `C₁^{⋆ 1} = C₁` and
  `(C₁ ∪ C₂)^{⋆ 1} = C₁ ∪ C₂`, even though neither `C₁` nor `C₂` is binomial
  (`counterexample_powhyper_exponent_one_trinomial_complex`).
-/

@[expose] public section

open Set
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2109_09548

open Projectivization

/-! ### Part 1: Hadamard powers of coordinate-hyperplane unions -/

section CoordinateHyperplanePowers

variable {K : Type*} [Field K] {n : ℕ}

/-- Every Hadamard power `H_i^{⋆ t}` (`1 ≤ t`) of a coordinate hyperplane `H_i` equals `H_i`. -/
theorem hadamardPow_coordHyperplane (i : Fin (n + 1)) {t : ℕ} (ht : 1 ≤ t) :
    hadamardPow (coordHyperplane (K := K) i) t = coordHyperplane i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction m with
  | zero =>
    rw [zero_add, hadamardPow_one,
      isClosed_projZariski_iff.mp (isClosed_projZariski_coordHyperplane i)]
  | succ m ih =>
    rw [hadamardPow_succ, ih le_add_self, hadamardProd_coordHyperplane, Set.inter_self]

/-- Every Hadamard power `(⋃ i ∈ S, H_i)^{⋆ t}` (`1 ≤ t`) of a finite union of coordinate
hyperplanes equals `⋃ i ∈ S, H_i`. -/
theorem hadamardPow_biUnion_coordHyperplane (S : Finset (Fin (n + 1))) {t : ℕ} (ht : 1 ≤ t) :
    hadamardPow (⋃ i ∈ S, coordHyperplane (K := K) i) t = ⋃ i ∈ S, coordHyperplane i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction m with
  | zero =>
    let _ : TopologicalSpace (ℙ K (Fin (n + 1) → K)) := projZariskiTopology K (Fin (n + 1))
    rw [zero_add, hadamardPow_one, isClosed_projZariski_iff.mp
      (isClosed_biUnion_finset fun i _ ↦ isClosed_projZariski_coordHyperplane i)]
  | succ m ih =>
    rw [hadamardPow_succ, ih le_add_self, hadamardProd_biUnion_finset_left]
    refine subset_antisymm ?_ ?_
    · refine Set.iUnion₂_subset fun i hi ↦ ?_
      rw [hadamardProd_biUnion_finset_right]
      refine Set.iUnion₂_subset fun j _ ↦ ?_
      rw [hadamardProd_coordHyperplane]
      exact Set.subset_iUnion₂_of_subset i hi Set.inter_subset_left
    · refine Set.iUnion₂_subset fun i hi ↦ Set.subset_iUnion₂_of_subset i hi ?_
      rw [hadamardProd_biUnion_finset_right]
      refine Set.subset_iUnion₂_of_subset i hi ?_
      rw [hadamardProd_coordHyperplane, Set.inter_self]

private lemma isHomogeneous_prod_X_pow (a : Fin (n + 1) → ℕ) :
    (∏ i : Fin (n + 1), (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K) ^ a i).IsHomogeneous
      (∑ i : Fin (n + 1), a i) := by
  classical
  have hfin : ∀ s : Finset (Fin (n + 1)),
      (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K) ^ a i).IsHomogeneous
        (∑ i ∈ s, a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using MvPolynomial.isHomogeneous_C (Fin (n + 1)) (1 : K)
    | insert i t hit ih =>
      rw [Finset.prod_insert hit, Finset.sum_insert hit]
      simpa [one_mul] using ((MvPolynomial.isHomogeneous_X K i).pow (a i)).mul ih
  exact hfin Finset.univ

/-- The projective hypersurface locus of `∏ i, x_i^{a_i}` equals the union of the coordinate
hyperplanes `H_i` with `a_i ≠ 0`. -/
theorem hypersurfaceLocus_prod_X_pow_eq_biUnion (a : Fin (n + 1) → ℕ) :
    (∏ i : Fin (n + 1), (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K) ^ a i).hypersurfaceLocus =
      ⋃ i ∈ Finset.univ.filter (fun i ↦ a i ≠ 0), coordHyperplane i := by
  classical
  ext p
  rw [MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep (isHomogeneous_prod_X_pow a) p,
    map_prod, Finset.prod_eq_zero_iff]
  simp only [map_pow, MvPolynomial.eval_X, Finset.mem_univ, true_and, Set.mem_iUnion,
    Finset.mem_filter, mem_coordHyperplane_iff, exists_prop]
  constructor
  · rintro ⟨i, hi⟩
    by_cases ha : a i = 0
    · simp [ha] at hi
    · exact ⟨i, ha, eq_zero_of_pow_eq_zero hi⟩
  · rintro ⟨i, ha, hpi⟩
    exact ⟨i, by rw [hpi, zero_pow ha]⟩

/-- Every Hadamard power (`1 ≤ t`) of `Z(∏ i, x_i^{a_i})` equals `Z(∏ i, x_i^{a_i})`. -/
theorem hadamardPow_hypersurfaceLocus_prod_X_pow (a : Fin (n + 1) → ℕ) {t : ℕ} (ht : 1 ≤ t) :
    hadamardPow
      ((∏ i : Fin (n + 1),
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K) ^ a i).hypersurfaceLocus) t =
      (∏ i : Fin (n + 1),
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K) ^ a i).hypersurfaceLocus := by
  classical
  rw [hypersurfaceLocus_prod_X_pow_eq_biUnion]
  exact hadamardPow_biUnion_coordHyperplane _ ht

end CoordinateHyperplanePowers

/-! ### Part 2: Binomial hypersurfaces of type `(t, ε)` and idempotency -/

section BinomialHypersurfaceType

variable {K : Type*} [Field K] {n : ℕ}

private lemma isHomogeneous_binomial_monic {d : ℕ} {I₁ I₂ : Fin (n + 1) →₀ ℕ} (c : K)
    (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d) :
    (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ c).IsHomogeneous d :=
  (MvPolynomial.isHomogeneous_monomial (1 : K) hdeg₁).sub
    (MvPolynomial.isHomogeneous_monomial c hdeg₂)

/-- A projective subset `C ⊆ ℙ K (Fin (n + 1) → K)` is a *binomial hypersurface of type `(t, ε)`*
if `1 ≤ ε ≤ t - 1` and `C = Z(X^{I₁} - ξ^ε X^{I₂})` for some irreducible homogeneous binomial
`X^{I₁} - ξ^ε X^{I₂}` of positive degree `d ≥ 1` with `I₁ ≠ I₂` and a primitive `(t - 1)`-th root
of unity `ξ ∈ K`. -/
def IsBinomialHypersurfaceOfType (C : Set (ℙ K (Fin (n + 1) → K))) (t ε : ℕ) : Prop :=
  1 ≤ ε ∧ ε ≤ t - 1 ∧
    ∃ (d : ℕ) (I₁ I₂ : Fin (n + 1) →₀ ℕ) (ξ : K),
      1 ≤ d ∧ I₁.degree = d ∧ I₂.degree = d ∧ I₁ ≠ I₂ ∧
        IsPrimitiveRoot ξ (t - 1) ∧
        Irreducible (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ (ξ ^ ε)) ∧
        C = (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ (ξ ^ ε)).hypersurfaceLocus

/-- Definitional unfolding of `Papers.arxiv_2109_09548.IsBinomialHypersurfaceOfType`. -/
theorem isBinomialHypersurfaceOfType_def (C : Set (ℙ K (Fin (n + 1) → K))) (t ε : ℕ) :
    IsBinomialHypersurfaceOfType C t ε =
      (1 ≤ ε ∧ ε ≤ t - 1 ∧
        ∃ (d : ℕ) (I₁ I₂ : Fin (n + 1) →₀ ℕ) (ξ : K),
          1 ≤ d ∧ I₁.degree = d ∧ I₂.degree = d ∧ I₁ ≠ I₂ ∧
            IsPrimitiveRoot ξ (t - 1) ∧
            Irreducible (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ (ξ ^ ε)) ∧
            C = (MvPolynomial.monomial I₁ (1 : K) -
              MvPolynomial.monomial I₂ (ξ ^ ε)).hypersurfaceLocus) :=
  rfl

/-- Characterization of `Papers.arxiv_2109_09548.IsBinomialHypersurfaceOfType`. -/
@[simp, grind =]
theorem isBinomialHypersurfaceOfType_iff {C : Set (ℙ K (Fin (n + 1) → K))} {t ε : ℕ} :
    IsBinomialHypersurfaceOfType C t ε ↔
      1 ≤ ε ∧ ε ≤ t - 1 ∧
        ∃ (d : ℕ) (I₁ I₂ : Fin (n + 1) →₀ ℕ) (ξ : K),
          1 ≤ d ∧ I₁.degree = d ∧ I₂.degree = d ∧ I₁ ≠ I₂ ∧
            IsPrimitiveRoot ξ (t - 1) ∧
            Irreducible (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ (ξ ^ ε)) ∧
            C = (MvPolynomial.monomial I₁ (1 : K) -
              MvPolynomial.monomial I₂ (ξ ^ ε)).hypersurfaceLocus :=
  Iff.rfl

/-- Every binomial hypersurface of type `(t, ε)` has `2 ≤ t`. -/
theorem IsBinomialHypersurfaceOfType.two_le {C : Set (ℙ K (Fin (n + 1) → K))} {t ε : ℕ}
    (hC : IsBinomialHypersurfaceOfType C t ε) : 2 ≤ t := by
  rcases hC with ⟨h1, h2, -⟩
  omega

/-- Every binomial hypersurface of type `(t, ε)` is a binomial hypersurface. -/
theorem IsBinomialHypersurfaceOfType.isBinomialHypersurface {C : Set (ℙ K (Fin (n + 1) → K))}
    {t ε : ℕ} (hC : IsBinomialHypersurfaceOfType C t ε) : IsBinomialHypersurface C := by
  obtain ⟨hε1, hε2, d, I₁, I₂, ξ, hd, hdeg₁, hdeg₂, hI, hξ, hirr, rfl⟩ := hC
  have hξ_ne : ξ ≠ 0 := hξ.ne_zero (by omega)
  exact ⟨d, I₁, I₂, 1, ξ ^ ε, hd, hdeg₁, hdeg₂, hI, one_ne_zero, pow_ne_zero ε hξ_ne, hirr, rfl⟩

/-- Every binomial hypersurface of type `(t, ε)` is an irreducible projective hypersurface. -/
theorem IsBinomialHypersurfaceOfType.isIrreducibleHypersurface
    {C : Set (ℙ K (Fin (n + 1) → K))} {t ε : ℕ} (hC : IsBinomialHypersurfaceOfType C t ε) :
    IsIrreducibleHypersurface C :=
  hC.isBinomialHypersurface.isIrreducibleHypersurface

/-- Over an algebraically closed field `K`, no binomial hypersurface of type `(t, ε)` is contained
in `coordHyperplaneUnion`. -/
theorem IsBinomialHypersurfaceOfType.not_subset_coordHyperplaneUnion [IsAlgClosed K]
    {C : Set (ℙ K (Fin (n + 1) → K))} {t ε : ℕ} (hC : IsBinomialHypersurfaceOfType C t ε) :
    ¬ C ⊆ coordHyperplaneUnion :=
  hC.isBinomialHypersurface.not_subset_coordHyperplaneUnion

/-- Over an algebraically closed field `K`, a binomial hypersurface of type `(t, ε)` is a binomial
variety of type `[(t, ε)]`. -/
theorem IsBinomialHypersurfaceOfType.isBinomialVarietyOfType [IsAlgClosed K]
    {C : Set (ℙ K (Fin (n + 1) → K))} {t ε : ℕ} (hC : IsBinomialHypersurfaceOfType C t ε) :
    IsBinomialVarietyOfType C 1 ![t] ![ε] := by
  have hclosed := hC.isIrreducibleHypersurface.isClosed_projZariski
  obtain ⟨hε1, hε2, d, I₁, I₂, ξ, hd, hdeg₁, hdeg₂, -, hξ, hirr, hC_eq⟩ := hC
  refine ⟨hclosed, ![d], ![I₁], ![I₂], ![ξ], ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j; exact hd
  · intro j; fin_cases j; exact ⟨hdeg₁, hdeg₂⟩
  · intro j; fin_cases j; exact hξ
  · intro j; fin_cases j; exact ⟨hε1, hε2⟩
  · have hvan := projVanishingIdeal_hypersurfaceLocus_eq_span hd
      (isHomogeneous_binomial_monic (ξ ^ ε) hdeg₁ hdeg₂) hirr
    have hrg : (Set.range fun j : Fin 1 ↦
        MvPolynomial.monomial (![I₁] j) (1 : K) -
          MvPolynomial.monomial (![I₂] j) (![ξ] j ^ ![ε] j)) =
        {MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ (ξ ^ ε)} := by
      ext g
      simp only [Set.mem_range, Fin.exists_fin_one, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    rw [hC_eq, hvan, hrg]

/-- **Idempotency of binomial hypersurfaces of type `(t, ε)`**: if `C` is a binomial hypersurface
of type `(t, ε)`, then `hadamardPow C t = C`. -/
theorem hadamardPow_eq_self_of_isBinomialHypersurfaceOfType
    {C : Set (ℙ K (Fin (n + 1) → K))} {t ε : ℕ} (hC : IsBinomialHypersurfaceOfType C t ε) :
    hadamardPow C t = C := by
  have ht : 2 ≤ t := hC.two_le
  obtain ⟨-, -, d, I₁, I₂, ξ, -, hdeg₁, hdeg₂, -, hξ, -, rfl⟩ := hC
  rw [MvPolynomial.hypersurfaceLocus_def]
  refine hadamardPow_zeroLocus_monomial_sub_eq_self (d := fun _ : Unit ↦ d)
    (fun _ ↦ hdeg₁) (fun _ ↦ hdeg₂) ht fun _ ↦ ?_
  rw [← pow_mul, mul_comm ε (t - 1), pow_mul, hξ.pow_eq_one, one_pow]

/-- **Divisibility of idempotent Hadamard exponents for type `(t, ε)`**: over an algebraically
closed field `K`, if `IsBinomialHypersurfaceOfType C t ε`, `Nat.Coprime (t - 1) ε`, `1 ≤ r`, and
`hadamardPow C r = C`, then `(t - 1) ∣ (r - 1)`. -/
theorem dvd_sub_one_of_hadamardPow_eq_self_of_isBinomialHypersurfaceOfType [IsAlgClosed K]
    {C : Set (ℙ K (Fin (n + 1) → K))} {t ε r : ℕ}
    (hC : IsBinomialHypersurfaceOfType C t ε) (hcop : Nat.Coprime (t - 1) ε)
    (hr : 1 ≤ r) (hpow : hadamardPow C r = C) :
    (t - 1) ∣ (r - 1) := by
  have hlcm : binomialTypeLcm 1 ![t] ![ε] = t - 1 := by
    rw [binomialTypeLcm_def]
    simp [hcop.gcd_eq_one]
  exact dvd_sub_one_of_hadamardPow_eq_self_of_isBinomialVarietyOfType
    hC.isBinomialVarietyOfType hC.not_subset_coordHyperplaneUnion hlcm hr hpow

/-- **Minimality of the idempotent Hadamard exponent**: over an algebraically closed field `K`, if
`IsBinomialHypersurfaceOfType C t ε`, `Nat.Coprime (t - 1) ε`, `2 ≤ r`, and
`hadamardPow C r = C`, then `t ≤ r`. -/
theorem le_of_hadamardPow_eq_self_of_isBinomialHypersurfaceOfType [IsAlgClosed K]
    {C : Set (ℙ K (Fin (n + 1) → K))} {t ε r : ℕ}
    (hC : IsBinomialHypersurfaceOfType C t ε) (hcop : Nat.Coprime (t - 1) ε)
    (hr : 2 ≤ r) (hpow : hadamardPow C r = C) :
    t ≤ r := by
  have ht : 2 ≤ t := hC.two_le
  have hdvd := dvd_sub_one_of_hadamardPow_eq_self_of_isBinomialHypersurfaceOfType
    hC hcop (by omega) hpow
  have hle : t - 1 ≤ r - 1 := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **Reduced-exponent reduction for non-coprime `(t - 1, ε)`**: if `C` is a binomial
hypersurface of type `(t, ε)`, `g = Nat.gcd (t - 1) ε`, and `r = (t - 1) / g + 1`, then `C` is
also of type `(r, ε / g)` with `Nat.Coprime (r - 1) (ε / g)` and `hadamardPow C r = C`. -/
theorem isBinomialHypersurfaceOfType_div_gcd {C : Set (ℙ K (Fin (n + 1) → K))} {t ε : ℕ}
    (hC : IsBinomialHypersurfaceOfType C t ε) :
    let g := Nat.gcd (t - 1) ε
    let r := (t - 1) / g + 1
    IsBinomialHypersurfaceOfType C r (ε / g) ∧
      Nat.Coprime (r - 1) (ε / g) ∧
      hadamardPow C r = C := by
  obtain ⟨hε1, hε2, d, I₁, I₂, ξ, hd, hdeg₁, hdeg₂, hI, hξ, hirr, hC_eq⟩ := hC
  let g := Nat.gcd (t - 1) ε
  let r := (t - 1) / g + 1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left ε (by omega)
  have hdiv_pos : 1 ≤ ε / g :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hg_pos
  have hdiv_le : ε / g ≤ r - 1 := by
    change ε / g ≤ (t - 1) / g + 1 - 1
    rw [Nat.add_sub_cancel]
    exact Nat.div_le_div_right hε2
  have hprim : IsPrimitiveRoot (ξ ^ g) (r - 1) := by
    rw [show r - 1 = (t - 1) / g from Nat.add_sub_cancel _ 1]
    exact hξ.pow_of_dvd hg_pos.ne' (Nat.gcd_dvd_left _ _)
  have hpow_eq : (ξ ^ g) ^ (ε / g) = ξ ^ ε := by
    rw [← pow_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have htype : IsBinomialHypersurfaceOfType C r (ε / g) := by
    refine ⟨hdiv_pos, hdiv_le, d, I₁, I₂, ξ ^ g, hd, hdeg₁, hdeg₂, hI, hprim, ?_, ?_⟩
    · rwa [hpow_eq]
    · rwa [hpow_eq]
  have hcop : Nat.Coprime (r - 1) (ε / g) := by
    rw [show r - 1 = (t - 1) / g from Nat.add_sub_cancel _ 1]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  exact ⟨htype, hcop, hadamardPow_eq_self_of_isBinomialHypersurfaceOfType htype⟩

/-- **Minimal reduced exponent for non-coprime `(t - 1, ε)`**: over an algebraically closed field
`K`, the reduced exponent `r = (t - 1) / gcd(t - 1, ε) + 1` is the minimal exponent `m ≥ 2`
satisfying `hadamardPow C m = C`. -/
theorem isBinomialHypersurfaceOfType_div_gcd_minimal [IsAlgClosed K]
    {C : Set (ℙ K (Fin (n + 1) → K))} {t ε : ℕ} (hC : IsBinomialHypersurfaceOfType C t ε) :
    let g := Nat.gcd (t - 1) ε
    let r := (t - 1) / g + 1
    IsBinomialHypersurfaceOfType C r (ε / g) ∧
      Nat.Coprime (r - 1) (ε / g) ∧
      hadamardPow C r = C ∧
      ∀ m, 2 ≤ m → hadamardPow C m = C → r ≤ m := by
  obtain ⟨htype, hcop, hpow⟩ := isBinomialHypersurfaceOfType_div_gcd hC
  exact ⟨htype, hcop, hpow,
    fun _ hm hpm ↦ le_of_hadamardPow_eq_self_of_isBinomialHypersurfaceOfType htype hcop hm hpm⟩

end BinomialHypersurfaceType

/-! ### Part 3: Converses for irreducible and reducible hypersurfaces -/

section HadamardPowConverses

private lemma isIrreducibleHypersurface_ptHadamardProd {K : Type*} [Field K] {n : ℕ}
    {P : ℙ K (Fin (n + 1) → K)} (hP : P ∉ coordHyperplaneUnion)
    {V : Set (ℙ K (Fin (n + 1) → K))} (hV : IsIrreducibleHypersurface V) :
    IsIrreducibleHypersurface (ptHadamardProd P V) := by
  obtain ⟨d, f, hd, hf_hom, hf_irr, rfl⟩ := hV
  have htr_irr : Irreducible (hadamardTransform P f) := by
    rw [← hadamardTransformEquiv_apply P hP f]
    refine ⟨fun hu ↦ hf_irr.not_isUnit ?_, fun a b hab ↦ ?_⟩
    · have hu' := hu.map (hadamardTransformEquiv P hP).symm
      rwa [AlgEquiv.symm_apply_apply] at hu'
    · have hmul := congrArg (hadamardTransformEquiv P hP).symm hab
      rw [map_mul, AlgEquiv.symm_apply_apply] at hmul
      refine (hf_irr.isUnit_or_isUnit hmul).imp (fun ha ↦ ?_) (fun hb ↦ ?_)
      · have ha' := ha.map (hadamardTransformEquiv P hP)
        rwa [AlgEquiv.apply_symm_apply] at ha'
      · have hb' := hb.map (hadamardTransformEquiv P hP)
        rwa [AlgEquiv.apply_symm_apply] at hb'
  exact ⟨d, hadamardTransform P f, hd, isHomogeneous_hadamardTransform hf_hom, htr_irr,
    ptHadamardProd_hypersurfaceLocus_eq hP f⟩

private lemma isIrreducibleHypersurface_ne_univ {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {V : Set (ℙ K (Fin (n + 1) → K))}
    (hV : IsIrreducibleHypersurface V) : V ≠ Set.univ := by
  obtain ⟨d, f, hd, hf_hom, hf_irr, rfl⟩ := hV
  intro huniv
  have hspan := projVanishingIdeal_hypersurfaceLocus_eq_span hd hf_hom hf_irr
  rw [huniv, projVanishingIdeal_univ] at hspan
  exact hf_irr.ne_zero (Ideal.span_singleton_eq_bot.mp hspan.symm)

private lemma hadamardPtPow_notMem_coordHyperplaneUnion {K : Type*} [Field K] {n : ℕ}
    {P : ℙ K (Fin (n + 1) → K)} (hP : P ∉ coordHyperplaneUnion) (m : ℕ) :
    hadamardPtPow P m ∉ coordHyperplaneUnion := by
  have hpm : P.rep ^ m ≠ 0 :=
    fun h0 ↦ P.rep_ne_zero (funext fun i ↦ eq_zero_of_pow_eq_zero (congrFun h0 i))
  rw [hadamardPtPow_def P m hpm, mk_notMem_coordHyperplaneUnion_iff]
  intro i
  exact pow_ne_zero m (notMem_coordHyperplaneUnion_iff.mp hP i)

private lemma one_le_of_isIrreducibleHypersurface_not_subset {K : Type*} [Field K] {n : ℕ}
    {C : Set (ℙ K (Fin (n + 1) → K))} (hC : IsIrreducibleHypersurface C)
    (hC_not : ¬ C ⊆ coordHyperplaneUnion) : 1 ≤ n := by
  obtain ⟨P, hPC, -⟩ := Set.not_subset.mp hC_not
  cases n with
  | zero =>
    obtain ⟨d, f, hd, hf_hom, hf_irr, rfl⟩ := hC
    have hne := hf_irr.ne_zero
    obtain ⟨I₀, hI₀⟩ := MvPolynomial.support_nonempty.mpr hne
    have hsupp_eq : f.support = {I₀} := by
      refine Finset.Subset.antisymm (fun I hI ↦ Finset.mem_singleton.mpr ?_)
        (Finset.singleton_subset_iff.mpr hI₀)
      ext i
      rw [show i = 0 from Fin.ext (by omega)]
      have hdeg_I : ∑ j ∈ I.support, I j = d := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hf_hom (MvPolynomial.mem_support_iff.mp hI)
      have hdeg_I₀ : ∑ j ∈ I₀.support, I₀ j = d := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hf_hom (MvPolynomial.mem_support_iff.mp hI₀)
      have hsum_single (J : Fin 1 →₀ ℕ) : ∑ j ∈ J.support, J j = J 0 := by
        by_cases h0 : J 0 = 0
        · have hs : J.support = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦
            Finsupp.mem_support_iff.mp hj ((Fin.ext (by omega) : j = 0) ▸ h0)
          simp [hs, h0]
        · have hs : J.support = {0} := Finset.Subset.antisymm
            (fun j _ ↦ Finset.mem_singleton.mpr (Fin.ext (by omega)))
            (Finset.singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr h0))
          simp [hs]
      rw [← hsum_single I, ← hsum_single I₀, hdeg_I, hdeg_I₀]
    have hfeq : f = MvPolynomial.monomial I₀ (f.coeff I₀) := by
      conv_lhs => rw [f.as_sum, hsupp_eq, Finset.sum_singleton]
    have hc0 : f.coeff I₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hI₀
    have hev := (MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep hf_hom P).mp hPC
    rw [hfeq, MvPolynomial.eval_monomial, Finsupp.prod] at hev
    obtain ⟨k, hk⟩ := Function.ne_iff.mp P.rep_ne_zero
    have hp0 : P.rep 0 ≠ 0 := (Fin.ext (by omega) : k = 0) ▸ hk
    have hprod_ne : Finset.prod I₀.support (fun i ↦ P.rep i ^ I₀ i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ ((Fin.ext (by omega) : i = 0) ▸ hp0)
    exact (mul_ne_zero hc0 hprod_ne hev).elim
  | succ _ => omega

private lemma isProjectiveHypersurface_hadamardProd_of_ptHadamardProd_subset
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {A B E : Set (ℙ K (Fin (n + 1) → K))}
    (hA : IsIrreducibleHypersurface A) (hB : IsIrreducibleHypersurface B)
    (hE : IsIrreducibleHypersurface E)
    (hA_not : ¬ A ⊆ coordHyperplaneUnion) (hB_not : ¬ B ⊆ coordHyperplaneUnion)
    {Q : ℙ K (Fin (n + 1) → K)} (hQ : Q ∉ coordHyperplaneUnion)
    (hsub : ptHadamardProd Q (hadamardProd A B) ⊆ E) :
    IsProjectiveHypersurface (hadamardProd A B) := by
  have hn : 1 ≤ n := one_le_of_isIrreducibleHypersurface_not_subset hA hA_not
  have : Nontrivial (Fin (n + 1)) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  obtain ⟨P_A, hPA_mem, hPA_not⟩ := Set.not_subset.mp hA_not
  obtain ⟨P_B, hPB_mem, -⟩ := Set.not_subset.mp hB_not
  have hPB_hyp : IsIrreducibleHypersurface (ptHadamardProd P_A B) :=
    isIrreducibleHypersurface_ptHadamardProd hPA_not hB
  have hQE_hyp : IsIrreducibleHypersurface (ptHadamardProd (invPt Q hQ) E) :=
    isIrreducibleHypersurface_ptHadamardProd (invPt_notMem_coordHyperplaneUnion Q hQ) hE
  have hsub₁ : ptHadamardProd P_A B ⊆ hadamardProd A B := by
    rw [ptHadamardProd_def]
    exact hadamardProd_mono (Set.singleton_subset_iff.mpr hPA_mem) Subset.rfl
  have hsub₂ : hadamardProd A B ⊆ ptHadamardProd (invPt Q hQ) E := by
    rw [← isClosed_projZariski_iff.mp (isClosed_projZariski_hadamardProd A B),
      ← ptHadamardProd_invPt_ptHadamardProd hQ (hadamardProd A B)]
    exact ptHadamardProd_mono (invPt Q hQ) hsub
  have hAB_ne_univ : hadamardProd A B ≠ Set.univ := fun huniv ↦
    isIrreducibleHypersurface_ne_univ hQE_hyp (Set.eq_univ_of_subset hsub₂ huniv)
  have hAB_ne : (hadamardProd A B).Nonempty :=
    ⟨hadamardPt P_A P_B (hadamardDefined_of_notMem_coordHyperplaneUnion_left hPA_not P_B),
      hadamardPt_mem_hadamardProd hPA_mem hPB_mem _⟩
  have hAB_irr := isIrreducible_projZariski_hadamardProd hA.isIrreducible_projZariski
    hB.isIrreducible_projZariski hAB_ne
  have heq := eq_of_isIrreducibleHypersurface_subset_of_isIrreducible hPB_hyp
    (isClosed_projZariski_hadamardProd A B) hAB_irr hsub₁ hAB_ne_univ
  rw [heq]
  exact hPB_hyp.isProjectiveHypersurface

private lemma exists_isPrimitiveRoot_of_pos {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) : ∃ ξ : K, IsPrimitiveRoot ξ m := by
  have hne : NeZero (m : K) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot K m

private lemma exists_pow_eq_of_pow_eq_one {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) {α : K} (hα : α ^ m = 1) :
    ∃ (ξ : K) (ε : ℕ), IsPrimitiveRoot ξ m ∧ 1 ≤ ε ∧ ε ≤ m ∧ ξ ^ ε = α := by
  obtain ⟨ξ, hξ⟩ := exists_isPrimitiveRoot_of_pos (K := K) hm
  have hm0 : NeZero m := ⟨by omega⟩
  obtain ⟨k, hk, rfl⟩ := hξ.eq_pow_of_pow_eq_one hα
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨ξ, m, hξ, hm, le_rfl, by simp [hξ.pow_eq_one]⟩
  · exact ⟨ξ, k, hξ, by omega, by omega, rfl⟩

/-- **Converse for irreducible hypersurfaces**: over an algebraically closed field `K` of
characteristic zero, if `2 ≤ t` and an irreducible hypersurface `C ⊆ ℙ K (Fin (n + 1) → K)` not
contained in `coordHyperplaneUnion` satisfies `hadamardPow C t = C`, then `C` is a binomial
hypersurface of type `(t, ε)` for some `1 ≤ ε ≤ t - 1`. -/
theorem exists_isBinomialHypersurfaceOfType_of_hadamardPow_eq_self
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n t : ℕ} (ht : 2 ≤ t)
    {C : Set (ℙ K (Fin (n + 1) → K))} (hC : IsIrreducibleHypersurface C)
    (hC_not : ¬ C ⊆ coordHyperplaneUnion) (hpow : hadamardPow C t = C) :
    ∃ ε : ℕ, IsBinomialHypersurfaceOfType C t ε := by
  obtain ⟨P₀, hP₀C, hP₀_not⟩ := Set.not_subset.mp hC_not
  let Q : ℙ K (Fin (n + 1) → K) := hadamardPtPow P₀ (t - 2)
  have hQ_not : Q ∉ coordHyperplaneUnion := hadamardPtPow_notMem_coordHyperplaneUnion hP₀_not _
  have hQ_mem : Q ∈ hadamardPow C (t - 2) := hadamardPtPow_mem_hadamardPow hP₀C _
  have hsub : ptHadamardProd Q (hadamardProd C C) ⊆ C := by
    rw [ptHadamardProd_def, hadamardProd_comm]
    conv_rhs => rw [← hpow, show t = 2 + (t - 2) by omega, hadamardPow_add, hadamardPow_two]
    exact hadamardProd_mono Subset.rfl (Set.singleton_subset_iff.mpr hQ_mem)
  have hCC : IsProjectiveHypersurface (hadamardProd C C) :=
    isProjectiveHypersurface_hadamardProd_of_ptHadamardProd_subset
      hC hC hC hC_not hC_not hQ_not hsub
  obtain ⟨d, I₁, I₂, α₁, α₂, -, -, hd, hdeg₁, hdeg₂, hI, hα₁, hα₂, -, -, hirr, -, hC_eq, -⟩ :=
    exists_binomial_of_isProjectiveHypersurface_hadamardProd hC hC hC_not hC_not hCC
  let α : K := α₂ / α₁
  have hα : α ≠ 0 := div_ne_zero hα₂ hα₁
  have hC_monic : C =
      (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ α).hypersurfaceLocus :=
    hC_eq.trans (hypersurfaceLocus_monomial_sub_eq_monic hα₁)
  obtain ⟨hdisj, -, hgcd⟩ := coprime_of_irreducible_monomial_sub_monomial hd hdeg₁ hdeg₂ hI hα₁ hirr
  have hirr_monic : Irreducible (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ α) :=
    MvPolynomial.irreducible_monomial_sub_monomial one_ne_zero hα hI hdeg₁ hdeg₂ hd hdisj hgcd
  have hnot_zl : ¬ zeroLocus (fun _ : Unit ↦
      MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ α) ⊆ coordHyperplaneUnion := by
    rwa [← MvPolynomial.hypersurfaceLocus_def, ← hC_monic]
  have hpow_zl : hadamardPow (zeroLocus fun _ : Unit ↦
      MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ α) t ⊆
      zeroLocus fun _ : Unit ↦
        MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ α := by
    rw [← MvPolynomial.hypersurfaceLocus_def, ← hC_monic, hpow]
  have hα_pow : α ^ (t - 1) = 1 :=
    pow_sub_one_eq_one_of_hadamardPow_zeroLocus_subset (d := fun _ : Unit ↦ d)
      (fun _ ↦ hdeg₁) (fun _ ↦ hdeg₂) hnot_zl (by omega) hpow_zl ()
  obtain ⟨ξ, ε, hξ, hε1, hε2, hξε⟩ := exists_pow_eq_of_pow_eq_one (by omega : 1 ≤ t - 1) hα_pow
  exact ⟨ε, hε1, hε2, d, I₁, I₂, ξ, hd, hdeg₁, hdeg₂, hI, hξ, hξε ▸ hirr_monic, hξε ▸ hC_monic⟩

/-- **Converse and minimality for irreducible hypersurfaces**: over an algebraically closed field
`K` of characteristic zero, if `2 ≤ t` and an irreducible hypersurface
`C ⊆ ℙ K (Fin (n + 1) → K)` not contained in `coordHyperplaneUnion` satisfies
`hadamardPow C t = C`, then `C` is of type `(t, ε)` for some `ε`, and whenever
`Nat.Coprime (t - 1) ε`, `t` is minimal among exponents `r ≥ 2` with `hadamardPow C r = C`. -/
theorem exists_isBinomialHypersurfaceOfType_and_minimal_of_hadamardPow_eq_self
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n t : ℕ} (ht : 2 ≤ t)
    {C : Set (ℙ K (Fin (n + 1) → K))} (hC : IsIrreducibleHypersurface C)
    (hC_not : ¬ C ⊆ coordHyperplaneUnion) (hpow : hadamardPow C t = C) :
    ∃ ε : ℕ, IsBinomialHypersurfaceOfType C t ε ∧
      (Nat.Coprime (t - 1) ε → ∀ r, 2 ≤ r → hadamardPow C r = C → t ≤ r) := by
  obtain ⟨ε, htype⟩ :=
    exists_isBinomialHypersurfaceOfType_of_hadamardPow_eq_self ht hC hC_not hpow
  exact ⟨ε, htype,
    fun hcop _ hr hpowr ↦ le_of_hadamardPow_eq_self_of_isBinomialHypersurfaceOfType htype hcop hr
      hpowr⟩

/-- Coordinate-stratum `Δ_{n - 1}` version of
`exists_isBinomialHypersurfaceOfType_of_hadamardPow_eq_self` for `1 ≤ n`. -/
theorem exists_isBinomialHypersurfaceOfType_of_hadamardPow_eq_self_coordStratum
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t)
    {C : Set (ℙ K (Fin (n + 1) → K))} (hC : IsIrreducibleHypersurface C)
    (hC_not : ¬ C ⊆ coordStratum (n - 1)) (hpow : hadamardPow C t = C) :
    ∃ ε : ℕ, IsBinomialHypersurfaceOfType C t ε := by
  rw [coordStratum_sub_one_eq_coordHyperplaneUnion hn] at hC_not
  exact exists_isBinomialHypersurfaceOfType_of_hadamardPow_eq_self ht hC hC_not hpow

private lemma hadamardPow_iUnion_eq_iUnion_hadamardProdFamily {K ι : Type*} [Field K] [Nonempty ι]
    {s m : ℕ} (V : Fin s → Set (ℙ K (ι → K))) :
    hadamardPow (⋃ i : Fin s, V i) (m + 1) =
      ⋃ f : Fin (m + 1) → Fin s, hadamardProdFamily fun k ↦ V (f k) := by
  induction m with
  | zero =>
    have huniv : (⋃ i : Fin s, V i) = ⋃ i ∈ (Finset.univ : Finset (Fin s)), V i := by simp
    conv_lhs => rw [zero_add, hadamardPow_one, huniv, projZariskiClosure_biUnion_finset]
    ext p
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, hadamardProdFamily_zero]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨fun _ ↦ i, hi⟩, fun ⟨f, hf⟩ ↦ ⟨f 0, hf⟩⟩
  | succ m ih =>
    rw [hadamardPow_succ, ih]
    have hL : (⋃ i : Fin s, V i) = ⋃ i ∈ (Finset.univ : Finset (Fin s)), V i := by simp
    have hR : (⋃ g : Fin (m + 1) → Fin s, hadamardProdFamily fun k ↦ V (g k)) =
        ⋃ g ∈ (Finset.univ : Finset (Fin (m + 1) → Fin s)),
          hadamardProdFamily fun k ↦ V (g k) := by
      simp
    rw [hL, hR, hadamardProd_biUnion_finset_left]
    simp_rw [hadamardProd_biUnion_finset_right]
    ext p
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, hadamardProdFamily_succ]
    constructor
    · rintro ⟨i, g, hp⟩
      refine ⟨Fin.cons i g, ?_⟩
      simpa [Fin.cons_zero, Function.comp_def] using hp
    · rintro ⟨f, hp⟩
      exact ⟨f 0, f ∘ Fin.succ, hp⟩

private lemma hadamardProdFamily_binomial_hypersurfaceLocus {K : Type*} [Field K] [IsAlgClosed K]
    {n d m : ℕ} {I₁ I₂ : Fin (n + 1) →₀ ℕ} (α : Fin (m + 1) → K)
    (hd : 1 ≤ d) (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d)
    (hdisj : Disjoint I₁.support I₂.support) (hα : ∀ k, α k ≠ 0) :
    hadamardProdFamily (fun k : Fin (m + 1) ↦
      (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ (α k)).hypersurfaceLocus) =
      (MvPolynomial.monomial I₁ (1 : K) -
        MvPolynomial.monomial I₂ (∏ k : Fin (m + 1), α k)).hypersurfaceLocus := by
  induction m with
  | zero =>
    rw [hadamardProdFamily_zero, projZariskiClosure_hypersurfaceLocus, Fin.prod_univ_one]
  | succ m ih =>
    rw [hadamardProdFamily_succ]
    change hadamardProd _ (hadamardProdFamily fun k : Fin (m + 1) ↦
      (MvPolynomial.monomial I₁ (1 : K) -
        MvPolynomial.monomial I₂ (α k.succ)).hypersurfaceLocus) = _
    rw [ih (fun k ↦ α k.succ) (fun k ↦ hα k.succ),
      hadamardProd_binomial_hypersurfaceLocus 1 (∏ k : Fin (m + 1), α k.succ)
        hd hdeg₁ hdeg₂ hdisj one_ne_zero (hα 0),
      one_mul, ← Fin.prod_univ_succ]

private lemma exists_mem_hadamardProdFamily_notMem_coordHyperplaneUnion
    {K : Type*} [Field K] {n m : ℕ} {V : Fin (m + 1) → Set (ℙ K (Fin (n + 1) → K))}
    (hnot : ∀ k, ∃ P ∈ V k, P ∉ coordHyperplaneUnion) :
    ∃ P ∈ hadamardProdFamily V, P ∉ coordHyperplaneUnion := by
  induction m with
  | zero =>
    obtain ⟨P, hPV, hP_not⟩ := hnot 0
    exact ⟨P, subset_projZariskiClosure _ hPV, hP_not⟩
  | succ m ih =>
    obtain ⟨P₀, hP₀V, hP₀_not⟩ := hnot 0
    obtain ⟨Q, hQV, hQ_not⟩ := ih (fun k ↦ hnot k.succ)
    have hdef := hadamardDefined_of_notMem_coordHyperplaneUnion_left hP₀_not Q
    exact ⟨hadamardPt P₀ Q hdef, hadamardPt_mem_hadamardProd hP₀V hQV hdef,
      hadamardPt_notMem_coordHyperplaneUnion hP₀_not hQ_not hdef⟩

private lemma isIrreducible_projZariski_hadamardProdFamily
    {K : Type*} [Field K] {n m : ℕ} {V : Fin (m + 1) → Set (ℙ K (Fin (n + 1) → K))}
    (hV : ∀ k, @IsIrreducible (ℙ K (Fin (n + 1) → K)) (projZariskiTopology K (Fin (n + 1))) (V k))
    (hnot : ∀ k, ∃ P ∈ V k, P ∉ coordHyperplaneUnion) :
    @IsIrreducible (ℙ K (Fin (n + 1) → K)) (projZariskiTopology K (Fin (n + 1)))
      (hadamardProdFamily V) := by
  induction m with
  | zero =>
    rw [hadamardProdFamily_zero]
    exact isIrreducible_projZariski_closure (hV 0)
  | succ m ih =>
    obtain ⟨P₀, hP₀V, hP₀_not⟩ := hnot 0
    obtain ⟨Q, hQV, hQ_not⟩ :=
      exists_mem_hadamardProdFamily_notMem_coordHyperplaneUnion (fun k ↦ hnot k.succ)
    have hne : (hadamardProdFamily V).Nonempty := by
      rw [hadamardProdFamily_succ]
      have hdef := hadamardDefined_of_notMem_coordHyperplaneUnion_left hP₀_not Q
      exact ⟨hadamardPt P₀ Q hdef, hadamardPt_mem_hadamardProd hP₀V hQV hdef⟩
    rw [hadamardProdFamily_succ]
    exact isIrreducible_projZariski_hadamardProd (hV 0)
      (ih (fun k ↦ hV k.succ) (fun k ↦ hnot k.succ)) hne

private lemma prod_comp_fin_eq_prod_pow {M : Type*} [CommMonoid M] {s r : ℕ}
    (a : Fin s → M) (f : Fin r → Fin s) :
    let w : Fin s → ℕ := fun i ↦ (Finset.univ.filter fun k : Fin r ↦ f k = i).card
    (∑ i : Fin s, w i = r) ∧ (∏ k : Fin r, a (f k) = ∏ i : Fin s, a i ^ w i) := by
  classical
  intro w
  have hsum : ∑ i : Fin s, w i = r := by
    simpa [w, Fintype.card_fin] using
      Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin r)))
        (t := (Finset.univ : Finset (Fin s))) f
  have hprod : ∏ k : Fin r, a (f k) = ∏ i : Fin s, a i ^ w i := by
    have hfib := Finset.prod_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (Fin s)))
      (g := f) (fun _ _ ↦ Finset.mem_univ _) (fun k ↦ a (f k))
    rw [← hfib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
  exact ⟨hsum, hprod⟩

private lemma exists_fun_prod_eq_of_sum_eq {M : Type*} [CommMonoid M] {s r : ℕ}
    (a : Fin s → M) {w : Fin s → ℕ} (hw : ∑ i : Fin s, w i = r) :
    ∃ f : Fin r → Fin s, ∏ k : Fin r, a (f k) = ∏ i : Fin s, a i ^ w i := by
  classical
  have hcard : Fintype.card (Σ i : Fin s, Fin (w i)) = r := by
    simp [Fintype.card_sigma, hw]
  let e : Fin r ≃ Σ i : Fin s, Fin (w i) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun k ↦ (e k).1, ?_⟩
  calc ∏ k : Fin r, a (e k).1
      = ∏ p : (Σ i : Fin s, Fin (w i)), a p.1 :=
          Fintype.prod_equiv e _ (fun p ↦ a p.1) (fun _ ↦ rfl)
    _ = ∏ i : Fin s, ∏ _ : Fin (w i), a i := Fintype.prod_sigma (fun p ↦ a p.1)
    _ = ∏ i : Fin s, a i ^ w i := by simp [Finset.prod_const]

/-- **Sufficiency for reducible hypersurfaces**: over an algebraically closed field `K`, if
`1 ≤ s`, `1 ≤ r`, and components `C : Fin s → Set (ℙ K (Fin (n + 1) → K))` are binomial
hypersurfaces of type `(t, ε i)` sharing `(I₁, I₂)` and `ξ` such that every `r`-fold product of
`ξ^{ε i}` equals `ξ^{ε j}` for some `j`, then `hadamardPow (⋃ i, C i) r = ⋃ i, C i`. -/
theorem hadamardPow_iUnion_eq_self_of_binomial_type {K : Type*} [Field K] [IsAlgClosed K]
    {n s r t d : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    {C : Fin s → Set (ℙ K (Fin (n + 1) → K))} {I₁ I₂ : Fin (n + 1) →₀ ℕ} {ξ : K}
    {ε : Fin s → ℕ} (hd : 1 ≤ d) (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d)
    (hI : I₁ ≠ I₂) (hξ : IsPrimitiveRoot ξ (t - 1)) (hε : ∀ i, 1 ≤ ε i ∧ ε i ≤ t - 1)
    (hirr : ∀ i,
      Irreducible (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ (ξ ^ ε i)))
    (hC_eq : ∀ i, C i =
      (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ (ξ ^ ε i)).hypersurfaceLocus)
    (hprod : ∀ w : Fin s → ℕ, (∑ i, w i) = r → ∃ j : Fin s, (∏ i, (ξ ^ ε i) ^ w i) = ξ ^ ε j) :
    hadamardPow (⋃ i, C i) r = ⋃ i, C i := by
  classical
  have ht_sub : 1 ≤ t - 1 := by
    obtain ⟨h1, h2⟩ := hε ⟨0, hs⟩
    omega
  have hξ_ne : ξ ≠ 0 := hξ.ne_zero (by omega)
  have hα_ne : ∀ i : Fin s, ξ ^ ε i ≠ 0 := fun i ↦ pow_ne_zero _ hξ_ne
  obtain ⟨hdisj, -, -⟩ := coprime_of_irreducible_monomial_sub_monomial hd hdeg₁ hdeg₂ hI
    one_ne_zero (hirr ⟨0, hs⟩)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hpow_eq := hadamardPow_iUnion_eq_iUnion_hadamardProdFamily (m := m) C
  have hfam (f : Fin (m + 1) → Fin s) :
      hadamardProdFamily (fun k ↦ C (f k)) =
        (MvPolynomial.monomial I₁ (1 : K) -
          MvPolynomial.monomial I₂ (∏ k, ξ ^ ε (f k))).hypersurfaceLocus := by
    have hfun : (fun k ↦ C (f k)) = fun k ↦
        (MvPolynomial.monomial I₁ (1 : K) -
          MvPolynomial.monomial I₂ (ξ ^ ε (f k))).hypersurfaceLocus := funext fun k ↦ hC_eq (f k)
    rw [hfun]
    exact hadamardProdFamily_binomial_hypersurfaceLocus (fun k ↦ ξ ^ ε (f k))
      hd hdeg₁ hdeg₂ hdisj (fun k ↦ hα_ne (f k))
  refine subset_antisymm ?_ ?_
  · rw [hpow_eq]
    refine Set.iUnion_subset fun f ↦ ?_
    obtain ⟨hw_sum, hw_prod⟩ := prod_comp_fin_eq_prod_pow (fun i ↦ ξ ^ ε i) f
    obtain ⟨j, hj⟩ := hprod _ hw_sum
    rw [hfam f, hw_prod, hj, ← hC_eq j]
    exact Set.subset_iUnion C j
  · let i₀ : Fin s := ⟨0, hs⟩
    let A : Finset K := Finset.univ.image fun i : Fin s ↦ ξ ^ ε i
    let c : K := (ξ ^ ε i₀) ^ m
    have hc_ne : c ≠ 0 := pow_ne_zero _ (hα_ne i₀)
    have himg_sub : A.image (c * ·) ⊆ A := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨k, -, hkx⟩ := Finset.mem_image.mp hx
      rw [← hkx]
      by_cases hk : k = i₀
      · rw [hk]
        let w : Fin s → ℕ := fun i ↦ if i = i₀ then m + 1 else 0
        have hw_sum : ∑ i : Fin s, w i = m + 1 := by simp [w]
        have hw_prod : (∏ i : Fin s, (ξ ^ ε i) ^ w i) = c * ξ ^ ε i₀ := by
          rw [Finset.prod_eq_single i₀]
          · simp [w, c, pow_succ, mul_comm]
          · intro i _ hi; simp [w, hi]
          · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
        obtain ⟨j, hj⟩ := hprod w hw_sum
        rw [← hw_prod, hj]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      · let w : Fin s → ℕ := fun i ↦ if i = i₀ then m else if i = k then 1 else 0
        have hw_sum : ∑ i : Fin s, w i = m + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have hi₀_val : w i₀ = m := by simp [w]
          rw [hi₀_val, Finset.sum_eq_single k]
          · simp [w, hk]
          · intro i hi hik
            have hii₀ : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            simp [w, hii₀, hik]
          · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)).elim
        have hw_prod : (∏ i : Fin s, (ξ ^ ε i) ^ w i) = c * ξ ^ ε k := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
          have hi₀_val : w i₀ = m := by simp [w]
          rw [hi₀_val, Finset.prod_eq_single k]
          · simp [w, hk, c]
          · intro i hi hik
            have hii₀ : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            simp [w, hii₀, hik]
          · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)).elim
        obtain ⟨j, hj⟩ := hprod w hw_sum
        rw [← hw_prod, hj]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have himg_eq : A.image (c * ·) = A :=
      Finset.eq_of_subset_of_card_le himg_sub
        (by rw [Finset.card_image_of_injective A (mul_right_injective₀ hc_ne)])
    refine Set.iUnion_subset fun j ↦ ?_
    have hj_mem : ξ ^ ε j ∈ A.image (c * ·) :=
      himg_eq.symm ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    obtain ⟨x, hxA, hcx⟩ := Finset.mem_image.mp hj_mem
    obtain ⟨k, -, hkx⟩ := Finset.mem_image.mp hxA
    let f : Fin (m + 1) → Fin s := fun p ↦ if p = 0 then k else i₀
    have hf_prod : ∏ p : Fin (m + 1), ξ ^ ε (f p) = ξ ^ ε j := by
      rw [Fin.prod_univ_succ]
      have h0 : f 0 = k := ite_eq_left rfl
      have hsuc : ∀ p : Fin m, f p.succ = i₀ := fun p ↦ ite_eq_right (Fin.succ_ne_zero p)
      simp only [h0, hsuc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [mul_comm, hkx]
      exact hcx
    rw [hpow_eq, hC_eq j, ← hf_prod, ← hfam f]
    exact Set.subset_iUnion (fun f ↦ hadamardProdFamily fun p ↦ C (f p)) f

private lemma hadamardProdFamily_mem_and_isProjectiveHypersurface
    {K : Type*} [Field K] [IsAlgClosed K] {n s m : ℕ}
    {C : Fin s → Set (ℙ K (Fin (n + 1) → K))}
    (hC : ∀ i, IsIrreducibleHypersurface (C i))
    (hC_not : ∀ i, ¬ C i ⊆ coordHyperplaneUnion)
    (hpow : hadamardPow (⋃ i, C i) (m + 2) = ⋃ i, C i) :
    (∀ f : Fin (m + 2) → Fin s, ∃ j : Fin s, hadamardProdFamily (fun k ↦ C (f k)) = C j) ∧
      (∀ a b : Fin s, IsProjectiveHypersurface (hadamardProd (C a) (C b))) := by
  classical
  have hpow_eq := hadamardPow_iUnion_eq_iUnion_hadamardProdFamily (m := m + 1) C
  have hC_pt (i : Fin s) : ∃ P ∈ C i, P ∉ coordHyperplaneUnion := Set.not_subset.mp (hC_not i)
  have hfam_sub (f : Fin (m + 2) → Fin s) :
      ∃ j : Fin s, hadamardProdFamily (fun k ↦ C (f k)) = C j := by
    have hn : 1 ≤ n := one_le_of_isIrreducibleHypersurface_not_subset (hC (f 0)) (hC_not (f 0))
    have : Nontrivial (Fin (n + 1)) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    have hC_irr (i : Fin s) :
        @IsIrreducible (ℙ K (Fin (n + 1) → K)) (projZariskiTopology K (Fin (n + 1))) (C i) :=
      (hC i).isIrreducible_projZariski
    have hsub_union : hadamardProdFamily (fun k ↦ C (f k)) ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin s)), C i := by
      rw [show (⋃ i ∈ (Finset.univ : Finset (Fin s)), C i) = ⋃ i : Fin s, C i by simp,
        ← hpow, hpow_eq]
      exact Set.subset_iUnion (fun g ↦ hadamardProdFamily fun k ↦ C (g k)) f
    have hfam_irr := isIrreducible_projZariski_hadamardProdFamily
      (fun k ↦ hC_irr (f k)) (fun k ↦ hC_pt (f k))
    obtain ⟨j, -, hsub_j⟩ := exists_subset_of_isIrreducible_projZariski_subset_biUnion hfam_irr
      (fun i _ ↦ (hC i).isClosed_projZariski) hsub_union
    obtain ⟨Q, hQ_mem, hQ_not⟩ :=
      exists_mem_hadamardProdFamily_notMem_coordHyperplaneUnion (fun k ↦ hC_pt (f k.succ))
    have hQ_sub : ptHadamardProd Q (C (f 0)) ⊆ hadamardProdFamily (fun k ↦ C (f k)) := by
      rw [hadamardProdFamily_succ, ptHadamardProd_def, hadamardProd_comm]
      exact hadamardProd_mono Subset.rfl (Set.singleton_subset_iff.mpr hQ_mem)
    have hQ_hyp : IsIrreducibleHypersurface (ptHadamardProd Q (C (f 0))) :=
      isIrreducibleHypersurface_ptHadamardProd hQ_not (hC (f 0))
    have hCj_eq_Q : C j = ptHadamardProd Q (C (f 0)) :=
      eq_of_isIrreducibleHypersurface_subset_of_isIrreducible hQ_hyp
        (hC j).isClosed_projZariski (hC_irr j) (hQ_sub.trans hsub_j)
        (isIrreducibleHypersurface_ne_univ (hC j))
    exact ⟨j, subset_antisymm hsub_j (hCj_eq_Q ▸ hQ_sub)⟩
  refine ⟨hfam_sub, fun a b ↦ ?_⟩
  cases m with
  | zero =>
    let f : Fin 2 → Fin s := fun k ↦ if k = 0 then a else b
    obtain ⟨j, hj⟩ := hfam_sub f
    have heq : hadamardProd (C a) (C b) = C j := by
      rw [← hj, hadamardProdFamily_succ, hadamardProdFamily_zero]
      dsimp only [Function.comp_apply]
      rw [isClosed_projZariski_iff.mp (hC (f (0 : Fin 1).succ)).isClosed_projZariski]
      simp [f]
    rw [heq]
    exact (hC j).isProjectiveHypersurface
  | succ m' =>
    let f : Fin (m' + 3) → Fin s := fun k ↦ if k.val = 0 then a else if k.val = 1 then b else a
    obtain ⟨j, hj⟩ := hfam_sub f
    obtain ⟨Q, hQ_mem, hQ_not⟩ :=
      exists_mem_hadamardProdFamily_notMem_coordHyperplaneUnion (m := m')
        (fun k ↦ hC_pt (f k.succ.succ))
    have hsub_j : ptHadamardProd Q (hadamardProd (C a) (C b)) ⊆ C j := by
      rw [← hj, ptHadamardProd_def, hadamardProd_comm, hadamardProdFamily_succ,
        hadamardProdFamily_succ, ← hadamardProd_assoc]
      dsimp only [Function.comp_apply]
      have hfa : f 0 = a := by simp [f]
      have hfb : f (0 : Fin (m' + 2)).succ = b := by simp [f]
      rw [hfa, hfb]
      exact hadamardProd_mono Subset.rfl (Set.singleton_subset_iff.mpr hQ_mem)
    exact isProjectiveHypersurface_hadamardProd_of_ptHadamardProd_subset
      (hC a) (hC b) (hC j) (hC_not a) (hC_not b) hQ_not hsub_j

private lemma exists_primitiveRoot_pow_of_prod_mem_range
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {s r : ℕ} (hr : 2 ≤ r)
    {α : Fin s → K} (hα_ne : ∀ i, α i ≠ 0)
    (hprod : ∀ w : Fin s → ℕ, (∑ i, w i) = r → ∃ j : Fin s, (∏ i, α i ^ w i) = α j) :
    ∃ (t : ℕ) (ξ : K) (ε : Fin s → ℕ),
      2 ≤ t ∧ IsPrimitiveRoot ξ (t - 1) ∧
      (∀ i, 1 ≤ ε i ∧ ε i ≤ t - 1) ∧
      (∀ i, ξ ^ ε i = α i) := by
  classical
  let A : Finset K := Finset.univ.image α
  have hroot : ∀ i : Fin s, ∃ m_i : ℕ, 1 ≤ m_i ∧ α i ^ m_i = 1 := by
    intro i
    have hmemA : ∀ k : ℕ, α i ^ r ^ k ∈ A := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, pow_one]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      | succ k ih =>
        obtain ⟨u, -, hu⟩ := Finset.mem_image.mp ih
        let w : Fin s → ℕ := fun v ↦ if v = u then r else 0
        have hw_sum : ∑ v : Fin s, w v = r := by simp [w]
        have hw_prod : (∏ v : Fin s, α v ^ w v) = α u ^ r := by
          rw [Finset.prod_eq_single u]
          · simp [w]
          · intro v _ hvu; simp [w, hvu]
          · intro hnot; exact (hnot (Finset.mem_univ u)).elim
        obtain ⟨j, hj⟩ := hprod w hw_sum
        rw [pow_succ, pow_mul, ← hu, ← hw_prod, hj]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    let φ : Fin (A.card + 1) → A := fun k ↦ ⟨α i ^ r ^ k.val, hmemA k.val⟩
    have hcard_lt : Fintype.card A < Fintype.card (Fin (A.card + 1)) := by
      simp [Fintype.card_coe]
    obtain ⟨k₁, k₂, hkne, hkeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
    have hval_ne : k₁.val ≠ k₂.val := fun h ↦ hkne (Fin.ext h)
    have hval_eq : α i ^ r ^ k₁.val = α i ^ r ^ k₂.val := congrArg Subtype.val hkeq
    rcases lt_or_gt_of_ne hval_ne with hlt | hlt
    · have hpow_lt : r ^ k₁.val < r ^ k₂.val := Nat.pow_lt_pow_right (by omega) hlt
      refine ⟨r ^ k₂.val - r ^ k₁.val, by omega, ?_⟩
      refine mul_left_cancel₀ (pow_ne_zero (r ^ k₁.val) (hα_ne i)) ?_
      rw [← pow_add, Nat.add_sub_cancel' hpow_lt.le, mul_one, hval_eq]
    · have hpow_lt : r ^ k₂.val < r ^ k₁.val := Nat.pow_lt_pow_right (by omega) hlt
      refine ⟨r ^ k₁.val - r ^ k₂.val, by omega, ?_⟩
      refine mul_left_cancel₀ (pow_ne_zero (r ^ k₂.val) (hα_ne i)) ?_
      rw [← pow_add, Nat.add_sub_cancel' hpow_lt.le, mul_one, hval_eq]
  choose m_i hm_pos hm_pow using hroot
  let M : ℕ := Finset.univ.lcm m_i
  have hM_pos : 1 ≤ M := by
    rw [Nat.one_le_iff_ne_zero, Finset.lcm_ne_zero_iff]
    intro i _; have := hm_pos i; omega
  obtain ⟨ξ, hξ⟩ := exists_isPrimitiveRoot_of_pos (K := K) hM_pos
  have hM_zero : NeZero M := ⟨by omega⟩
  have hpow_M (i : Fin s) : α i ^ M = 1 := by
    obtain ⟨q, hq⟩ := (Finset.dvd_lcm (Finset.mem_univ i) : m_i i ∣ M)
    change α i ^ (Finset.univ.lcm m_i) = 1
    rw [hq, pow_mul, hm_pow i, one_pow]
  have hfind_eps (i : Fin s) : ∃ ε_i : ℕ, 1 ≤ ε_i ∧ ε_i ≤ M ∧ ξ ^ ε_i = α i := by
    obtain ⟨k, hk, hkeq⟩ := hξ.eq_pow_of_pow_eq_one (hpow_M i)
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : (1 : K) = α i := by simpa using hkeq
      exact ⟨M, hM_pos, le_rfl, by rw [hξ.pow_eq_one, h1]⟩
    · exact ⟨k, by omega, by omega, hkeq⟩
  choose ε hε1 hε2 hξε using hfind_eps
  exact ⟨M + 1, ξ, ε, by omega, by simpa using hξ, fun i ↦ ⟨hε1 i, by simpa using hε2 i⟩, hξε⟩

/-- **Characterization of reducible hypersurfaces idempotent under the `r`-th Hadamard power**: over
an algebraically closed field `K` of characteristic zero, for `1 ≤ s` and `2 ≤ r`, a union
`⋃ i : Fin s, C i` of irreducible hypersurfaces not contained in `coordHyperplaneUnion` satisfies
`hadamardPow (⋃ i, C i) r = ⋃ i, C i` if and only if all `C i` are binomial hypersurfaces of type
`(t, ε i)` sharing a common `(I₁, I₂)` and primitive `(t - 1)`-th root `ξ` whose `r`-fold products
of coefficients `ξ^{ε i}` stay within `{ξ^{ε j} | j}`. -/
theorem hadamardPow_iUnion_eq_self_iff {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {n s r : ℕ} (hs : 1 ≤ s) (hr : 2 ≤ r) {C : Fin s → Set (ℙ K (Fin (n + 1) → K))}
    (hC : ∀ i, IsIrreducibleHypersurface (C i))
    (hC_not : ∀ i, ¬ C i ⊆ coordHyperplaneUnion) :
    hadamardPow (⋃ i, C i) r = ⋃ i, C i ↔
      ∃ (t d : ℕ) (I₁ I₂ : Fin (n + 1) →₀ ℕ) (ξ : K) (ε : Fin s → ℕ),
        2 ≤ t ∧ 1 ≤ d ∧ I₁.degree = d ∧ I₂.degree = d ∧ I₁ ≠ I₂ ∧
        IsPrimitiveRoot ξ (t - 1) ∧
        Irreducible (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ (1 : K)) ∧
        (∀ i, 1 ≤ ε i ∧ ε i ≤ t - 1) ∧
        (∀ i, Irreducible
          (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ (ξ ^ ε i))) ∧
        (∀ i, C i = (MvPolynomial.monomial I₁ (1 : K) -
          MvPolynomial.monomial I₂ (ξ ^ ε i)).hypersurfaceLocus) ∧
        (∀ w : Fin s → ℕ, (∑ i, w i) = r → ∃ j : Fin s, (∏ i, (ξ ^ ε i) ^ w i) = ξ ^ ε j) := by
  classical
  constructor
  · intro hpow
    let i₀ : Fin s := ⟨0, hs⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
    obtain ⟨hfam_sub, hprod_hyp⟩ :=
      hadamardProdFamily_mem_and_isProjectiveHypersurface hC hC_not hpow
    obtain ⟨d, I₁, I₂, α₁, α₂, -, -, hd, hdeg₁, hdeg₂, hI, hα₁, hα₂, -, -, hirr₀, -, hC₀_eq, -⟩ :=
      exists_binomial_of_isProjectiveHypersurface_hadamardProd
        (hC i₀) (hC i₀) (hC_not i₀) (hC_not i₀) (hprod_hyp i₀ i₀)
    obtain ⟨hdisj, -, hgcd⟩ :=
      coprime_of_irreducible_monomial_sub_monomial hd hdeg₁ hdeg₂ hI hα₁ hirr₀
    have hcoeff_find (i : Fin s) :
        ∃ α : K, α ≠ 0 ∧ C i =
          (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ α).hypersurfaceLocus := by
      obtain ⟨d', J₁, J₂, γ₁, γ₂, δ₁, δ₂, hd', hdegJ₁, hdegJ₂, hJ, hγ₁, hγ₂, hδ₁, hδ₂,
          hirr_γ, -, hC₀_eq', hCi_eq', -⟩ :=
        exists_binomial_of_isProjectiveHypersurface_hadamardProd
          (hC i₀) (hC i) (hC_not i₀) (hC_not i) (hprod_hyp i₀ i)
      have heq_loc :
          (MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂).hypersurfaceLocus =
            (MvPolynomial.monomial J₁ γ₁ - MvPolynomial.monomial J₂ γ₂).hypersurfaceLocus :=
        hC₀_eq.symm.trans hC₀_eq'
      obtain ⟨c, -, hceq⟩ := (hypersurfaceLocus_eq_iff_exists_C_mul hd hd'
        ((MvPolynomial.isHomogeneous_monomial α₁ hdeg₁).sub
          (MvPolynomial.isHomogeneous_monomial α₂ hdeg₂))
        ((MvPolynomial.isHomogeneous_monomial γ₁ hdegJ₁).sub
          (MvPolynomial.isHomogeneous_monomial γ₂ hdegJ₂)) hirr₀ hirr_γ).mp heq_loc
      have hJ_mem (J : Fin (n + 1) →₀ ℕ) (hJ_nz : (MvPolynomial.monomial J₁ γ₁ -
          MvPolynomial.monomial J₂ γ₂).coeff J ≠ 0) : J = I₁ ∨ J = I₂ := by
        by_contra hnot; rw [not_or] at hnot; apply hJ_nz
        rw [hceq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
          MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hnot.1),
          ite_eq_right (Ne.symm hnot.2), sub_zero, mul_zero]
      have hJ₁_mem : J₁ = I₁ ∨ J₁ = I₂ := hJ_mem J₁ (by
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
          ite_eq_left rfl, ite_eq_right hJ.symm, sub_zero]; exact hγ₁)
      have hJ₂_mem : J₂ = I₁ ∨ J₂ = I₂ := hJ_mem J₂ (by
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
          ite_eq_right hJ, ite_eq_left rfl, zero_sub]; exact neg_ne_zero.mpr hγ₂)
      rcases hJ₁_mem with hJ₁ | hJ₁ <;> rcases hJ₂_mem with hJ₂ | hJ₂
      · exact (hJ (hJ₁.trans hJ₂.symm)).elim
      · rw [hJ₁, hJ₂] at hCi_eq'
        exact ⟨δ₂ / δ₁, div_ne_zero hδ₂ hδ₁,
          hCi_eq'.trans (hypersurfaceLocus_monomial_sub_eq_monic hδ₁)⟩
      · rw [hJ₁, hJ₂] at hCi_eq'
        have hswap :
            (MvPolynomial.monomial I₂ δ₁ - MvPolynomial.monomial I₁ δ₂).hypersurfaceLocus =
              (MvPolynomial.monomial I₁ δ₂ - MvPolynomial.monomial I₂ δ₁).hypersurfaceLocus := by
          ext p; simp only [MvPolynomial.mem_hypersurfaceLocus_iff]
          exact forall₂_congr fun v _ ↦ by rw [map_sub, map_sub, sub_eq_zero, sub_eq_zero, eq_comm]
        exact ⟨δ₁ / δ₂, div_ne_zero hδ₁ hδ₂,
          hCi_eq'.trans (hswap.trans (hypersurfaceLocus_monomial_sub_eq_monic hδ₂))⟩
      · exact (hJ (hJ₁.trans hJ₂.symm)).elim
    choose α hα_ne hC_α using hcoeff_find
    have hirr_α {c : K} (hc : c ≠ 0) :
        Irreducible (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ c) :=
      MvPolynomial.irreducible_monomial_sub_monomial one_ne_zero hc hI hdeg₁ hdeg₂ hd hdisj hgcd
    have hprod_α : ∀ w : Fin s → ℕ, (∑ i, w i) = m + 2 →
        ∃ j : Fin s, (∏ i, α i ^ w i) = α j := by
      intro w hw
      obtain ⟨f, hf⟩ := exists_fun_prod_eq_of_sum_eq α hw
      obtain ⟨j, hj⟩ := hfam_sub f
      have hfam_eq : hadamardProdFamily (fun k ↦ C (f k)) =
          (MvPolynomial.monomial I₁ (1 : K) -
            MvPolynomial.monomial I₂ (∏ k, α (f k))).hypersurfaceLocus := by
        have hfun : (fun k ↦ C (f k)) = fun k ↦ (MvPolynomial.monomial I₁ (1 : K) -
            MvPolynomial.monomial I₂ (α (f k))).hypersurfaceLocus :=
          funext fun k ↦ hC_α (f k)
        rw [hfun]
        exact hadamardProdFamily_binomial_hypersurfaceLocus (fun k ↦ α (f k))
          hd hdeg₁ hdeg₂ hdisj (fun k ↦ hα_ne (f k))
      have heq_loc :
          (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ (α j)).hypersurfaceLocus =
            (MvPolynomial.monomial I₁ (1 : K) -
              MvPolynomial.monomial I₂ (∏ i, α i ^ w i)).hypersurfaceLocus := by
        rw [← hC_α j, ← hj, hfam_eq, hf]
      have hprod_ne : (∏ i : Fin s, α i ^ w i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hα_ne i)
      obtain ⟨c, -, hceq⟩ := (hypersurfaceLocus_eq_iff_exists_C_mul hd hd
        (isHomogeneous_binomial_monic (α j) hdeg₁ hdeg₂)
        (isHomogeneous_binomial_monic (∏ i, α i ^ w i) hdeg₁ hdeg₂)
        (hirr_α (hα_ne j)) (hirr_α hprod_ne)).mp heq_loc
      have hc1 : c = 1 := by
        have h1 := congrArg (fun p : MvPolynomial (Fin (n + 1)) K ↦ p.coeff I₁) hceq
        simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, hI.symm] using h1.symm
      have h2 := congrArg (fun p : MvPolynomial (Fin (n + 1)) K ↦ p.coeff I₂) hceq
      simp only [hc1, map_one, one_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
        ite_eq_right hI, ↓reduceIte, zero_sub, neg_inj] at h2
      exact ⟨j, h2⟩
    obtain ⟨t, ξ, ε, ht2, hξ, hε, hξε⟩ :=
      exists_primitiveRoot_pow_of_prod_mem_range hr hα_ne hprod_α
    refine ⟨t, d, I₁, I₂, ξ, ε, ht2, hd, hdeg₁, hdeg₂, hI, hξ, hirr_α one_ne_zero, hε,
      fun i ↦ hξε i ▸ hirr_α (hα_ne i), fun i ↦ hξε i ▸ hC_α i, fun w hw ↦ ?_⟩
    obtain ⟨j, hj⟩ := hprod_α w hw
    exact ⟨j, by simpa only [hξε] using hj⟩
  · rintro ⟨t, d, I₁, I₂, ξ, ε, -, hd, hdeg₁, hdeg₂, hI, hξ, -, hε, hirr, hC_eq, hprod⟩
    exact hadamardPow_iUnion_eq_self_of_binomial_type hs (by omega) hd hdeg₁ hdeg₂ hI hξ hε
      hirr hC_eq hprod

/-- A finite product of homogeneous polynomials cuts out the union of their projective hypersurface
loci. -/
theorem hypersurfaceLocus_prod_eq_iUnion {K : Type*} [Field K] {n s : ℕ}
    {f : Fin s → MvPolynomial (Fin (n + 1)) K} {d : Fin s → ℕ}
    (hf_hom : ∀ i, (f i).IsHomogeneous (d i)) :
    (∏ i : Fin s, f i).hypersurfaceLocus = ⋃ i : Fin s, (f i).hypersurfaceLocus := by
  have hprod_hom : (∏ i : Fin s, f i).IsHomogeneous (∑ i : Fin s, d i) := by
    have hfin : ∀ t : Finset (Fin s),
        (∏ i ∈ t, f i).IsHomogeneous (∑ i ∈ t, d i) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_C (Fin (n + 1)) (1 : K)
      | insert i u hiu ih =>
        rw [Finset.prod_insert hiu, Finset.sum_insert hiu]
        exact (hf_hom i).mul ih
    exact hfin Finset.univ
  ext p
  rw [MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep hprod_hom p, map_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Set.mem_iUnion]
  exact exists_congr fun i ↦ (MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep (hf_hom i) p).symm

/-- Polynomial-product version of `hadamardPow_iUnion_eq_self_iff` for `C = Z(∏ i, f i)`. -/
theorem hadamardPow_hypersurfaceLocus_prod_eq_self_iff
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n s r : ℕ} (hs : 1 ≤ s) (hr : 2 ≤ r)
    {f : Fin s → MvPolynomial (Fin (n + 1)) K} {d : Fin s → ℕ}
    (hd : ∀ i, 1 ≤ d i) (hf_hom : ∀ i, (f i).IsHomogeneous (d i))
    (hf_irr : ∀ i, Irreducible (f i))
    (hf_not : ∀ i, ¬ (f i).hypersurfaceLocus ⊆ coordHyperplaneUnion) :
    hadamardPow (∏ i : Fin s, f i).hypersurfaceLocus r = (∏ i : Fin s, f i).hypersurfaceLocus ↔
      ∃ (t d₀ : ℕ) (I₁ I₂ : Fin (n + 1) →₀ ℕ) (ξ : K) (ε : Fin s → ℕ),
        2 ≤ t ∧ 1 ≤ d₀ ∧ I₁.degree = d₀ ∧ I₂.degree = d₀ ∧ I₁ ≠ I₂ ∧
        IsPrimitiveRoot ξ (t - 1) ∧
        Irreducible (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ (1 : K)) ∧
        (∀ i, 1 ≤ ε i ∧ ε i ≤ t - 1) ∧
        (∀ i, Irreducible
          (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ (ξ ^ ε i))) ∧
        (∀ i, (f i).hypersurfaceLocus = (MvPolynomial.monomial I₁ (1 : K) -
          MvPolynomial.monomial I₂ (ξ ^ ε i)).hypersurfaceLocus) ∧
        (∀ w : Fin s → ℕ, (∑ i, w i) = r → ∃ j : Fin s, (∏ i, (ξ ^ ε i) ^ w i) = ξ ^ ε j) := by
  rw [hypersurfaceLocus_prod_eq_iUnion hf_hom]
  exact hadamardPow_iUnion_eq_self_iff hs hr
    (fun i ↦ ⟨d i, f i, hd i, hf_hom i, hf_irr i, rfl⟩) hf_not

end HadamardPowConverses

/-! ### Part 4: Six-component cyclic family and exponent-one counterexample -/

section SixFamilyAndCounterexample

/-- The `6`-component cyclic family `𝒞_{j + 1} = Z(X^{I₁} - ξ^{j + 1} X^{I₂})` (`j : Fin 6`) of
binomial hypersurfaces attached to `I₁, I₂` and a primitive `6`-th root of unity `ξ`. -/
noncomputable def binomialSixFamily {K : Type*} [Field K] {n : ℕ}
    (I₁ I₂ : Fin (n + 1) →₀ ℕ) (ξ : K) (j : Fin 6) : Set (ℙ K (Fin (n + 1) → K)) :=
  (MvPolynomial.monomial I₁ (1 : K) - MvPolynomial.monomial I₂ (ξ ^ (j.val + 1))).hypersurfaceLocus

/-- Definitional unfolding of `Papers.arxiv_2109_09548.binomialSixFamily`. -/
theorem binomialSixFamily_def {K : Type*} [Field K] {n : ℕ}
    (I₁ I₂ : Fin (n + 1) →₀ ℕ) (ξ : K) (j : Fin 6) :
    binomialSixFamily I₁ I₂ ξ j =
      (MvPolynomial.monomial I₁ (1 : K) -
        MvPolynomial.monomial I₂ (ξ ^ (j.val + 1))).hypersurfaceLocus :=
  rfl

/-- **Hadamard multiplication table for the `6`-component cyclic family**: over an algebraically
closed field `K`, for disjointly supported multi-indices `I₁, I₂` of degree `d ≥ 1` and a
primitive `6`-th root of unity `ξ`, `𝒞_{j + 1} ⋆ 𝒞_{k + 1} = 𝒞_{((j + k + 1) % 6) + 1}`. -/
theorem hadamardProd_binomialSixFamily {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ}
    {I₁ I₂ : Fin (n + 1) →₀ ℕ} (hd : 1 ≤ d) (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d)
    (hdisj : Disjoint I₁.support I₂.support) {ξ : K} (hξ : IsPrimitiveRoot ξ 6) (j k : Fin 6) :
    hadamardProd (binomialSixFamily I₁ I₂ ξ j) (binomialSixFamily I₁ I₂ ξ k) =
      binomialSixFamily I₁ I₂ ξ ⟨(j.val + k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ := by
  have hξ_ne : ξ ≠ 0 := hξ.ne_zero (by omega)
  rw [binomialSixFamily_def, binomialSixFamily_def, binomialSixFamily_def,
    hadamardProd_binomial_hypersurfaceLocus 1 (ξ ^ (k.val + 1)) hd hdeg₁ hdeg₂ hdisj
      one_ne_zero (pow_ne_zero _ hξ_ne),
    one_mul, ← pow_add]
  have hpow : ξ ^ (j.val + 1 + (k.val + 1)) = ξ ^ ((j.val + k.val + 1) % 6 + 1) := by
    have hdiv := Nat.div_add_mod (j.val + k.val + 1) 6
    have hexp : j.val + 1 + (k.val + 1) =
        6 * ((j.val + k.val + 1) / 6) + ((j.val + k.val + 1) % 6 + 1) := by
      omega
    rw [hexp, pow_add, pow_mul, hξ.pow_eq_one, one_pow, one_mul]
  rw [hpow]

/-- Over an algebraically closed field `K`, for disjointly supported multi-indices `I₁, I₂` of
degree `d ≥ 1` and a primitive `6`-th root of unity `ξ`, the Hadamard square of `𝒞₁ ∪ 𝒞₃ ∪ 𝒞₅`
equals `𝒞₂ ∪ 𝒞₄ ∪ 𝒞₆`. -/
theorem hadamardPow_two_binomialSixFamily {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ}
    {I₁ I₂ : Fin (n + 1) →₀ ℕ} (hd : 1 ≤ d) (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d)
    (hdisj : Disjoint I₁.support I₂.support) {ξ : K} (hξ : IsPrimitiveRoot ξ 6) :
    hadamardPow
      (binomialSixFamily I₁ I₂ ξ 0 ∪ binomialSixFamily I₁ I₂ ξ 2 ∪ binomialSixFamily I₁ I₂ ξ 4)
      2 =
      binomialSixFamily I₁ I₂ ξ 1 ∪ binomialSixFamily I₁ I₂ ξ 3 ∪ binomialSixFamily I₁ I₂ ξ 5 := by
  have htab := hadamardProd_binomialSixFamily hd hdeg₁ hdeg₂ hdisj hξ
  rw [hadamardPow_two]
  simp only [hadamardProd_union_left, hadamardProd_union_right, htab]
  ext x
  simp only [Set.mem_union]
  tauto

/-- Over an algebraically closed field `K`, for disjointly supported multi-indices `I₁, I₂` of
degree `d ≥ 1` and a primitive `6`-th root of unity `ξ`, the Hadamard cube of `𝒞₁ ∪ 𝒞₃ ∪ 𝒞₅`
equals `𝒞₁ ∪ 𝒞₃ ∪ 𝒞₅`. -/
theorem hadamardPow_three_binomialSixFamily {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ}
    {I₁ I₂ : Fin (n + 1) →₀ ℕ} (hd : 1 ≤ d) (hdeg₁ : I₁.degree = d) (hdeg₂ : I₂.degree = d)
    (hdisj : Disjoint I₁.support I₂.support) {ξ : K} (hξ : IsPrimitiveRoot ξ 6) :
    hadamardPow
      (binomialSixFamily I₁ I₂ ξ 0 ∪ binomialSixFamily I₁ I₂ ξ 2 ∪ binomialSixFamily I₁ I₂ ξ 4)
      3 =
      binomialSixFamily I₁ I₂ ξ 0 ∪ binomialSixFamily I₁ I₂ ξ 2 ∪ binomialSixFamily I₁ I₂ ξ 4 := by
  let _ : TopologicalSpace (ℙ K (Fin (n + 1) → K)) := projZariskiTopology K (Fin (n + 1))
  have hclosed : IsClosed
      (binomialSixFamily I₁ I₂ ξ 0 ∪ binomialSixFamily I₁ I₂ ξ 2 ∪
        binomialSixFamily I₁ I₂ ξ 4) :=
    ((isClosed_projZariski_hypersurfaceLocus _).union
      (isClosed_projZariski_hypersurfaceLocus _)).union
      (isClosed_projZariski_hypersurfaceLocus _)
  have htab := hadamardProd_binomialSixFamily hd hdeg₁ hdeg₂ hdisj hξ
  rw [show (3 : ℕ) = 1 + 2 by norm_num, hadamardPow_add, hadamardPow_one_of_isClosed hclosed,
    hadamardPow_two_binomialSixFamily hd hdeg₁ hdeg₂ hdisj hξ]
  simp only [hadamardProd_union_left, hadamardProd_union_right, htab]
  ext x
  simp only [Set.mem_union]
  tauto

/-- **Concrete complex instantiation of the `6`-component cyclic family**: in `ℙ ℂ (Fin 3 → ℂ)`
with `ξ = exp(2πi / 6)`, `I₁ = e₀`, `I₂ = e₁`, each `𝒞_{j + 1}` is of type `(7, j + 1)`, the full
multiplication table holds, `(𝒞₁ ∪ 𝒞₃ ∪ 𝒞₅)^{⋆ 2} = 𝒞₂ ∪ 𝒞₄ ∪ 𝒞₆`, and
`(𝒞₁ ∪ 𝒞₃ ∪ 𝒞₅)^{⋆ 3} = 𝒞₁ ∪ 𝒞₃ ∪ 𝒞₅`. -/
theorem example_six_family_complex :
    let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 6)
    let I₁ : Fin 3 →₀ ℕ := Finsupp.single 0 1
    let I₂ : Fin 3 →₀ ℕ := Finsupp.single 1 1
    IsPrimitiveRoot ξ 6 ∧
      (∀ j : Fin 6, IsBinomialHypersurfaceOfType (binomialSixFamily I₁ I₂ ξ j) 7 (j.val + 1)) ∧
      (∀ j k : Fin 6,
        hadamardProd (binomialSixFamily I₁ I₂ ξ j) (binomialSixFamily I₁ I₂ ξ k) =
          binomialSixFamily I₁ I₂ ξ ⟨(j.val + k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) ∧
      hadamardPow
        (binomialSixFamily I₁ I₂ ξ 0 ∪ binomialSixFamily I₁ I₂ ξ 2 ∪ binomialSixFamily I₁ I₂ ξ 4)
        2 =
        binomialSixFamily I₁ I₂ ξ 1 ∪ binomialSixFamily I₁ I₂ ξ 3 ∪ binomialSixFamily I₁ I₂ ξ 5 ∧
      hadamardPow
        (binomialSixFamily I₁ I₂ ξ 0 ∪ binomialSixFamily I₁ I₂ ξ 2 ∪ binomialSixFamily I₁ I₂ ξ 4)
        3 =
        binomialSixFamily I₁ I₂ ξ 0 ∪ binomialSixFamily I₁ I₂ ξ 2 ∪
          binomialSixFamily I₁ I₂ ξ 4 := by
  intro ξ I₁ I₂
  have hξ : IsPrimitiveRoot ξ 6 := by
    simpa [ξ] using Complex.isPrimitiveRoot_exp 6 (by norm_num)
  have hI : I₁ ≠ I₂ := fun h ↦ by simpa [I₁, I₂] using congrArg (fun x : Fin 3 →₀ ℕ ↦ x 0) h
  have hdeg₁ : I₁.degree = 1 := by simp [I₁]
  have hdeg₂ : I₂.degree = 1 := by simp [I₂]
  have hdisj : Disjoint I₁.support I₂.support := by simp [I₁, I₂]
  have hgcd : Nat.gcd (I₁.support.gcd I₁) (I₂.support.gcd I₂) = 1 := by simp [I₁, I₂]
  have hξ_ne : ξ ≠ 0 := hξ.ne_zero (by omega)
  refine ⟨hξ, fun j ↦ ?_,
    hadamardProd_binomialSixFamily le_rfl hdeg₁ hdeg₂ hdisj hξ,
    hadamardPow_two_binomialSixFamily le_rfl hdeg₁ hdeg₂ hdisj hξ,
    hadamardPow_three_binomialSixFamily le_rfl hdeg₁ hdeg₂ hdisj hξ⟩
  refine ⟨Nat.succ_pos j.val, by omega, 1, I₁, I₂, ξ, le_rfl, hdeg₁, hdeg₂, hI, hξ, ?_,
    binomialSixFamily_def I₁ I₂ ξ j⟩
  exact MvPolynomial.irreducible_monomial_sub_monomial one_ne_zero (pow_ne_zero _ hξ_ne) hI
    hdeg₁ hdeg₂ le_rfl hdisj hgcd

private lemma irreducible_trinomial_fin3_complex (c₁ c₂ : ℂ) :
    Irreducible (MvPolynomial.X (0 : Fin 3) + MvPolynomial.C c₁ * MvPolynomial.X 1 +
      MvPolynomial.C c₂ * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) := by
  let ψ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.aeval
      ![MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1 +
          MvPolynomial.C c₂ * MvPolynomial.X 2,
        MvPolynomial.X 1, MvPolynomial.X 2]
  let φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.aeval
      ![MvPolynomial.X 0 - MvPolynomial.C c₁ * MvPolynomial.X 1 -
          MvPolynomial.C c₂ * MvPolynomial.X 2,
        MvPolynomial.X 1, MvPolynomial.X 2]
  have hφψ : φ.comp ψ = AlgHom.id ℂ (MvPolynomial (Fin 3) ℂ) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    fin_cases i <;> simp [φ, ψ]
    ring
  have hψφ : ψ.comp φ = AlgHom.id ℂ (MvPolynomial (Fin 3) ℂ) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    fin_cases i <;> simp [φ, ψ]
    ring
  let e : MvPolynomial (Fin 3) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
    AlgEquiv.ofAlgHom ψ φ hψφ hφψ
  have he0 : e (MvPolynomial.X 0) = MvPolynomial.X 0 +
      MvPolynomial.C c₁ * MvPolynomial.X 1 + MvPolynomial.C c₂ * MvPolynomial.X 2 := by
    simp [e, ψ]
  rw [← he0]
  have hirrX : Irreducible (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) :=
    MvPolynomial.prime_X.irreducible
  exact ⟨fun hu ↦ hirrX.not_isUnit (by simpa using hu.map e.symm), fun a b hab ↦ by
    have hmul := congrArg e.symm hab
    rw [map_mul, AlgEquiv.symm_apply_apply] at hmul
    exact (hirrX.isUnit_or_isUnit hmul).imp
      (fun ha ↦ by simpa using ha.map e)
      (fun hb ↦ by simpa using hb.map e)⟩

private lemma not_isBinomialHypersurface_trinomial_complex {c₁ c₂ : ℂ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    ¬ IsBinomialHypersurface
      ((MvPolynomial.X (0 : Fin 3) + MvPolynomial.C c₁ * MvPolynomial.X 1 +
        MvPolynomial.C c₂ * MvPolynomial.X 2 :
          MvPolynomial (Fin 3) ℂ).hypersurfaceLocus) := by
  let f : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1 + MvPolynomial.C c₂ * MvPolynomial.X 2
  have hf_hom : f.IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).add
      ((MvPolynomial.isHomogeneous_X ℂ 1).C_mul c₁)).add
      ((MvPolynomial.isHomogeneous_X ℂ 2).C_mul c₂)
  have hf_irr : Irreducible f := irreducible_trinomial_fin3_complex c₁ c₂
  rintro ⟨d, I₁, I₂, α₁, α₂, hd, hdeg₁, hdeg₂, hI, -, -, hirr_g, hloc⟩
  let g : MvPolynomial (Fin 3) ℂ := MvPolynomial.monomial I₁ α₁ - MvPolynomial.monomial I₂ α₂
  have hg_hom : g.IsHomogeneous d :=
    (MvPolynomial.isHomogeneous_monomial α₁ hdeg₁).sub
      (MvPolynomial.isHomogeneous_monomial α₂ hdeg₂)
  obtain ⟨c, hc, hceq⟩ := (hypersurfaceLocus_eq_iff_exists_C_mul le_rfl hd hf_hom hg_hom
    hf_irr hirr_g).mp hloc
  have hsupp_g (J : Fin 3 →₀ ℕ) (hJc : g.coeff J ≠ 0) : J = I₁ ∨ J = I₂ := by
    by_contra hnot
    rw [not_or] at hnot
    exact hJc (by simp [g, MvPolynomial.coeff_monomial, Ne.symm hnot.1, Ne.symm hnot.2])
  have hf_coeff (j : Fin 3) :
      g.coeff (Finsupp.single j 1) = c * f.coeff (Finsupp.single j 1) := by
    rw [hceq, MvPolynomial.coeff_C_mul]
  have hne01 : (Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    simpa using congrArg (fun x : Fin 3 →₀ ℕ ↦ x 0) h
  have hne02 : (Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := fun h ↦ by
    simpa using congrArg (fun x : Fin 3 →₀ ℕ ↦ x 0) h
  have hne12 : (Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := fun h ↦ by
    simpa using congrArg (fun x : Fin 3 →₀ ℕ ↦ x 1) h
  have h0_mem : Finsupp.single (0 : Fin 3) 1 = I₁ ∨ Finsupp.single (0 : Fin 3) 1 = I₂ := by
    refine hsupp_g _ ?_
    rw [hf_coeff 0]
    have hc0 : f.coeff (Finsupp.single 0 1) = 1 := by
      simp [f, MvPolynomial.X, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
        hne01.symm, hne02.symm]
    rw [hc0, mul_one]; exact hc
  have h1_mem : Finsupp.single (1 : Fin 3) 1 = I₁ ∨ Finsupp.single (1 : Fin 3) 1 = I₂ := by
    refine hsupp_g _ ?_
    rw [hf_coeff 1]
    have hc1 : f.coeff (Finsupp.single 1 1) = c₁ := by
      simp [f, MvPolynomial.X, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
        hne01, hne12.symm]
    rw [hc1]; exact mul_ne_zero hc hc₁
  have h2_mem : Finsupp.single (2 : Fin 3) 1 = I₁ ∨ Finsupp.single (2 : Fin 3) 1 = I₂ := by
    refine hsupp_g _ ?_
    rw [hf_coeff 2]
    have hc2 : f.coeff (Finsupp.single 2 1) = c₂ := by
      simp [f, MvPolynomial.X, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
        hne02, hne12]
    rw [hc2]; exact mul_ne_zero hc hc₂
  rcases h0_mem with h0 | h0 <;> rcases h1_mem with h1 | h1 <;> rcases h2_mem with h2 | h2
  · exact hne01 (h0.trans h1.symm)
  · exact hne01 (h0.trans h1.symm)
  · exact hne02 (h0.trans h2.symm)
  · exact hne12 (h1.trans h2.symm)
  · exact hne12 (h1.trans h2.symm)
  · exact hne02 (h0.trans h2.symm)
  · exact hne01 (h0.trans h1.symm)
  · exact hne01 (h0.trans h1.symm)

/-- **Exponent-one counterexample on `ℙ^2(ℂ)`**: the distinct trinomial lines
`C₁ = Z(x_0 + x_1 + x_2)` and `C₂ = Z(x_0 + 2 x_1 + 3 x_2)` are irreducible hypersurfaces not
contained in `coordHyperplaneUnion`, satisfy `hadamardPow C₁ 1 = C₁` and
`hadamardPow (C₁ ∪ C₂) 1 = C₁ ∪ C₂`, yet neither `C₁` nor `C₂` is binomial. -/
theorem counterexample_powhyper_exponent_one_trinomial_complex :
    let C₁ : Set (ℙ ℂ (Fin 3 → ℂ)) :=
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 :
        MvPolynomial (Fin 3) ℂ).hypersurfaceLocus
    let C₂ : Set (ℙ ℂ (Fin 3 → ℂ)) :=
      (MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1 +
        MvPolynomial.C 3 * MvPolynomial.X 2 :
          MvPolynomial (Fin 3) ℂ).hypersurfaceLocus
    IsIrreducibleHypersurface C₁ ∧
      IsIrreducibleHypersurface C₂ ∧
      C₁ ≠ C₂ ∧
      ¬ C₁ ⊆ coordHyperplaneUnion ∧
      ¬ C₂ ⊆ coordHyperplaneUnion ∧
      hadamardPow C₁ 1 = C₁ ∧
      hadamardPow (C₁ ∪ C₂) 1 = C₁ ∪ C₂ ∧
      ¬ IsBinomialHypersurface C₁ ∧
      ¬ IsBinomialHypersurface C₂ := by
  intro C₁ C₂
  let f₁ : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
  let f₂ : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1 + MvPolynomial.C 3 * MvPolynomial.X 2
  have hf₁_hom : f₁.IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).add
      (MvPolynomial.isHomogeneous_X ℂ 1)).add (MvPolynomial.isHomogeneous_X ℂ 2)
  have hf₂_hom : f₂.IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).add
      ((MvPolynomial.isHomogeneous_X ℂ 1).C_mul 2)).add
      ((MvPolynomial.isHomogeneous_X ℂ 2).C_mul 3)
  have hC₁_irr : IsIrreducibleHypersurface C₁ :=
    ⟨1, f₁, le_rfl, hf₁_hom, by simpa [f₁] using irreducible_trinomial_fin3_complex 1 1, rfl⟩
  have hC₂_irr : IsIrreducibleHypersurface C₂ :=
    ⟨1, f₂, le_rfl, hf₂_hom, irreducible_trinomial_fin3_complex 2 3, rfl⟩
  let v₁ : Fin 3 → ℂ := ![-2, 1, 1]
  have hv₁ : v₁ ≠ 0 := Function.ne_iff.mpr ⟨1, by simp [v₁]⟩
  have hv₁_C₁ : mk ℂ v₁ hv₁ ∈ C₁ := by
    rw [show C₁ = f₁.hypersurfaceLocus from rfl, MvPolynomial.mk_mem_hypersurfaceLocus_iff hf₁_hom]
    norm_num [f₁, v₁]
  have hv₁_not : mk ℂ v₁ hv₁ ∉ coordHyperplaneUnion := by
    rw [mk_notMem_coordHyperplaneUnion_iff]
    intro i; fin_cases i <;> norm_num [v₁]
  let v₂ : Fin 3 → ℂ := ![-5, 1, 1]
  have hv₂ : v₂ ≠ 0 := Function.ne_iff.mpr ⟨1, by simp [v₂]⟩
  have hv₂_C₂ : mk ℂ v₂ hv₂ ∈ C₂ := by
    rw [show C₂ = f₂.hypersurfaceLocus from rfl, MvPolynomial.mk_mem_hypersurfaceLocus_iff hf₂_hom]
    norm_num [f₂, v₂]
  have hv₂_not : mk ℂ v₂ hv₂ ∉ coordHyperplaneUnion := by
    rw [mk_notMem_coordHyperplaneUnion_iff]
    intro i; fin_cases i <;> norm_num [v₂]
  have hne : C₁ ≠ C₂ := fun heq ↦ by
    have hv₁_C₂ : mk ℂ v₁ hv₁ ∈ C₂ := heq ▸ hv₁_C₁
    rw [show C₂ = f₂.hypersurfaceLocus from rfl,
      MvPolynomial.mk_mem_hypersurfaceLocus_iff hf₂_hom] at hv₁_C₂
    norm_num [f₂, v₁] at hv₁_C₂
  let _ : TopologicalSpace (ℙ ℂ (Fin 3 → ℂ)) := projZariskiTopology ℂ (Fin 3)
  have hunion_closed : IsClosed (C₁ ∪ C₂) :=
    hC₁_irr.isClosed_projZariski.union hC₂_irr.isClosed_projZariski
  refine ⟨hC₁_irr, hC₂_irr, hne, fun hsub ↦ hv₁_not (hsub hv₁_C₁),
    fun hsub ↦ hv₂_not (hsub hv₂_C₂),
    hadamardPow_one_of_isClosed hC₁_irr.isClosed_projZariski,
    hadamardPow_one_of_isClosed hunion_closed, ?_, ?_⟩
  · simpa [C₁] using not_isBinomialHypersurface_trinomial_complex (c₁ := 1) (c₂ := 1)
      one_ne_zero one_ne_zero
  · exact not_isBinomialHypersurface_trinomial_complex (by norm_num) (by norm_num)

end SixFamilyAndCounterexample

end Papers.arxiv_2109_09548
