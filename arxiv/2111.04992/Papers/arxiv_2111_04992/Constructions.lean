/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Sho Suda, Akane Urano,
   "Mutually orthogonal Sudoku Latin squares and their graphs", arXiv:2111.04992,
   https://arxiv.org/abs/2111.04992, DOI: https://doi.org/10.1007/s00373-023-02718-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2111_04992.MOSLSSpectrum

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Constructions of Mutually Orthogonal Sudoku Latin Squares

This module formalizes Section 4 (`\section{Construction of mutually orthogonal Sudoku Latin
squares}`) and Table 1 of `arXiv:2111.04992` (S. Kubota, S. Suda, and A. Urano, *Mutually
orthogonal Sudoku Latin squares and their graphs*):

1. **Finite-field construction (Section 4.1)**: on `AdjoinRoot f` for any irreducible polynomial
   `f : (ZMod p)[X]` of degree `m + n` (`0 < m`, `0 < n`), the affine squares
   `finiteFieldLatinSquare ha` (`(x, y) ↦ x - a * y`) partitioned into degree-split cosets `X_k`
   (`rowBlockFinEquiv`) and `Y_ℓ` (`colBlockFinEquiv`) reindex via `adjoinRootSudoku` to mutually
   orthogonal block-permutational Sudoku Latin squares whenever `a = AdjoinRoot.mk f g` for a
   polynomial `g` of degree `n` (`isSudoku_adjoinRootSudoku`,
   `exists_permMatrix_sudokuBlock_adjoinRootSudoku`, `isBlockPermutational_adjoinRootSudoku`).
   Combining degree-`n` and transposed degree-`m` families yields `exists_mosls_of_prime_pow`
   (`\label{thm:const}`), alongside single-factor `(p ^ m, 1)` and `(1, p ^ n)` constructions.
2. **Kronecker-type recursive construction (Section 4.2)**: `sudokuProd` combines Sudoku Latin
   squares of types `(q₁, r₁)` and `(q₂, r₂)` into a Sudoku Latin square of type
   `(q₁ * q₂, r₁ * r₂)` preserving orthogonality and block-permutational structure, establishing
   `exists_orthogonal_mosls_mul` (`\label{thm:rec}`) directly from the commutation hypothesis
   `Commute (molsSingletonAdjMatrix Lᵢ m) (moslsB qᵢ rᵢ)`.
3. **Prime-product theorem and boundary correction**: `printedEll`, counterexamples
   `not_exists_mosls_printedEll_two_one_zero`, `not_exists_mols_of_printedEll_zero_right`, and
   `not_exists_mols_of_printedEll_zero_left`, and the repaired bound `sharpEll` with
   `exists_mosls_prod_of_primes`.
4. **Small-order lower bounds (Table 1)**: all 18 rows of Table 1 (`order ∈ {2, ..., 12}`),
   including Parker's `10 × 10` orthogonal pair for `(10, (1, 10))` (`f ≥ 2`) and five mutually
   orthogonal Latin squares of order `12` from orthomorphisms of `ZMod 6 × ZMod 2` for
   `(12, (1, 12))` (`f ≥ 5`).

## Main declarations

- `finiteFieldLatinSquare`, `orthogonal_finiteFieldLatinSquare`:
  subtraction-multiplication Latin squares `(x, y) ↦ x - a * y` over a field.
- `finPowEquivVec`, `polyOfVec`, `rowBlockFinEquiv`,
  `colBlockFinEquiv`, `adjoinRootSymEquiv`,
  `adjoinRootSudoku`: polynomial-coset partitions `X_k, Y_ℓ` and reindexed Sudoku
  squares on `AdjoinRoot f`.
- `isSudoku_adjoinRootSudoku`,
  `exists_permMatrix_sudokuBlock_adjoinRootSudoku`,
  `isBlockPermutational_adjoinRootSudoku`: Sudoku property and `\label{lem:adj1}`.
- `exists_irreducible_zmod_natDegree`, `exists_mosls_of_prime_pow`,
  `exists_mosls_of_prime_pow_one_right`,
  `exists_mosls_of_prime_pow_one_left`: prime-power MOSLS (`\label{thm:const}`).
- `prodRowEquiv`, `prodColEquiv`, `prodSymEquiv`,
  `sudokuProd`, `orthogonal_sudokuProd`,
  `areMutuallyOrthogonal_sudokuProd`, `isSudoku_sudokuProd`,
  `isBlockPermutational_sudokuProd`,
  `exists_mosls_mul_of_commute`, `exists_orthogonal_mosls_mul`:
  recursive product construction (`\label{thm:rec}`).
- `printedEll`, `not_exists_mosls_printedEll_two_one_zero`,
  `not_exists_mols_of_printedEll_zero_right`,
  `not_exists_mols_of_printedEll_zero_left`, `sharpEll`,
  `exists_mosls_prod_of_primes`: prime-product MOSLS theorem and boundary analysis.
- `parker10A`, `parker10B`, `orthogonal_parker10A_parker10B`,
  `orthomorphismSquare`, `orthogonal_orthomorphismSquare`,
  `exists_mosls_order_two_type_one_two` through
  `exists_mosls_order_twelve_type_three_four`: all 18 entries of Table 1.

## Source correspondence

Corresponds to `main.tex`, Section 4:
- Finite-field `L_a`, `X_k`, `Y_ℓ`, and Sudoku lemma (`main.tex:498-529`):
  `finiteFieldLatinSquare`, `rowBlockFinEquiv`,
  `colBlockFinEquiv`, `adjoinRootSudoku`,
  `isSudoku_adjoinRootSudoku`.
- Block-permutational lemma (`\label{lem:adj1}`, `main.tex:534-555`):
  `exists_permMatrix_sudokuBlock_adjoinRootSudoku`,
  `isBlockPermutational_adjoinRootSudoku`.
- Prime-power construction (`\label{thm:const}`, `main.tex:558-561`):
  `exists_mosls_of_prime_pow`.
- Recursive product construction (`\label{thm:rec}`, `main.tex:566-571`):
  `sudokuProd`, `exists_orthogonal_mosls_mul`,
  `exists_mosls_mul_of_commute`.
- Prime-product theorem (`main.tex:602-614`): `printedEll`, `sharpEll`,
  `exists_mosls_prod_of_primes`.
- Table 1 (`main.tex:615-639`): `exists_mosls_order_two_type_one_two` through
  `exists_mosls_order_twelve_type_three_four`.

## Formalization notes

In Theorem 4.5 (`main.tex:602-614`), the displayed piecewise definition of `\ell(p, m, n)`
(`main.tex:608-612`, formalized verbatim as `printedEll`) writes `\max\{p^m(p - 1), p^n - 1\}` for
`m > 0, n = 0` and `\max\{p^m - 1, p^n(p - 1)\}` for `m = 0, n > 0`. Since `p^0 - 1 = 0` and
`p^m(p - 1) \ge p^m > p^m - 1` for every prime `p` and `m > 0`, those two branches evaluate to
`p^m(p - 1)` and `p^n(p - 1)`, exceeding the universal MOLS upper bound `p^m - 1` (respectively
`p^n - 1`) on a carrier of order `p^m` (respectively `p^n`), as shown in
`not_exists_mosls_printedEll_two_one_zero`, `not_exists_mols_of_printedEll_zero_right`, and
`not_exists_mols_of_printedEll_zero_left` (and as reflected in Table 1, e.g. `f = 1` for
`(2, (1, 2))` and `f = 2` for `(3, (1, 3))`). Replacing those single-factor branches by `p^m - 1`
and `p^n - 1` (`sharpEll`) yields `exists_mosls_prod_of_primes`.
-/

@[expose] public section

open scoped Kronecker _root_.Matrix Polynomial

namespace Papers.arxiv_2111_04992

open SimpleGraph _root_.Matrix LatinSquare

/-! ### 1. Finite-Field Construction (`main.tex:498-561`) -/

section FiniteFieldSquare

/-- The affine Latin square `(x, y) ↦ x - a * y` over a field `K` associated with a nonzero scalar
`a ≠ 0` (`main.tex:504`). -/
def finiteFieldLatinSquare {K : Type*} [Field K] {a : K} (ha : a ≠ 0) : LatinSquare K where
  toFun x y := x - a * y
  row_bijective x := (Equiv.subLeft x).bijective.comp (Units.mk0 a ha).mulLeft_bijective
  col_bijective y := (Equiv.subRight (a * y)).bijective

/-- Definitional expansion of `finiteFieldLatinSquare`. -/
theorem finiteFieldLatinSquare_def {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    finiteFieldLatinSquare ha =
      ⟨fun x y ↦ x - a * y,
        fun x ↦ (Equiv.subLeft x).bijective.comp (Units.mk0 a ha).mulLeft_bijective,
        fun y ↦ (Equiv.subRight (a * y)).bijective⟩ := rfl

@[simp, grind =]
theorem finiteFieldLatinSquare_apply {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (x y : K) :
    finiteFieldLatinSquare ha x y = x - a * y := rfl

/-- Distinct nonzero scalars `a₁ ≠ a₂` in a field `K` define orthogonal Latin squares
`finiteFieldLatinSquare ha₁` and `finiteFieldLatinSquare ha₂` (`main.tex:505`). -/
theorem orthogonal_finiteFieldLatinSquare {K : Type*} [Field K] {a₁ a₂ : K}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hne : a₁ ≠ a₂) :
    (finiteFieldLatinSquare ha₁).Orthogonal (finiteFieldLatinSquare ha₂) := by
  have hsub : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  let Ψ : K × K → K × K := fun uv ↦
    (uv.1 + a₁ * ((a₂ - a₁)⁻¹ * (uv.1 - uv.2)), (a₂ - a₁)⁻¹ * (uv.1 - uv.2))
  rw [orthogonal_iff]
  refine Function.bijective_iff_has_inverse.mpr ⟨Ψ, fun ⟨x, y⟩ ↦ ?_, fun ⟨u, v⟩ ↦ ?_⟩
  · have hdiff : x - a₁ * y - (x - a₂ * y) = (a₂ - a₁) * y := by ring
    ext <;> dsimp [Ψ]
    · rw [hdiff, inv_mul_cancel_left₀ hsub]; ring
    · rw [hdiff, inv_mul_cancel_left₀ hsub]
  · ext <;> dsimp [Ψ]
    · ring
    · calc
        u + a₁ * ((a₂ - a₁)⁻¹ * (u - v)) - a₂ * ((a₂ - a₁)⁻¹ * (u - v))
          = u - (a₂ - a₁) * ((a₂ - a₁)⁻¹ * (u - v)) := by ring
        _ = u - (u - v) := by rw [mul_inv_cancel_left₀ hsub]
        _ = v := by ring

end FiniteFieldSquare

section AdjoinRootSudoku

/-- Canonical base-`p` coordinate equivalence `Fin (p ^ d) ≃ (Fin d → ZMod p)` for `p ≠ 0`. -/
def finPowEquivVec (p : ℕ) [NeZero p] : (d : ℕ) → Fin (p ^ d) ≃ (Fin d → ZMod p)
  | 0 => Equiv.ofUnique (Fin 1) (Fin 0 → ZMod p)
  | d + 1 =>
    (Fin.castOrderIso (pow_succ p d)).toEquiv.trans <|
      finProdFinEquiv.symm.trans <|
        ((finPowEquivVec p d).prodCongr (ZMod.finEquiv p).toEquiv).trans <|
          (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ ↦ ZMod p)

/-- Polynomial `∑ i : Fin d, C (c i) * X ^ i` of degree `< d` with coefficient tuple `c`. -/
noncomputable def polyOfVec {R : Type*} [Semiring R] {d : ℕ} (c : Fin d → R) : R[X] :=
  ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

/-- Definitional expansion of `polyOfVec`. -/
theorem polyOfVec_def {R : Type*} [Semiring R] {d : ℕ} (c : Fin d → R) :
    polyOfVec c = ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) := rfl

private lemma polyOfVec_zero {R : Type*} [Semiring R] {d : ℕ} :
    polyOfVec (0 : Fin d → R) = 0 := by simp [polyOfVec]

private lemma polyOfVec_add {R : Type*} [Semiring R] {d : ℕ} (c₁ c₂ : Fin d → R) :
    polyOfVec (c₁ + c₂) = polyOfVec c₁ + polyOfVec c₂ := by
  simp only [polyOfVec, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private lemma polyOfVec_sub {R : Type*} [Ring R] {d : ℕ} (c₁ c₂ : Fin d → R) :
    polyOfVec (c₁ - c₂) = polyOfVec c₁ - polyOfVec c₂ := by
  simp only [polyOfVec, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

private lemma coeff_polyOfVec {R : Type*} [Semiring R] {d : ℕ} (c : Fin d → R) (k : ℕ) :
    (polyOfVec c).coeff k = if hk : k < d then c ⟨k, hk⟩ else 0 := by
  rw [polyOfVec, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj; simp [Fin.ext_iff.not.mp hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right_iff]; intro hkj; omega

private lemma polyOfVec_injective {R : Type*} [Semiring R] {d : ℕ} :
    Function.Injective (polyOfVec (R := R) (d := d)) := fun c₁ c₂ h ↦ by
  ext i
  have hi := congrArg (fun P : R[X] ↦ P.coeff i.val) h
  simpa [coeff_polyOfVec, i.isLt] using hi

private lemma degree_polyOfVec_lt {R : Type*} [Semiring R] {d : ℕ} (c : Fin d → R) :
    (polyOfVec c).degree < (d : WithBot ℕ) := by
  rcases Nat.eq_zero_or_pos d with rfl | _
  · have hc0 : polyOfVec c = 0 := by simp [polyOfVec]
    rw [hc0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe 0
  · rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk; simp [coeff_polyOfVec, show ¬ k < d by omega]

private lemma finite_and_natCard_adjoinRoot {p : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} [Fact (Irreducible f)] :
    Finite (AdjoinRoot f) ∧ Nat.card (AdjoinRoot f) = p ^ f.natDegree := by
  have hf0 : f ≠ 0 := (Fact.out : Irreducible f).ne_zero
  let pb := AdjoinRoot.powerBasis hf0
  refine ⟨Finite.of_equiv _ pb.basis.equivFun.toEquiv.symm, ?_⟩
  rw [Nat.card_congr pb.basis.equivFun.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, AdjoinRoot.powerBasis_dim]

/-- Core degree-splitting bijection on `AdjoinRoot f`: when `f : (ZMod p)[X]` is irreducible of
degree `m + n` and `g ≠ 0` has `g.natDegree = n`, the map `(u, v) ↦ mk f u - mk f g * mk f v` from
low-degree coefficient pairs `(Fin n → ZMod p) × (Fin m → ZMod p)` to `AdjoinRoot f` is bijective.
-/
theorem bijective_mk_polyOfVec_sub_mul {p m n : ℕ} [Fact p.Prime]
    (f : (ZMod p)[X]) [Fact (Irreducible f)] {g : (ZMod p)[X]} (hf : f.natDegree = m + n)
    (hg0 : g ≠ 0) (hg : g.natDegree = n) :
    Function.Bijective (fun uv : (Fin n → ZMod p) × (Fin m → ZMod p) ↦
      AdjoinRoot.mk f (polyOfVec uv.1) -
        AdjoinRoot.mk f g * AdjoinRoot.mk f (polyOfVec uv.2)) := by
  have hf0 : f ≠ 0 := (Fact.out : Irreducible f).ne_zero
  obtain ⟨hfin, hcard_K⟩ := finite_and_natCard_adjoinRoot (f := f)
  have : Fintype (AdjoinRoot f) := Fintype.ofFinite (AdjoinRoot f)
  have hcard_dom : Fintype.card ((Fin n → ZMod p) × (Fin m → ZMod p)) =
      Fintype.card (AdjoinRoot f) := by
    rw [← Nat.card_eq_fintype_card (α := AdjoinRoot f), hcard_K, hf, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
      add_comm m n, pow_add]
  have hinj : Function.Injective (fun uv : (Fin n → ZMod p) × (Fin m → ZMod p) ↦
      AdjoinRoot.mk f (polyOfVec uv.1) -
        AdjoinRoot.mk f g * AdjoinRoot.mk f (polyOfVec uv.2)) := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
    have hmk : AdjoinRoot.mk f (polyOfVec (u₁ - u₂) - g * polyOfVec (v₁ - v₂)) = 0 := by
      rw [map_sub, map_mul, polyOfVec_sub, polyOfVec_sub, map_sub, map_sub]
      linear_combination heq
    have hdvd : f ∣ (polyOfVec (u₁ - u₂) - g * polyOfVec (v₁ - v₂)) :=
      AdjoinRoot.mk_eq_zero.mp hmk
    have hv_eq : v₁ = v₂ := by
      by_contra hv_ne
      have hQ0 : polyOfVec (v₁ - v₂) ≠ 0 := fun h0 ↦
        hv_ne (sub_eq_zero.mp (polyOfVec_injective (h0.trans polyOfVec_zero.symm)))
      have hg_deg : g.degree = (n : WithBot ℕ) :=
        Polynomial.degree_eq_natDegree hg0 ▸ congrArg Nat.cast hg
      have hQ_lt : (polyOfVec (v₁ - v₂)).degree < (m : WithBot ℕ) := degree_polyOfVec_lt _
      have hQ_ge0 : (0 : WithBot ℕ) ≤ (polyOfVec (v₁ - v₂)).degree :=
        Polynomial.zero_le_degree_iff.mpr hQ0
      have hmul_deg : (g * polyOfVec (v₁ - v₂)).degree =
          g.degree + (polyOfVec (v₁ - v₂)).degree := Polynomial.degree_mul
      have hge_n : (n : WithBot ℕ) ≤ (g * polyOfVec (v₁ - v₂)).degree := by
        rw [hmul_deg, hg_deg]; exact le_add_of_nonneg_right hQ_ge0
      have hP_lt : (polyOfVec (u₁ - u₂)).degree < (g * polyOfVec (v₁ - v₂)).degree :=
        lt_of_lt_of_le (degree_polyOfVec_lt _) hge_n
      have hdiff_deg :
          (polyOfVec (u₁ - u₂) - g * polyOfVec (v₁ - v₂)).degree =
            (g * polyOfVec (v₁ - v₂)).degree := by
        rw [sub_eq_add_neg, Polynomial.degree_add_eq_right_of_degree_lt
          (by rwa [Polynomial.degree_neg]), Polynomial.degree_neg]
      have hdiff_lt : (polyOfVec (u₁ - u₂) - g * polyOfVec (v₁ - v₂)).degree < f.degree := by
        rw [hdiff_deg, hmul_deg, hg_deg, Polynomial.degree_eq_natDegree hf0, hf, add_comm m n]
        exact WithBot.add_lt_add_left WithBot.coe_ne_bot hQ_lt
      have hdiff_ne0 : polyOfVec (u₁ - u₂) - g * polyOfVec (v₁ - v₂) ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.degree_zero] at hdiff_deg
        exact absurd (le_trans (WithBot.coe_le_coe.mpr (Nat.zero_le n)) hge_n)
          (by rw [← hdiff_deg]; exact not_le_of_gt (WithBot.bot_lt_coe 0))
      exact not_le_of_gt hdiff_lt (Polynomial.degree_le_of_dvd hdvd hdiff_ne0)
    subst hv_eq
    rw [sub_self, polyOfVec_zero, mul_zero, sub_zero] at hdvd
    have hu_eq : u₁ = u₂ := by
      by_contra hu_ne
      have hP0 : polyOfVec (u₁ - u₂) ≠ 0 := fun h0 ↦
        hu_ne (sub_eq_zero.mp (polyOfVec_injective (h0.trans polyOfVec_zero.symm)))
      have hP_lt : (polyOfVec (u₁ - u₂)).degree < f.degree := by
        rw [Polynomial.degree_eq_natDegree hf0, hf]
        exact lt_of_lt_of_le (degree_polyOfVec_lt _) (WithBot.coe_le_coe.mpr (Nat.le_add_left n m))
      exact not_le_of_gt hP_lt (Polynomial.degree_le_of_dvd hdvd hP0)
    subst hu_eq
    rfl
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard_dom⟩

/-- Bijectivity of the high/low degree coset decomposition
`Fin (p ^ a) × Fin (p ^ b) → AdjoinRoot f` when `f.natDegree = a + b`. -/
theorem bijective_adjoinRootSplit {p a b : ℕ} [Fact p.Prime]
    (f : (ZMod p)[X]) [Fact (Irreducible f)] (hf : f.natDegree = a + b) :
    Function.Bijective (fun ku : Fin (p ^ a) × Fin (p ^ b) ↦
      AdjoinRoot.mk f (Polynomial.X ^ b * polyOfVec (finPowEquivVec p a ku.1) +
        polyOfVec (finPowEquivVec p b ku.2))) := by
  have hXn0 : (-Polynomial.X ^ b : (ZMod p)[X]) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero b Polynomial.X_ne_zero)
  have hXn_deg : (-Polynomial.X ^ b : (ZMod p)[X]).natDegree = b := by
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
  have hbij := bijective_mk_polyOfVec_sub_mul f hf hXn0 hXn_deg
  let ePair : Fin (p ^ a) × Fin (p ^ b) ≃ (Fin b → ZMod p) × (Fin a → ZMod p) :=
    ((finPowEquivVec p a).prodCongr (finPowEquivVec p b)).trans (Equiv.prodComm _ _)
  have hcomp :
      (fun ku : Fin (p ^ a) × Fin (p ^ b) ↦
          AdjoinRoot.mk f (Polynomial.X ^ b * polyOfVec (finPowEquivVec p a ku.1) +
            polyOfVec (finPowEquivVec p b ku.2))) =
        (fun uv : (Fin b → ZMod p) × (Fin a → ZMod p) ↦
          AdjoinRoot.mk f (polyOfVec uv.1) -
            AdjoinRoot.mk f (-Polynomial.X ^ b) * AdjoinRoot.mk f (polyOfVec uv.2)) ∘ ePair := by
    ext ⟨k, u⟩
    simp only [Function.comp_apply, ePair, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.prodComm_apply, Prod.map_apply, Prod.fst_swap, Prod.snd_swap,
      map_add, map_mul, map_neg, neg_mul, sub_neg_eq_add]
    ring
  rw [hcomp]
  exact hbij.comp ePair.bijective

/-- Row-block decomposition `Fin (p ^ m) × Fin (p ^ n) ≃ AdjoinRoot f` corresponding to the coset
partition `X_k = {f_k(t) + ∑_{i=0}^{n-1} a_i t^i}` (`main.tex:509, 515`). -/
noncomputable def rowBlockFinEquiv {p m n : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    [Fact (Irreducible f)] (hf : f.natDegree = m + n) : Fin (p ^ m) × Fin (p ^ n) ≃ AdjoinRoot f :=
  Equiv.ofBijective _ (bijective_adjoinRootSplit f hf)

/-- Definitional expansion of `rowBlockFinEquiv`. -/
theorem rowBlockFinEquiv_def {p m n : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) [Fact (Irreducible f)]
    (hf : f.natDegree = m + n) (ku : Fin (p ^ m) × Fin (p ^ n)) :
    rowBlockFinEquiv f hf ku =
      AdjoinRoot.mk f (Polynomial.X ^ n * polyOfVec (finPowEquivVec p m ku.1) +
        polyOfVec (finPowEquivVec p n ku.2)) := rfl

@[simp, grind =] theorem rowBlockFinEquiv_apply {p m n : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    [Fact (Irreducible f)] (hf : f.natDegree = m + n) (ku : Fin (p ^ m) × Fin (p ^ n)) :
    rowBlockFinEquiv f hf ku =
      AdjoinRoot.mk f (Polynomial.X ^ n * polyOfVec (finPowEquivVec p m ku.1)) +
        AdjoinRoot.mk f (polyOfVec (finPowEquivVec p n ku.2)) := by
  rw [rowBlockFinEquiv_def, map_add]

/-- Column-block decomposition `Fin (p ^ n) × Fin (p ^ m) ≃ AdjoinRoot f` corresponding to the
coset partition `Y_ℓ = {g_ℓ(t) + ∑_{i=0}^{m-1} a_i t^i}` (`main.tex:510, 516`). -/
noncomputable def colBlockFinEquiv {p m n : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    [Fact (Irreducible f)] (hf : f.natDegree = m + n) : Fin (p ^ n) × Fin (p ^ m) ≃ AdjoinRoot f :=
  Equiv.ofBijective _ (bijective_adjoinRootSplit f (hf.trans (add_comm m n)))

/-- Definitional expansion of `colBlockFinEquiv`. -/
theorem colBlockFinEquiv_def {p m n : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) [Fact (Irreducible f)]
    (hf : f.natDegree = m + n) (lv : Fin (p ^ n) × Fin (p ^ m)) :
    colBlockFinEquiv f hf lv =
      AdjoinRoot.mk f (Polynomial.X ^ m * polyOfVec (finPowEquivVec p n lv.1) +
        polyOfVec (finPowEquivVec p m lv.2)) := rfl

@[simp, grind =] theorem colBlockFinEquiv_apply {p m n : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    [Fact (Irreducible f)] (hf : f.natDegree = m + n) (lv : Fin (p ^ n) × Fin (p ^ m)) :
    colBlockFinEquiv f hf lv =
      AdjoinRoot.mk f (Polynomial.X ^ m * polyOfVec (finPowEquivVec p n lv.1)) +
        AdjoinRoot.mk f (polyOfVec (finPowEquivVec p m lv.2)) := by
  rw [colBlockFinEquiv_def, map_add]

/-- Canonical symbol bijection `AdjoinRoot f ≃ Fin (p ^ n * p ^ m)`. -/
noncomputable def adjoinRootSymEquiv {p m n : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    [Fact (Irreducible f)] (hf : f.natDegree = m + n) : AdjoinRoot f ≃ Fin (p ^ n * p ^ m) :=
  (rowBlockFinEquiv f hf).symm.trans (sudokuRowEquiv (p ^ n) (p ^ m))

/-- Definitional expansion of `adjoinRootSymEquiv`. -/
theorem adjoinRootSymEquiv_def {p m n : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) [Fact (Irreducible f)]
    (hf : f.natDegree = m + n) :
    adjoinRootSymEquiv f hf =
      (rowBlockFinEquiv f hf).symm.trans (sudokuRowEquiv (p ^ n) (p ^ m)) := rfl

/-- The finite-field Latin square `finiteFieldLatinSquare ha` on `AdjoinRoot f`, reindexed to
`Fin (p ^ n * p ^ m)` with block partitions `X_k` (`rowBlockFinEquiv`) and `Y_ℓ`
(`colBlockFinEquiv`). -/
noncomputable def adjoinRootSudoku {p m n : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    [Fact (Irreducible f)] (hf : f.natDegree = m + n) {a : AdjoinRoot f} (ha : a ≠ 0) :
    LatinSquare (Fin (p ^ n * p ^ m)) :=
  reindexSudoku (finiteFieldLatinSquare ha)
    (rowBlockFinEquiv f hf) (colBlockFinEquiv f hf) (adjoinRootSymEquiv f hf)

/-- Definitional expansion of `adjoinRootSudoku`. -/
theorem adjoinRootSudoku_def {p m n : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) [Fact (Irreducible f)]
    (hf : f.natDegree = m + n) {a : AdjoinRoot f} (ha : a ≠ 0) :
    adjoinRootSudoku f hf ha = reindexSudoku (finiteFieldLatinSquare ha)
      (rowBlockFinEquiv f hf) (colBlockFinEquiv f hf) (adjoinRootSymEquiv f hf) := rfl

@[simp, grind =] theorem adjoinRootSudoku_apply {p m n : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    [Fact (Irreducible f)] (hf : f.natDegree = m + n) {a : AdjoinRoot f} (ha : a ≠ 0)
    (u v : Fin (p ^ n * p ^ m)) :
    adjoinRootSudoku f hf ha u v = adjoinRootSymEquiv f hf
      (rowBlockFinEquiv f hf ((sudokuRowEquiv (p ^ n) (p ^ m)).symm u) -
        a * colBlockFinEquiv f hf ((sudokuColEquiv (p ^ n) (p ^ m)).symm v)) := rfl

/-- Any polynomial `g : (ZMod p)[X]` of positive degree `n` with `0 < m` and `f.natDegree = m + n`
maps to a nonzero element in `AdjoinRoot f`. -/
theorem adjoinRoot_mk_ne_zero_of_natDegree_eq {p m n : ℕ} [Fact p.Prime]
    (f : (ZMod p)[X]) [Fact (Irreducible f)] {g : (ZMod p)[X]} (hf : f.natDegree = m + n)
    (hm : 0 < m) (hn : 0 < n) (hg : g.natDegree = n) :
    AdjoinRoot.mk f g ≠ 0 := by
  have hg0 : g ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (hg ▸ hn)
  rw [ne_eq, AdjoinRoot.mk_eq_zero]
  intro hdvd
  have hle := Polynomial.natDegree_le_of_dvd hdvd hg0
  omega

/-- **Finite-field Sudoku lemma** (`main.tex:519-529`): if `g : (ZMod p)[X]` has `g.natDegree = n`
(`0 < m`, `0 < n`), then `adjoinRootSudoku` with `a = AdjoinRoot.mk f g` is a Sudoku Latin square
of type `(p ^ n, p ^ m)`. -/
theorem isSudoku_adjoinRootSudoku {p m n : ℕ} [Fact p.Prime]
    (f : (ZMod p)[X]) [Fact (Irreducible f)] {g : (ZMod p)[X]} (hf : f.natDegree = m + n)
    (hm : 0 < m) (hn : 0 < n) (hg : g.natDegree = n) :
    IsSudoku (adjoinRootSudoku f hf (adjoinRoot_mk_ne_zero_of_natDegree_eq f hf hm hn hg))
      (q := p ^ n) (r := p ^ m) := by
  have hg0 : g ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (hg ▸ hn)
  rw [adjoinRootSudoku_def, isSudoku_reindexSudoku_iff, isSudokuPartition_iff]
  intro i j
  let c : AdjoinRoot f :=
    AdjoinRoot.mk f (Polynomial.X ^ n * polyOfVec (finPowEquivVec p m i)) -
      AdjoinRoot.mk f g * AdjoinRoot.mk f (Polynomial.X ^ m * polyOfVec (finPowEquivVec p n j))
  let Φ := fun uv : (Fin n → ZMod p) × (Fin m → ZMod p) ↦
    AdjoinRoot.mk f (polyOfVec uv.1) - AdjoinRoot.mk f g * AdjoinRoot.mk f (polyOfVec uv.2)
  have hcomp :
      Function.uncurry (sudokuBlockOf (finiteFieldLatinSquare
          (adjoinRoot_mk_ne_zero_of_natDegree_eq f hf hm hn hg))
          (rowBlockFinEquiv f hf) (colBlockFinEquiv f hf) i j) =
        Equiv.addLeft c ∘ Φ ∘ ((finPowEquivVec p n).prodCongr (finPowEquivVec p m)) := by
    funext ⟨k, l⟩
    change (sudokuBlockOf (finiteFieldLatinSquare _)
        (rowBlockFinEquiv f hf) (colBlockFinEquiv f hf) i j k l) =
      c + Φ (finPowEquivVec p n k, finPowEquivVec p m l)
    rw [sudokuBlockOf_apply, finiteFieldLatinSquare_apply, rowBlockFinEquiv_apply,
      colBlockFinEquiv_apply]
    dsimp only [c, Φ]
    ring
  rw [hcomp]
  exact (Equiv.addLeft c).bijective.comp
    ((bijective_mk_polyOfVec_sub_mul f hf hg0 hg).comp
      ((finPowEquivVec p n).prodCongr (finPowEquivVec p m)).bijective)

/-- **Block-permutational structure of `adjoinRootSudoku`** (`\label{lem:adj1}`,
`main.tex:534-555`): when `g : (ZMod p)[X]` has `g.natDegree = n` (`0 < m`, `0 < n`), any two
blocks `L[i, j]` and `L[i', j']` of `adjoinRootSudoku` satisfy `L[i, j] = P⁻¹ * L[i', j'] * Q`
for permutation matrices `P, Q`. -/
theorem isBlockPermutational_adjoinRootSudoku {p m n : ℕ} [Fact p.Prime]
    (f : (ZMod p)[X]) [Fact (Irreducible f)] {g : (ZMod p)[X]} (hf : f.natDegree = m + n)
    (hm : 0 < m) (hn : 0 < n) (hg : g.natDegree = n) :
    IsBlockPermutational
      (adjoinRootSudoku f hf (adjoinRoot_mk_ne_zero_of_natDegree_eq f hf hm hn hg))
      (q := p ^ n) (r := p ^ m) := by
  have hg0 : g ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (hg ▸ hn)
  let valK : AdjoinRoot f → ℝ := finRealSymbol (p ^ n * p ^ m) ∘ adjoinRootSymEquiv f hf
  have hvalK : Function.Injective valK :=
    (finRealSymbol_injective _).comp (adjoinRootSymEquiv f hf).injective
  rw [adjoinRootSudoku_def, isBlockPermutational_reindexSudoku_iff _ _ _ _ hvalK,
    isBlockPermutationalPartition_iff_exists_perm _ _ _ hvalK]
  intro i i' j j'
  let fHigh := fun x : Fin (p ^ m) ↦
    AdjoinRoot.mk f (Polynomial.X ^ n * polyOfVec (finPowEquivVec p m x))
  let gHigh := fun y : Fin (p ^ n) ↦
    AdjoinRoot.mk f (Polynomial.X ^ m * polyOfVec (finPowEquivVec p n y))
  let target : AdjoinRoot f := (fHigh i - fHigh i') - AdjoinRoot.mk f g * (gHigh j - gHigh j')
  obtain ⟨⟨A, B⟩, hAB⟩ := (bijective_mk_polyOfVec_sub_mul f hf hg0 hg).surjective target
  let σ : Equiv.Perm (Fin (p ^ n)) :=
    (finPowEquivVec p n).trans ((Equiv.addRight A).trans (finPowEquivVec p n).symm)
  let τ : Equiv.Perm (Fin (p ^ m)) :=
    (finPowEquivVec p m).trans ((Equiv.addRight B).trans (finPowEquivVec p m).symm)
  refine ⟨σ, τ, fun k l ↦ ?_⟩
  rw [sudokuBlockOf_apply, sudokuBlockOf_apply, finiteFieldLatinSquare_apply,
    finiteFieldLatinSquare_apply, rowBlockFinEquiv_apply, rowBlockFinEquiv_apply,
    colBlockFinEquiv_apply, colBlockFinEquiv_apply]
  have hσ : finPowEquivVec p n (σ k) = finPowEquivVec p n k + A :=
    (finPowEquivVec p n).apply_symm_apply _
  have hτ : finPowEquivVec p m (τ l) = finPowEquivVec p m l + B :=
    (finPowEquivVec p m).apply_symm_apply _
  rw [hσ, hτ, polyOfVec_add, polyOfVec_add, map_add, map_add]
  dsimp only [fHigh, gHigh, target] at hAB ⊢
  linear_combination -hAB

/-- Explicit block-matrix form of `\label{lem:adj1}` (`main.tex:534-537`): any two blocks `(i, j)`
and `(i', j')` of `adjoinRootSudoku` are related by `L[i, j] = P⁻¹ * L[i', j'] * Q` for
permutation matrices `P, Q`. -/
theorem exists_permMatrix_sudokuBlock_adjoinRootSudoku {p m n : ℕ} [Fact p.Prime]
    (f : (ZMod p)[X]) [Fact (Irreducible f)] {g : (ZMod p)[X]} (hf : f.natDegree = m + n)
    (hm : 0 < m) (hn : 0 < n) (hg : g.natDegree = n)
    (i i' : Fin (p ^ m)) (j j' : Fin (p ^ n)) :
    let ha := adjoinRoot_mk_ne_zero_of_natDegree_eq f hf hm hn hg
    ∃ (P : Matrix (Fin (p ^ n)) (Fin (p ^ n)) ℝ) (Q : Matrix (Fin (p ^ m)) (Fin (p ^ m)) ℝ),
      IsPermMatrix P ∧ IsPermMatrix Q ∧
        (sudokuBlock (adjoinRootSudoku f hf ha) i j).map (finRealSymbol (p ^ n * p ^ m)) =
          P⁻¹ * (sudokuBlock (adjoinRootSudoku f hf ha) i' j').map
            (finRealSymbol (p ^ n * p ^ m)) * Q :=
  (isBlockPermutational_iff _).mp
    (isBlockPermutational_adjoinRootSudoku f hf hm hn hg) i i' j j'

/-- For every prime `p` and positive integer `d`, there exists an irreducible polynomial
`f : (ZMod p)[X]` of degree `d`. -/
theorem exists_irreducible_zmod_natDegree {p d : ℕ} (hp : p.Prime) (hd : 0 < d) :
    ∃ f : (ZMod p)[X], Irreducible f ∧ f.natDegree = d := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod p) (GaloisField p d)
  refine ⟨minpoly (ZMod p) α, minpoly.irreducible (Algebra.IsIntegral.isIntegral α), ?_⟩
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hα,
    IntermediateField.topEquiv.toLinearEquiv.finrank_eq, GaloisField.finrank p hd.ne']

private noncomputable def degPoly {p : ℕ} [Fact p.Prime] (n : ℕ)
    (uc : Fin (p ^ n) × Fin (p - 1)) : (ZMod p)[X] :=
  polyOfVec (finPowEquivVec p n uc.1) +
    Polynomial.C ((uc.2.val + 1 : ℕ) : ZMod p) * Polynomial.X ^ n

private lemma coeff_degPoly_self {p : ℕ} [Fact p.Prime] (n : ℕ)
    (uc : Fin (p ^ n) × Fin (p - 1)) :
    (degPoly n uc).coeff n = ((uc.2.val + 1 : ℕ) : ZMod p) := by
  rw [degPoly, Polynomial.coeff_add, coeff_polyOfVec, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  simp

private lemma coeff_degPoly_ne_zero {p : ℕ} [Fact p.Prime] (n : ℕ)
    (uc : Fin (p ^ n) × Fin (p - 1)) :
    (degPoly n uc).coeff n ≠ 0 := by
  have hp : p.Prime := Fact.out
  rw [coeff_degPoly_self]
  intro h0
  have hlt : uc.2.val + 1 < p := by have := hp.two_le; omega
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
  omega

private lemma natDegree_degPoly {p : ℕ} [Fact p.Prime] (n : ℕ)
    (uc : Fin (p ^ n) × Fin (p - 1)) :
    (degPoly n uc).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (coeff_degPoly_ne_zero n uc)
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [degPoly, Polynomial.coeff_add, coeff_polyOfVec, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  have hn_lt : ¬ k < n := by omega
  have hkn : ¬ k = n := by omega
  simp [hn_lt, hkn]

private lemma degPoly_injective {p : ℕ} [Fact p.Prime] (n : ℕ) :
    Function.Injective (degPoly (p := p) n) := by
  have hp : p.Prime := Fact.out
  rintro ⟨u₁, c₁⟩ ⟨u₂, c₂⟩ h
  have hc_cast := (coeff_degPoly_self n (u₁, c₁)).symm.trans
    (congrArg (fun P : (ZMod p)[X] ↦ P.coeff n) h |>.trans (coeff_degPoly_self n (u₂, c₂)))
  have hlt₁ : c₁.val + 1 < p := by have := hp.two_le; omega
  have hlt₂ : c₂.val + 1 < p := by have := hp.two_le; omega
  have hc_val : c₁.val + 1 = c₂.val + 1 := by
    have hv := congrArg ZMod.val hc_cast
    rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
  have hc_eq : c₁ = c₂ := Fin.ext (by omega)
  subst hc_eq
  have hpoly : polyOfVec (finPowEquivVec p n u₁) = polyOfVec (finPowEquivVec p n u₂) :=
    add_right_cancel h
  exact Prod.ext ((finPowEquivVec p n).injective (polyOfVec_injective hpoly)) rfl

private lemma exists_mosls_of_prime_pow_base {p m n : ℕ} (hp : p.Prime) (hm : 0 < m) (hn : 0 < n) :
    ∃ L : Fin (p ^ n * (p - 1)) → LatinSquare (Fin (p ^ n * p ^ m)),
      AreMutuallyOrthogonal L ∧
        (∀ k, IsSudoku (L k) (q := p ^ n) (r := p ^ m)) ∧
        (∀ k, IsBlockPermutational (L k) (q := p ^ n) (r := p ^ m)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨f, hf_irr, hf_deg⟩ := exists_irreducible_zmod_natDegree hp (by omega : 0 < m + n)
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  let idx : Fin (p ^ n * (p - 1)) ≃ Fin (p ^ n) × Fin (p - 1) := finProdFinEquiv.symm
  let g : Fin (p ^ n * (p - 1)) → (ZMod p)[X] := fun k ↦ degPoly n (idx k)
  have hg_deg : ∀ k, (g k).natDegree = n := fun k ↦ natDegree_degPoly n (idx k)
  let a : Fin (p ^ n * (p - 1)) → AdjoinRoot f := fun k ↦ AdjoinRoot.mk f (g k)
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦
    adjoinRoot_mk_ne_zero_of_natDegree_eq f hf_deg hm hn (hg_deg k)
  have ha_inj : Function.Injective a := fun k₁ k₂ heq ↦ by
    by_contra hne
    have hg_ne : g k₁ - g k₂ ≠ 0 := sub_ne_zero.mpr fun hg_eq ↦
      hne (idx.injective (degPoly_injective n hg_eq))
    have hdvd : f ∣ (g k₁ - g k₂) :=
      AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, sub_eq_zero]; exact heq)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hg_ne
    have hsub_le : (g k₁ - g k₂).natDegree ≤ n :=
      le_trans (Polynomial.natDegree_sub_le _ _) (by rw [hg_deg k₁, hg_deg k₂, max_self])
    omega
  let raw : Fin (p ^ n * (p - 1)) → LatinSquare (AdjoinRoot f) :=
    fun k ↦ finiteFieldLatinSquare (ha0 k)
  have hraw : AreMutuallyOrthogonal raw := fun k₁ k₂ hne ↦
    orthogonal_finiteFieldLatinSquare (ha0 k₁) (ha0 k₂) (ha_inj.ne hne)
  refine ⟨fun k ↦ adjoinRootSudoku f hf_deg (ha0 k), ?_,
    fun k ↦ isSudoku_adjoinRootSudoku f hf_deg hm hn (hg_deg k),
    fun k ↦ isBlockPermutational_adjoinRootSudoku f hf_deg hm hn (hg_deg k)⟩
  simpa only [adjoinRootSudoku_def] using
    orthogonal_reindexSudoku hraw (rowBlockFinEquiv f hf_deg) (colBlockFinEquiv f hf_deg)
      (fun _ ↦ adjoinRootSymEquiv f hf_deg)

/-- **Prime-power MOSLS construction** (`\label{thm:const}`, `main.tex:558-561`): for any prime `p`
and positive integers `m, n`, there exist `max (p ^ m * (p - 1)) (p ^ n * (p - 1))` mutually
orthogonal block-permutational Sudoku Latin squares of order `p ^ m * p ^ n` and type
`(p ^ m, p ^ n)`. -/
theorem exists_mosls_of_prime_pow {p m n : ℕ} (hp : p.Prime) (hm : 0 < m) (hn : 0 < n) :
    ∃ L : Fin (max (p ^ m * (p - 1)) (p ^ n * (p - 1))) → LatinSquare (Fin (p ^ m * p ^ n)),
      AreMutuallyOrthogonal L ∧
        (∀ k, IsSudoku (L k) (q := p ^ m) (r := p ^ n)) ∧
        (∀ k, IsBlockPermutational (L k) (q := p ^ m) (r := p ^ n)) := by
  rcases le_total (p ^ n * (p - 1)) (p ^ m * (p - 1)) with hle | hle
  · rw [max_eq_left hle]
    exact exists_mosls_of_prime_pow_base hp hn hm
  · rw [max_eq_right hle]
    obtain ⟨L, hOrth, hSud, hBP⟩ := exists_mosls_of_prime_pow_base hp hm hn
    exact ⟨fun k ↦ sudokuTranspose (L k), areMutuallyOrthogonal_sudokuTranspose hOrth,
      fun k ↦ (hSud k).transpose, fun k ↦ (hBP k).transpose⟩

/-- For any prime `p` and `0 < m`, there exist `p ^ m - 1` mutually orthogonal block-permutational
Sudoku Latin squares of order `p ^ m` and type `(p ^ m, 1)`. -/
theorem exists_mosls_of_prime_pow_one_right {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    ∃ L : Fin (p ^ m - 1) → LatinSquare (Fin (p ^ m * 1)),
      AreMutuallyOrthogonal L ∧
        (∀ k, IsSudoku (L k) (q := p ^ m) (r := 1)) ∧
        (∀ k, IsBlockPermutational (L k) (q := p ^ m) (r := 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨f, hf_irr, hf_deg⟩ := exists_irreducible_zmod_natDegree hp hm
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  obtain ⟨hfinK, hcardK⟩ := finite_and_natCard_adjoinRoot (f := f)
  let eSym : AdjoinRoot f ≃ Fin (p ^ m * 1) :=
    (Finite.equivFin (AdjoinRoot f)).trans
      (Fin.castOrderIso (by rw [hcardK, hf_deg, mul_one])).toEquiv
  have hcardU : Nat.card (AdjoinRoot f)ˣ = p ^ m - 1 := by
    have h1 := Nat.card_eq_card_units_add_one (AdjoinRoot f)
    rw [hcardK, hf_deg] at h1
    omega
  let eU : Fin (p ^ m - 1) ≃ (AdjoinRoot f)ˣ :=
    ((Finite.equivFin (AdjoinRoot f)ˣ).trans (Fin.castOrderIso hcardU).toEquiv).symm
  let eRow : Fin 1 × Fin (p ^ m) ≃ AdjoinRoot f := (sudokuRowEquiv (p ^ m) 1).trans eSym.symm
  let eCol : Fin (p ^ m) × Fin 1 ≃ AdjoinRoot f := (sudokuColEquiv (p ^ m) 1).trans eSym.symm
  let raw : Fin (p ^ m - 1) → LatinSquare (AdjoinRoot f) := fun k ↦ linearField (eU k)
  have hraw : AreMutuallyOrthogonal raw := fun i j hij ↦
    orthogonal_linearField (eU.injective.ne hij)
  exact ⟨fun k ↦ reindexSudoku (raw k) eRow eCol eSym,
    orthogonal_reindexSudoku hraw eRow eCol (fun _ ↦ eSym),
    fun k ↦ isSudoku_of_one_right _, fun k ↦ isBlockPermutational_of_one_right _⟩

/-- For any prime `p` and `0 < n`, there exist `p ^ n - 1` mutually orthogonal block-permutational
Sudoku Latin squares of order `p ^ n` and type `(1, p ^ n)`. -/
theorem exists_mosls_of_prime_pow_one_left {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ∃ L : Fin (p ^ n - 1) → LatinSquare (Fin (1 * p ^ n)),
      AreMutuallyOrthogonal L ∧
        (∀ k, IsSudoku (L k) (q := 1) (r := p ^ n)) ∧
        (∀ k, IsBlockPermutational (L k) (q := 1) (r := p ^ n)) := by
  obtain ⟨L, hOrth, hSud, hBP⟩ := exists_mosls_of_prime_pow_one_right hp hn
  exact ⟨fun k ↦ sudokuTranspose (L k), areMutuallyOrthogonal_sudokuTranspose hOrth,
    fun k ↦ (hSud k).transpose, fun k ↦ (hBP k).transpose⟩

end AdjoinRootSudoku

/-! ### 2. Recursive Product Construction and Prime-Product Theorem (`main.tex:564-614`) -/

section RecursiveConstruction

/-- Row-block equivalence for the product of types `(q₁, r₁)` and `(q₂, r₂)`, matching row-block
pairs `(i₁, i₂)` and within-block row pairs `(k₁, k₂)`. -/
def prodRowEquiv (q₁ r₁ q₂ r₂ : ℕ) :
    Fin (r₁ * r₂) × Fin (q₁ * q₂) ≃ Fin (q₁ * r₁) × Fin (q₂ * r₂) :=
  (finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans <|
    (Equiv.prodProdProdComm (Fin r₁) (Fin r₂) (Fin q₁) (Fin q₂)).trans <|
      (sudokuRowEquiv q₁ r₁).prodCongr (sudokuRowEquiv q₂ r₂)

/-- Definitional expansion of `prodRowEquiv`. -/
theorem prodRowEquiv_def (q₁ r₁ q₂ r₂ : ℕ) (p : Fin (r₁ * r₂) × Fin (q₁ * q₂)) :
    prodRowEquiv q₁ r₁ q₂ r₂ p =
      (sudokuRowEquiv q₁ r₁ ((finProdFinEquiv.symm p.1).1, (finProdFinEquiv.symm p.2).1),
       sudokuRowEquiv q₂ r₂ ((finProdFinEquiv.symm p.1).2, (finProdFinEquiv.symm p.2).2)) := rfl

/-- Column-block equivalence for the product of types `(q₁, r₁)` and `(q₂, r₂)`, matching
column-block pairs `(j₁, j₂)` and within-block column pairs `(l₁, l₂)`. -/
def prodColEquiv (q₁ r₁ q₂ r₂ : ℕ) :
    Fin (q₁ * q₂) × Fin (r₁ * r₂) ≃ Fin (q₁ * r₁) × Fin (q₂ * r₂) :=
  (finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans <|
    (Equiv.prodProdProdComm (Fin q₁) (Fin q₂) (Fin r₁) (Fin r₂)).trans <|
      (sudokuColEquiv q₁ r₁).prodCongr (sudokuColEquiv q₂ r₂)

/-- Definitional expansion of `prodColEquiv`. -/
theorem prodColEquiv_def (q₁ r₁ q₂ r₂ : ℕ) (p : Fin (q₁ * q₂) × Fin (r₁ * r₂)) :
    prodColEquiv q₁ r₁ q₂ r₂ p =
      (sudokuColEquiv q₁ r₁ ((finProdFinEquiv.symm p.1).1, (finProdFinEquiv.symm p.2).1),
       sudokuColEquiv q₂ r₂ ((finProdFinEquiv.symm p.1).2, (finProdFinEquiv.symm p.2).2)) := rfl

/-- Symbol equivalence `Fin (q₁ * r₁) × Fin (q₂ * r₂) ≃ Fin ((q₁ * q₂) * (r₁ * r₂))` for
`sudokuProd`. -/
def prodSymEquiv (q₁ r₁ q₂ r₂ : ℕ) :
    Fin (q₁ * r₁) × Fin (q₂ * r₂) ≃ Fin ((q₁ * q₂) * (r₁ * r₂)) :=
  finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_mul_mul_comm q₁ r₁ q₂ r₂)).toEquiv

/-- Definitional expansion of `prodSymEquiv`. -/
theorem prodSymEquiv_def (q₁ r₁ q₂ r₂ : ℕ) :
    prodSymEquiv q₁ r₁ q₂ r₂ =
      finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_mul_mul_comm q₁ r₁ q₂ r₂)).toEquiv := rfl

/-- Kronecker-type product of a Latin square `L₁` of order `q₁ * r₁` and `L₂` of order `q₂ * r₂`
yielding a Latin square of order `(q₁ * q₂) * (r₁ * r₂)` (`main.tex:577`). -/
def sudokuProd {q₁ r₁ q₂ r₂ : ℕ} (L₁ : LatinSquare (Fin (q₁ * r₁)))
    (L₂ : LatinSquare (Fin (q₂ * r₂))) : LatinSquare (Fin ((q₁ * q₂) * (r₁ * r₂))) :=
  reindexSudoku (L₁.prod L₂)
    (prodRowEquiv q₁ r₁ q₂ r₂) (prodColEquiv q₁ r₁ q₂ r₂) (prodSymEquiv q₁ r₁ q₂ r₂)

/-- Definitional expansion of `sudokuProd`. -/
theorem sudokuProd_def {q₁ r₁ q₂ r₂ : ℕ} (L₁ : LatinSquare (Fin (q₁ * r₁)))
    (L₂ : LatinSquare (Fin (q₂ * r₂))) :
    sudokuProd L₁ L₂ =
      reindexSudoku (L₁.prod L₂)
        (prodRowEquiv q₁ r₁ q₂ r₂) (prodColEquiv q₁ r₁ q₂ r₂) (prodSymEquiv q₁ r₁ q₂ r₂) := rfl

@[simp, grind =]
theorem sudokuProd_apply {q₁ r₁ q₂ r₂ : ℕ} (L₁ : LatinSquare (Fin (q₁ * r₁)))
    (L₂ : LatinSquare (Fin (q₂ * r₂))) (u v : Fin ((q₁ * q₂) * (r₁ * r₂))) :
    sudokuProd L₁ L₂ u v =
      prodSymEquiv q₁ r₁ q₂ r₂
        (L₁ (prodRowEquiv q₁ r₁ q₂ r₂ ((sudokuRowEquiv (q₁ * q₂) (r₁ * r₂)).symm u)).1
            (prodColEquiv q₁ r₁ q₂ r₂ ((sudokuColEquiv (q₁ * q₂) (r₁ * r₂)).symm v)).1,
         L₂ (prodRowEquiv q₁ r₁ q₂ r₂ ((sudokuRowEquiv (q₁ * q₂) (r₁ * r₂)).symm u)).2
            (prodColEquiv q₁ r₁ q₂ r₂ ((sudokuColEquiv (q₁ * q₂) (r₁ * r₂)).symm v)).2) := rfl

/-- `sudokuProd` preserves mutual orthogonality across any index type `ι`. -/
theorem areMutuallyOrthogonal_sudokuProd {ι : Type*} {q₁ r₁ q₂ r₂ : ℕ}
    {L₁ : ι → LatinSquare (Fin (q₁ * r₁))} {L₂ : ι → LatinSquare (Fin (q₂ * r₂))}
    (h₁ : AreMutuallyOrthogonal L₁) (h₂ : AreMutuallyOrthogonal L₂) :
    AreMutuallyOrthogonal (fun m ↦ sudokuProd (L₁ m) (L₂ m)) :=
  orthogonal_reindexSudoku (h₁.prod h₂)
    (prodRowEquiv q₁ r₁ q₂ r₂) (prodColEquiv q₁ r₁ q₂ r₂) (fun _ ↦ prodSymEquiv q₁ r₁ q₂ r₂)

/-- `sudokuProd` preserves orthogonality of pairs of Latin squares. -/
theorem orthogonal_sudokuProd {q₁ r₁ q₂ r₂ : ℕ}
    {L₁ M₁ : LatinSquare (Fin (q₁ * r₁))} {L₂ M₂ : LatinSquare (Fin (q₂ * r₂))}
    (h₁ : L₁.Orthogonal M₁) (h₂ : L₂.Orthogonal M₂) :
    (sudokuProd L₁ L₂).Orthogonal (sudokuProd M₁ M₂) := by
  let F₁ : Fin 2 → LatinSquare (Fin (q₁ * r₁)) := ![L₁, M₁]
  let F₂ : Fin 2 → LatinSquare (Fin (q₂ * r₂)) := ![L₂, M₂]
  have hF₁ : AreMutuallyOrthogonal F₁ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> [exact absurd rfl hij; exact h₁; exact h₁.symm;
      exact absurd rfl hij]
  have hF₂ : AreMutuallyOrthogonal F₂ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> [exact absurd rfl hij; exact h₂; exact h₂.symm;
      exact absurd rfl hij]
  exact areMutuallyOrthogonal_sudokuProd hF₁ hF₂ (by decide : (0 : Fin 2) ≠ 1)

private lemma sudokuBlockOf_prod {q₁ r₁ q₂ r₂ : ℕ} (L₁ : LatinSquare (Fin (q₁ * r₁)))
    (L₂ : LatinSquare (Fin (q₂ * r₂))) (i : Fin (r₁ * r₂)) (j : Fin (q₁ * q₂))
    (k : Fin (q₁ * q₂)) (l : Fin (r₁ * r₂)) :
    sudokuBlockOf (L₁.prod L₂) (prodRowEquiv q₁ r₁ q₂ r₂) (prodColEquiv q₁ r₁ q₂ r₂) i j k l =
      (sudokuBlock L₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
          (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm l).1,
       sudokuBlock L₂ (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
          (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm l).2) := rfl

/-- If `L₁` is Sudoku of type `(q₁, r₁)` and `L₂` is Sudoku of type `(q₂, r₂)`, then
`sudokuProd L₁ L₂` is Sudoku of type `(q₁ * q₂, r₁ * r₂)` (`main.tex:583-590`). -/
theorem isSudoku_sudokuProd {q₁ r₁ q₂ r₂ : ℕ} {L₁ : LatinSquare (Fin (q₁ * r₁))}
    {L₂ : LatinSquare (Fin (q₂ * r₂))} (h₁ : IsSudoku L₁) (h₂ : IsSudoku L₂) :
    IsSudoku (sudokuProd L₁ L₂) (q := q₁ * q₂) (r := r₁ * r₂) := by
  rw [sudokuProd_def, isSudoku_reindexSudoku_iff, isSudokuPartition_iff]
  intro i j
  let i' := finProdFinEquiv.symm i
  let j' := finProdFinEquiv.symm j
  let eKL : Fin (q₁ * q₂) × Fin (r₁ * r₂) ≃ (Fin q₁ × Fin r₁) × (Fin q₂ × Fin r₂) :=
    (finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans
      (Equiv.prodProdProdComm (Fin q₁) (Fin q₂) (Fin r₁) (Fin r₂))
  have hcomp :
      Function.uncurry (sudokuBlockOf (L₁.prod L₂)
          (prodRowEquiv q₁ r₁ q₂ r₂) (prodColEquiv q₁ r₁ q₂ r₂) i j) =
        Prod.map (Function.uncurry (sudokuBlock L₁ i'.1 j'.1))
          (Function.uncurry (sudokuBlock L₂ i'.2 j'.2)) ∘ eKL := by
    funext ⟨k, l⟩; rfl
  rw [hcomp]
  exact ((h₁ i'.1 j'.1).prodMap (h₂ i'.2 j'.2)).comp eKL.bijective

/-- If `L₁` and `L₂` are block-permutational of types `(q₁, r₁)` and `(q₂, r₂)`, then
`sudokuProd L₁ L₂` is block-permutational of type `(q₁ * q₂, r₁ * r₂)` (`main.tex:592-597`). -/
theorem isBlockPermutational_sudokuProd {q₁ r₁ q₂ r₂ : ℕ}
    {L₁ : LatinSquare (Fin (q₁ * r₁))} {L₂ : LatinSquare (Fin (q₂ * r₂))}
    (h₁ : IsBlockPermutational L₁) (h₂ : IsBlockPermutational L₂) :
    IsBlockPermutational (sudokuProd L₁ L₂) (q := q₁ * q₂) (r := r₁ * r₂) := by
  let valP : Fin (q₁ * r₁) × Fin (q₂ * r₂) → ℝ :=
    finRealSymbol ((q₁ * q₂) * (r₁ * r₂)) ∘ prodSymEquiv q₁ r₁ q₂ r₂
  have hvalP : Function.Injective valP :=
    (finRealSymbol_injective _).comp (prodSymEquiv q₁ r₁ q₂ r₂).injective
  rw [sudokuProd_def, isBlockPermutational_reindexSudoku_iff _ _ _ _ hvalP,
    isBlockPermutationalPartition_iff_exists_perm _ _ _ hvalP]
  rw [isBlockPermutational_iff_exists_perm] at h₁ h₂
  intro i a j b
  obtain ⟨σ₁, τ₁, hkl₁⟩ := h₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm a).1
    (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm b).1
  obtain ⟨σ₂, τ₂, hkl₂⟩ := h₂ (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm a).2
    (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm b).2
  let σ : Equiv.Perm (Fin (q₁ * q₂)) :=
    finProdFinEquiv.symm.trans ((σ₁.prodCongr σ₂).trans finProdFinEquiv)
  let τ : Equiv.Perm (Fin (r₁ * r₂)) :=
    finProdFinEquiv.symm.trans ((τ₁.prodCongr τ₂).trans finProdFinEquiv)
  refine ⟨σ, τ, fun k l ↦ ?_⟩
  rw [sudokuBlockOf_prod, sudokuBlockOf_prod]
  have hk : finProdFinEquiv.symm (σ k) =
      (σ₁ (finProdFinEquiv.symm k).1, σ₂ (finProdFinEquiv.symm k).2) := by
    simp [σ]
  have hl : finProdFinEquiv.symm (τ l) =
      (τ₁ (finProdFinEquiv.symm l).1, τ₂ (finProdFinEquiv.symm l).2) := by
    simp [τ]
  rw [hk, hl, hkl₁, hkl₂]

private lemma isBlockPermutational_of_singleton_commute {ι : Type*} {q r : ℕ}
    {L : ι → LatinSquare (Fin (q * r))} {m : ι} (hSud : IsSudoku (L m))
    (hComm : Commute (molsSingletonAdjMatrix L m) (moslsB q r)) :
    IsBlockPermutational (L m) := by
  have heq : molsSingletonAdjMatrix L m = molsSingletonAdjMatrix (fun _ : Fin 1 ↦ L m) 0 := by
    ext u v; simp only [molsSingletonAdjMatrix_apply]
  rw [heq] at hComm
  exact (commute_molsSingletonAdjMatrix_moslsB_iff hSud).mp hComm

/-- General `ι`-indexed recursive construction: from mutually orthogonal Sudoku families `L₁` of
type `(q₁, r₁)` and `L₂` of type `(q₂, r₂)` whose individual MOLS adjacency matrices commute with
`moslsB`, `sudokuProd` produces a mutually orthogonal block-permutational Sudoku family of type
`(q₁ * q₂, r₁ * r₂)`. -/
theorem exists_mosls_mul_of_commute {ι : Type*} {q₁ r₁ q₂ r₂ : ℕ}
    {L₁ : ι → LatinSquare (Fin (q₁ * r₁))} {L₂ : ι → LatinSquare (Fin (q₂ * r₂))}
    (hOrth₁ : AreMutuallyOrthogonal L₁) (hOrth₂ : AreMutuallyOrthogonal L₂)
    (hSud₁ : ∀ m, IsSudoku (L₁ m)) (hSud₂ : ∀ m, IsSudoku (L₂ m))
    (hComm₁ : ∀ m, Commute (molsSingletonAdjMatrix L₁ m) (moslsB q₁ r₁))
    (hComm₂ : ∀ m, Commute (molsSingletonAdjMatrix L₂ m) (moslsB q₂ r₂)) :
    ∃ M : ι → LatinSquare (Fin ((q₁ * q₂) * (r₁ * r₂))),
      AreMutuallyOrthogonal M ∧
        (∀ m, IsSudoku (M m) (q := q₁ * q₂) (r := r₁ * r₂)) ∧
        (∀ m, IsBlockPermutational (M m) (q := q₁ * q₂) (r := r₁ * r₂)) :=
  ⟨fun m ↦ sudokuProd (L₁ m) (L₂ m),
    areMutuallyOrthogonal_sudokuProd hOrth₁ hOrth₂,
    fun m ↦ isSudoku_sudokuProd (hSud₁ m) (hSud₂ m),
    fun m ↦ isBlockPermutational_sudokuProd
      (isBlockPermutational_of_singleton_commute (hSud₁ m) (hComm₁ m))
      (isBlockPermutational_of_singleton_commute (hSud₂ m) (hComm₂ m))⟩

/-- **Recursive MOSLS construction** (`\label{thm:rec}`, `main.tex:566-571`): if for `i = 1, 2`
there exist orthogonal Sudoku Latin squares of order `qᵢ * rᵢ` and type `(qᵢ, rᵢ)` each satisfying
the single-square commutation hypothesis `Commute (molsSingletonAdjMatrix Lᵢ m) (moslsB qᵢ rᵢ)`,
then there exist orthogonal block-permutational Sudoku Latin squares of order
`(q₁ * q₂) * (r₁ * r₂)` and type `(q₁ * q₂, r₁ * r₂)`. -/
theorem exists_orthogonal_mosls_mul {q₁ r₁ q₂ r₂ : ℕ}
    {L₁ : Fin 2 → LatinSquare (Fin (q₁ * r₁))} {L₂ : Fin 2 → LatinSquare (Fin (q₂ * r₂))}
    (hOrth₁ : AreMutuallyOrthogonal L₁) (hOrth₂ : AreMutuallyOrthogonal L₂)
    (hSud₁ : ∀ m, IsSudoku (L₁ m)) (hSud₂ : ∀ m, IsSudoku (L₂ m))
    (hComm₁ : ∀ m, Commute (molsSingletonAdjMatrix L₁ m) (moslsB q₁ r₁))
    (hComm₂ : ∀ m, Commute (molsSingletonAdjMatrix L₂ m) (moslsB q₂ r₂)) :
    ∃ M : Fin 2 → LatinSquare (Fin ((q₁ * q₂) * (r₁ * r₂))),
      AreMutuallyOrthogonal M ∧
        (∀ m, IsSudoku (M m) (q := q₁ * q₂) (r := r₁ * r₂)) ∧
        (∀ m, IsBlockPermutational (M m) (q := q₁ * q₂) (r := r₁ * r₂)) :=
  exists_mosls_mul_of_commute hOrth₁ hOrth₂ hSud₁ hSud₂ hComm₁ hComm₂

end RecursiveConstruction

section PrimeProductAndErratum

/-- The verbatim piecewise formula `\ell(p, m, n)` printed in `main.tex:608-612`. -/
def printedEll (p m n : ℕ) : ℕ :=
  if 0 < m ∧ 0 < n then max (p ^ m * (p - 1)) (p ^ n * (p - 1))
  else if 0 < m ∧ n = 0 then max (p ^ m * (p - 1)) (p ^ n - 1)
  else if m = 0 ∧ 0 < n then max (p ^ m - 1) (p ^ n * (p - 1))
  else 0

/-- Definitional expansion of `printedEll`. -/
theorem printedEll_def (p m n : ℕ) :
    printedEll p m n =
      if 0 < m ∧ 0 < n then max (p ^ m * (p - 1)) (p ^ n * (p - 1))
      else if 0 < m ∧ n = 0 then max (p ^ m * (p - 1)) (p ^ n - 1)
      else if m = 0 ∧ 0 < n then max (p ^ m - 1) (p ^ n * (p - 1))
      else 0 := rfl

/-- Counterexample to `printedEll` at `(p, m, n) = (2, 1, 0)`: `printedEll 2 1 0 = 2`, whereas no
two orthogonal Latin squares of order `2` exist (`not_orthogonal_of_card_eq_two`). -/
theorem not_exists_mosls_printedEll_two_one_zero :
    printedEll 2 1 0 = 2 ∧
      ¬ ∃ L : Fin (printedEll 2 1 0) → LatinSquare (Fin (2 ^ 1 * 2 ^ 0)),
          AreMutuallyOrthogonal L := by
  have hval : printedEll 2 1 0 = 2 := by decide
  refine ⟨hval, fun ⟨L, hL⟩ ↦ ?_⟩
  have h01 : (⟨0, by omega⟩ : Fin (printedEll 2 1 0)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  exact not_orthogonal_of_card_eq_two (Fintype.card_fin 2)
    (L ⟨0, by omega⟩) (L ⟨1, by omega⟩) (hL h01)

/-- General disproof of the `n = 0` branch of `printedEll`: for every prime `p` and `0 < m`, no
family of `printedEll p m 0 = p ^ m * (p - 1)` mutually orthogonal Latin squares of order `p ^ m`
exists. -/
theorem not_exists_mols_of_printedEll_zero_right {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    ¬ ∃ L : Fin (printedEll p m 0) → LatinSquare (Fin (p ^ m * p ^ 0)),
        AreMutuallyOrthogonal L := by
  rintro ⟨L, hL⟩
  have hpm_ge : 2 ≤ p ^ m := le_trans hp.two_le (Nat.le_self_pow hm.ne' p)
  have hcard_lt : 1 < p ^ m * p ^ 0 := by rw [pow_zero, mul_one]; omega
  have : Nontrivial (Fin (p ^ m * p ^ 0)) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, hcard_lt⟩, by simp [Fin.ext_iff]⟩⟩
  have hub := card_add_one_le_of_areMutuallyOrthogonal hL
  rw [Fintype.card_fin, Fintype.card_fin, pow_zero, mul_one] at hub
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hell : p ^ m ≤ printedEll p m 0 := by
    simp only [printedEll_def, lt_self_iff_false, and_false, ↓reduceIte, hm, and_true,
      pow_zero, tsub_self]
    exact le_trans (Nat.le_mul_of_pos_right (p ^ m) hp1) (le_max_left _ _)
  omega

/-- General disproof of the `m = 0` branch of `printedEll`: for every prime `p` and `0 < n`, no
family of `printedEll p 0 n = p ^ n * (p - 1)` mutually orthogonal Latin squares of order `p ^ n`
exists. -/
theorem not_exists_mols_of_printedEll_zero_left {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ¬ ∃ L : Fin (printedEll p 0 n) → LatinSquare (Fin (p ^ 0 * p ^ n)),
        AreMutuallyOrthogonal L := by
  rintro ⟨L, hL⟩
  have hsymm : printedEll p n 0 = printedEll p 0 n := by simp [printedEll_def, hn]
  exact not_exists_mols_of_printedEll_zero_right hp hn
    ⟨fun k ↦ sudokuTranspose (L (Fin.cast hsymm k)),
      fun i j hij ↦ areMutuallyOrthogonal_sudokuTranspose hL
        ((Fin.castOrderIso hsymm).injective.ne hij)⟩

/-- Repaired single-prime-power MOSLS lower-bound function:
`max (p ^ m * (p - 1)) (p ^ n * (p - 1))` when `0 < m` and `0 < n`, `p ^ m - 1` when `0 < m` and
`n = 0`, and `p ^ n - 1` when `m = 0` and `0 < n`. -/
def sharpEll (p m n : ℕ) : ℕ :=
  if 0 < m ∧ 0 < n then max (p ^ m * (p - 1)) (p ^ n * (p - 1))
  else if 0 < m ∧ n = 0 then p ^ m - 1
  else if m = 0 ∧ 0 < n then p ^ n - 1
  else 0

/-- Definitional expansion of `sharpEll`. -/
theorem sharpEll_def (p m n : ℕ) :
    sharpEll p m n =
      if 0 < m ∧ 0 < n then max (p ^ m * (p - 1)) (p ^ n * (p - 1))
      else if 0 < m ∧ n = 0 then p ^ m - 1
      else if m = 0 ∧ 0 < n then p ^ n - 1
      else 0 := rfl

private lemma exists_mosls_congr {f f' q q' r r' : ℕ} (hf : f' ≤ f) (hq : q = q') (hr : r = r')
    (h : ∃ L : Fin f → LatinSquare (Fin (q * r)),
      AreMutuallyOrthogonal L ∧ (∀ j, IsSudoku (L j)) ∧ (∀ j, IsBlockPermutational (L j))) :
    ∃ L' : Fin f' → LatinSquare (Fin (q' * r')),
      AreMutuallyOrthogonal L' ∧ (∀ j, IsSudoku (L' j)) ∧ (∀ j, IsBlockPermutational (L' j)) := by
  subst hq; subst hr
  obtain ⟨L, hOrth, hSud, hBP⟩ := h
  exact ⟨fun j ↦ L (Fin.castLE hf j),
    fun i j hij ↦ hOrth ((Fin.castLE_injective hf).ne hij),
    fun j ↦ hSud _, fun j ↦ hBP _⟩

/-- Unified prime-power MOSLS theorem covering `m > 0, n > 0`, `m > 0, n = 0`, and `m = 0, n > 0`
with `sharpEll p m n`. -/
theorem exists_mosls_of_prime_sharpEll {p m n : ℕ} (hp : p.Prime) (hmn : 0 < m ∨ 0 < n) :
    ∃ L : Fin (sharpEll p m n) → LatinSquare (Fin (p ^ m * p ^ n)),
      AreMutuallyOrthogonal L ∧
        (∀ j, IsSudoku (L j) (q := p ^ m) (r := p ^ n)) ∧
        (∀ j, IsBlockPermutational (L j) (q := p ^ m) (r := p ^ n)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hn : 0 < n := hmn.resolve_left (lt_irrefl 0)
    have hs : sharpEll p 0 n = p ^ n - 1 := by simp [sharpEll_def, hn]
    exact exists_mosls_congr (le_of_eq hs) (pow_zero p).symm rfl
      (exists_mosls_of_prime_pow_one_left hp hn)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hs : sharpEll p m 0 = p ^ m - 1 := by simp [sharpEll_def, hm]
      exact exists_mosls_congr (le_of_eq hs) rfl (pow_zero p).symm
        (exists_mosls_of_prime_pow_one_right hp hm)
    · have hs : sharpEll p m n = max (p ^ m * (p - 1)) (p ^ n * (p - 1)) := by
        simp [sharpEll_def, hm, hn]
      exact exists_mosls_congr (le_of_eq hs) rfl rfl (exists_mosls_of_prime_pow hp hm hn)

private lemma exists_mosls_prod_fin_succ {f : ℕ} :
    ∀ (d : ℕ) (q r : Fin (d + 1) → ℕ),
      (∀ i, ∃ L : Fin f → LatinSquare (Fin (q i * r i)),
        AreMutuallyOrthogonal L ∧ (∀ j, IsSudoku (L j)) ∧ (∀ j, IsBlockPermutational (L j))) →
      ∃ M : Fin f → LatinSquare (Fin ((∏ i, q i) * (∏ i, r i))),
        AreMutuallyOrthogonal M ∧ (∀ j, IsSudoku (M j)) ∧ (∀ j, IsBlockPermutational (M j))
  | 0, q, r, h =>
    exists_mosls_congr le_rfl (Fin.prod_univ_one q).symm (Fin.prod_univ_one r).symm (h 0)
  | d + 1, q, r, h => by
    obtain ⟨L₀, hO₀, hS₀, hB₀⟩ := h 0
    obtain ⟨L', hO', hS', hB'⟩ := exists_mosls_prod_fin_succ d (fun i ↦ q i.succ)
      (fun i ↦ r i.succ) (fun i ↦ h i.succ)
    exact exists_mosls_congr le_rfl (Fin.prod_univ_succ q).symm (Fin.prod_univ_succ r).symm
      ⟨fun j ↦ sudokuProd (L₀ j) (L' j),
        areMutuallyOrthogonal_sudokuProd hO₀ hO',
        fun j ↦ isSudoku_sudokuProd (hS₀ j) (hS' j),
        fun j ↦ isBlockPermutational_sudokuProd (hB₀ j) (hB' j)⟩

/-- **Prime-product MOSLS theorem** (`main.tex:602-614`, with `sharpEll`): for `0 < k`, primes
`p i`, and exponents `m i, n i` with `0 < m i ∨ 0 < n i`, there exist
`min_i sharpEll (p i) (m i) (n i)` mutually orthogonal block-permutational Sudoku Latin squares of
type `(∏ i, p i ^ m i, ∏ i, p i ^ n i)` and order `∏ i, p i ^ (m i + n i)`. -/
theorem exists_mosls_prod_of_primes {k : ℕ} (hk : 0 < k) (p m n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hmn : ∀ i, 0 < m i ∨ 0 < n i) :
    ∃ L : Fin (Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          fun i ↦ sharpEll (p i) (m i) (n i)) →
        LatinSquare (Fin ((∏ i, p i ^ m i) * (∏ i, p i ^ n i))),
      AreMutuallyOrthogonal L ∧
        (∀ j, IsSudoku (L j) (q := ∏ i, p i ^ m i) (r := ∏ i, p i ^ n i)) ∧
        (∀ j, IsBlockPermutational (L j) (q := ∏ i, p i ^ m i) (r := ∏ i, p i ^ n i)) := by
  let f := Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i ↦ sharpEll (p i) (m i) (n i)
  have hf_le : ∀ i : Fin k, f ≤ sharpEll (p i) (m i) (n i) := fun i ↦
    Finset.inf'_le (fun i ↦ sharpEll (p i) (m i) (n i)) (Finset.mem_univ i)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact exists_mosls_prod_fin_succ d (fun i ↦ p i ^ m i) (fun i ↦ p i ^ n i) fun i ↦
    exists_mosls_congr (hf_le i) rfl rfl (exists_mosls_of_prime_sharpEll (hp i) (hmn i))

end PrimeProductAndErratum

/-! ### 3. Table 1 Lower Bounds for Orders `2` through `12` (`main.tex:615-639`) -/

section ParkerOrderTen

/-- Underlying binary table for `parker10A` on `Fin (1 * 10)`. -/
def parker10TableA (x y : Fin (1 * 10)) : Fin (1 * 10) :=
  let xv := x.val; let yv := y.val
  if xv < 7 ∧ yv < 7 then
    let d := (yv + 7 - xv) % 7
    if d = 0 then 7 else if d = 1 then 8 else if d = 3 then 9 else ⟨(xv + yv) % 7, by omega⟩
  else if xv < 7 then
    ⟨(2 * xv + (if yv = 7 then 0 else if yv = 8 then 1 else 3)) % 7, by omega⟩
  else if yv < 7 then
    ⟨(2 * yv + (if xv = 7 then 0 else if xv = 8 then 6 else 4)) % 7, by omega⟩
  else ⟨7 + (xv - 7 + (yv - 7)) % 3, by omega⟩

/-- Underlying binary table for `parker10B` on `Fin (1 * 10)`. -/
def parker10TableB (x y : Fin (1 * 10)) : Fin (1 * 10) :=
  let xv := x.val; let yv := y.val
  if xv < 7 ∧ yv < 7 then
    let d := (yv + 7 - xv) % 7
    if d = 4 then 7 else if d = 2 then 8 else if d = 5 then 9 else ⟨(xv + 2 * yv) % 7, by omega⟩
  else if xv < 7 then
    ⟨(3 * xv + (if yv = 7 then 1 else if yv = 8 then 4 else 3)) % 7, by omega⟩
  else if yv < 7 then
    ⟨(3 * yv + (if xv = 7 then 5 else if xv = 8 then 2 else 3)) % 7, by omega⟩
  else ⟨7 + (2 * (xv - 7) + (yv - 7)) % 3, by omega⟩

private def parker10Inv (a b : Fin (1 * 10)) : Fin (1 * 10) × Fin (1 * 10) :=
  let av := a.val; let bv := b.val
  if 7 ≤ av ∧ 7 ≤ bv then
    let u := av - 7; let v := bv - 7
    (⟨7 + (v + 3 - u) % 3, by omega⟩, ⟨7 + (2 * u + 3 - v) % 3, by omega⟩)
  else if 7 ≤ av then
    let d := if av = 7 then 0 else if av = 8 then 1 else 3
    let x := (5 * (bv + 14 - 2 * d)) % 7
    (⟨x, by omega⟩, ⟨(x + d) % 7, by omega⟩)
  else if 7 ≤ bv then
    let d := if bv = 7 then 4 else if bv = 8 then 2 else 5
    let x := (4 * (av + 7 - d)) % 7
    (⟨x, by omega⟩, ⟨(x + d) % 7, by omega⟩)
  else
    let s := (3 * av + 14 - 2 * bv) % 7
    if s = 1 then
      let x := (4 * (av + 1)) % 7
      (⟨x, by omega⟩, ⟨(x + 6) % 7, by omega⟩)
    else if s = 5 ∨ s = 2 ∨ s = 3 then
      (⟨(4 * (av + 7 - (if s = 5 then 0 else if s = 2 then 1 else 3))) % 7, by omega⟩,
       ⟨7 + (if s = 5 then 0 else if s = 2 then 1 else 2), by split_ifs <;> omega⟩)
    else
      (⟨7 + (if s = 4 then 0 else if s = 0 then 1 else 2), by split_ifs <;> omega⟩,
       ⟨(4 * (av + 7 - (if s = 4 then 0 else if s = 0 then 6 else 4))) % 7, by omega⟩)

/-- First square of Parker's `10 × 10` orthogonal Latin square pair on `ZMod 7 ⊕ Fin 3`
(`Fin (1 * 10)`). -/
def parker10A : LatinSquare (Fin (1 * 10)) where
  toFun := parker10TableA
  row_bijective i := by rw [← Finite.injective_iff_bijective]; fin_cases i <;> decide
  col_bijective j := by rw [← Finite.injective_iff_bijective]; fin_cases j <;> decide

/-- Definitional expansion of `parker10A`. -/
theorem parker10A_def (x y : Fin (1 * 10)) : parker10A x y = parker10TableA x y := rfl

@[simp, grind =]
theorem parker10A_apply (x y : Fin (1 * 10)) : parker10A x y = parker10TableA x y := rfl

/-- Second square of Parker's `10 × 10` orthogonal Latin square pair on `ZMod 7 ⊕ Fin 3`
(`Fin (1 * 10)`). -/
def parker10B : LatinSquare (Fin (1 * 10)) where
  toFun := parker10TableB
  row_bijective i := by rw [← Finite.injective_iff_bijective]; fin_cases i <;> decide
  col_bijective j := by rw [← Finite.injective_iff_bijective]; fin_cases j <;> decide

/-- Definitional expansion of `parker10B`. -/
theorem parker10B_def (x y : Fin (1 * 10)) : parker10B x y = parker10TableB x y := rfl

@[simp, grind =]
theorem parker10B_apply (x y : Fin (1 * 10)) : parker10B x y = parker10TableB x y := rfl

/-- Parker's `10 × 10` Latin squares `parker10A` and `parker10B` are orthogonal. -/
theorem orthogonal_parker10A_parker10B : parker10A.Orthogonal parker10B := by
  have hright : ∀ a b : Fin (1 * 10),
      (parker10A (parker10Inv a b).1 (parker10Inv a b).2,
        parker10B (parker10Inv a b).1 (parker10Inv a b).2) = (a, b) := by
    decide
  rw [orthogonal_iff_surjective]
  rintro ⟨a, b⟩
  exact ⟨parker10Inv a b, hright a b⟩

end ParkerOrderTen

section OrthomorphismOrderTwelve

/-- Latin square `(x, y) ↦ φ x + y` on an additive group `A` induced by a bijection `φ : A → A`. -/
def orthomorphismSquare {A : Type*} [AddGroup A] {φ : A → A} (hφ : Function.Bijective φ) :
    LatinSquare A where
  toFun x y := φ x + y
  row_bijective x := (Equiv.addLeft (φ x)).bijective
  col_bijective y := (Equiv.addRight y).bijective.comp hφ

/-- Definitional expansion of `orthomorphismSquare`. -/
theorem orthomorphismSquare_def {A : Type*} [AddGroup A] {φ : A → A}
    (hφ : Function.Bijective φ) :
    orthomorphismSquare hφ =
      ⟨fun x y ↦ φ x + y,
        fun x ↦ (Equiv.addLeft (φ x)).bijective,
        fun y ↦ (Equiv.addRight y).bijective.comp hφ⟩ := rfl

@[simp, grind =]
theorem orthomorphismSquare_apply {A : Type*} [AddGroup A] {φ : A → A}
    (hφ : Function.Bijective φ) (x y : A) :
    orthomorphismSquare hφ x y = φ x + y := rfl

/-- Two additive-group Latin squares `orthomorphismSquare hφ₁` and `orthomorphismSquare hφ₂` on an
abelian group `A` are orthogonal whenever `x ↦ φ₁ x - φ₂ x` is bijective. -/
theorem orthogonal_orthomorphismSquare {A : Type*} [AddCommGroup A] {φ₁ φ₂ : A → A}
    (hφ₁ : Function.Bijective φ₁) (hφ₂ : Function.Bijective φ₂)
    (hdiff : Function.Bijective (fun x ↦ φ₁ x - φ₂ x)) :
    (orthomorphismSquare hφ₁).Orthogonal (orthomorphismSquare hφ₂) := by
  let e : A ≃ A := Equiv.ofBijective (fun x ↦ φ₁ x - φ₂ x) hdiff
  let Ψ : A × A → A × A := fun uv ↦ (e.symm (uv.1 - uv.2), uv.1 - φ₁ (e.symm (uv.1 - uv.2)))
  rw [orthogonal_iff]
  refine Function.bijective_iff_has_inverse.mpr ⟨Ψ, fun ⟨x, y⟩ ↦ ?_, fun ⟨u, v⟩ ↦ ?_⟩
  · have hsub : φ₁ x + y - (φ₂ x + y) = e x := by change _ = φ₁ x - φ₂ x; abel
    ext <;> dsimp [Ψ]
    · rw [hsub, e.symm_apply_apply]
    · rw [hsub, e.symm_apply_apply]; abel
  · have he : φ₁ (e.symm (u - v)) - φ₂ (e.symm (u - v)) = u - v := e.apply_symm_apply (u - v)
    ext <;> dsimp [Ψ]
    · abel
    · calc
        φ₂ (e.symm (u - v)) + (u - φ₁ (e.symm (u - v)))
          = u - (φ₁ (e.symm (u - v)) - φ₂ (e.symm (u - v))) := by abel
        _ = u - (u - v) := by rw [he]
        _ = v := by abel

private def z6z2EquivFin12 : ZMod 6 × ZMod 2 ≃ Fin 12 :=
  ((ZMod.finEquiv 6).symm.toEquiv.prodCongr (ZMod.finEquiv 2).symm.toEquiv).trans
    (finProdFinEquiv.trans (Fin.castOrderIso (by decide : 6 * 2 = 12)).toEquiv)

private def orth12Table : Fin 5 → Fin 12 → Fin 12
  | 0 => ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  | 1 => ![0, 4, 5, 2, 8, 10, 3, 1, 7, 11, 6, 9]
  | 2 => ![0, 2, 6, 11, 10, 3, 7, 9, 1, 4, 5, 8]
  | 3 => ![0, 3, 10, 7, 9, 4, 1, 2, 11, 6, 8, 5]
  | 4 => ![0, 10, 8, 4, 11, 9, 2, 6, 5, 7, 3, 1]

private def subZ6Z2Fin12 (u v : Fin 12) : Fin 12 :=
  ⟨(((u.val / 2 + 6 - v.val / 2) % 6) * 2 + (u.val % 2 + 2 - v.val % 2) % 2), by omega⟩

private lemma z6z2_sub_eq_subZ6Z2Fin12 (a b : ZMod 6 × ZMod 2) :
    z6z2EquivFin12 (a - b) = subZ6Z2Fin12 (z6z2EquivFin12 a) (z6z2EquivFin12 b) := by
  revert a b; decide

private def orthZ6Z2 (m : Fin 5) (x : ZMod 6 × ZMod 2) : ZMod 6 × ZMod 2 :=
  z6z2EquivFin12.symm (orth12Table m (z6z2EquivFin12 x))

private lemma bijective_orthZ6Z2 (m : Fin 5) : Function.Bijective (orthZ6Z2 m) := by
  have hinj : Function.Injective (orth12Table m) := by fin_cases m <;> decide
  exact z6z2EquivFin12.symm.bijective.comp
    ((Finite.injective_iff_bijective.mp hinj).comp z6z2EquivFin12.bijective)

private lemma bijective_diff_orthZ6Z2 {m₁ m₂ : Fin 5} (hne : m₁ ≠ m₂) :
    Function.Bijective (fun x : ZMod 6 × ZMod 2 ↦ orthZ6Z2 m₁ x - orthZ6Z2 m₂ x) := by
  have hstep : ∀ a b : Fin 5, a < b →
      Function.Injective (fun x : ZMod 6 × ZMod 2 ↦ orthZ6Z2 a x - orthZ6Z2 b x) := by
    intro a b hab x y hxy
    have haux : Function.Injective (fun u : Fin 12 ↦
        subZ6Z2Fin12 (orth12Table a u) (orth12Table b u)) := by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
    have hfin := congrArg z6z2EquivFin12 hxy
    rw [z6z2_sub_eq_subZ6Z2Fin12, z6z2_sub_eq_subZ6Z2Fin12] at hfin
    simp only [orthZ6Z2, Equiv.apply_symm_apply] at hfin
    exact z6z2EquivFin12.injective (haux hfin)
  rw [← Finite.injective_iff_bijective]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hstep m₁ m₂ hlt
  · intro x y hxy
    exact hstep m₂ m₁ hlt (by simpa using congrArg Neg.neg hxy)

end OrthomorphismOrderTwelve

section TableOneEntries

private lemma exists_mosls_two_primes (p₀ p₁ m₀ m₁ n₀ n₁ f q r : ℕ)
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hmn₀ : 0 < m₀ ∨ 0 < n₀) (hmn₁ : 0 < m₁ ∨ 0 < n₁)
    (hf : f ≤ min (sharpEll p₀ m₀ n₀) (sharpEll p₁ m₁ n₁))
    (hq : p₀ ^ m₀ * p₁ ^ m₁ = q) (hr : p₀ ^ n₀ * p₁ ^ n₁ = r) :
    ∃ L : Fin f → LatinSquare (Fin (q * r)),
      AreMutuallyOrthogonal L ∧
        (∀ j, IsSudoku (L j) (q := q) (r := r)) ∧
        (∀ j, IsBlockPermutational (L j) (q := q) (r := r)) := by
  have hp : ∀ i : Fin 2, (![p₀, p₁] i).Prime := fun i ↦ by fin_cases i <;> assumption
  have hmn : ∀ i : Fin 2, 0 < ![m₀, m₁] i ∨ 0 < ![n₀, n₁] i := fun i ↦ by
    fin_cases i <;> assumption
  have hinf : min (sharpEll p₀ m₀ n₀) (sharpEll p₁ m₁ n₁) ≤
      Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i : Fin 2 ↦ sharpEll (![p₀, p₁] i) (![m₀, m₁] i) (![n₀, n₁] i)) := by
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hq' : (∏ i : Fin 2, (![p₀, p₁] i) ^ (![m₀, m₁] i)) = q := by
    rw [Fin.prod_univ_two]; exact hq
  have hr' : (∏ i : Fin 2, (![p₀, p₁] i) ^ (![n₀, n₁] i)) = r := by
    rw [Fin.prod_univ_two]; exact hr
  exact exists_mosls_congr (le_trans hf hinf) hq' hr'
    (exists_mosls_prod_of_primes (by omega : 0 < 2) ![p₀, p₁] ![m₀, m₁] ![n₀, n₁] hp hmn)

/-- Table 1, row 1 (`main.tex:620`): order `2`, type `(1, 2)`, `f = 1`. -/
theorem exists_mosls_order_two_type_one_two :
    ∃ L : Fin 1 → LatinSquare (Fin (1 * 2)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) :=
  exists_mosls_congr (by decide) rfl (by decide)
    (exists_mosls_of_prime_pow_one_left Nat.prime_two (by omega : 0 < 1))

/-- Table 1, row 2 (`main.tex:621`): order `3`, type `(1, 3)`, `f = 2`. -/
theorem exists_mosls_order_three_type_one_three :
    ∃ L : Fin 2 → LatinSquare (Fin (1 * 3)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) :=
  exists_mosls_congr (by decide) rfl (by decide)
    (exists_mosls_of_prime_pow_one_left Nat.prime_three (by omega : 0 < 1))

/-- Table 1, row 3 (`main.tex:622`): order `4`, type `(1, 4)`, `f = 3`. -/
theorem exists_mosls_order_four_type_one_four :
    ∃ L : Fin 3 → LatinSquare (Fin (1 * 4)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) :=
  exists_mosls_congr (by decide) rfl (by decide)
    (exists_mosls_of_prime_pow_one_left Nat.prime_two (by omega : 0 < 2))

/-- Table 1, row 4 (`main.tex:623`): order `4`, type `(2, 2)`, `f = 2`. -/
theorem exists_mosls_order_four_type_two_two :
    ∃ L : Fin 2 → LatinSquare (Fin (2 * 2)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) :=
  exists_mosls_congr (by decide) (by decide) (by decide)
    (exists_mosls_of_prime_pow Nat.prime_two (by omega : 0 < 1) (by omega : 0 < 1))

/-- Table 1, row 5 (`main.tex:624`): order `5`, type `(1, 5)`, `f = 4`. -/
theorem exists_mosls_order_five_type_one_five :
    ∃ L : Fin 4 → LatinSquare (Fin (1 * 5)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) :=
  exists_mosls_congr (by decide) rfl (by decide)
    (exists_mosls_of_prime_pow_one_left (by decide : Nat.Prime 5) (by omega : 0 < 1))

/-- Table 1, row 6 (`main.tex:625`): order `6`, type `(1, 6)`, `f = 1`. -/
theorem exists_mosls_order_six_type_one_six :
    ∃ L : Fin 1 → LatinSquare (Fin (1 * 6)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) :=
  exists_mosls_two_primes 2 3 0 0 1 1 1 1 6 Nat.prime_two Nat.prime_three
    (Or.inr (by omega)) (Or.inr (by omega)) (by decide) (by decide) (by decide)

/-- Table 1, row 7 (`main.tex:626`): order `6`, type `(2, 3)`, `f = 1`. -/
theorem exists_mosls_order_six_type_two_three :
    ∃ L : Fin 1 → LatinSquare (Fin (2 * 3)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) :=
  exists_mosls_two_primes 2 3 1 0 0 1 1 2 3 Nat.prime_two Nat.prime_three
    (Or.inl (by omega)) (Or.inr (by omega)) (by decide) (by decide) (by decide)

/-- Table 1, row 8 (`main.tex:627`): order `7`, type `(1, 7)`, `f = 6`. -/
theorem exists_mosls_order_seven_type_one_seven :
    ∃ L : Fin 6 → LatinSquare (Fin (1 * 7)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) :=
  exists_mosls_congr (by decide) rfl (by decide)
    (exists_mosls_of_prime_pow_one_left (by decide : Nat.Prime 7) (by omega : 0 < 1))

/-- Table 1, row 9 (`main.tex:628`): order `8`, type `(1, 8)`, `f = 7`. -/
theorem exists_mosls_order_eight_type_one_eight :
    ∃ L : Fin 7 → LatinSquare (Fin (1 * 8)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) :=
  exists_mosls_congr (by decide) rfl (by decide)
    (exists_mosls_of_prime_pow_one_left Nat.prime_two (by omega : 0 < 3))

/-- Table 1, row 10 (`main.tex:629`): order `8`, type `(2, 4)`, `f = 4`. -/
theorem exists_mosls_order_eight_type_two_four :
    ∃ L : Fin 4 → LatinSquare (Fin (2 * 4)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) :=
  exists_mosls_congr (by decide) (by decide) (by decide)
    (exists_mosls_of_prime_pow Nat.prime_two (by omega : 0 < 1) (by omega : 0 < 2))

/-- Table 1, row 11 (`main.tex:630`): order `9`, type `(1, 9)`, `f = 8`. -/
theorem exists_mosls_order_nine_type_one_nine :
    ∃ L : Fin 8 → LatinSquare (Fin (1 * 9)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) :=
  exists_mosls_congr (by decide) rfl (by decide)
    (exists_mosls_of_prime_pow_one_left Nat.prime_three (by omega : 0 < 2))

/-- Table 1, row 12 (`main.tex:631`): order `9`, type `(3, 3)`, `f = 6`. -/
theorem exists_mosls_order_nine_type_three_three :
    ∃ L : Fin 6 → LatinSquare (Fin (3 * 3)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) :=
  exists_mosls_congr (by decide) (by decide) (by decide)
    (exists_mosls_of_prime_pow Nat.prime_three (by omega : 0 < 1) (by omega : 0 < 1))

/-- Table 1, row 13 (`main.tex:632`): order `10`, type `(1, 10)`, `f ≥ 2`. -/
theorem exists_mosls_order_ten_type_one_ten :
    ∃ L : Fin 2 → LatinSquare (Fin (1 * 10)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) := by
  refine ⟨![parker10A, parker10B], fun i j hij ↦ ?_,
    fun j ↦ isSudoku_of_one_left _, fun j ↦ isBlockPermutational_of_one_left _⟩
  fin_cases i <;> fin_cases j
  exacts [absurd rfl hij, orthogonal_parker10A_parker10B,
    orthogonal_parker10A_parker10B.symm, absurd rfl hij]

/-- Table 1, row 14 (`main.tex:633`): order `10`, type `(2, 5)`, `f ≥ 1`. -/
theorem exists_mosls_order_ten_type_two_five :
    ∃ L : Fin 1 → LatinSquare (Fin (2 * 5)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) :=
  exists_mosls_two_primes 2 5 1 0 0 1 1 2 5 Nat.prime_two (by decide : Nat.Prime 5)
    (Or.inl (by omega)) (Or.inr (by omega)) (by decide) (by decide) (by decide)

/-- Table 1, row 15 (`main.tex:634`): order `11`, type `(1, 11)`, `f = 10`. -/
theorem exists_mosls_order_eleven_type_one_eleven :
    ∃ L : Fin 10 → LatinSquare (Fin (1 * 11)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) :=
  exists_mosls_congr (by decide) rfl (by decide)
    (exists_mosls_of_prime_pow_one_left (by decide : Nat.Prime 11) (by omega : 0 < 1))

/-- Table 1, row 16 (`main.tex:635`): order `12`, type `(1, 12)`, `f ≥ 5`. -/
theorem exists_mosls_order_twelve_type_one_twelve :
    ∃ L : Fin 5 → LatinSquare (Fin (1 * 12)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) := by
  let raw : Fin 5 → LatinSquare (ZMod 6 × ZMod 2) :=
    fun m ↦ orthomorphismSquare (bijective_orthZ6Z2 m)
  have hraw : AreMutuallyOrthogonal raw := fun m₁ m₂ hne ↦
    orthogonal_orthomorphismSquare (bijective_orthZ6Z2 m₁) (bijective_orthZ6Z2 m₂)
      (bijective_diff_orthZ6Z2 hne)
  let eSym : ZMod 6 × ZMod 2 ≃ Fin (1 * 12) :=
    z6z2EquivFin12.trans (Fin.castOrderIso (by decide : 12 = 1 * 12)).toEquiv
  let eRow : Fin 12 × Fin 1 ≃ ZMod 6 × ZMod 2 := (sudokuRowEquiv 1 12).trans eSym.symm
  let eCol : Fin 1 × Fin 12 ≃ ZMod 6 × ZMod 2 := (sudokuColEquiv 1 12).trans eSym.symm
  exact ⟨fun m ↦ reindexSudoku (raw m) eRow eCol eSym,
    orthogonal_reindexSudoku hraw eRow eCol (fun _ ↦ eSym),
    fun _ ↦ isSudoku_of_one_left _, fun _ ↦ isBlockPermutational_of_one_left _⟩

/-- Table 1, row 17 (`main.tex:636`): order `12`, type `(2, 6)`, `f ≥ 2`. -/
theorem exists_mosls_order_twelve_type_two_six :
    ∃ L : Fin 2 → LatinSquare (Fin (2 * 6)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) :=
  exists_mosls_two_primes 2 3 1 0 1 1 2 2 6 Nat.prime_two Nat.prime_three
    (Or.inl (by omega)) (Or.inr (by omega)) (by decide) (by decide) (by decide)

/-- Table 1, row 18 (`main.tex:637`): order `12`, type `(3, 4)`, `f ≥ 2`. -/
theorem exists_mosls_order_twelve_type_three_four :
    ∃ L : Fin 2 → LatinSquare (Fin (3 * 4)), AreMutuallyOrthogonal L ∧
      (∀ j, IsSudoku (L j)) ∧ ∀ j, IsBlockPermutational (L j) :=
  exists_mosls_two_primes 2 3 0 1 2 0 2 3 4 Nat.prime_two Nat.prime_three
    (Or.inr (by omega)) (Or.inl (by omega)) (by decide) (by decide) (by decide)

end TableOneEntries

end Papers.arxiv_2111_04992
