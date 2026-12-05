module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqin Qian, Xiwang Cao, Wei Lu, Patrick
   Sole, "A new method for constructing linear codes with small hulls", arXiv:2103.10874 (v1),
   https://arxiv.org/abs/2103.10874. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LCD
public import PaperLib.InformationTheory.Coding.SmallHull
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2103_10874.CodeConstruction
public import Papers.arxiv_2103_10874.LCDConstructions
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.InformationTheory.Hamming
import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.Equivalence
import TauCeti.InformationTheory.Coding.Matrix
import TauCeti.InformationTheory.Coding.Reindex

/-!
# Concrete Construction B Example over $\mathbb{F}_{25}$ and Sharp LCD Characterization

This module formalizes Section 4, Example 4.7 of Qian, Cao, Lu, and Solé
(`arXiv:2103.10874v1`), analyzing the Construction B systematic code with parameters
$r = 2, m = 2, N = 3, p = 5, q = 25$ and $v = \beta^2$ over $\mathbb{F}_{25}$.

We establish the explicit $4 \times 4$ parity matrix `example47ParityMatrix`, prove that both
the resulting code and its Euclidean dual are $[8, 4, 4]_{25}$ Almost MDS codes for every
primitive element $\beta \in \mathbb{F}_{25}^*$, and determine the exact dichotomy for its
Euclidean hull: the code is LCD if and only if $\beta^4 - 2\beta^2 - 1 = 0$ (satisfied by the
four roots of $X^2 + 4X + 2$), and otherwise has a one-dimensional Euclidean hull (realized by
the four roots of $X^2 + 2X + 3$).

## Main declarations

- `Papers.arxiv_2103_10874.example47ParityMatrix`,
  `Papers.arxiv_2103_10874.example47Equiv`,
  `Papers.arxiv_2103_10874.example_4_7_matrix`:
  explicit $4 \times 4$ parity matrix over `GaloisField 5 2`, coordinate bijection
  `Fin 4 ≃ GaloisField 2 2`, and matrix identification.
- `Papers.arxiv_2103_10874.example_4_7_almostMDS`,
  `Papers.arxiv_2103_10874.example_4_7`,
  `Papers.arxiv_2103_10874.example_4_7_of_conway`,
  `Papers.arxiv_2103_10874.exists_example_4_7`:
  $[8, 4, 4]_{25}$ Almost MDS parameters for $C$ and $C^\perp$, exact LCD characterization,
  Conway primitive-polynomial specialization, and non-vacuity witness.
- `Papers.arxiv_2103_10874.example_4_7_counterexample`:
  witness showing that a primitive root of $X^2 + 2X + 3$ over $\mathbb{F}_5$ produces a
  one-dimensional Euclidean hull rather than an LCD code when $v = \beta^2$.

## Source correspondence

`新建文件夹/qianhullcodes.tex` (`arXiv:2103.10874v1`):
- Section 4, Example 4.7: `example47ParityMatrix`, `example47Equiv`,
  `example_4_7_matrix`, `example_4_7_almostMDS`, `example_4_7`, `example_4_7_of_conway`,
  `exists_example_4_7`, `example_4_7_counterexample`.

## Formalization Notes

In `arXiv:2103.10874v1`, Section 4, Example 4.7, the construction sets
$v = \beta^2$ for an unspecified primitive element $\beta$ of $\mathbb{F}_{25}^*$. Over
$\mathbb{F}_5$, the eight primitive elements of $\mathbb{F}_{25}^*$ partition into four roots of
$X^2 + 4X + 2$ (satisfying $\beta^4 - 2\beta^2 - 1 = 0$, for which the resulting $[8, 4, 4]_{25}$
code is LCD, formalized in `example_4_7` and `example_4_7_of_conway`) and four roots of
$X^2 + 2X + 3$ (satisfying $\beta^4 + 2\beta^2 - 1 = 0$, for which the code is Almost MDS with
parameters $[8, 4, 4]_{25}$ but has a one-dimensional Euclidean hull rather than being LCD,
formalized in `example_4_7_counterexample`).
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Matrix Polynomial

namespace Papers.arxiv_2103_10874

/-!
### Explicit `4 × 4` Parity Matrix over `GaloisField 5 2`
-/

/-- Explicit `4 × 4` symmetric parity matrix `P` over `GaloisField 5 2` for the `[8, 4, 4]_{25}`
Construction B code with `v = β ^ 2`. -/
def example47ParityMatrix (β : (GaloisField 5 2)ˣ) :
    Matrix (Fin 4) (Fin 4) (GaloisField 5 2) :=
  let v : GaloisField 5 2 := (β ^ 2 : (GaloisField 5 2)ˣ)
  let w : GaloisField 5 2 := (β ^ 8 : (GaloisField 5 2)ˣ)
  let w2 : GaloisField 5 2 := (β ^ 16 : (GaloisField 5 2)ˣ)
  Matrix.of fun i j : Fin 4 ↦
    if i = j then v
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then w2
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then w
    else 1

/-- Coordinate bijection `Fin 4 ≃ GaloisField 2 2` ordered as `(0, α ^ 2, α, 1)`. -/
def example47Equiv (α : (GaloisField 2 2)ˣ) (hα : IsPrimitiveRoot α (4 - 1)) :
    Fin 4 ≃ GaloisField 2 2 := by
  let f : Fin 4 → GaloisField 2 2 := fun i ↦
    if i = 0 then 0
    else if i = 1 then (α ^ 2 : (GaloisField 2 2)ˣ)
    else if i = 2 then (α : GaloisField 2 2)
    else 1
  have hα_ne1 : (α : GaloisField 2 2) ≠ 1 := fun h ↦ hα.ne_one (by decide) (Units.ext h)
  have hα2_ne1 : ((α ^ 2 : (GaloisField 2 2)ˣ) : GaloisField 2 2) ≠ 1 := fun h ↦
    hα.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by decide : 2 < 4 - 1) (Units.ext h)
  have hα2_ne_α : ((α ^ 2 : (GaloisField 2 2)ˣ) : GaloisField 2 2) ≠ (α : GaloisField 2 2) := by
    intro h
    have h1 : α ^ 2 = α := Units.ext h
    exact hα.ne_one (by decide) (by
      calc α = α ^ 2 * α⁻¹ := by rw [sq, mul_inv_cancel_right]
        _ = α * α⁻¹ := by rw [h1]
        _ = 1 := mul_inv_cancel α)
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      dsimp only [f] at hij ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceEq, ↓reduceIte] at hij
    all_goals
      first
      | exact absurd hij (Units.ne_zero (α ^ 2))
      | exact absurd hij.symm (Units.ne_zero (α ^ 2))
      | exact absurd hij (Units.ne_zero α)
      | exact absurd hij.symm (Units.ne_zero α)
      | exact absurd hij.symm one_ne_zero
      | exact absurd hij one_ne_zero
      | exact absurd hij hα2_ne_α
      | exact absurd hij.symm hα2_ne_α
      | exact absurd hij hα2_ne1
      | exact absurd hij.symm hα2_ne1
      | exact absurd hij hα_ne1
      | exact absurd hij.symm hα_ne1
  exact Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by rw [Fintype.card_fin, card_galoisField_two_two]⟩)

/-- Identification of the Construction B parity matrix for `r = 2, m = 2, N = 3, p = 5, q = 25`
and `v = β ^ 2` with `example47ParityMatrix β` under `example47Equiv α hα`. -/
theorem example_4_7_matrix
    (α : (GaloisField 2 2)ˣ) (hα : IsPrimitiveRoot α (4 - 1))
    (β : (GaloisField 5 2)ˣ) (hβ : IsPrimitiveRoot β (25 - 1)) :
    (codeMatrix (mulHomOfPrimRoots hα hβ (card_units_sub_one card_galoisField_two_two)
      (card_units_sub_one card_galoisField_five_two) (by decide : 3 ∣ 4 - 1)
      (by decide : 3 ∣ 25 - 1)) ((β ^ 2 : (GaloisField 5 2)ˣ) : GaloisField 5 2)).submatrix
      (example47Equiv α hα) (example47Equiv α hα) = example47ParityMatrix β := by
  let E4 := GaloisField 2 2
  let F25 := GaloisField 5 2
  let φ := mulHomOfPrimRoots hα hβ (card_units_sub_one card_galoisField_two_two)
    (card_units_sub_one card_galoisField_five_two) (by decide : 3 ∣ 4 - 1) (by decide : 3 ∣ 25 - 1)
  have hα_sq : (α : E4) ^ 2 + (α : E4) + 1 = 0 := galoisField_two_two_primRoot_sq hα
  have hchar2 : ∀ z : E4, z + z = 0 := CharTwo.add_self_eq_zero
  have hneg : ∀ z : E4, -z = z := CharTwo.neg_eq
  have h2E : (2 : E4) = 0 := CharP.cast_eq_zero E4 2
  have h12 : (α : E4) ^ 2 + 1 = (α : E4) := by
    linear_combination hα_sq - (α : E4) * h2E
  have h12' : (1 : E4) + (α : E4) ^ 2 = (α : E4) := by rw [add_comm, h12]
  have h11 : (α : E4) + 1 = (α : E4) ^ 2 := by
    linear_combination hα_sq - (α : E4) ^ 2 * h2E
  have h11' : (1 : E4) + (α : E4) = (α : E4) ^ 2 := by rw [add_comm, h11]
  have h21 : (α : E4) ^ 2 + (α : E4) = 1 := by
    linear_combination hα_sq - h2E
  have h21' : (α : E4) + (α : E4) ^ 2 = 1 := by rw [add_comm, h21]
  have hφ0 : (φ 1 : F25) = 1 := by simp
  have hφ1 : (φ α : F25) = (β ^ 8 : F25ˣ) := by
    have h := mulHomOfPrimRoots_apply_pow hα hβ (card_units_sub_one card_galoisField_two_two)
      (card_units_sub_one card_galoisField_five_two) (by decide : 3 ∣ 4 - 1)
      (by decide : 3 ∣ 25 - 1) 1
    rw [pow_one, pow_one] at h
    exact congrArg Units.val h
  have hφ2 : (φ (α ^ 2) : F25) = (β ^ 16 : F25ˣ) := by
    have h := mulHomOfPrimRoots_apply_pow hα hβ (card_units_sub_one card_galoisField_two_two)
      (card_units_sub_one card_galoisField_five_two) (by decide : 3 ∣ 4 - 1)
      (by decide : 3 ∣ 25 - 1) 2
    rw [← pow_mul] at h
    exact congrArg Units.val h
  have hc0 : codeMatrixEntry φ ((β ^ 2 : F25ˣ) : F25) 0 = ((β ^ 2 : F25ˣ) : F25) :=
    codeMatrixEntry_zero _ _
  have hc1 : codeMatrixEntry φ ((β ^ 2 : F25ˣ) : F25) 1 = 1 := by
    rw [show (1 : E4) = ((1 : E4ˣ) : E4) from rfl, codeMatrixEntry_units, hφ0]
  have hca : codeMatrixEntry φ ((β ^ 2 : F25ˣ) : F25) (α : E4) = (β ^ 8 : F25ˣ) := by
    rw [codeMatrixEntry_units, hφ1]
  have hca2 : codeMatrixEntry φ ((β ^ 2 : F25ˣ) : F25) ((α : E4) ^ 2) = (β ^ 16 : F25ˣ) := by
    rw [show (α : E4) ^ 2 = ((α ^ 2 : E4ˣ) : E4) by simp, codeMatrixEntry_units, hφ2]
  have he0 : example47Equiv α hα 0 = 0 := rfl
  have he1 : example47Equiv α hα 1 = (α : E4) ^ 2 := by simp [example47Equiv]
  have he2 : example47Equiv α hα 2 = (α : E4) := by simp [example47Equiv]
  have he3 : example47Equiv α hα 3 = 1 := by simp [example47Equiv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.submatrix_apply,
      codeMatrix_apply, example47ParityMatrix, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, and_self, and_true, and_false, or_self, or_true, or_false,
      he0, he1, he2, he3, sub_eq_add_neg, hneg, add_zero, zero_add, hchar2,
      h12, h12', h11, h11', h21, h21']
  all_goals first | exact hc0 | exact hc1 | exact hca | exact hca2

/-!
### Spectral Dichotomy and Minimum Distance Analysis
-/

private lemma two_le_hammingNorm_of_disjoint_det_ne_zero {F : Type*} [Field F] [DecidableEq F]
    {u₁ u₂ : Fin 4 → F} {c₁ : F} (hc₁ : c₁ ≠ 0) (c₂ : F)
    (k₁ k₂ l₁ l₂ : Fin 4)
    (hdisj1 : k₁ ≠ l₁) (hdisj2 : k₁ ≠ l₂) (hdisj3 : k₂ ≠ l₁) (hdisj4 : k₂ ≠ l₂)
    (hdet1 : u₁ k₁ * u₂ k₂ - u₁ k₂ * u₂ k₁ ≠ 0)
    (hdet2 : u₁ l₁ * u₂ l₂ - u₁ l₂ * u₂ l₁ ≠ 0) :
    2 ≤ hammingNorm (c₁ • u₁ + c₂ • u₂) := by
  let x := c₁ • u₁ + c₂ • u₂
  have hx1 : x k₁ ≠ 0 ∨ x k₂ ≠ 0 := by
    by_contra h; push Not at h
    have h1 : c₁ * u₁ k₁ + c₂ * u₂ k₁ = 0 := by simpa [x] using h.1
    have h2 : c₁ * u₁ k₂ + c₂ * u₂ k₂ = 0 := by simpa [x] using h.2
    exact (mul_ne_zero hc₁ hdet1) (by linear_combination u₂ k₂ * h1 - u₂ k₁ * h2)
  have hx2 : x l₁ ≠ 0 ∨ x l₂ ≠ 0 := by
    by_contra h; push Not at h
    have h1 : c₁ * u₁ l₁ + c₂ * u₂ l₁ = 0 := by simpa [x] using h.1
    have h2 : c₁ * u₁ l₂ + c₂ * u₂ l₂ = 0 := by simpa [x] using h.2
    exact (mul_ne_zero hc₁ hdet2) (by linear_combination u₂ l₂ * h1 - u₂ l₁ * h2)
  obtain ⟨k, hk_ne, hk_eq⟩ : ∃ k : Fin 4, x k ≠ 0 ∧ (k = k₁ ∨ k = k₂) :=
    hx1.elim (fun h ↦ ⟨k₁, h, Or.inl rfl⟩) (fun h ↦ ⟨k₂, h, Or.inr rfl⟩)
  obtain ⟨l, hl_ne, hl_eq⟩ : ∃ l : Fin 4, x l ≠ 0 ∧ (l = l₁ ∨ l = l₂) :=
    hx2.elim (fun h ↦ ⟨l₁, h, Or.inl rfl⟩) (fun h ↦ ⟨l₂, h, Or.inr rfl⟩)
  have hkl : k ≠ l := by
    rcases hk_eq with rfl | rfl <;> rcases hl_eq with rfl | rfl <;> assumption
  have hsub : ({k, l} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun i : Fin 4 ↦ x i ≠ 0) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_ne⟩
    · rw [Finset.mem_singleton.mp hi']
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl_ne⟩
  exact (Finset.card_pair hkl).symm.trans_le (Finset.card_le_card hsub)

private lemma neg_sub_ne_zero {F : Type*} [CommRing F] {a b : F} (h : a - b ≠ 0) : b - a ≠ 0 :=
  fun h' ↦ h (by linear_combination -h')

private lemma example47_pair_norm_ge_two
    {F25 : Type*} [Field F25] [DecidableEq F25] (P : Matrix (Fin 4) (Fin 4) F25) (v w : F25)
    (hw3 : w ^ 3 = 1)
    (hP : P = Matrix.of ![![v, w ^ 2, w, 1], ![w ^ 2, v, 1, w],
      ![w, 1, v, w ^ 2], ![1, w, w ^ 2, v]])
    (hd_v2_w : v ^ 2 - w ≠ 0) (hd_v2_w2 : v ^ 2 - w ^ 2 ≠ 0) (hd_v2_1 : v ^ 2 - 1 ≠ 0)
    (hd_w2_1 : w ^ 2 - 1 ≠ 0) (hd_w_1 : w - 1 ≠ 0) (hd_w_w2 : w - w ^ 2 ≠ 0) :
    ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → ∀ c₁ c₂ : F25, c₁ ≠ 0 →
      2 ≤ hammingNorm (c₁ • P i₁ + c₂ • P i₂) := by
  have hw4 : (w * w) * (w * w) = w := by linear_combination w * hw3
  intro i₁ i₂ hi12 c₁ c₂ hc₁
  subst hP
  fin_cases i₁ <;> fin_cases i₂
  · exact absurd rfl hi12
  · exact two_le_hammingNorm_of_disjoint_det_ne_zero hc₁ c₂ 0 1 2 3
      (by decide) (by decide) (by decide) (by decide)
      (by simpa [sq, hw4] using hd_v2_w) (by simpa [sq] using hd_w2_1)
  · exact two_le_hammingNorm_of_disjoint_det_ne_zero hc₁ c₂ 0 2 1 3
      (by decide) (by decide) (by decide) (by decide)
      (by simpa [sq] using hd_v2_w2) (by simpa [sq, hw4] using hd_w_1)
  · exact two_le_hammingNorm_of_disjoint_det_ne_zero hc₁ c₂ 0 3 1 2
      (by decide) (by decide) (by decide) (by decide)
      (by simpa [sq] using hd_v2_1) (by simpa [sq, hw4] using hd_w_w2)
  · exact two_le_hammingNorm_of_disjoint_det_ne_zero hc₁ c₂ 0 1 2 3
      (by decide) (by decide) (by decide) (by decide)
      (by simpa [sq, hw4] using neg_sub_ne_zero hd_v2_w)
      (by simpa [sq] using neg_sub_ne_zero hd_w2_1)
  · exact absurd rfl hi12
  · exact two_le_hammingNorm_of_disjoint_det_ne_zero hc₁ c₂ 0 3 1 2
      (by decide) (by decide) (by decide) (by decide)
      (by simpa [sq, hw4] using hd_w_w2) (by simpa [sq] using hd_v2_1)
  · exact two_le_hammingNorm_of_disjoint_det_ne_zero hc₁ c₂ 0 2 1 3
      (by decide) (by decide) (by decide) (by decide)
      (by simpa [sq, hw4] using hd_w_1) (by simpa [sq] using hd_v2_w2)
  · exact two_le_hammingNorm_of_disjoint_det_ne_zero hc₁ c₂ 0 2 1 3
      (by decide) (by decide) (by decide) (by decide)
      (by simpa [sq] using neg_sub_ne_zero hd_v2_w2)
      (by simpa [sq, hw4] using neg_sub_ne_zero hd_w_1)
  · exact two_le_hammingNorm_of_disjoint_det_ne_zero hc₁ c₂ 0 3 1 2
      (by decide) (by decide) (by decide) (by decide)
      (by simpa [sq, hw4] using neg_sub_ne_zero hd_w_w2)
      (by simpa [sq] using neg_sub_ne_zero hd_v2_1)
  · exact absurd rfl hi12
  · exact two_le_hammingNorm_of_disjoint_det_ne_zero hc₁ c₂ 0 1 2 3
      (by decide) (by decide) (by decide) (by decide)
      (by simpa [sq] using hd_w2_1) (by simpa [sq, hw4] using hd_v2_w)
  · exact two_le_hammingNorm_of_disjoint_det_ne_zero hc₁ c₂ 0 3 1 2
      (by decide) (by decide) (by decide) (by decide)
      (by simpa [sq] using neg_sub_ne_zero hd_v2_1)
      (by simpa [sq, hw4] using neg_sub_ne_zero hd_w_w2)
  · exact two_le_hammingNorm_of_disjoint_det_ne_zero hc₁ c₂ 0 2 1 3
      (by decide) (by decide) (by decide) (by decide)
      (by simpa [sq, hw4] using neg_sub_ne_zero hd_w_1)
      (by simpa [sq] using neg_sub_ne_zero hd_v2_w2)
  · exact two_le_hammingNorm_of_disjoint_det_ne_zero hc₁ c₂ 0 1 2 3
      (by decide) (by decide) (by decide) (by decide)
      (by simpa [sq] using neg_sub_ne_zero hd_w2_1)
      (by simpa [sq, hw4] using neg_sub_ne_zero hd_v2_w)
  · exact absurd rfl hi12

private lemma example47_spectral_and_dist
    (β : (GaloisField 5 2)ˣ) (hβ : IsPrimitiveRoot β (25 - 1)) :
    let F25 := GaloisField 5 2
    let P := example47ParityMatrix β
    let C := (Matrix.fromCols (1 : Matrix (Fin 4) (Fin 4) F25) P).generatedBy
    (C : Set (Fin 4 ⊕ Fin 4 → F25)).hammingMinDist = 4 ∧
      (C.IsLCD ↔ (β : F25) ^ 4 - 2 * (β : F25) ^ 2 - 1 = 0) ∧
      ((β : F25) ^ 4 - 2 * (β : F25) ^ 2 - 1 ≠ 0 → C.IsOneDimHull) := by
  intro F25 P C
  let v : F25 := (β ^ 2 : F25ˣ)
  let w : F25 := (β ^ 8 : F25ˣ)
  let w2 : F25 := (β ^ 16 : F25ˣ)
  have hv_eq : v = (β : F25) ^ 2 := by simp [v]
  have hw_eq : w = (β : F25) ^ 8 := by simp [w]
  have hw2_eq : w2 = w ^ 2 := by
    simp only [w, w2, ← Units.val_pow_eq_pow_val]; rw [← pow_mul]
  have hw2_beta : (β : F25) ^ 16 = w ^ 2 := by
    calc (β : F25) ^ 16 = ((β : F25) ^ 8) ^ 2 := by ring
      _ = w ^ 2 := by rw [← hw_eq]
  have hv0 : v ≠ 0 := (β ^ 2).ne_zero
  have hw0 : w ≠ 0 := (β ^ 8).ne_zero
  have hw3 : w ^ 3 = 1 := by
    rw [hw_eq, ← pow_mul]
    have h24 : (β : F25) ^ 24 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hβ.pow_eq_one, Units.val_one]
    exact h24
  have hw1 : w ≠ 1 := fun h ↦
    hβ.pow_ne_one_of_pos_of_lt (by decide : 8 ≠ 0) (by decide : 8 < 25 - 1)
      (Units.ext (by simpa [w] using h))
  have hw_sum : w ^ 2 + w + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hw3 : (w - 1) * (w ^ 2 + w + 1) = 0)).resolve_left
      (sub_ne_zero.mpr hw1)
  have hv4 : v ^ 4 = w := by rw [hv_eq, hw_eq, ← pow_mul]
  have hv12 : v ^ 12 = 1 := by
    calc v ^ 12 = (v ^ 4) ^ 3 := by ring
      _ = w ^ 3 := by rw [hv4]
      _ = 1 := hw3
  have hv6 : v ^ 6 = -1 := by
    have hne1 : v ^ 6 ≠ 1 := fun h ↦
      hβ.pow_ne_one_of_pos_of_lt (by decide : 12 ≠ 0) (by decide : 12 < 25 - 1)
        (Units.ext (by simpa [v, ← pow_mul] using h))
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp (by linear_combination hv12 : (v ^ 6 - 1) * (v ^ 6 + 1) = 0)).resolve_left
        (sub_ne_zero.mpr hne1))
  have hv2_ne_neg1 : v ^ 2 ≠ -1 := fun h ↦
    hw1 (by calc w = v ^ 4 := hv4.symm
      _ = (v ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [h]
      _ = 1 := by ring)
  have h5 : (5 : F25) = 0 := CharP.cast_eq_zero F25 5
  have h2_ne0 : (2 : F25) ≠ 0 := by
    intro h
    have h6 : (6 : F25) = 0 := by linear_combination 3 * h
    have h1 : (1 : F25) = 0 := by
      calc (1 : F25) = 6 - 5 := by norm_num
        _ = 0 := by rw [h6, h5, sub_zero]
    exact one_ne_zero h1
  have hv_quartic : (v ^ 2 - 2 * v - 1) * (v ^ 2 + 2 * v - 1) = 0 := by
    have h4 : v ^ 4 - v ^ 2 + 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination hv6 :
        (v ^ 2 + 1) * (v ^ 4 - v ^ 2 + 1) = 0)).resolve_left
        (fun h0 ↦ hv2_ne_neg1 (eq_neg_of_add_eq_zero_left h0))
    linear_combination h4 - v ^ 2 * h5
  have hv_ne_pm2 : v ≠ 2 ∧ v ≠ -2 :=
    ⟨fun h ↦ hw1 (by calc w = v ^ 4 := hv4.symm
        _ = 2 ^ 4 := by rw [h]
        _ = 1 := by linear_combination 3 * h5),
     fun h ↦ hw1 (by calc w = v ^ 4 := hv4.symm
        _ = (-2) ^ 4 := by rw [h]
        _ = 1 := by linear_combination 3 * h5)⟩
  have hv_ne_1 : v ≠ 1 := fun h ↦ hw1 (by rw [← hv4, h, one_pow])
  have hv_ne_neg1 : v ≠ -1 := fun h ↦ hw1 (by rw [← hv4, h]; ring)
  let b : Fin 4 → (Fin 4 → F25) :=
    ![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, 1, -1, -1], ![1, -1, -1, 1]]
  let μ : Fin 4 → F25 := ![v, v + 2 * w, v - 2 * w - 2, v + 2]
  have hb_li : LinearIndependent F25 b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    have h3 := congrFun hc 3
    rw [Fin.sum_univ_four] at h0 h1 h2 h3
    change c 0 * 1 + c 1 * 1 + c 2 * 1 + c 3 * 1 = 0 at h0
    change c 0 * 1 + c 1 * (-1) + c 2 * 1 + c 3 * (-1) = 0 at h1
    change c 0 * 1 + c 1 * 1 + c 2 * (-1) + c 3 * (-1) = 0 at h2
    change c 0 * 1 + c 1 * (-1) + c 2 * (-1) + c 3 * 1 = 0 at h3
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination -h0 - h1 - h2 - h3 + c 0 * h5
    · linear_combination -h0 + h1 - h2 + h3 + c 1 * h5
    · linear_combination -h0 - h1 + h2 + h3 + c 2 * h5
    · linear_combination -h0 + h1 + h2 - h3 + c 3 * h5
  have hb_mulVec : ∀ i : Fin 4, P *ᵥ b i = μ i • b i := by
    intro i; ext j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, P, example47ParityMatrix, b, μ,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ,
        Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Units.val_pow_eq_pow_val, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        and_self, and_true, and_false, or_self, or_true, or_false]
    all_goals
      rw [← hv_eq, ← hw_eq, hw2_beta]
      first | linear_combination hw_sum | linear_combination -hw_sum
  have hP_symm : Pᵀ = P := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, example47ParityMatrix]
  have hb_gram : ∀ i : Fin 4, (P * Pᵀ) *ᵥ b i = (μ i ^ 2) • b i := fun i ↦ by
    rw [hP_symm, ← Matrix.mulVec_mulVec, hb_mulVec, Matrix.mulVec_smul, hb_mulVec, smul_smul, sq]
  have hsq_eq_neg1 : ∀ z : F25, z ^ 2 = -1 ↔ z = 2 ∨ z = -2 := fun z ↦ by
    have hfac : (z - 2) * (z + 2) = z ^ 2 + 1 := by linear_combination -h5
    rw [← sub_eq_zero, sub_neg_eq_add, ← hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  have hμ0_ne : μ 0 ^ 2 ≠ -1 := by
    rw [ne_eq, hsq_eq_neg1]; rintro (h | h) <;> exact absurd h (by simp [μ, hv_ne_pm2])
  have hμ3_ne : μ 3 ^ 2 ≠ -1 := by
    rw [ne_eq, hsq_eq_neg1, show μ 3 = v + 2 from rfl]; rintro (h | h)
    · exact hv0 (by linear_combination h)
    · exact hv_ne_1 (by linear_combination h - h5)
  have hcaseA : v ^ 2 - 2 * v - 1 = 0 →
      (w = 2 * v ∧ μ 1 = 0 ∧ μ 1 ^ 2 ≠ -1 ∧ μ 2 ^ 2 ≠ -1) := by
    intro hA
    have hv2 : v ^ 2 = 2 * v + 1 := by linear_combination hA
    have hw_val : w = 2 * v := by
      calc w = v ^ 4 := hv4.symm
        _ = (v ^ 2) ^ 2 := by ring
        _ = (2 * v + 1) ^ 2 := by rw [hv2]
        _ = 4 * v ^ 2 + 4 * v + 1 := by ring
        _ = 4 * (2 * v + 1) + 4 * v + 1 := by rw [hv2]
        _ = 2 * v := by linear_combination (2 * v + 1) * h5
    have hμ1_val : μ 1 = 0 := by
      simp [μ, hw_val]; linear_combination v * h5
    have hμ1_ne : μ 1 ^ 2 ≠ -1 := by
      rw [hμ1_val, zero_pow (by decide)]
      intro h0
      exact one_ne_zero (by linear_combination h0)
    have hμ2_ne : μ 2 ^ 2 ≠ -1 := by
      rw [ne_eq, hsq_eq_neg1, show μ 2 = v - 2 * w - 2 from rfl, hw_val]
      rintro (h | h)
      · exact hv_ne_pm2.1 (by linear_combination -2 * h - (v + 2) * h5)
      · exact hv0 (by linear_combination -2 * h - v * h5)
    exact ⟨hw_val, hμ1_val, hμ1_ne, hμ2_ne⟩
  have hcaseB : v ^ 2 - 2 * v - 1 ≠ 0 →
      (v ^ 2 + 2 * v - 1 = 0 ∧ w = 3 * v ∧ μ 1 = 2 * v ∧ μ 2 = -2 ∧
        μ 1 ^ 2 ≠ -1 ∧ μ 2 ^ 2 = -1) := by
    intro hneA
    have hB : v ^ 2 + 2 * v - 1 = 0 := (mul_eq_zero.mp hv_quartic).resolve_left hneA
    have hv2 : v ^ 2 = -2 * v + 1 := by linear_combination hB
    have hw_val : w = 3 * v := by
      calc w = v ^ 4 := hv4.symm
        _ = (v ^ 2) ^ 2 := by ring
        _ = (-2 * v + 1) ^ 2 := by rw [hv2]
        _ = 4 * v ^ 2 - 4 * v + 1 := by ring
        _ = 4 * (-2 * v + 1) - 4 * v + 1 := by rw [hv2]
        _ = 3 * v := by linear_combination (-3 * v + 1) * h5
    have hμ1_val : μ 1 = 2 * v := by
      simp [μ, hw_val]; linear_combination v * h5
    have hμ2_val : μ 2 = -2 := by
      simp [μ, hw_val]; linear_combination -v * h5
    have hμ1_ne : μ 1 ^ 2 ≠ -1 := by
      rw [ne_eq, hsq_eq_neg1, hμ1_val]
      rintro (h | h)
      · exact hv_ne_1 (by linear_combination -2 * h + v * h5 - h5)
      · exact hv_ne_neg1 (by linear_combination -2 * h + v * h5 + h5)
    exact ⟨hB, hw_val, hμ1_val, hμ2_val, hμ1_ne, by rw [hμ2_val]; linear_combination h5⟩
  have hOneDim : (β : F25) ^ 4 - 2 * (β : F25) ^ 2 - 1 ≠ 0 → C.IsOneDimHull := by
    intro hne
    have hneA : v ^ 2 - 2 * v - 1 ≠ 0 := by
      rw [hv_eq]; intro h; exact hne (by linear_combination h)
    obtain ⟨_, _, _, _, hμ1_ne, hμ2_eq⟩ := hcaseB hneA
    refine Matrix.generatedBy_one_fromCols_isOneDimHull_of_eigenvector_basis P b
      (fun i ↦ μ i ^ 2) hb_li hb_gram ⟨2, hμ2_eq, fun i hi ↦ ?_⟩
    fin_cases i
    · exact absurd hi hμ0_ne
    · exact absurd hi hμ1_ne
    · rfl
    · exact absurd hi hμ3_ne
  have hLCD_iff : C.IsLCD ↔ (β : F25) ^ 4 - 2 * (β : F25) ^ 2 - 1 = 0 := by
    constructor
    · intro hLCD
      by_contra hne
      exact (hOneDim hne).not_isLCD hLCD
    · intro hpoly
      have hA : v ^ 2 - 2 * v - 1 = 0 := by rw [hv_eq]; linear_combination hpoly
      obtain ⟨_, _, hμ1_ne, hμ2_ne⟩ := hcaseA hA
      refine Matrix.generatedBy_one_fromCols_isLCD_of_eigenvector_basis P b
        (fun i ↦ μ i ^ 2) hb_li hb_gram fun i ↦ ?_
      fin_cases i <;> assumption
  have hdist : (C : Set (Fin 4 ⊕ Fin 4 → F25)).hammingMinDist = 4 := by
    have hd_ge : ∀ a : Fin 4 → F25, a ≠ 0 → 4 ≤ hammingNorm a + hammingNorm (a ᵥ* P) := by
      intro a ha0
      by_cases ha4 : 4 ≤ hammingNorm a
      · omega
      · have hker_norm : a ᵥ* P ≠ 0 := by
          intro h0
          have hspan : Submodule.span F25 (Set.range b) = ⊤ :=
            hb_li.span_eq_top_of_card_eq_finrank
              (by rw [Fintype.card_fin, Module.finrank_fin_fun])
          obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
            (hspan ▸ Submodule.mem_top : a ∈ Submodule.span F25 (Set.range b))
          rw [Finsupp.sum_fintype c (fun i a ↦ a • b i) (fun _ ↦ zero_smul _ _)] at ha0 h0 ha4
          have hsum_P : (∑ i : Fin 4, c i • b i) ᵥ* P =
              ∑ i : Fin 4, (c i * μ i) • b i := by
            rw [Matrix.sum_vecMul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.smul_vecMul, ← Matrix.mulVec_transpose, hP_symm, hb_mulVec, smul_smul]
          have hc_eq0 := Fintype.linearIndependent_iff.mp hb_li (fun i ↦ c i * μ i) (hsum_P ▸ h0)
          have hc0 : c 0 = 0 := (mul_eq_zero.mp (hc_eq0 0)).resolve_right (by
            rw [show μ 0 = v from rfl]; exact hv0)
          have hc3 : c 3 = 0 := (mul_eq_zero.mp (hc_eq0 3)).resolve_right (by
            rw [show μ 3 = v + 2 from rfl]
            intro h
            exact hw1 (by calc w = v ^ 4 := hv4.symm
              _ = 3 ^ 4 := by rw [show v = 3 by linear_combination h - h5]
              _ = 1 := by linear_combination 16 * h5))
          by_cases hA : v ^ 2 - 2 * v - 1 = 0
          · obtain ⟨hw_val, _, _, _⟩ := hcaseA hA
            have hc2 : c 2 = 0 := (mul_eq_zero.mp (hc_eq0 2)).resolve_right (by
              rw [show μ 2 = v - 2 * w - 2 from rfl, hw_val]
              exact fun h ↦ hv_ne_1 (by linear_combination -2 * h - (v + 1) * h5))
            have hc1_ne : c 1 ≠ 0 := fun hc1 ↦ ha0 (by simp [Fin.sum_univ_four, hc0, hc1, hc2, hc3])
            have ha_eq : (∑ i : Fin 4, c i • b i) = c 1 • b 1 := by
              simp [Fin.sum_univ_four, hc0, hc2, hc3]
            rw [ha_eq] at ha4
            have hnorm_b1 : hammingNorm (c 1 • b 1) = 4 := by
              have hflt :
                  (Finset.univ.filter fun j : Fin 4 ↦ (c 1 • b 1) j ≠ 0) = Finset.univ := by
                ext j; fin_cases j <;> simp [b, hc1_ne]
              rw [hammingNorm, hflt, Finset.card_univ, Fintype.card_fin]
            omega
          · obtain ⟨_, _, hμ1_val, hμ2_val, _, _⟩ := hcaseB hA
            have hc1 : c 1 = 0 := (mul_eq_zero.mp (hc_eq0 1)).resolve_right (by
              rw [hμ1_val]; exact mul_ne_zero h2_ne0 hv0)
            have hc2 : c 2 = 0 := (mul_eq_zero.mp (hc_eq0 2)).resolve_right (by
              rw [hμ2_val]; exact neg_ne_zero.mpr h2_ne0)
            exact ha0 (by simp [Fin.sum_univ_four, hc0, hc1, hc2, hc3])
        have haP_pos : 1 ≤ hammingNorm (a ᵥ* P) := hammingNorm_pos_iff.mpr hker_norm
        have ha_pos : 1 ≤ hammingNorm a := hammingNorm_pos_iff.mpr ha0
        rcases (by omega : hammingNorm a = 1 ∨ hammingNorm a = 2 ∨ hammingNorm a = 3) with
          ha1 | ha2 | ha3
        · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp ha1
          have hi₀_ne : a i₀ ≠ 0 := by
            have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin 4 ↦ a i ≠ 0) := by
              rw [hi₀]; exact Finset.mem_singleton_self i₀
            exact (Finset.mem_filter.mp hmem).2
          have hrow_all : ∀ j : Fin 4, (a ᵥ* P) j ≠ 0 := fun j ↦ by
            rw [Matrix.vecMul_apply, dotProduct,
              sum_eq_sum_filter_ne_zero a _ (fun i hi ↦ by rw [hi, zero_mul]),
              hi₀, Finset.sum_singleton]
            refine mul_ne_zero hi₀_ne ?_
            fin_cases i₀ <;> fin_cases j <;> simp [P, example47ParityMatrix]
          have hflt : (Finset.univ.filter fun j : Fin 4 ↦ (a ᵥ* P) j ≠ 0) = Finset.univ := by
            ext j; simp [hrow_all j]
          have haP4 : hammingNorm (a ᵥ* P) = 4 := by simp [hammingNorm, hflt]
          omega
        · obtain ⟨i₁, i₂, hi12, hi12_set⟩ := Finset.card_eq_two.mp ha2
          have hi₁_ne : a i₁ ≠ 0 := by
            have hmem : i₁ ∈ Finset.univ.filter (fun i : Fin 4 ↦ a i ≠ 0) := by
              rw [hi12_set]; exact Finset.mem_insert_self i₁ {i₂}
            exact (Finset.mem_filter.mp hmem).2
          have haP_eq : a ᵥ* P = a i₁ • P i₁ + a i₂ • P i₂ := by
            ext j
            rw [Matrix.vecMul_apply, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
              smul_eq_mul, smul_eq_mul,
              sum_eq_sum_filter_ne_zero a _ (fun i hi ↦ by rw [hi, zero_mul]),
              hi12_set, Finset.sum_pair hi12, Matrix.col_apply, Matrix.col_apply]
          have hd_v2_1 : v ^ 2 - 1 ≠ 0 := fun h ↦
            hw1 (by calc w = v ^ 4 := hv4.symm
              _ = (v ^ 2) ^ 2 := by ring
              _ = 1 := by rw [sub_eq_zero.mp h, one_pow])
          have hd_v2_w : v ^ 2 - w ≠ 0 := fun h ↦
            hd_v2_1 (by
              have hEq : v ^ 2 * (v ^ 2 - 1) = 0 := by linear_combination hv4 - h
              exact (mul_eq_zero.mp hEq).resolve_left (pow_ne_zero 2 hv0))
          have hd_v2_w2 : v ^ 2 - w ^ 2 ≠ 0 := by
            intro h
            have h' : v ^ 2 = w ^ 2 := sub_eq_zero.mp h
            by_cases hA : v ^ 2 - 2 * v - 1 = 0
            · obtain ⟨hw_val, _, _, _⟩ := hcaseA hA
              have h2v : v ^ 2 = (2 * v) ^ 2 := by rw [h', hw_val]
              have hv0' : v ^ 2 = 0 := by linear_combination 3 * h2v + 2 * v ^ 2 * h5
              exact pow_ne_zero 2 hv0 hv0'
            · obtain ⟨_, hw_val, _, _, _, _⟩ := hcaseB hA
              have h3v : v ^ 2 = (3 * v) ^ 2 := by rw [h', hw_val]
              have hv0' : v ^ 2 = 0 := by linear_combination 3 * h3v + 5 * v ^ 2 * h5
              exact pow_ne_zero 2 hv0 hv0'
          have hd_w2_1 : w ^ 2 - 1 ≠ 0 := fun h ↦
            hw1 (by calc w = w ^ 3 * w := by rw [hw3, one_mul]
              _ = (w ^ 2) ^ 2 := by ring
              _ = 1 := by rw [sub_eq_zero.mp h, one_pow])
          have hd_w_1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
          have hd_w_w2 : w - w ^ 2 ≠ 0 := fun h ↦ hw1 (by
            have h1 : w ^ 2 = w := (sub_eq_zero.mp h).symm
            calc w = w ^ 2 := h1.symm
              _ = w * w := sq w
              _ = w ^ 2 * w := by rw [h1]
              _ = w ^ 3 := by ring
              _ = 1 := hw3)
          have hP_mat : P = Matrix.of ![![v, w ^ 2, w, 1], ![w ^ 2, v, 1, w],
              ![w, 1, v, w ^ 2], ![1, w, w ^ 2, v]] := by
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [P, example47ParityMatrix, ← hv_eq, ← hw_eq, hw2_beta]
          have haP2 : 2 ≤ hammingNorm (a ᵥ* P) := haP_eq ▸
            example47_pair_norm_ge_two P v w hw3 hP_mat hd_v2_w hd_v2_w2 hd_v2_1 hd_w2_1
              hd_w_1 hd_w_w2 i₁ i₂ hi12 (a i₁) (a i₂) hi₁_ne
          omega
        · omega
    by_cases hA : v ^ 2 - 2 * v - 1 = 0
    · obtain ⟨_, hμ1_val, _, _⟩ := hcaseA hA
      have ha₀_ne : b 1 ≠ 0 := fun h ↦
        (one_ne_zero : (1 : F25) ≠ 0) (by simpa [b] using congrFun h 0)
      have ha₀_norm : hammingNorm (b 1) = 4 := by
        have hflt : (Finset.univ.filter fun i : Fin 4 ↦ b 1 i ≠ 0) = Finset.univ := by
          ext i; fin_cases i <;> simp [b]
        rw [hammingNorm, hflt, Finset.card_univ, Fintype.card_fin]
      have ha₀P0 : b 1 ᵥ* P = 0 := by
        rw [← Matrix.mulVec_transpose, hP_symm, hb_mulVec 1, hμ1_val, zero_smul]
      refine hammingMinDist_systematicCode_eq P hd_ge (b 1) ha₀_ne ?_
      rw [ha₀_norm, ha₀P0, hammingNorm_zero, add_zero]
    · obtain ⟨hB, hw_val, _, _, _, _⟩ := hcaseB hA
      let a₀ : Fin 4 → F25 := ![1, v + 3, 2 * v, 0]
      have ha₀_ne : a₀ ≠ 0 := fun h ↦
        (one_ne_zero : (1 : F25) ≠ 0) (by simpa [a₀] using congrFun h 0)
      have hv3_ne : v + 3 ≠ 0 := fun h ↦ hv_ne_pm2.1 (by linear_combination h - h5)
      have h2v_ne : 2 * v ≠ 0 := mul_ne_zero h2_ne0 hv0
      have ha₀_norm : hammingNorm a₀ = 3 := by
        have hflt : (Finset.univ.filter fun i : Fin 4 ↦ a₀ i ≠ 0) = {0, 1, 2} := by
          ext i; fin_cases i <;> simp [a₀, hv3_ne, h2v_ne]
        rw [hammingNorm, hflt]; decide
      have ha₀P_val : ∀ j : Fin 4, (a₀ ᵥ* P) j = if j = 3 then 3 * v + 3 else 0 := fun j ↦ by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · have h : (a₀ ᵥ* P) 0 = v + (v + 3) * w ^ 2 + 2 * v * w := by
            simp [P, example47ParityMatrix, a₀, Matrix.vecMul_apply, dotProduct,
              Fin.sum_univ_four, ← hv_eq, ← hw_eq, hw2_beta]
          rw [h, hw_val]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
          linear_combination (9 * v + 15) * hB + (-4 * v + 3) * h5
        · have h : (a₀ ᵥ* P) 1 = w ^ 2 + (v + 3) * v + 2 * v := by
            simp [P, example47ParityMatrix, a₀, Matrix.vecMul_apply, dotProduct,
              Fin.sum_univ_four, ← hv_eq, ← hw_eq, hw2_beta]
          rw [h, hw_val]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
          linear_combination (2 * v ^ 2 + v) * h5
        · have h : (a₀ ᵥ* P) 2 = w + (v + 3) + 2 * v * v := by
            simp [P, example47ParityMatrix, a₀, Matrix.vecMul_apply, dotProduct,
              Fin.sum_univ_four, ← hv_eq, ← hw_eq, hw2_beta]
          rw [h, hw_val]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
          linear_combination 2 * hB + h5
        · have h : (a₀ ᵥ* P) 3 = 1 + (v + 3) * w + 2 * v * w ^ 2 := by
            simp [P, example47ParityMatrix, a₀, Matrix.vecMul_apply, dotProduct,
              Fin.sum_univ_four, ← hv_eq, ← hw_eq, hw2_beta]
          rw [h, hw_val]; simp only [↓reduceIte]
          linear_combination (18 * v - 33) * hB + (18 * v - 7) * h5
      have ha₀P_norm : hammingNorm (a₀ ᵥ* P) ≤ 1 := by
        have hsub : (Finset.univ.filter fun j : Fin 4 ↦ (a₀ ᵥ* P) j ≠ 0) ⊆ {3} := by
          intro j hj
          have hj' : (a₀ ᵥ* P) j ≠ 0 := (Finset.mem_filter.mp hj).2
          rw [ha₀P_val j] at hj'
          by_cases hj3 : j = 3
          · simp [hj3]
          · simp [hj3] at hj'
        exact (Finset.card_le_card hsub).trans (by decide)
      exact hammingMinDist_systematicCode_eq P hd_ge a₀ ha₀_ne (by omega)
  exact ⟨hdist, hLCD_iff, hOneDim⟩

/-!
### Almost MDS Parameters, LCD Characterization, Witnesses, and Counterexample
-/

/-- For `r = 2, m = 2, N = 3, p = 5, q = 25` and `v = β ^ 2`, for every primitive element `β` of
`GaloisField 5 2`, both `C` and `C.euclideanDual` are `[8, 4, 4]_{25}` Almost MDS codes, and `C`
is LCD if and only if `(β : GaloisField 5 2) ^ 4 - 2 * (β : GaloisField 5 2) ^ 2 - 1 = 0`. -/
theorem example_4_7_almostMDS
    (α : (GaloisField 2 2)ˣ) (hα : IsPrimitiveRoot α (4 - 1))
    (β : (GaloisField 5 2)ˣ) (hβ : IsPrimitiveRoot β (25 - 1)) :
    let F25 := GaloisField 5 2
    let φ := mulHomOfPrimRoots hα hβ (card_units_sub_one card_galoisField_two_two)
      (card_units_sub_one card_galoisField_five_two) (by decide : 3 ∣ 4 - 1)
      (by decide : 3 ∣ 25 - 1)
    let C := systematicCode φ ((β ^ 2 : F25ˣ) : F25)
    Module.finrank F25 C = 4 ∧
      (C : Set (GaloisField 2 2 ⊕ GaloisField 2 2 → F25)).hammingMinDist = 4 ∧
      C.IsAlmostMDS ∧
      Module.finrank F25 C.euclideanDual = 4 ∧
      (C.euclideanDual : Set (GaloisField 2 2 ⊕ GaloisField 2 2 → F25)).hammingMinDist = 4 ∧
      C.euclideanDual.IsAlmostMDS ∧
      (C.IsLCD ↔ (β : F25) ^ 4 - 2 * (β : F25) ^ 2 - 1 = 0) := by
  intro F25 φ C
  let P := example47ParityMatrix β
  let C' := (Matrix.fromCols (1 : Matrix (Fin 4) (Fin 4) F25) P).generatedBy
  have hperm : TauCeti.IsPermutationEquivalent C C' := by
    dsimp only [C', P]
    rw [← example_4_7_matrix α hα β hβ]
    exact systematicCode_perm_submatrix φ ((β ^ 2 : F25ˣ) : F25) (example47Equiv α hα)
  have hdim : Module.finrank F25 C = 4 := by
    have hcard4 : Fintype.card (GaloisField 2 2) = 2 ^ 2 := card_galoisField_two_two
    simpa using finrank_systematicCode_of_card_eq hcard4 φ ((β ^ 2 : F25ˣ) : F25)
  obtain ⟨hdist', hLCD', _⟩ := example47_spectral_and_dist β hβ
  have hdist : (C : Set (GaloisField 2 2 ⊕ GaloisField 2 2 → F25)).hammingMinDist = 4 :=
    hperm.hammingMinDist_eq.trans hdist'
  have hne : C ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
  have hamds : C.IsAlmostMDS := by
    rw [Submodule.isAlmostMDS_iff_of_ne_bot hne, hdim, hdist, Fintype.card_sum,
      card_galoisField_two_two]
  have hP_symm : Pᵀ = P := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, example47ParityMatrix]
  have hdual_mono : TauCeti.IsMonomialEquivalent C C.euclideanDual :=
    hperm.isMonomialEquivalent.trans
      ((isMonomialEquivalent_euclideanDual_of_transpose_eq P hP_symm).trans
        hperm.symm.isMonomialEquivalent.euclideanDual)
  have hLCD_iff : C.IsLCD ↔ (β : F25) ^ 4 - 2 * (β : F25) ^ 2 - 1 = 0 :=
    (isLCD_iff_of_isPermutationEquivalent hperm).trans hLCD'
  exact ⟨hdim, hdist, hamds, hdual_mono.finrank_eq.symm.trans hdim,
    hdual_mono.hammingMinDist_eq.symm.trans hdist, hdual_mono.isAlmostMDS_iff.mp hamds, hLCD_iff⟩

/-- Sharp LCD statement for the Construction B code over `GaloisField 5 2`: when the primitive
element `β` satisfies `(β : GaloisField 5 2) ^ 4 - 2 * (β : GaloisField 5 2) ^ 2 - 1 = 0`,
taking `v = β ^ 2` yields an `[8, 4, 4]_{25}` Almost MDS LCD code `C` whose Euclidean dual is
also an `[8, 4, 4]_{25}` Almost MDS LCD code. -/
theorem example_4_7
    (α : (GaloisField 2 2)ˣ) (hα : IsPrimitiveRoot α (4 - 1))
    (β : (GaloisField 5 2)ˣ) (hβ : IsPrimitiveRoot β (25 - 1))
    (hβ_poly : (β : GaloisField 5 2) ^ 4 - 2 * (β : GaloisField 5 2) ^ 2 - 1 = 0) :
    let φ := mulHomOfPrimRoots hα hβ (card_units_sub_one card_galoisField_two_two)
      (card_units_sub_one card_galoisField_five_two) (by decide : 3 ∣ 4 - 1)
      (by decide : 3 ∣ 25 - 1)
    let C := systematicCode φ ((β ^ 2 : (GaloisField 5 2)ˣ) : GaloisField 5 2)
    C.IsLCD ∧ Module.finrank (GaloisField 5 2) C = 4 ∧
      (C : Set (GaloisField 2 2 ⊕ GaloisField 2 2 → GaloisField 5 2)).hammingMinDist = 4 ∧
      C.IsAlmostMDS ∧ C.euclideanDual.IsLCD ∧
      Module.finrank (GaloisField 5 2) C.euclideanDual = 4 ∧
      (C.euclideanDual : Set (GaloisField 2 2 ⊕ GaloisField 2 2 → GaloisField 5 2)).hammingMinDist =
        4 ∧
      C.euclideanDual.IsAlmostMDS := by
  intro φ C
  obtain ⟨hdim, hdist, hamds, hdual_dim, hdual_dist, hdual_amds, hLCD_iff⟩ :=
    example_4_7_almostMDS α hα β hβ
  have hLCD : C.IsLCD := hLCD_iff.mpr hβ_poly
  exact ⟨hLCD, hdim, hdist, hamds, Submodule.isLCD_euclideanDual_iff.mpr hLCD,
    hdual_dim, hdual_dist, hdual_amds⟩

/-- Conway polynomial specialization of `example_4_7`: when `β` is a root of the Conway primitive
polynomial `X ^ 2 + 4 * X + 2` over `ZMod 5`, taking `v = β ^ 2` yields an `[8, 4, 4]_{25}`
Almost MDS LCD code and dual. -/
theorem example_4_7_of_conway
    (α : (GaloisField 2 2)ˣ) (hα : IsPrimitiveRoot α (4 - 1))
    (β : (GaloisField 5 2)ˣ) (hβ : IsPrimitiveRoot β (25 - 1))
    (hconway : (β : GaloisField 5 2) ^ 2 + 4 * (β : GaloisField 5 2) + 2 = 0) :
    let φ := mulHomOfPrimRoots hα hβ (card_units_sub_one card_galoisField_two_two)
      (card_units_sub_one card_galoisField_five_two) (by decide : 3 ∣ 4 - 1)
      (by decide : 3 ∣ 25 - 1)
    let C := systematicCode φ ((β ^ 2 : (GaloisField 5 2)ˣ) : GaloisField 5 2)
    C.IsLCD ∧ Module.finrank (GaloisField 5 2) C = 4 ∧
      (C : Set (GaloisField 2 2 ⊕ GaloisField 2 2 → GaloisField 5 2)).hammingMinDist = 4 ∧
      C.IsAlmostMDS ∧ C.euclideanDual.IsLCD ∧
      Module.finrank (GaloisField 5 2) C.euclideanDual = 4 ∧
      (C.euclideanDual : Set (GaloisField 2 2 ⊕ GaloisField 2 2 → GaloisField 5 2)).hammingMinDist =
        4 ∧
      C.euclideanDual.IsAlmostMDS := by
  have h5 : (5 : GaloisField 5 2) = 0 := CharP.cast_eq_zero (GaloisField 5 2) 5
  have hpoly : (β : GaloisField 5 2) ^ 4 - 2 * (β : GaloisField 5 2) ^ 2 - 1 = 0 := by
    linear_combination ((β : GaloisField 5 2) ^ 2 - 4 * (β : GaloisField 5 2) + 12) * hconway -
      (8 * (β : GaloisField 5 2) + 5) * h5
  exact example_4_7 α hα β hβ hpoly

private lemma exists_conway_primRoot_galoisField_five_two :
    ∃ β : (GaloisField 5 2)ˣ, IsPrimitiveRoot β (25 - 1) ∧
      (β : GaloisField 5 2) ^ 2 + 4 * (β : GaloisField 5 2) + 2 = 0 := by
  let F25 := GaloisField 5 2
  let _ : Fintype F25 := Fintype.ofFinite F25
  let _ : DecidableEq F25 := Classical.decEq F25
  have h5 : (5 : F25) = 0 := CharP.cast_eq_zero F25 5
  obtain ⟨γ, hγ_gen⟩ := IsCyclic.exists_generator (α := F25ˣ)
  have hcard_units : Fintype.card F25ˣ = 24 := by
    rw [Fintype.card_units]
    change Fintype.card (GaloisField 5 2) - 1 = 24
    rw [card_galoisField_five_two]
  have hγ : IsPrimitiveRoot γ (25 - 1) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rw [show 25 - 1 = Fintype.card F25ˣ from hcard_units.symm]
      exact pow_card_eq_one
    · rw [← orderOf_dvd_iff_pow_eq_one, orderOf_eq_card_of_forall_mem_zpowers hγ_gen,
        Nat.card_eq_fintype_card, hcard_units] at hl
      exact hl
  have hγ12 : (γ : F25) ^ 12 = -1 := by
    have h24 : (γ : F25) ^ 24 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hγ.pow_eq_one, Units.val_one]
    have hne1 : (γ : F25) ^ 12 ≠ 1 := fun h ↦
      hγ.pow_ne_one_of_pos_of_lt (by decide : 12 ≠ 0) (by decide : 12 < 25 - 1) (Units.ext h)
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp (by linear_combination h24 :
        ((γ : F25) ^ 12 - 1) * ((γ : F25) ^ 12 + 1) = 0)).resolve_left (sub_ne_zero.mpr hne1))
  have hγ6_cases : (γ : F25) ^ 6 = 2 ∨ (γ : F25) ^ 6 = 3 := by
    have hprod : ((γ : F25) ^ 6 - 2) * ((γ : F25) ^ 6 - 3) = 0 := by
      linear_combination hγ12 - ((γ : F25) ^ 6 - 1) * h5
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  obtain ⟨β₁, hβ₁, hb₁_six⟩ :
      ∃ β₁ : F25ˣ, IsPrimitiveRoot β₁ (25 - 1) ∧ (β₁ : F25) ^ 6 = 2 := by
    rcases hγ6_cases with h2 | h3
    · exact ⟨γ, hγ, h2⟩
    · refine ⟨γ ^ 7, hγ.pow_of_coprime 7 (by decide), ?_⟩
      simp only [Units.val_pow_eq_pow_val]
      calc ((γ : F25) ^ 7) ^ 6 = ((γ : F25) ^ 6) ^ 7 := by ring
        _ = 3 ^ 7 := by rw [h3]
        _ = 2 := by linear_combination 437 * h5
  let b₁ : F25 := β₁
  have hb₁_ne2 : b₁ ^ 2 + 2 ≠ 0 := by
    intro h0
    have hb2 : b₁ ^ 2 = -2 := eq_neg_of_add_eq_zero_left h0
    have hb8 : b₁ ^ 8 = 1 := by
      calc b₁ ^ 8 = (b₁ ^ 2) ^ 4 := by ring
        _ = (-2) ^ 4 := by rw [hb2]
        _ = 1 := by linear_combination 3 * h5
    exact hβ₁.pow_ne_one_of_pos_of_lt (by decide : 8 ≠ 0) (by decide : 8 < 25 - 1)
      (Units.ext (by simpa [b₁] using hb8))
  have hfac : (b₁ ^ 2 + 2) * ((b₁ ^ 2 + 4 * b₁ + 2) * (b₁ ^ 2 + b₁ + 2)) = 0 := by
    linear_combination hb₁_six +
      (b₁ ^ 5 + 2 * b₁ ^ 4 + 4 * b₁ ^ 3 + 4 * b₁ ^ 2 + 4 * b₁ + 2) * h5
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hb₁_ne2) with hpos | hneg
  · exact ⟨β₁, hβ₁, hpos⟩
  · refine ⟨-β₁, ?_, ?_⟩
    · rw [IsPrimitiveRoot.iff_def]
      have h24_val : (β₁ : F25) ^ 24 = 1 := by
        rw [← Units.val_pow_eq_pow_val, hβ₁.pow_eq_one, Units.val_one]
      have hneg24 : (-β₁) ^ 24 = 1 := by
        apply Units.ext
        simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
        calc (-(β₁ : F25)) ^ 24 = (β₁ : F25) ^ 24 := by ring
          _ = 1 := h24_val
      refine ⟨hneg24, fun l hl ↦ ?_⟩
      have h2l : β₁ ^ (2 * l) = 1 := by
        apply Units.ext
        have hl_val : (-(β₁ : F25)) ^ l = 1 := by
          simpa [Units.val_pow_eq_pow_val] using congrArg (fun u : F25ˣ ↦ (u : F25)) hl
        simp only [Units.val_pow_eq_pow_val, Units.val_one]
        calc (β₁ : F25) ^ (2 * l) = ((β₁ : F25) ^ 2) ^ l := by rw [pow_mul]
          _ = ((-(β₁ : F25)) ^ 2) ^ l := by rw [neg_sq]
          _ = ((-(β₁ : F25)) ^ l) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
          _ = 1 ^ 2 := by rw [hl_val]
          _ = 1 := one_pow 2
      have hdvd24 : 24 ∣ 2 * l := hβ₁.dvd_of_pow_eq_one (2 * l) h2l
      have hdvd12 : 12 ∣ l := by omega
      obtain ⟨k, rfl⟩ := hdvd12
      have h12_ne : (-β₁) ^ 12 ≠ 1 := by
        intro h12
        have hval : (β₁ : F25) ^ 12 = 1 := by
          have h12_val : (-(β₁ : F25)) ^ 12 = 1 := by
            simpa [Units.val_pow_eq_pow_val] using congrArg (fun u : F25ˣ ↦ (u : F25)) h12
          calc (β₁ : F25) ^ 12 = (-(β₁ : F25)) ^ 12 := by ring
            _ = 1 := h12_val
        have h6sq : b₁ ^ 12 = 4 := by
          calc b₁ ^ 12 = (b₁ ^ 6) ^ 2 := by ring
            _ = 2 ^ 2 := by rw [hb₁_six]
            _ = 4 := by norm_num
        change b₁ ^ 12 = 1 at hval
        rw [h6sq] at hval
        have h10 : (1 : F25) = 0 := by
          calc (1 : F25) = 2 * 4 - (2 + 5) := by norm_num
            _ = 2 * 1 - (2 + 0) := by rw [hval, h5]
            _ = 0 := by ring
        exact one_ne_zero h10
      have hk_even : Even k := by
        by_contra hk_odd
        obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hk_odd
        have hpow : (-β₁) ^ (12 * (2 * m + 1)) = (-β₁) ^ 12 := by
          apply Units.ext
          simp only [Units.val_pow_eq_pow_val, Units.val_neg]
          calc (-(β₁ : F25)) ^ (12 * (2 * m + 1))
              = (-(β₁ : F25)) ^ (24 * m + 12) := by ring_nf
            _ = (-(β₁ : F25)) ^ (24 * m) * (-(β₁ : F25)) ^ 12 := by rw [pow_add]
            _ = (((-(β₁ : F25)) ^ 2) ^ 12) ^ m * (-(β₁ : F25)) ^ 12 := by
                rw [show 24 * m = 2 * 12 * m by ring, pow_mul, pow_mul]
            _ = (((β₁ : F25) ^ 2) ^ 12) ^ m * (-(β₁ : F25)) ^ 12 := by rw [neg_sq]
            _ = ((β₁ : F25) ^ 24) ^ m * (-(β₁ : F25)) ^ 12 := by
                rw [show ((β₁ : F25) ^ 2) ^ 12 = (β₁ : F25) ^ 24 by ring]
            _ = 1 ^ m * (-(β₁ : F25)) ^ 12 := by rw [h24_val]
            _ = (-(β₁ : F25)) ^ 12 := by rw [one_pow, one_mul]
        rw [hpow] at hl
        exact h12_ne hl
      obtain ⟨m, rfl⟩ := hk_even
      exact ⟨m, by ring⟩
    · simp only [Units.val_neg]
      linear_combination hneg - (β₁ : F25) * h5

/-- Existence of primitive roots witnessing `example_4_7` and `example_4_7_of_conway`. -/
theorem exists_example_4_7 :
    ∃ (α : (GaloisField 2 2)ˣ) (β : (GaloisField 5 2)ˣ),
      IsPrimitiveRoot α (4 - 1) ∧ IsPrimitiveRoot β (25 - 1) ∧
      (β : GaloisField 5 2) ^ 2 + 4 * (β : GaloisField 5 2) + 2 = 0 := by
  obtain ⟨α, hα⟩ := exists_primRoot_galoisField_two_two
  obtain ⟨β25, hβ25, hconway⟩ := exists_conway_primRoot_galoisField_five_two
  exact ⟨α, β25, hα, hβ25, hconway⟩

/-- Counterexample showing that the LCD conclusion depends on the choice of primitive element `β`
of `GaloisField 5 2`: for a primitive root of `X ^ 2 + 2 * X + 3` over `ZMod 5`, taking
`v = β ^ 2` yields an `[8, 4, 4]_{25}` code that is not LCD and instead has a one-dimensional
Euclidean hull. -/
theorem example_4_7_counterexample :
    ∃ (α : (GaloisField 2 2)ˣ) (β : (GaloisField 5 2)ˣ),
      ∃ (hα : IsPrimitiveRoot α (4 - 1)) (hβ : IsPrimitiveRoot β (25 - 1)),
        (β : GaloisField 5 2) ^ 2 + 2 * (β : GaloisField 5 2) + 3 = 0 ∧
        ¬ (systematicCode
            (mulHomOfPrimRoots hα hβ (card_units_sub_one card_galoisField_two_two)
              (card_units_sub_one card_galoisField_five_two) (by decide : 3 ∣ 4 - 1)
              (by decide : 3 ∣ 25 - 1))
            ((β ^ 2 : (GaloisField 5 2)ˣ) : GaloisField 5 2)).IsLCD ∧
        (systematicCode
            (mulHomOfPrimRoots hα hβ (card_units_sub_one card_galoisField_two_two)
              (card_units_sub_one card_galoisField_five_two) (by decide : 3 ∣ 4 - 1)
              (by decide : 3 ∣ 25 - 1))
            ((β ^ 2 : (GaloisField 5 2)ˣ) : GaloisField 5 2)).IsOneDimHull := by
  obtain ⟨α, β₁, hα, hβ₁, hconway⟩ := exists_example_4_7
  let F25 := GaloisField 5 2
  let β : F25ˣ := β₁ ^ 23
  have hβ : IsPrimitiveRoot β (25 - 1) := hβ₁.pow_of_coprime 23 (by decide)
  have h5 : (5 : F25) = 0 := CharP.cast_eq_zero F25 5
  let b₁ : F25 := β₁
  have hb₁ : b₁ ^ 2 + 4 * b₁ + 2 = 0 := hconway
  have hb₁_ne : b₁ ≠ 0 := β₁.ne_zero
  have hb2 : b₁ ^ 2 = b₁ + 3 := by linear_combination hb₁ - (b₁ + 1) * h5
  have hb4 : b₁ ^ 4 = 2 * b₁ + 2 := by
    calc b₁ ^ 4 = (b₁ ^ 2) ^ 2 := by ring
      _ = (b₁ + 3) ^ 2 := by rw [hb2]
      _ = b₁ ^ 2 + 6 * b₁ + 9 := by ring
      _ = (b₁ + 3) + 6 * b₁ + 9 := by rw [hb2]
      _ = 2 * b₁ + 2 := by linear_combination (b₁ + 2) * h5
  have hb6 : b₁ ^ 6 = 2 := by
    calc b₁ ^ 6 = b₁ ^ 2 * b₁ ^ 4 := by ring
      _ = (b₁ + 3) * (2 * b₁ + 2) := by rw [hb2, hb4]
      _ = 2 * b₁ ^ 2 + 8 * b₁ + 6 := by ring
      _ = 2 * (b₁ + 3) + 8 * b₁ + 6 := by rw [hb2]
      _ = 2 := by linear_combination 2 * (b₁ + 1) * h5
  have hb12 : b₁ ^ 12 = -1 := by
    calc b₁ ^ 12 = (b₁ ^ 6) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [hb6]
      _ = -1 := by linear_combination h5
  have hb11 : b₁ ^ 11 = 3 * b₁ + 2 := by
    apply mul_left_cancel₀ hb₁_ne
    calc b₁ * b₁ ^ 11 = b₁ ^ 12 := by ring
      _ = -1 := hb12
      _ = 3 * (b₁ + 3) + 2 * b₁ - (b₁ + 2) * 5 := by ring
      _ = 3 * b₁ ^ 2 + 2 * b₁ - (b₁ + 2) * 5 := by rw [hb2]
      _ = b₁ * (3 * b₁ + 2) := by linear_combination -(b₁ + 2) * h5
  have hb23 : b₁ ^ 23 = 2 * b₁ + 3 := by
    calc b₁ ^ 23 = b₁ ^ 12 * b₁ ^ 11 := by ring
      _ = (-1) * (3 * b₁ + 2) := by rw [hb12, hb11]
      _ = 2 * b₁ + 3 := by linear_combination -(b₁ + 1) * h5
  have hmin : (β : F25) ^ 2 + 2 * (β : F25) + 3 = 0 := by
    have hval : (β : F25) = 2 * b₁ + 3 := by
      simpa [β, b₁, ← Units.val_pow_eq_pow_val] using hb23
    rw [hval]
    linear_combination 4 * hb₁ + 2 * h5
  have hpoly_ne : (β : F25) ^ 4 - 2 * (β : F25) ^ 2 - 1 ≠ 0 := by
    intro hzero
    let b : F25 := β
    have hb_sq : b ^ 2 = 3 * b + 2 := by
      change (β : F25) ^ 2 + 2 * (β : F25) + 3 = 0 at hmin
      linear_combination hmin - (b + 1) * h5
    have hb_four : b ^ 4 = 4 * b + 2 := by
      calc b ^ 4 = (b ^ 2) ^ 2 := by ring
        _ = (3 * b + 2) ^ 2 := by rw [hb_sq]
        _ = 9 * b ^ 2 + 12 * b + 4 := by ring
        _ = 9 * (3 * b + 2) + 12 * b + 4 := by rw [hb_sq]
        _ = 4 * b + 2 := by linear_combination (7 * b + 4) * h5
    have h3b2 : 3 * b + 2 = 0 := by
      change b ^ 4 - 2 * b ^ 2 - 1 = 0 at hzero
      rw [hb_four, hb_sq] at hzero
      linear_combination hzero + (b + 1) * h5
    have hb_eq1 : b = 1 := by
      linear_combination 2 * h3b2 - (b + 1) * h5
    exact hβ.ne_one (by decide) (Units.ext hb_eq1)
  let φ := mulHomOfPrimRoots hα hβ (card_units_sub_one card_galoisField_two_two)
    (card_units_sub_one card_galoisField_five_two) (by decide : 3 ∣ 4 - 1) (by decide : 3 ∣ 25 - 1)
  let C := systematicCode φ ((β ^ 2 : F25ˣ) : F25)
  obtain ⟨_, _, _, _, _, _, hLCD_iff⟩ := example_4_7_almostMDS α hα β hβ
  have hnotLCD : ¬ C.IsLCD := fun h ↦ hpoly_ne (hLCD_iff.mp h)
  obtain ⟨_, _, hOneDim'⟩ := example47_spectral_and_dist β hβ
  have hperm : TauCeti.IsPermutationEquivalent C
      (Matrix.fromCols (1 : Matrix (Fin 4) (Fin 4) F25)
        (example47ParityMatrix β)).generatedBy := by
    rw [← example_4_7_matrix α hα β hβ]
    exact systematicCode_perm_submatrix φ ((β ^ 2 : F25ˣ) : F25) (example47Equiv α hα)
  obtain ⟨e, he⟩ := TauCeti.isPermutationEquivalent_iff.mp hperm
  have hOneDim : C.IsOneDimHull := by
    have h1 := hOneDim' hpoly_ne
    rw [show (Matrix.fromCols (1 : Matrix (Fin 4) (Fin 4) F25)
      (example47ParityMatrix β)).generatedBy = TauCeti.reindex C e.symm by
      rw [TauCeti.reindex_def]; exact he.symm] at h1
    exact (Submodule.isOneDimHull_reindex_iff C e.symm).mp h1
  exact ⟨α, β, hα, hβ, hmin, hnotLCD, hOneDim⟩

end Papers.arxiv_2103_10874

end
