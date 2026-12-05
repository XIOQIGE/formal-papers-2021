module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, "Bressoud's identities
   for even moduli. New companions and related positivity results", arXiv:2111.13994,
   https://arxiv.org/abs/2111.13994, DOI: https://doi.org/10.1016/j.disc.2022.113104. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.BressoudPositivity
public import Papers.arxiv_2111_13994.Defs
public import Papers.arxiv_2111_13994.FodaQuanoBressoud
public import Papers.arxiv_2111_13994.Transformations

/-!
# Foda–Quano Identities at $v = 2$, Variant Polynomials, and `Theorem 3.1`

This module formalizes Section 3 (`lines 402–540`, equations `\eqref{2.1}`–`\eqref{2.25}` and
`Theorem 3.1` `\label{T2.1}`) of Alexander Berkovich, *Bressoud's identities for even moduli. New
companions and related positivity results*, `arXiv:2111.13994`
(`main.tex`) under standard Lean axioms.

## Main declarations

- **Section 3 polynomial families**: `variantFtilde` (`\eqref{2.2}`), `variantA` (`\eqref{2.9}`),
  `variantB` (`\eqref{2.10}`), `variantX` (`\eqref{2.16}`), `variantY` (`\eqref{2.17}`),
  `variantZ` (`\eqref{2.20}`), and `variantC` (`\eqref{2.22}`), with `_def`, `@[simp]` values at
  $L = 0$, finite-support theorems, and `map_*` ring-homomorphism lemmas.
- **$v = 2$ Foda–Quano specializations and Cauchy evaluations (`\eqref{2.1}`–`\eqref{2.7}`,
  `\eqref{2.11}`)**: `sum_pow_sq_add_qBinom_sq_eq_variantFtilde`, `variantFtilde_eq_qPochhammer`,
  `sum_pow_sq_qBinom_sq_eq_finsum`, `qPochhammer_neg_q_sq_eq_finsum_even`,
  `qPochhammer_neg_q_sq_eq_finsum_odd`, `finsum_pow_two_sq_add_two_qBinomZ_decomp`,
  `finsum_pow_two_sq_add_two_qBinomZ_odd_eq_zero`, and `finsum_pow_two_sq_add_two_qBinomZ_eq`.
- **Linear system, closed forms, and positivity for $A(L), B(L)$ (`\eqref{2.8}`–`\eqref{2.14}`)**:
  `variantAB_rel_2_8`, `variantAB_rel_2_8_field`, `variantAB_rel_2_12`, `variantA_eq_of_pos`,
  `variantA_eq_qPochhammerZ`, `variantB_eq_of_pos`, `variantB_eq_qPochhammer_inv`, and
  `hasNonnegCoeffs_variantB`.
- **Linear system, `\eqref{2.15}` disproof and repair, closed forms, and positivity for
  $X(L), Y(L), Z(L)$ (`\eqref{2.15}`–`\eqref{2.21}`)**: `variantXY_rel_left`,
  `not_variantXY_printed_2_15`, `variantXY_rel_right`, `variantX_eq_of_pos`,
  `two_mul_variantX_eq`, `variantX_eq_div_two`, `variantX_eq_qPochhammerZ`,
  `hasNonnegCoeffs_variantX`, `variantY_eq_of_pos`, `variantY_eq_qPochhammerZ`,
  `variantZ_eq_add`, `two_mul_variantZ_eq`, and `variantZ_eq_div_two`.
- **Prodinger's recurrence and `Theorem 3.1` (`\label{T2.1}`, `\eqref{2.22}`–`\eqref{2.25}`)**:
  `prodinger_recurrence_2_24`, `variantC_decomp_2_25`, `two_mul_variantC_succ_eq`,
  `variantC_eq_of_two_le`, and `theorem3_1_variantC_eq`.

## Source correspondence

- `\eqref{2.1}`–`\eqref{2.7}`, `\eqref{2.11}` (`lines 406–442`, `458–461`):
  `variantFtilde`, `sum_pow_sq_add_qBinom_sq_eq_variantFtilde`, `variantFtilde_eq_qPochhammer`,
  `sum_pow_sq_qBinom_sq_eq_finsum`, `qPochhammer_neg_q_sq_eq_finsum_even`,
  `qPochhammer_neg_q_sq_eq_finsum_odd`, `finsum_pow_two_sq_add_two_qBinomZ_decomp`,
  `finsum_pow_two_sq_add_two_qBinomZ_odd_eq_zero`, `finsum_pow_two_sq_add_two_qBinomZ_eq`.
- `\eqref{2.8}`–`\eqref{2.14}` (`lines 443–475`): `variantA`, `variantB`, `variantAB_rel_2_8`,
  `variantAB_rel_2_8_field`, `variantAB_rel_2_12`, `variantA_eq_of_pos`,
  `variantA_eq_qPochhammerZ`, `variantB_eq_of_pos`, `variantB_eq_qPochhammer_inv`,
  `hasNonnegCoeffs_variantB`.
- `\eqref{2.15}`–`\eqref{2.21}` (`lines 476–511`): `variantX`, `variantY`, `variantZ`,
  `variantXY_rel_left`, `not_variantXY_printed_2_15`, `variantXY_rel_right`, `variantX_eq_of_pos`,
  `two_mul_variantX_eq`, `variantX_eq_div_two`, `variantX_eq_qPochhammerZ`,
  `hasNonnegCoeffs_variantX`, `variantY_eq_of_pos`, `variantY_eq_qPochhammerZ`, `variantZ_eq_add`,
  `two_mul_variantZ_eq`, `variantZ_eq_div_two`.
- `\eqref{2.22}`–`\eqref{2.25}` and `Theorem 3.1` (`\label{T2.1}`, `lines 512–540`): `variantC`,
  `prodinger_recurrence_2_24`, `variantC_decomp_2_25`, `two_mul_variantC_succ_eq`,
  `variantC_eq_of_two_le`, `theorem3_1_variantC_eq`.

## Formalization Notes

- In `\eqref{2.15}` (`line 478` of `arXiv:2111.13994`), the middle expression is printed as
  $X(L) - q^2 Y(L)$ rather than $X(L) - q^L Y(L)$: at $L = 1$ in $\mathbb{Z}[X]$,
  $X(1) = 1 + X$ and $Y(1) = 1 - X$, so $X(1) - X^2 Y(1) = 1 + X - X^2 + X^3 \ne 1 + X^2 =
  (-X^2; X^2)_1$. `not_variantXY_printed_2_15` proves this counterexample at $L = 1$, and
  `variantXY_rel_right` proves the repaired identity $X(L) - q^L Y(L) = (-q^2; q^2)_L$.
-/

public section

namespace Papers.arxiv_2111_13994

open QAnalogue
open scoped Polynomial

/-! ### Part 1: Section 3 polynomial families and basic `finsum` API -/

section VariantDefs

private lemma quad_add_one_nonneg (j : ℤ) : 0 ≤ 2 * j * j + j := by
  rcases le_or_gt 0 j with hj | hj <;> nlinarith

private lemma quad_sub_one_nonneg (j : ℤ) : 0 ≤ 2 * j * j - j := by
  rcases le_or_gt j 0 with hj | hj <;> nlinarith

private lemma quad_add_two_nonneg (j : ℤ) : 0 ≤ 2 * j * j + 2 * j := by
  rcases le_or_gt 0 j with hj | hj <;> nlinarith

private lemma quad_sub_two_nonneg (j : ℤ) : 0 ≤ 2 * j * j - 2 * j := by
  rcases le_or_gt j 0 with hj | hj <;> nlinarith

private lemma neg_one_pow_succ_natAbs {A : Type*} [Ring A] (j : ℤ) :
    (-1 : A) ^ (j + 1).natAbs = -((-1 : A) ^ j.natAbs) := by
  rcases le_or_gt 0 j with hj | hj
  · rw [show (j + 1).natAbs = j.natAbs + 1 by omega, pow_succ, mul_neg_one]
  · rw [show j.natAbs = (j + 1).natAbs + 1 by omega, pow_succ, mul_neg_one, neg_neg]

private lemma neg_one_pow_neg_sub_one_natAbs' {A : Type*} [Ring A] (j : ℤ) :
    (-1 : A) ^ (-j - 1).natAbs = -((-1 : A) ^ j.natAbs) := by
  rcases le_or_gt 0 j with hj | hj
  · rw [show (-j - 1).natAbs = j.natAbs + 1 by omega, pow_succ, mul_neg_one]
  · rw [show j.natAbs = (-j - 1).natAbs + 1 by omega, pow_succ, mul_neg_one, neg_neg]

private lemma support_qBinomZ_subset_Icc {A : Type*} [Semiring A] (q : A) (α : ℤ → A)
    (u : ℤ) (v : ℤ → ℤ) (a b : ℤ)
    (hv : ∀ j : ℤ, j ∉ Finset.Icc a b → v j < 0 ∨ u < v j) :
    Function.support (fun j : ℤ ↦ α j * qBinomZ q u (v j)) ⊆ (Finset.Icc a b : Set ℤ) := by
  intro j hj
  rw [Function.mem_support] at hj
  by_contra hnot
  rcases hv j (by simpa using hnot) with hv0 | huv
  · exact hj (by rw [qBinomZ_of_neg_right q u hv0, mul_zero])
  · exact hj (by rw [qBinomZ_of_lt q huv, mul_zero])

private lemma finsum_linear_comb {A : Type*} [CommRing A] (c₁ c₂ : A) (f₁ f₂ : ℤ → A)
    (hf₁ : (Function.support f₁).Finite) (hf₂ : (Function.support f₂).Finite) :
    (∑ᶠ j : ℤ, (c₁ * f₁ j + c₂ * f₂ j)) = c₁ * (∑ᶠ j : ℤ, f₁ j) + c₂ * (∑ᶠ j : ℤ, f₂ j) := by
  classical
  let s : Finset ℤ := hf₁.toFinset ∪ hf₂.toFinset
  have hs1 : Function.support f₁ ⊆ (s : Set ℤ) := fun j hj ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (hf₁.mem_toFinset.mpr hj))
  have hs2 : Function.support f₂ ⊆ (s : Set ℤ) := fun j hj ↦
    Finset.mem_coe.mpr (Finset.mem_union_right _ (hf₂.mem_toFinset.mpr hj))
  have hs12 : Function.support (fun j ↦ c₁ * f₁ j + c₂ * f₂ j) ⊆ (s : Set ℤ) := by
    intro j hj
    rw [Function.mem_support] at hj
    by_contra hnot
    have h1 : f₁ j = 0 := Function.notMem_support.mp fun h ↦ hnot (hs1 h)
    have h2 : f₂ j = 0 := Function.notMem_support.mp fun h ↦ hnot (hs2 h)
    exact hj (by rw [h1, h2, mul_zero, mul_zero, add_zero])
  rw [finsum_eq_sum_of_support_subset _ hs12, finsum_eq_sum_of_support_subset _ hs1,
    finsum_eq_sum_of_support_subset _ hs2, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]

/-- For any function $\alpha : \mathbb{Z} \to A$ into a semiring `A` and $L \in \mathbb{N}$, the
summand $j \mapsto \alpha(j) \binom{2 L + 1}{L - 2 j}_q$ has finite support. -/
theorem finite_support_mul_qBinomZ_two_mul_add_one_sub_two_mul {A : Type*} [Semiring A] (q : A)
    (α : ℤ → A) (L : ℕ) :
    (Function.support fun j : ℤ ↦ α j * qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j)).Finite :=
  (Finset.finite_toSet _).subset <|
    support_qBinomZ_subset_Icc q α (2 * (L : ℤ) + 1) (fun j ↦ (L : ℤ) - 2 * j)
      (-((L : ℤ) + 1)) (L : ℤ) fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega

/-- Foda–Quano $v = 2, i = 1$ polynomial $\tilde{F}(L)$ (`\eqref{2.2}`). -/
noncomputable def variantFtilde {A : Type*} [CommRing A] (q : A) (L : ℕ) : A :=
  ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j + j).natAbs *
    qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j)

/-- Explicit unfolding of `variantFtilde` (`\eqref{2.2}`). -/
lemma variantFtilde_def {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    variantFtilde q L = ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j + j).natAbs *
      qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j) := by rfl

/-- Variant polynomial $A(L)$ (`\eqref{2.9}`). -/
noncomputable def variantA {A : Type*} [CommRing A] (q : A) (L : ℕ) : A :=
  ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j).natAbs *
    qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)

/-- Explicit unfolding of `variantA` (`\eqref{2.9}`). -/
lemma variantA_def {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    variantA q L = ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j).natAbs *
      qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1) := by rfl

/-- Variant polynomial $B(L)$ (`\eqref{2.10}`). -/
noncomputable def variantB {A : Type*} [CommRing A] (q : A) (L : ℕ) : A :=
  ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j - 2 * j).natAbs *
    qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j)

/-- Explicit unfolding of `variantB` (`\eqref{2.10}`). -/
lemma variantB_def {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    variantB q L = ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j - 2 * j).natAbs *
      qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j) := by rfl

/-- Variant polynomial $X(L)$ (`\eqref{2.16}`). -/
noncomputable def variantX {A : Type*} [CommRing A] (q : A) (L : ℕ) : A :=
  ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j - j).natAbs *
    qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j)

/-- Explicit unfolding of `variantX` (`\eqref{2.16}`). -/
lemma variantX_def {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    variantX q L = ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j - j).natAbs *
      qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j) := by rfl

/-- Variant polynomial $Y(L)$ (`\eqref{2.17}`). -/
noncomputable def variantY {A : Type*} [CommRing A] (q : A) (L : ℕ) : A :=
  ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j + j).natAbs *
    qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)

/-- Explicit unfolding of `variantY` (`\eqref{2.17}`). -/
lemma variantY_def {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    variantY q L = ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j + j).natAbs *
      qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1) := by rfl

/-- Variant polynomial $Z(L)$ (`\eqref{2.20}`). -/
noncomputable def variantZ {A : Type*} [CommRing A] (q : A) (L : ℕ) : A :=
  ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j - j).natAbs *
    qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j)

/-- Explicit unfolding of `variantZ` (`\eqref{2.20}`). -/
lemma variantZ_def {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    variantZ q L = ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j - j).natAbs *
      qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j) := by rfl

/-- Variant polynomial $C(L)$ (`\eqref{2.22}`). -/
noncomputable def variantC {A : Type*} [CommRing A] (q : A) (L : ℕ) : A :=
  ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j - j).natAbs *
    qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)

/-- Explicit unfolding of `variantC` (`\eqref{2.22}`). -/
lemma variantC_def {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    variantC q L = ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j - j).natAbs *
      qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1) := by rfl

/-- Finite support of the `variantFtilde` summand. -/
theorem finite_support_variantFtilde_term {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    (Function.support fun j : ℤ ↦ (-1 : A) ^ j.natAbs * q ^ (2 * j * j + j).natAbs *
      qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j)).Finite :=
  finite_support_mul_qBinomZ_two_mul_add_one_sub_two_mul q _ L

/-- Finite support of the `variantA` summand. -/
theorem finite_support_variantA_term {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    (Function.support fun j : ℤ ↦ (-1 : A) ^ j.natAbs * q ^ (2 * j * j).natAbs *
      qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)).Finite :=
  finite_support_mul_qBinomZ_two_mul_sub_two_mul_sub_one q _ L

/-- Finite support of the `variantB` summand. -/
theorem finite_support_variantB_term {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    (Function.support fun j : ℤ ↦ (-1 : A) ^ j.natAbs * q ^ (2 * j * j - 2 * j).natAbs *
      qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j)).Finite :=
  finite_support_mul_qBinomZ_two_mul_sub_two_mul q _ L

/-- Finite support of the `variantX` summand. -/
theorem finite_support_variantX_term {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    (Function.support fun j : ℤ ↦ (-1 : A) ^ j.natAbs * q ^ (2 * j * j - j).natAbs *
      qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j)).Finite :=
  finite_support_mul_qBinomZ_two_mul_sub_two_mul q _ L

/-- Finite support of the `variantY` summand. -/
theorem finite_support_variantY_term {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    (Function.support fun j : ℤ ↦ (-1 : A) ^ j.natAbs * q ^ (2 * j * j + j).natAbs *
      qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)).Finite :=
  finite_support_mul_qBinomZ_two_mul_sub_two_mul_sub_one q _ L

/-- Finite support of the `variantZ` summand. -/
theorem finite_support_variantZ_term {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    (Function.support fun j : ℤ ↦ (-1 : A) ^ j.natAbs * q ^ (2 * j * j - j).natAbs *
      qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j)).Finite :=
  finite_support_mul_qBinomZ_two_mul_add_one_sub_two_mul q _ L

/-- Finite support of the `variantC` summand. -/
theorem finite_support_variantC_term {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    (Function.support fun j : ℤ ↦ (-1 : A) ^ j.natAbs * q ^ (2 * j * j - j).natAbs *
      qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)).Finite :=
  finite_support_mul_qBinomZ_two_mul_sub_two_mul_sub_one q _ L

private lemma finsum_zero_even {A : Type*} [CommRing A] (q : A) (e : ℤ → ℕ) (he : e 0 = 0)
    (u : ℤ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ e j * qBinomZ q u (((0 : ℕ) : ℤ) - 2 * j)) = 1 := by
  rw [finsum_eq_single _ 0 fun j hj ↦ by
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · rw [qBinomZ_of_lt q (by omega), mul_zero]
    · rw [qBinomZ_of_neg_right q _ (by omega), mul_zero]]
  simp [he, qBinomZ_zero_right q hu0]

private lemma finsum_zero_odd {A : Type*} [CommRing A] (q : A) (e : ℤ → ℕ) :
    (∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ e j *
      qBinomZ q (2 * ((0 : ℕ) : ℤ)) (((0 : ℕ) : ℤ) - 2 * j - 1)) = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun j ↦ by
    rw [Nat.cast_zero, mul_zero, zero_sub, qBinomZ_zero_left,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero]

@[simp] lemma variantFtilde_zero {A : Type*} [CommRing A] (q : A) : variantFtilde q 0 = 1 :=
  variantFtilde_def q 0 ▸ finsum_zero_even q _ rfl _ (by omega) (by omega)

@[simp] lemma variantA_zero {A : Type*} [CommRing A] (q : A) : variantA q 0 = 0 :=
  variantA_def q 0 ▸ finsum_zero_odd q _

@[simp] lemma variantB_zero {A : Type*} [CommRing A] (q : A) : variantB q 0 = 1 :=
  variantB_def q 0 ▸ finsum_zero_even q _ rfl _ (by omega) (by omega)

@[simp] lemma variantX_zero {A : Type*} [CommRing A] (q : A) : variantX q 0 = 1 :=
  variantX_def q 0 ▸ finsum_zero_even q _ rfl _ (by omega) (by omega)

@[simp] lemma variantY_zero {A : Type*} [CommRing A] (q : A) : variantY q 0 = 0 :=
  variantY_def q 0 ▸ finsum_zero_odd q _

@[simp] lemma variantZ_zero {A : Type*} [CommRing A] (q : A) : variantZ q 0 = 1 :=
  variantZ_def q 0 ▸ finsum_zero_even q _ rfl _ (by omega) (by omega)

@[simp] lemma variantC_zero {A : Type*} [CommRing A] (q : A) : variantC q 0 = 0 :=
  variantC_def q 0 ▸ finsum_zero_odd q _

private lemma map_finsum_variant {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (q : A)
    (e : ℤ → ℕ) (u : ℤ) (v : ℤ → ℤ) (a b : ℤ)
    (hv : ∀ j : ℤ, j ∉ Finset.Icc a b → v j < 0 ∨ u < v j) :
    f (∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ e j * qBinomZ q u (v j)) =
      ∑ᶠ j : ℤ, (-1 : B) ^ j.natAbs * (f q) ^ e j * qBinomZ (f q) u (v j) := by
  rw [finsum_eq_sum_of_support_subset _ (support_qBinomZ_subset_Icc q _ u v a b hv),
    finsum_eq_sum_of_support_subset _ (support_qBinomZ_subset_Icc (f q) _ u v a b hv), map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [map_mul, map_pow, map_qBinomZ]

lemma map_variantFtilde {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (q : A) (L : ℕ) :
    f (variantFtilde q L) = variantFtilde (f q) L := by
  rw [variantFtilde_def, variantFtilde_def]
  exact map_finsum_variant f q _ _ _ (-((L : ℤ) + 1)) (L : ℤ) fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; omega

lemma map_variantA {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (q : A) (L : ℕ) :
    f (variantA q L) = variantA (f q) L := by
  rw [variantA_def, variantA_def]
  exact map_finsum_variant f q _ _ _ (-((L : ℤ) + 1)) (L : ℤ) fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; omega

lemma map_variantB {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (q : A) (L : ℕ) :
    f (variantB q L) = variantB (f q) L := by
  rw [variantB_def, variantB_def]
  exact map_finsum_variant f q _ _ _ (-(L : ℤ)) (L : ℤ) fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; omega

lemma map_variantX {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (q : A) (L : ℕ) :
    f (variantX q L) = variantX (f q) L := by
  rw [variantX_def, variantX_def]
  exact map_finsum_variant f q _ _ _ (-(L : ℤ)) (L : ℤ) fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; omega

lemma map_variantY {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (q : A) (L : ℕ) :
    f (variantY q L) = variantY (f q) L := by
  rw [variantY_def, variantY_def]
  exact map_finsum_variant f q _ _ _ (-((L : ℤ) + 1)) (L : ℤ) fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; omega

lemma map_variantZ {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (q : A) (L : ℕ) :
    f (variantZ q L) = variantZ (f q) L := by
  rw [variantZ_def, variantZ_def]
  exact map_finsum_variant f q _ _ _ (-((L : ℤ) + 1)) (L : ℤ) fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; omega

lemma map_variantC {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (q : A) (L : ℕ) :
    f (variantC q L) = variantC (f q) L := by
  rw [variantC_def, variantC_def]
  exact map_finsum_variant f q _ _ _ (-((L : ℤ) + 1)) (L : ℤ) fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; omega

end VariantDefs

/-! ### Part 2: Foda–Quano $v = 2$ specializations and finite Cauchy evaluations -/

section FodaQuanoSpecializations

private lemma two_mul_choose_two_add_self (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
    linarith [ih, show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring]

/-- For any function $g : \mathbb{N} \to A$ into a semiring `A` and $L \in \mathbb{N}$, the summand
$n \mapsto g(n) \binom{L}{n}_q$ has finite support (contained in $\{0, \dots, L\}$). -/
theorem finite_support_mul_qBinom {A : Type*} [Semiring A] (q : A) (g : ℕ → A) (L : ℕ) :
    (Function.support fun n : ℕ ↦ g n * qBinom q L n).Finite :=
  (Finset.finite_toSet (Finset.range (L + 1))).subset fun n hn ↦ by
    rw [Function.mem_support] at hn
    by_contra hnot
    have hgt : L < n := by simp only [Finset.mem_coe, Finset.mem_range] at hnot; omega
    exact hn (by rw [qBinom_eq_zero_of_lt q hgt, mul_zero])

private lemma finsum_nat_mul_qBinom_eq_sum_range {A : Type*} [Semiring A] (q : A) (g : ℕ → A)
    (L : ℕ) :
    (∑ᶠ n : ℕ, g n * qBinom q L n) = ∑ n ∈ Finset.range (L + 1), g n * qBinom q L n :=
  finsum_eq_sum_of_support_subset _ fun n hn ↦ by
    rw [Function.mem_support] at hn
    by_contra hnot
    have hgt : L < n := by simp only [Finset.mem_coe, Finset.mem_range] at hnot; omega
    exact hn (by rw [qBinom_eq_zero_of_lt q hgt, mul_zero])

/-- Specialization `\eqref{2.1}` of `\eqref{1.2}` at $v = 2, i = 1$:
$\sum_{n_1 \ge 0} q^{n_1^2 + n_1} \binom{L}{n_1}_{q^2} = \tilde{F}(L)$. -/
theorem sum_pow_sq_add_qBinom_sq_eq_variantFtilde {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    (∑ᶠ n₁ : ℕ, q ^ (n₁ ^ 2 + n₁) * qBinom (q ^ 2) L n₁) = variantFtilde q L := by
  have hfq := fodaQuano_identity q (by decide : 2 ≤ 2) (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) L
  rw [finsum_mul_fodaQuanoProd_eq_sum (by decide : 0 < 2 - 1) q (2 - 1) L le_rfl] at hfq
  change ∑ n ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.range (L + 1)), _ = _ at hfq
  rw [sum_piFinset_one] at hfq
  rw [finsum_nat_mul_qBinom_eq_sum_range, variantFtilde_def]
  refine (Finset.sum_congr rfl fun n₁ _ ↦ ?_).trans (hfq.trans (finsum_congr fun j ↦ by simp))
  simp [quadTailExp_one, linTailExp_one_dim_one, fodaQuanoProd_one, qBinomZ_natCast]

/-- Finite Cauchy evaluation `\eqref{2.3}`: $\tilde{F}(L) = (-q^2; q^2)_L$. -/
theorem variantFtilde_eq_qPochhammer {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    variantFtilde q L = qPochhammer (-q ^ 2) (q ^ 2) L := by
  rw [← sum_pow_sq_add_qBinom_sq_eq_variantFtilde,
    ← sum_qBinom_pow_choose_two_eq_qPochhammer (q ^ 2) (q ^ 2) L]
  refine finsum_congr fun n₁ ↦ ?_
  congr 1
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1; linarith [two_mul_choose_two_add_self n₁]

/-- Specialization `\eqref{2.4}` of `\eqref{1.2}` at $v = 2, i = 2$:
$\sum_{n_1 \ge 0} q^{n_1^2} \binom{L}{n_1}_{q^2} =
\sum_{j \in \mathbb{Z}} (-1)^{|j|} q^{2 j^2} \binom{2 L}{L - 2 j}_q$. -/
theorem sum_pow_sq_qBinom_sq_eq_finsum {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    (∑ᶠ n₁ : ℕ, q ^ (n₁ ^ 2) * qBinom (q ^ 2) L n₁) =
      ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j) := by
  have hfq := fodaQuano_identity q (by decide : 2 ≤ 2) (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) L
  rw [finsum_mul_fodaQuanoProd_eq_sum (by decide : 0 < 2 - 1) q (2 - 2) L le_rfl] at hfq
  change ∑ n ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.range (L + 1)), _ = _ at hfq
  rw [sum_piFinset_one] at hfq
  rw [finsum_nat_mul_qBinom_eq_sum_range]
  refine (Finset.sum_congr rfl fun n₁ _ ↦ ?_).trans (hfq.trans (finsum_congr fun j ↦ by simp))
  simp [quadTailExp_one, fodaQuanoProd_one, qBinomZ_natCast]

/-- First equality of `\eqref{2.5}`:
$(-q; q^2)_L = \sum_{j \in \mathbb{Z}} (-1)^{|j|} q^{2 j^2} \binom{2 L}{L - 2 j}_q$. -/
theorem qPochhammer_neg_q_sq_eq_finsum_even {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    qPochhammer (-q) (q ^ 2) L =
      ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j) := by
  rw [← sum_pow_sq_qBinom_sq_eq_finsum, ← sum_qBinom_pow_choose_two_eq_qPochhammer (q ^ 2) q L]
  refine finsum_congr fun n₁ ↦ ?_
  congr 1; rw [← pow_mul, ← pow_add, two_mul_choose_two_add_self]

/-- Antisymmetric vanishing (`line 437`) under $j \mapsto -j - 1$:
$\sum_{j \in \mathbb{Z}} (-1)^{|j|} q^{2 j^2 + 2 j} \binom{2 L}{L - 2 j - 1}_q = 0$. -/
theorem finsum_pow_two_sq_add_two_qBinomZ_odd_eq_zero {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    (∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j + 2 * j).natAbs *
      qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)) = 0 := by
  let t : ℤ → A := fun j ↦ (-1 : A) ^ j.natAbs * q ^ (2 * j * j + 2 * j).natAbs *
    qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)
  rw [finsum_eq_sum_of_support_subset _
    (support_qBinomZ_subset_Icc q
      (fun j ↦ (-1 : A) ^ j.natAbs * q ^ (2 * j * j + 2 * j).natAbs)
      (2 * (L : ℤ)) (fun j ↦ (L : ℤ) - 2 * j - 1) (-((L : ℤ) + 1)) (L : ℤ)
      fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)]
  change ∑ j ∈ Finset.Icc (-((L : ℤ) + 1)) (L : ℤ), t j = 0
  have hunion : Finset.Icc (-((L : ℤ) + 1)) (L : ℤ) =
      Finset.Icc (-((L : ℤ) + 1)) (-1) ∪ Finset.Icc 0 (L : ℤ) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (-((L : ℤ) + 1)) (-1)) (Finset.Icc 0 (L : ℤ)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2; rw [Finset.mem_Icc] at hj1 hj2; omega
  rw [hunion, Finset.sum_union hdisj]
  have hneg : ∑ j ∈ Finset.Icc (-((L : ℤ) + 1)) (-1), t j = -∑ j ∈ Finset.Icc 0 (L : ℤ), t j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ -j - 1)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨-k - 1, by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩) fun j _ ↦ ?_
    dsimp [t]
    have hb : qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1) =
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * (-j - 1) - 1) := by
      rw [← qBinomZ_sub_self q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)]; congr 1; ring
    rw [hb, show 2 * (-j - 1) * (-j - 1) + 2 * (-j - 1) = 2 * j * j + 2 * j by ring,
      neg_one_pow_neg_sub_one_natAbs']
    ring
  rw [hneg, neg_add_cancel]

/-- Second equality of `\eqref{2.5}` and `\eqref{2.11}`:
$(-q; q^2)_L = \sum_{j \in \mathbb{Z}} (-1)^{|j|} q^{2 j^2} \binom{2 L + 1}{L - 2 j}_q$. -/
theorem qPochhammer_neg_q_sq_eq_finsum_odd {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    qPochhammer (-q) (q ^ 2) L =
      ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j).natAbs *
        qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j) := by
  have hstep : ∀ j : ℤ,
      (-1 : A) ^ j.natAbs * q ^ (2 * j * j).natAbs *
        qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j) =
      1 * ((-1 : A) ^ j.natAbs * q ^ (2 * j * j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j)) +
      q ^ (L + 1) * ((-1 : A) ^ j.natAbs * q ^ (2 * j * j + 2 * j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)) := fun j ↦ by
    rw [qBinomZ_recurrence_dual_of_pos q (by omega : 0 < 2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j),
      show 2 * (L : ℤ) + 1 - 1 = 2 * (L : ℤ) by ring,
      show (2 * (L : ℤ) + 1) - ((L : ℤ) - 2 * j) = (L : ℤ) + 2 * j + 1 by ring]
    rcases le_or_gt 0 ((L : ℤ) + 2 * j + 1) with hge | hlt
    · have hexp : (2 * j * j).natAbs + ((L : ℤ) + 2 * j + 1).natAbs =
          (L + 1) + (2 * j * j + 2 * j).natAbs := by
        have : 0 ≤ 2 * j * j := by nlinarith [sq_nonneg j]
        have := quad_add_two_nonneg j; omega
      have hpow : q ^ (2 * j * j).natAbs * q ^ ((L : ℤ) + 2 * j + 1).natAbs =
          q ^ (L + 1) * q ^ (2 * j * j + 2 * j).natAbs := by rw [← pow_add, hexp, pow_add]
      linear_combination
        ((-1 : A) ^ j.natAbs * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)) * hpow
    · rw [qBinomZ_of_lt q (by omega : 2 * (L : ℤ) < (L : ℤ) - 2 * j - 1)]; ring
  simp_rw [hstep]
  rw [finsum_linear_comb _ _ _ _ (finite_support_mul_qBinomZ_two_mul_sub_two_mul q _ L)
    (finite_support_mul_qBinomZ_two_mul_sub_two_mul_sub_one q _ L),
    finsum_pow_two_sq_add_two_qBinomZ_odd_eq_zero, mul_zero, add_zero, one_mul,
    ← qPochhammer_neg_q_sq_eq_finsum_even]

/-- Pascal decomposition `\eqref{2.6}`:
$\sum_{j \in \mathbb{Z}} (-1)^{|j|} q^{2 j^2 + 2 j} \binom{2 L + 1}{L - 2 j}_q =
q^L \sum_{j \in \mathbb{Z}} (-1)^{|j|} q^{2 j^2} \binom{2 L}{L - 2 j}_q +
\sum_{j \in \mathbb{Z}} (-1)^{|j|} q^{2 j^2 + 2 j} \binom{2 L}{L - 2 j - 1}_q$. -/
theorem finsum_pow_two_sq_add_two_qBinomZ_decomp {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    (∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j + 2 * j).natAbs *
      qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j)) =
      q ^ L * (∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j)) +
      (∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j + 2 * j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)) := by
  have hstep : ∀ j : ℤ,
      (-1 : A) ^ j.natAbs * q ^ (2 * j * j + 2 * j).natAbs *
        qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j) =
      q ^ L * ((-1 : A) ^ j.natAbs * q ^ (2 * j * j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j)) +
      1 * ((-1 : A) ^ j.natAbs * q ^ (2 * j * j + 2 * j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)) := fun j ↦ by
    rw [qBinomZ_recurrence_of_pos q (by omega : 0 < 2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j),
      show 2 * (L : ℤ) + 1 - 1 = 2 * (L : ℤ) by ring]
    rcases le_or_gt 0 ((L : ℤ) - 2 * j) with hge | hlt
    · have hexp : (2 * j * j + 2 * j).natAbs + ((L : ℤ) - 2 * j).natAbs =
          L + (2 * j * j).natAbs := by
        have : 0 ≤ 2 * j * j := by nlinarith [sq_nonneg j]
        have := quad_add_two_nonneg j; omega
      have hpow : q ^ (2 * j * j + 2 * j).natAbs * q ^ ((L : ℤ) - 2 * j).natAbs =
          q ^ L * q ^ (2 * j * j).natAbs := by rw [← pow_add, hexp, pow_add]
      linear_combination
        ((-1 : A) ^ j.natAbs * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j)) * hpow
    · rw [qBinomZ_of_neg_right q _ hlt]; ring
  simp_rw [hstep]
  rw [finsum_linear_comb _ _ _ _ (finite_support_mul_qBinomZ_two_mul_sub_two_mul q _ L)
    (finite_support_mul_qBinomZ_two_mul_sub_two_mul_sub_one q _ L), one_mul]

/-- Evaluation `\eqref{2.7}`:
$q^L (-q; q^2)_L = \sum_{j \in \mathbb{Z}} (-1)^{|j|} q^{2 j^2 + 2 j} \binom{2 L + 1}{L - 2 j}_q$.
-/
theorem finsum_pow_two_sq_add_two_qBinomZ_eq {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    q ^ L * qPochhammer (-q) (q ^ 2) L =
      ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (2 * j * j + 2 * j).natAbs *
        qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j) := by
  rw [finsum_pow_two_sq_add_two_qBinomZ_decomp, finsum_pow_two_sq_add_two_qBinomZ_odd_eq_zero,
    add_zero, qPochhammer_neg_q_sq_eq_finsum_even]

end FodaQuanoSpecializations

/-! ### Part 3: Linear system, closed forms, and positivity for $A(L)$ and $B(L)$ -/

section VariantAB

private lemma one_add_X_pow_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    1 + (Polynomial.X : ℤ[X]) ^ n ≠ 0 := by
  intro h
  have hc := congrArg (fun p : ℤ[X] ↦ p.eval 0) h
  simp [zero_pow (by omega : n ≠ 0)] at hc

/-- Linear relation `\eqref{2.8}` over any commutative ring `A` for $1 \le L$:
$-q^{L - 1} A(L) + B(L) = q^L (-q; q^2)_L$. -/
theorem variantAB_rel_2_8 {A : Type*} [CommRing A] (q : A) {L : ℕ} (hL : 1 ≤ L) :
    -q ^ (L - 1) * variantA q L + variantB q L = q ^ L * qPochhammer (-q) (q ^ 2) L := by
  rw [finsum_pow_two_sq_add_two_qBinomZ_eq, ← finsum_comp_equiv (Equiv.neg ℤ)]
  have hstep : ∀ j : ℤ,
      (-1 : A) ^ (-j).natAbs * q ^ (2 * (-j) * (-j) + 2 * (-j)).natAbs *
        qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * (-j)) =
      (-q ^ (L - 1)) * ((-1 : A) ^ (j - 1).natAbs * q ^ (2 * (j - 1) * (j - 1)).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * (j - 1) - 1)) +
      1 * ((-1 : A) ^ j.natAbs * q ^ (2 * j * j - 2 * j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j)) := fun j ↦ by
    have hsymm : qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * (-j)) =
        qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j + 1) := by
      rw [← qBinomZ_sub_self q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * (-j))]; congr 1; ring
    rw [Int.natAbs_neg, show 2 * (-j) * (-j) + 2 * (-j) = 2 * j * j - 2 * j by ring, hsymm,
      qBinomZ_recurrence_of_pos q (by omega : 0 < 2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j + 1),
      show 2 * (L : ℤ) + 1 - 1 = 2 * (L : ℤ) by ring,
      show (L : ℤ) - 2 * j + 1 - 1 = (L : ℤ) - 2 * j by ring,
      show (L : ℤ) - 2 * (j - 1) - 1 = (L : ℤ) - 2 * j + 1 by ring]
    have hsign : (-1 : A) ^ j.natAbs = -((-1 : A) ^ (j - 1).natAbs) := by
      simpa [sub_add_cancel] using neg_one_pow_succ_natAbs (A := A) (j - 1)
    rcases le_or_gt 0 ((L : ℤ) - 2 * j + 1) with hge | hlt
    · have hexp : (2 * j * j - 2 * j).natAbs + ((L : ℤ) - 2 * j + 1).natAbs =
          (L - 1) + (2 * (j - 1) * (j - 1)).natAbs := by
        have h1 := quad_sub_two_nonneg j
        have h2 : 0 ≤ 2 * (j - 1) * (j - 1) := by nlinarith [sq_nonneg (j - 1)]
        have h3 : (2 * j * j - 2 * j) + ((L : ℤ) - 2 * j + 1) =
            ((L - 1 : ℕ) : ℤ) + 2 * (j - 1) * (j - 1) := by push_cast [Nat.cast_sub hL]; ring
        omega
      have hpow : q ^ (2 * j * j - 2 * j).natAbs * q ^ ((L : ℤ) - 2 * j + 1).natAbs =
          q ^ (L - 1) * q ^ (2 * (j - 1) * (j - 1)).natAbs := by rw [← pow_add, hexp, pow_add]
      rw [hsign]
      linear_combination
        (-((-1 : A) ^ (j - 1).natAbs * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j + 1))) * hpow
    · rw [qBinomZ_of_neg_right q _ hlt]; ring
  simp_rw [Equiv.neg_apply, hstep]
  have hf1 : (Function.support fun j : ℤ ↦
      (-1 : A) ^ (j - 1).natAbs * q ^ (2 * (j - 1) * (j - 1)).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * (j - 1) - 1)).Finite :=
    (finite_support_variantA_term q L).preimage (Equiv.subRight (1 : ℤ)).injective.injOn
  rw [finsum_linear_comb _ _ _ _ hf1 (finite_support_variantB_term q L), one_mul, ← variantB_def]
  congr 2
  rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ)), variantA_def]
  exact finsum_congr fun j ↦ by simp

/-- Linear relation `\eqref{2.8}` over any field `K` for all $L \in \mathbb{N}$ when $q \ne 0$:
$-q^{L - 1} A(L) + B(L) = q^L (-q; q^2)_L$. -/
theorem variantAB_rel_2_8_field {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (L : ℕ) :
    -q ^ ((L : ℤ) - 1) * variantA q L + variantB q L = q ^ L * qPochhammer (-q) (q ^ 2) L := by
  refine mul_left_cancel₀ hq ?_
  have hzpow : q * q ^ ((L : ℤ) - 1) = q ^ L := by
    rw [← zpow_one_add₀ hq, show 1 + ((L : ℤ) - 1) = (L : ℤ) by omega, zpow_natCast]
  rcases L with _ | k
  · simp
  · have h := variantAB_rel_2_8 q (by omega : 1 ≤ k + 1)
    rw [Nat.add_sub_cancel] at h
    linear_combination q * h - variantA q (k + 1) * (hzpow.trans (pow_succ' q k))

/-- Linear relation `\eqref{2.12}` over any commutative ring `A` for all $L \in \mathbb{N}$:
$A(L) + q^L B(L) = (-q; q^2)_L$. -/
theorem variantAB_rel_2_12 {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    variantA q L + q ^ L * variantB q L = qPochhammer (-q) (q ^ 2) L := by
  rw [qPochhammer_neg_q_sq_eq_finsum_odd]
  have hstep : ∀ j : ℤ,
      (-1 : A) ^ j.natAbs * q ^ (2 * j * j).natAbs *
        qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j) =
      1 * ((-1 : A) ^ j.natAbs * q ^ (2 * j * j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)) +
      q ^ L * ((-1 : A) ^ j.natAbs * q ^ (2 * j * j - 2 * j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j)) := fun j ↦ by
    rw [qBinomZ_recurrence_of_pos q (by omega : 0 < 2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j),
      show 2 * (L : ℤ) + 1 - 1 = 2 * (L : ℤ) by ring]
    rcases le_or_gt 0 ((L : ℤ) - 2 * j) with hge | hlt
    · have hexp : (2 * j * j).natAbs + ((L : ℤ) - 2 * j).natAbs =
          L + (2 * j * j - 2 * j).natAbs := by
        have : 0 ≤ 2 * j * j := by nlinarith [sq_nonneg j]
        have := quad_sub_two_nonneg j; omega
      have hpow : q ^ (2 * j * j).natAbs * q ^ ((L : ℤ) - 2 * j).natAbs =
          q ^ L * q ^ (2 * j * j - 2 * j).natAbs := by rw [← pow_add, hexp, pow_add]
      linear_combination
        ((-1 : A) ^ j.natAbs * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j)) * hpow
    · rw [qBinomZ_of_neg_right q _ hlt]; ring
  simp_rw [hstep]
  rw [finsum_linear_comb _ _ _ _ (finite_support_variantA_term q L)
    (finite_support_variantB_term q L), one_mul, ← variantA_def, ← variantB_def]

/-- Closed form `\eqref{2.13}` over any commutative ring `A` for $1 \le L$:
$A(L) = (-q; q^2)_{L - 1} (1 - q^{2 L})$. -/
theorem variantA_eq_of_pos {A : Type*} [CommRing A] (q : A) {L : ℕ} (hL : 1 ≤ L) :
    variantA q L = qPochhammer (-q) (q ^ 2) (L - 1) * (1 - q ^ (2 * L)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, L = k + 1 := ⟨L - 1, by omega⟩
  have h1 := variantAB_rel_2_8 (Polynomial.X : ℤ[X]) (by omega : 1 ≤ k + 1)
  have h2 := variantAB_rel_2_12 (Polynomial.X : ℤ[X]) (k + 1)
  rw [Nat.add_sub_cancel] at h1
  have hp : qPochhammer (-(Polynomial.X : ℤ[X])) ((Polynomial.X : ℤ[X]) ^ 2) (k + 1) =
      qPochhammer (-(Polynomial.X : ℤ[X])) ((Polynomial.X : ℤ[X]) ^ 2) k *
        (1 + (Polynomial.X : ℤ[X]) ^ (2 * k + 1)) := by
    rw [qPochhammer_succ_right, show 2 * k + 1 = 1 + 2 * k by omega, pow_add, pow_mul, pow_one]
    ring
  have hmul : (1 + (Polynomial.X : ℤ[X]) ^ (2 * k + 1)) * variantA (Polynomial.X : ℤ[X]) (k + 1) =
      (1 + (Polynomial.X : ℤ[X]) ^ (2 * k + 1)) *
        (qPochhammer (-(Polynomial.X : ℤ[X])) ((Polynomial.X : ℤ[X]) ^ 2) k *
          (1 - (Polynomial.X : ℤ[X]) ^ (2 * (k + 1)))) := by
    have heq : (1 + (Polynomial.X : ℤ[X]) ^ (2 * k + 1)) * variantA (Polynomial.X : ℤ[X]) (k + 1) =
        (variantA (Polynomial.X : ℤ[X]) (k + 1) +
          (Polynomial.X : ℤ[X]) ^ (k + 1) * variantB (Polynomial.X : ℤ[X]) (k + 1)) -
        (Polynomial.X : ℤ[X]) ^ (k + 1) *
          (-(Polynomial.X : ℤ[X]) ^ k * variantA (Polynomial.X : ℤ[X]) (k + 1) +
            variantB (Polynomial.X : ℤ[X]) (k + 1)) := by
      rw [show 2 * k + 1 = (k + 1) + k by omega, pow_add]; ring
    rw [heq, h2, h1, hp, show 2 * (k + 1) = (k + 1) + (k + 1) by omega, pow_add]
    ring
  have hpoly := mul_left_cancel₀ (one_add_X_pow_ne_zero (by omega : 1 ≤ 2 * k + 1)) hmul
  have hmap := congrArg (Polynomial.aeval q).toRingHom hpoly
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_variantA, map_mul, map_qPochhammer,
    map_neg, map_pow, map_sub, map_one, Polynomial.aeval_X, Nat.add_sub_cancel] using hmap

/-- Closed form `\eqref{2.13}` over any field `K` for all $L \in \mathbb{N}$ when $q \ne 0$ and
$q \ne -1$: $A(L) = (-q; q^2)_{L - 1} (1 - q^{2 L})$. -/
theorem variantA_eq_qPochhammerZ {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (hq1 : q ≠ -1)
    (L : ℕ) :
    variantA q L = qPochhammerZ (-q) (q ^ 2) ((L : ℤ) - 1) * (1 - q ^ (2 * L)) := by
  cases L with
  | zero =>
    have hfac : 1 - (-q) * (q ^ 2) ^ (-1 : ℤ) ≠ 0 := by
      have hval : 1 - (-q) * (q ^ 2) ^ (-1 : ℤ) = (q + 1) / q := by
        rw [zpow_neg_one]; field_simp [hq]; ring
      rw [hval]
      exact div_ne_zero (fun h ↦ hq1 (eq_neg_iff_add_eq_zero.mpr h)) hq
    refine mul_right_cancel₀ hfac ?_
    simp
  | succ k =>
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, qPochhammerZ_natCast]
    exact variantA_eq_of_pos q (Nat.succ_pos k)

/-- Closed form for $B(L)$ over any commutative ring `A` when $1 \le L$:
$B(L) = q^{L - 1} (1 + q) (-q; q^2)_{L - 1}$. -/
theorem variantB_eq_of_pos {A : Type*} [CommRing A] (q : A) {L : ℕ} (hL : 1 ≤ L) :
    variantB q L = q ^ (L - 1) * (1 + q) * qPochhammer (-q) (q ^ 2) (L - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, L = k + 1 := ⟨L - 1, by omega⟩
  have h1 := variantAB_rel_2_8 q (by omega : 1 ≤ k + 1)
  rw [variantA_eq_of_pos q (by omega : 1 ≤ k + 1), Nat.add_sub_cancel, qPochhammer_succ_right,
    show (-q) * (q ^ 2) ^ k = -(q ^ k * q ^ (k + 1)) by
      rw [← pow_add, show k + (k + 1) = 1 + 2 * k by omega, pow_add, pow_mul, pow_one]; ring,
    show 2 * (k + 1) = (k + 1) + (k + 1) by omega, pow_add q (k + 1) (k + 1), pow_succ q k] at h1
  rw [Nat.add_sub_cancel]
  linear_combination h1

/-- Closed form `\eqref{2.14}` for $B(L)$ over any field `K` with $q \ne 0$:
$B(L) = q^L (-1 / q; q^2)_L$. -/
theorem variantB_eq_qPochhammer_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (L : ℕ) :
    variantB q L = q ^ L * qPochhammer (-1 / q) (q ^ 2) L := by
  cases L with
  | zero => simp
  | succ k =>
    rw [variantB_eq_of_pos q (Nat.succ_pos k), Nat.succ_sub_one, qPochhammer_succ_left,
      show (-1 / q) * q ^ 2 = -q by field_simp [hq], pow_succ, ← mul_assoc]
    congr 1
    field_simp [hq]; ring

private lemma hasNonnegCoeffs_qPochhammer_neg {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {a q : R[X]} (ha : a.HasNonnegCoeffs) (hq : q.HasNonnegCoeffs) (n : ℕ) :
    (qPochhammer (-a) q n).HasNonnegCoeffs := by
  induction n with
  | zero => simpa using Polynomial.hasNonnegCoeffs_one (R := R)
  | succ k ih =>
    rw [qPochhammer_succ_right, show 1 - -a * q ^ k = 1 + a * q ^ k by ring]
    exact ih.mul (Polynomial.hasNonnegCoeffs_one.add (ha.mul (hq.pow k)))

/-- Polynomial positivity in `\eqref{2.10}` and `\eqref{2.14}`: for all $L \in \mathbb{N}$ over any
ordered commutative ring `R`, $B(X) \in R[X]$ has nonnegative coefficients. -/
theorem hasNonnegCoeffs_variantB (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (L : ℕ) : (variantB (Polynomial.X : R[X]) L).HasNonnegCoeffs := by
  cases L with
  | zero => simpa using Polynomial.hasNonnegCoeffs_one (R := R)
  | succ k =>
    rw [variantB_eq_of_pos _ (Nat.succ_pos k), Nat.succ_sub_one]
    exact ((Polynomial.hasNonnegCoeffs_X_pow k).mul
      (Polynomial.hasNonnegCoeffs_one.add Polynomial.hasNonnegCoeffs_X)).mul
      (hasNonnegCoeffs_qPochhammer_neg Polynomial.hasNonnegCoeffs_X
        (Polynomial.hasNonnegCoeffs_X_pow 2) k)

end VariantAB

/-! ### Part 4: Linear system, `\eqref{2.15}` disproof + repair, and closed forms for $X, Y, Z$ -/

section VariantXYZ

/-- First linear relation of `\eqref{2.15}` over any commutative ring `A` for all
$L \in \mathbb{N}$: $q^L X(L) + Y(L) = (-q^2; q^2)_L$. -/
theorem variantXY_rel_left {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    q ^ L * variantX q L + variantY q L = qPochhammer (-q ^ 2) (q ^ 2) L := by
  rw [← variantFtilde_eq_qPochhammer, variantFtilde_def]
  have hstep : ∀ j : ℤ,
      (-1 : A) ^ j.natAbs * q ^ (2 * j * j + j).natAbs *
        qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j) =
      q ^ L * ((-1 : A) ^ j.natAbs * q ^ (2 * j * j - j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j)) +
      1 * ((-1 : A) ^ j.natAbs * q ^ (2 * j * j + j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)) := fun j ↦ by
    rw [qBinomZ_recurrence_of_pos q (by omega : 0 < 2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j),
      show 2 * (L : ℤ) + 1 - 1 = 2 * (L : ℤ) by ring]
    rcases le_or_gt 0 ((L : ℤ) - 2 * j) with hge | hlt
    · have hexp : (2 * j * j + j).natAbs + ((L : ℤ) - 2 * j).natAbs =
          L + (2 * j * j - j).natAbs := by
        have := quad_add_one_nonneg j; have := quad_sub_one_nonneg j; omega
      have hpow : q ^ (2 * j * j + j).natAbs * q ^ ((L : ℤ) - 2 * j).natAbs =
          q ^ L * q ^ (2 * j * j - j).natAbs := by rw [← pow_add, hexp, pow_add]
      linear_combination
        ((-1 : A) ^ j.natAbs * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j)) * hpow
    · rw [qBinomZ_of_neg_right q _ hlt]; ring
  simp_rw [hstep]
  rw [finsum_linear_comb _ _ _ _ (finite_support_variantX_term q L)
    (finite_support_variantY_term q L), one_mul, ← variantX_def, ← variantY_def]

/-- Repaired second linear relation of `\eqref{2.15}` over any commutative ring `A` for all
$L \in \mathbb{N}$: $X(L) - q^L Y(L) = (-q^2; q^2)_L$. -/
theorem variantXY_rel_right {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    variantX q L - q ^ L * variantY q L = qPochhammer (-q ^ 2) (q ^ 2) L := by
  rw [← variantFtilde_eq_qPochhammer, variantFtilde_def, ← finsum_comp_equiv (Equiv.neg ℤ)]
  have hstep : ∀ j : ℤ,
      (-1 : A) ^ (-j).natAbs * q ^ (2 * (-j) * (-j) + (-j)).natAbs *
        qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * (-j)) =
      1 * ((-1 : A) ^ j.natAbs * q ^ (2 * j * j - j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j)) +
      (-q ^ L) * ((-1 : A) ^ (j - 1).natAbs * q ^ (2 * (j - 1) * (j - 1) + (j - 1)).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * (j - 1) - 1)) := fun j ↦ by
    have hsymm : qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * (-j)) =
        qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j + 1) := by
      rw [← qBinomZ_sub_self q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * (-j))]; congr 1; ring
    rw [Int.natAbs_neg, show 2 * (-j) * (-j) + (-j) = 2 * j * j - j by ring, hsymm,
      qBinomZ_recurrence_of_pos q (by omega : 0 < 2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j + 1),
      show 2 * (L : ℤ) + 1 - 1 = 2 * (L : ℤ) by ring,
      show (L : ℤ) - 2 * j + 1 - 1 = (L : ℤ) - 2 * j by ring,
      show (L : ℤ) - 2 * (j - 1) - 1 = (L : ℤ) - 2 * j + 1 by ring]
    have hsign : (-1 : A) ^ j.natAbs = -((-1 : A) ^ (j - 1).natAbs) := by
      simpa [sub_add_cancel] using neg_one_pow_succ_natAbs (A := A) (j - 1)
    rcases le_or_gt 0 ((L : ℤ) - 2 * j + 1) with hge | hlt
    · have hexp : (2 * j * j - j).natAbs + ((L : ℤ) - 2 * j + 1).natAbs =
          L + (2 * (j - 1) * (j - 1) + (j - 1)).natAbs := by
        have h1 := quad_sub_one_nonneg j
        have h2 := quad_add_one_nonneg (j - 1)
        have h3 : (2 * j * j - j) + ((L : ℤ) - 2 * j + 1) =
            (L : ℤ) + (2 * (j - 1) * (j - 1) + (j - 1)) := by ring
        omega
      have hpow : q ^ (2 * j * j - j).natAbs * q ^ ((L : ℤ) - 2 * j + 1).natAbs =
          q ^ L * q ^ (2 * (j - 1) * (j - 1) + (j - 1)).natAbs := by rw [← pow_add, hexp, pow_add]
      rw [hsign]
      linear_combination
        (-((-1 : A) ^ (j - 1).natAbs * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j + 1))) * hpow
    · rw [qBinomZ_of_neg_right q _ hlt]; ring
  simp_rw [Equiv.neg_apply, hstep]
  have hf2 : (Function.support fun j : ℤ ↦
      (-1 : A) ^ (j - 1).natAbs * q ^ (2 * (j - 1) * (j - 1) + (j - 1)).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * (j - 1) - 1)).Finite :=
    (finite_support_variantY_term q L).preimage (Equiv.subRight (1 : ℤ)).injective.injOn
  rw [finsum_linear_comb _ _ _ _ (finite_support_variantX_term q L) hf2, one_mul, ← variantX_def,
    sub_eq_add_neg, ← neg_mul]
  congr 2
  rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ)), variantY_def]
  exact finsum_congr fun j ↦ by simp

/-- Closed form `\eqref{2.18}` over any commutative ring `A` for $1 \le L$:
$X(L) = (1 + q^L) (-q^2; q^2)_{L - 1}$. -/
theorem variantX_eq_of_pos {A : Type*} [CommRing A] (q : A) {L : ℕ} (hL : 1 ≤ L) :
    variantX q L = (1 + q ^ L) * qPochhammer (-q ^ 2) (q ^ 2) (L - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, L = k + 1 := ⟨L - 1, by omega⟩
  have hl := variantXY_rel_left (Polynomial.X : ℤ[X]) (k + 1)
  have hr := variantXY_rel_right (Polynomial.X : ℤ[X]) (k + 1)
  have hp : qPochhammer (-(Polynomial.X : ℤ[X]) ^ 2) ((Polynomial.X : ℤ[X]) ^ 2) (k + 1) =
      qPochhammer (-(Polynomial.X : ℤ[X]) ^ 2) ((Polynomial.X : ℤ[X]) ^ 2) k *
        (1 + (Polynomial.X : ℤ[X]) ^ (2 * (k + 1))) := by
    rw [qPochhammer_succ_right, show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_mul]; ring
  have hmul : (1 + (Polynomial.X : ℤ[X]) ^ (2 * (k + 1))) * variantX (Polynomial.X : ℤ[X]) (k + 1) =
      (1 + (Polynomial.X : ℤ[X]) ^ (2 * (k + 1))) *
        ((1 + (Polynomial.X : ℤ[X]) ^ (k + 1)) *
          qPochhammer (-(Polynomial.X : ℤ[X]) ^ 2) ((Polynomial.X : ℤ[X]) ^ 2) k) := by
    have heq : (1 + (Polynomial.X : ℤ[X]) ^ (2 * (k + 1))) *
        variantX (Polynomial.X : ℤ[X]) (k + 1) =
        (Polynomial.X : ℤ[X]) ^ (k + 1) *
          ((Polynomial.X : ℤ[X]) ^ (k + 1) * variantX (Polynomial.X : ℤ[X]) (k + 1) +
            variantY (Polynomial.X : ℤ[X]) (k + 1)) +
        (variantX (Polynomial.X : ℤ[X]) (k + 1) -
          (Polynomial.X : ℤ[X]) ^ (k + 1) * variantY (Polynomial.X : ℤ[X]) (k + 1)) := by
      rw [show 2 * (k + 1) = (k + 1) + (k + 1) by omega, pow_add]; ring
    rw [heq, hl, hr, hp]; ring
  have hpoly := mul_left_cancel₀ (one_add_X_pow_ne_zero (by omega : 1 ≤ 2 * (k + 1))) hmul
  have hmap := congrArg (Polynomial.aeval q).toRingHom hpoly
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_variantX, map_mul, map_qPochhammer,
    map_neg, map_pow, map_add, map_one, Polynomial.aeval_X, Nat.add_sub_cancel] using hmap

/-- Closed form `\eqref{2.19}` over any commutative ring `A` for $1 \le L$:
$Y(L) = (1 - q^L) (-q^2; q^2)_{L - 1}$. -/
theorem variantY_eq_of_pos {A : Type*} [CommRing A] (q : A) {L : ℕ} (hL : 1 ≤ L) :
    variantY q L = (1 - q ^ L) * qPochhammer (-q ^ 2) (q ^ 2) (L - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, L = k + 1 := ⟨L - 1, by omega⟩
  have hl := variantXY_rel_left q (k + 1)
  rw [variantX_eq_of_pos q (by omega : 1 ≤ k + 1), Nat.add_sub_cancel, qPochhammer_succ_right,
    show (-q ^ 2) * (q ^ 2) ^ k = -(q ^ (k + 1) * q ^ (k + 1)) by
      rw [← pow_add, show (k + 1) + (k + 1) = 2 + 2 * k by omega, pow_add, pow_mul]; ring] at hl
  rw [Nat.add_sub_cancel]
  linear_combination hl

/-- Counterexample in $\mathbb{Z}[X]$ at $L = 1$ to the printed middle expression $X(L) - q^2 Y(L)$
in `\eqref{2.15}` (`line 478`): $X(1) - X^2 Y(1) \ne (-X^2; X^2)_1$. -/
theorem not_variantXY_printed_2_15 :
    variantX (Polynomial.X : ℤ[X]) 1 -
        (Polynomial.X : ℤ[X]) ^ 2 * variantY (Polynomial.X : ℤ[X]) 1 ≠
      qPochhammer (-(Polynomial.X : ℤ[X]) ^ 2) ((Polynomial.X : ℤ[X]) ^ 2) 1 := by
  rw [variantX_eq_of_pos _ le_rfl, variantY_eq_of_pos _ le_rfl]
  intro h
  have hev := congrArg (Polynomial.eval 2) h
  simp at hev

private lemma qPochhammer_neg_one_succ {A : Type*} [CommRing A] (q : A) (k : ℕ) :
    qPochhammer (-1) (q ^ 2) (k + 1) = 2 * qPochhammer (-q ^ 2) (q ^ 2) k := by
  rw [qPochhammer_succ_left]; ring

/-- Division-free form of `\eqref{2.18}` over any commutative ring `A` for all $L \in \mathbb{N}$:
$2 X(L) = (1 + q^L) (-1; q^2)_L$. -/
theorem two_mul_variantX_eq {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    2 * variantX q L = (1 + q ^ L) * qPochhammer (-1) (q ^ 2) L := by
  rcases L with _ | k
  · simp; ring
  · rw [variantX_eq_of_pos q (by omega : 1 ≤ k + 1), Nat.add_sub_cancel, qPochhammer_neg_one_succ]
    ring

/-- Closed form of `\eqref{2.18}` over any characteristic-zero field `K` for all $L \in \mathbb{N}$:
$X(L) = \frac{1 + q^L}{2} (-1; q^2)_L$. -/
theorem variantX_eq_div_two {K : Type*} [Field K] [CharZero K] (q : K) (L : ℕ) :
    variantX q L = (1 + q ^ L) / 2 * qPochhammer (-1) (q ^ 2) L := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  refine mul_left_cancel₀ h2 ?_
  rw [two_mul_variantX_eq]; field_simp [h2]

private lemma one_sub_neg_sq_zpow_neg_one {K : Type*} [Field K] {q : K} (hq : q ≠ 0) :
    1 - (-q ^ 2) * (q ^ 2) ^ (-1 : ℤ) = 2 := by
  rw [zpow_neg_one]; field_simp [pow_ne_zero 2 hq]; ring

/-- Closed form `\eqref{2.18}` in `qPochhammerZ` notation over any characteristic-zero field `K`
when $q \ne 0$: $X(L) = (1 + q^L) (-q^2; q^2)_{L - 1}$. -/
theorem variantX_eq_qPochhammerZ {K : Type*} [Field K] [CharZero K] {q : K} (hq : q ≠ 0)
    (L : ℕ) :
    variantX q L = (1 + q ^ L) * qPochhammerZ (-q ^ 2) (q ^ 2) ((L : ℤ) - 1) := by
  cases L with
  | zero =>
    have hfac : 1 - (-q ^ 2) * (q ^ 2) ^ (-1 : ℤ) ≠ 0 := by
      rw [one_sub_neg_sq_zpow_neg_one hq]; exact two_ne_zero
    refine mul_right_cancel₀ hfac ?_
    have hsucc := qPochhammerZ_succ (-q ^ 2) (q ^ 2) (pow_ne_zero 2 hq) (-1) (fun _ ↦ hfac)
    simp only [Nat.cast_zero, zero_sub, pow_zero, variantX_zero, one_mul, mul_assoc]
    rw [← hsucc, show (-1 : ℤ) + 1 = 0 by omega, qPochhammerZ_zero, mul_one,
      one_sub_neg_sq_zpow_neg_one hq]
    ring
  | succ k =>
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, qPochhammerZ_natCast]
    exact variantX_eq_of_pos q (Nat.succ_pos k)

/-- Polynomial positivity in `\eqref{2.18}`: for all $L \in \mathbb{N}$ over any ordered
commutative ring `R`, $X(X) \in R[X]$ has nonnegative coefficients. -/
theorem hasNonnegCoeffs_variantX (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (L : ℕ) : (variantX (Polynomial.X : R[X]) L).HasNonnegCoeffs := by
  cases L with
  | zero => simpa using Polynomial.hasNonnegCoeffs_one (R := R)
  | succ k =>
    rw [variantX_eq_of_pos _ (Nat.succ_pos k), Nat.succ_sub_one]
    exact (Polynomial.hasNonnegCoeffs_one.add (Polynomial.hasNonnegCoeffs_X_pow (k + 1))).mul
      (hasNonnegCoeffs_qPochhammer_neg (Polynomial.hasNonnegCoeffs_X_pow 2)
        (Polynomial.hasNonnegCoeffs_X_pow 2) k)

/-- Closed form `\eqref{2.19}` in `qPochhammerZ` notation over any characteristic-zero field `K`
when $q \ne 0$: $Y(L) = (1 - q^L) (-q^2; q^2)_{L - 1}$. -/
theorem variantY_eq_qPochhammerZ {K : Type*} [Field K] [CharZero K] {q : K} (hq : q ≠ 0)
    (L : ℕ) :
    variantY q L = (1 - q ^ L) * qPochhammerZ (-q ^ 2) (q ^ 2) ((L : ℤ) - 1) := by
  cases L with
  | zero =>
    have hfac : 1 - (-q ^ 2) * (q ^ 2) ^ (-1 : ℤ) ≠ 0 := by
      rw [one_sub_neg_sq_zpow_neg_one hq]; exact two_ne_zero
    refine mul_right_cancel₀ hfac ?_
    simp
  | succ k =>
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, qPochhammerZ_natCast]
    exact variantY_eq_of_pos q (Nat.succ_pos k)

/-- First equality of `\eqref{2.21}` over any commutative ring `A` for all $L \in \mathbb{N}$:
$Z(L) = X(L) + q^{L + 1} Y(L)$. -/
theorem variantZ_eq_add {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    variantZ q L = variantX q L + q ^ (L + 1) * variantY q L := by
  rw [variantZ_def]
  have hstep : ∀ j : ℤ,
      (-1 : A) ^ j.natAbs * q ^ (2 * j * j - j).natAbs *
        qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j) =
      1 * ((-1 : A) ^ j.natAbs * q ^ (2 * j * j - j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j)) +
      q ^ (L + 1) * ((-1 : A) ^ j.natAbs * q ^ (2 * j * j + j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)) := fun j ↦ by
    rw [qBinomZ_recurrence_dual_of_pos q (by omega : 0 < 2 * (L : ℤ) + 1) ((L : ℤ) - 2 * j),
      show 2 * (L : ℤ) + 1 - 1 = 2 * (L : ℤ) by ring,
      show (2 * (L : ℤ) + 1) - ((L : ℤ) - 2 * j) = (L : ℤ) + 2 * j + 1 by ring]
    rcases le_or_gt 0 ((L : ℤ) + 2 * j + 1) with hge | hlt
    · have hexp : (2 * j * j - j).natAbs + ((L : ℤ) + 2 * j + 1).natAbs =
          (L + 1) + (2 * j * j + j).natAbs := by
        have := quad_sub_one_nonneg j; have := quad_add_one_nonneg j; omega
      have hpow : q ^ (2 * j * j - j).natAbs * q ^ ((L : ℤ) + 2 * j + 1).natAbs =
          q ^ (L + 1) * q ^ (2 * j * j + j).natAbs := by rw [← pow_add, hexp, pow_add]
      linear_combination
        ((-1 : A) ^ j.natAbs * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)) * hpow
    · rw [qBinomZ_of_lt q (by omega : 2 * (L : ℤ) < (L : ℤ) - 2 * j - 1)]; ring
  simp_rw [hstep]
  rw [finsum_linear_comb _ _ _ _ (finite_support_variantX_term q L)
    (finite_support_variantY_term q L), one_mul, ← variantX_def, ← variantY_def]

/-- Division-free second equality of `\eqref{2.21}` over any commutative ring `A` for all
$L \in \mathbb{N}$: $2 Z(L) = (-1; q^2)_L (1 + q^L + q^{L + 1} - q^{2 L + 1})$. -/
theorem two_mul_variantZ_eq {A : Type*} [CommRing A] (q : A) (L : ℕ) :
    2 * variantZ q L =
      qPochhammer (-1) (q ^ 2) L * (1 + q ^ L + q ^ (L + 1) - q ^ (2 * L + 1)) := by
  rw [variantZ_eq_add, mul_add, two_mul_variantX_eq]
  rcases L with _ | k
  · simp
  · rw [variantY_eq_of_pos q (by omega : 1 ≤ k + 1), Nat.add_sub_cancel, qPochhammer_neg_one_succ,
      show 2 * (k + 1) + 1 = (k + 1 + 1) + (k + 1) by omega, pow_add]
    ring

/-- Closed form `\eqref{2.21}` over any characteristic-zero field `K` for all $L \in \mathbb{N}$:
$Z(L) = \frac{(-1; q^2)_L}{2} (1 + q^L + q^{L + 1} - q^{2 L + 1})$. -/
theorem variantZ_eq_div_two {K : Type*} [Field K] [CharZero K] (q : K) (L : ℕ) :
    variantZ q L =
      qPochhammer (-1) (q ^ 2) L / 2 * (1 + q ^ L + q ^ (L + 1) - q ^ (2 * L + 1)) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  refine mul_left_cancel₀ h2 ?_
  rw [two_mul_variantZ_eq]; field_simp [h2]

end VariantXYZ

/-! ### Part 5: Prodinger's recurrence and `Theorem 3.1` -/

section Theorem3_1

/-- Prodinger's two-step $q$-binomial recurrence `\eqref{2.24}` over any commutative ring `A` for
$0 < L$ and $k \in \mathbb{Z}$. -/
theorem prodinger_recurrence_2_24 {A : Type*} [CommRing A] (q : A) {L : ℕ} (hL : 0 < L)
    (k : ℤ) :
    qBinomZ q (L : ℤ) k =
      (1 + q - q ^ L) * qBinomZ q ((L : ℤ) - 1) k +
      q ^ (2 * ((L : ℤ) - k).natAbs) * qBinomZ q ((L : ℤ) - 1) (k - 1) +
      (q ^ L - q) * qBinomZ q ((L : ℤ) - 2) k :=
  QAnalogue.prodinger_recurrence q hL k

/-- Prodinger decomposition (`\eqref{2.25}`, first line) over any commutative ring `A` for
$1 \le L$:
$C(L) = (1 + q - q^{2 L}) Z(L - 1) - q^{2 L + 1} \tilde{F}(L - 1) + (q^{2 L} - q) X(L - 1)$. -/
theorem variantC_decomp_2_25 {A : Type*} [CommRing A] (q : A) {L : ℕ} (hL : 1 ≤ L) :
    variantC q L =
      (1 + q - q ^ (2 * L)) * variantZ q (L - 1) -
      q ^ (2 * L + 1) * variantFtilde q (L - 1) +
      (q ^ (2 * L) - q) * variantX q (L - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, L = m + 1 := ⟨L - 1, by omega⟩
  rw [Nat.add_sub_cancel, variantC_def]
  let fF : ℤ → A := fun j ↦
    (-1 : A) ^ (-j - 1).natAbs * q ^ (2 * (-j - 1) * (-j - 1) + (-j - 1)).natAbs *
      qBinomZ q (2 * (m : ℤ) + 1) ((m : ℤ) - 2 * (-j - 1))
  have hstep : ∀ j : ℤ,
      (-1 : A) ^ j.natAbs * q ^ (2 * j * j - j).natAbs *
        qBinomZ q (2 * ((m + 1 : ℕ) : ℤ)) (((m + 1 : ℕ) : ℤ) - 2 * j - 1) =
      1 * ((1 + q - q ^ (2 * (m + 1))) * ((-1 : A) ^ j.natAbs * q ^ (2 * j * j - j).natAbs *
        qBinomZ q (2 * (m : ℤ) + 1) ((m : ℤ) - 2 * j)) +
        (-q ^ (2 * (m + 1) + 1)) * fF j) +
      (q ^ (2 * (m + 1)) - q) * ((-1 : A) ^ j.natAbs * q ^ (2 * j * j - j).natAbs *
        qBinomZ q (2 * (m : ℤ)) ((m : ℤ) - 2 * j)) := fun j ↦ by
    have hprod := prodinger_recurrence_2_24 q (by omega : 0 < 2 * (m + 1))
      (((m + 1 : ℕ) : ℤ) - 2 * j - 1)
    rw [show ((2 * (m + 1) : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) by omega] at hprod
    rw [hprod, show 2 * ((m + 1 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) + 1 by omega,
      show 2 * ((m + 1 : ℕ) : ℤ) - 2 = 2 * (m : ℤ) by omega,
      show ((m + 1 : ℕ) : ℤ) - 2 * j - 1 = (m : ℤ) - 2 * j by omega]
    dsimp only [fF]
    have hsymm : qBinomZ q (2 * (m : ℤ) + 1) ((m : ℤ) - 2 * j - 1) =
        qBinomZ q (2 * (m : ℤ) + 1) ((m : ℤ) - 2 * (-j - 1)) := by
      rw [← qBinomZ_sub_self q (2 * (m : ℤ) + 1) ((m : ℤ) - 2 * j - 1)]; congr 1; ring
    rw [show 2 * ((m + 1 : ℕ) : ℤ) - ((m : ℤ) - 2 * j) = (m : ℤ) + 2 + 2 * j by omega,
      hsymm, neg_one_pow_neg_sub_one_natAbs']
    rcases le_or_gt 0 ((m : ℤ) + 2 + 2 * j) with hge | hlt
    · have hexp : (2 * j * j - j).natAbs + 2 * ((m : ℤ) + 2 + 2 * j).natAbs =
          (2 * (m + 1) + 1) + (2 * (-j - 1) * (-j - 1) + (-j - 1)).natAbs := by
        have h1 := quad_sub_one_nonneg j; have h2 := quad_add_one_nonneg (-j - 1)
        have h3 : (2 * j * j - j) + 2 * ((m : ℤ) + 2 + 2 * j) =
            ((2 * (m + 1) + 1 : ℕ) : ℤ) + (2 * (-j - 1) * (-j - 1) + (-j - 1)) := by
          push_cast; ring
        omega
      have hpow : q ^ (2 * j * j - j).natAbs * q ^ (2 * ((m : ℤ) + 2 + 2 * j).natAbs) =
          q ^ (2 * (m + 1) + 1) * q ^ (2 * (-j - 1) * (-j - 1) + (-j - 1)).natAbs := by
        rw [← pow_add, hexp, pow_add]
      linear_combination
        ((-1 : A) ^ j.natAbs * qBinomZ q (2 * (m : ℤ) + 1) ((m : ℤ) - 2 * (-j - 1))) * hpow
    · rw [qBinomZ_of_neg_right q _ (by omega : (m : ℤ) - 2 * (-j - 1) < 0)]; ring
  simp_rw [hstep]
  let negShift : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))
  have hfF : (Function.support fF).Finite := by
    refine ((finite_support_variantFtilde_term q m).preimage negShift.injective.injOn).subset
      fun j hj ↦ ?_
    simpa [Function.mem_support, fF, negShift, sub_eq_add_neg] using hj
  have hfZF : (Function.support fun j : ℤ ↦
      (1 + q - q ^ (2 * (m + 1))) * ((-1 : A) ^ j.natAbs * q ^ (2 * j * j - j).natAbs *
        qBinomZ q (2 * (m : ℤ) + 1) ((m : ℤ) - 2 * j)) +
        (-q ^ (2 * (m + 1) + 1)) * fF j).Finite := by
    refine ((finite_support_variantZ_term q m).union hfF).subset fun j hj ↦ ?_
    rw [Function.mem_support] at hj
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, not_or, Classical.not_not] at hnot
    exact hj (by rw [hnot.1, hnot.2, mul_zero, mul_zero, add_zero])
  rw [finsum_linear_comb _ _ _ _ hfZF (finite_support_variantX_term q m),
    finsum_linear_comb _ _ _ _ (finite_support_variantZ_term q m) hfF, one_mul,
    ← variantZ_def, ← variantX_def]
  have hsumF : (∑ᶠ j : ℤ, fF j) = variantFtilde q m := by
    rw [variantFtilde_def q m, ← finsum_comp_equiv negShift]
    exact finsum_congr fun j ↦ by simp [fF, negShift, sub_eq_add_neg]
  rw [hsumF]; ring

/-- Division-free form of `Theorem 3.1` (`\eqref{2.23}`) at $L = k + 1$ over any commutative ring
`A`:
$2 C(k + 1) = (-1; q^2)_k ((1 + q^{k + 1})(1 - q^{2 k + 2}) + q^k (1 - q^{k + 1})(1 + q^2))$. -/
theorem two_mul_variantC_succ_eq {A : Type*} [CommRing A] (q : A) (k : ℕ) :
    2 * variantC q (k + 1) =
      qPochhammer (-1) (q ^ 2) k *
        ((1 + q ^ (k + 1)) * (1 - q ^ (2 * k + 2)) + q ^ k * (1 - q ^ (k + 1)) * (1 + q ^ 2)) := by
  have hp : 2 * variantFtilde q k = qPochhammer (-1) (q ^ 2) k * (1 + q ^ (2 * k)) := by
    rw [variantFtilde_eq_qPochhammer, ← qPochhammer_neg_one_succ, qPochhammer_succ_right,
      show (q ^ 2) ^ k = q ^ (2 * k) by rw [← pow_mul]]
    ring
  rw [variantC_decomp_2_25 q (Nat.succ_pos k), Nat.succ_sub_one,
    show 2 * ((1 + q - q ^ (2 * (k + 1))) * variantZ q k -
      q ^ (2 * (k + 1) + 1) * variantFtilde q k + (q ^ (2 * (k + 1)) - q) * variantX q k) =
      (1 + q - q ^ (2 * (k + 1))) * (2 * variantZ q k) -
      q ^ (2 * (k + 1) + 1) * (2 * variantFtilde q k) +
      (q ^ (2 * (k + 1)) - q) * (2 * variantX q k) by ring,
    two_mul_variantZ_eq, hp, two_mul_variantX_eq]
  set u : A := q ^ k
  have hk1 : q ^ (k + 1) = q * u := by rw [pow_succ']
  have h2k : q ^ (2 * k) = u ^ 2 := by rw [show 2 * k = k + k by omega, pow_add]; ring
  have h2k1 : q ^ (2 * k + 1) = q * u ^ 2 := by rw [pow_succ', h2k]
  have h2k2 : q ^ (2 * (k + 1)) = q ^ 2 * u ^ 2 := by
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, h2k]
  have h2k2' : q ^ (2 * k + 2) = q ^ 2 * u ^ 2 := h2k2
  have h2k3 : q ^ (2 * (k + 1) + 1) = q ^ 3 * u ^ 2 := by
    rw [show 2 * (k + 1) + 1 = 3 + 2 * k by omega, pow_add, h2k]
  rw [hk1, h2k, h2k1, h2k2, h2k2', h2k3]
  ring

/-- Polynomial form of `Theorem 3.1` (`\eqref{2.23}`) over any commutative ring `A` for $2 \le L$:
$C(L) = (-q^2; q^2)_{L - 2} ((1 + q^L)(1 - q^{2 L}) + q^{L - 1} (1 - q^L)(1 + q^2))$. -/
theorem variantC_eq_of_two_le {A : Type*} [CommRing A] (q : A) {L : ℕ} (hL : 2 ≤ L) :
    variantC q L =
      qPochhammer (-q ^ 2) (q ^ 2) (L - 2) *
        ((1 + q ^ L) * (1 - q ^ (2 * L)) + q ^ (L - 1) * (1 - q ^ L) * (1 + q ^ 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, L = m + 2 := ⟨L - 2, by omega⟩
  have h2C := two_mul_variantC_succ_eq (Polynomial.X : ℤ[X]) (m + 1)
  rw [qPochhammer_neg_one_succ, mul_assoc, show m + 1 + 1 = m + 2 from rfl,
    show 2 * (m + 1) + 2 = 2 * (m + 2) by omega] at h2C
  have h2ne : (2 : ℤ[X]) ≠ 0 := fun h ↦ by
    have hc := congrArg (fun p : ℤ[X] ↦ p.eval 0) h; norm_num at hc
  have hpoly := mul_left_cancel₀ h2ne h2C
  have hmap := congrArg (Polynomial.aeval q).toRingHom hpoly
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_variantC, map_mul, map_qPochhammer,
    map_neg, map_pow, map_add, map_sub, map_one, Polynomial.aeval_X,
    show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega] using hmap

/-- `Theorem 3.1` (`\label{T2.1}`, `\eqref{2.23}`) for all $L \in \mathbb{N}$ over any
characteristic-zero field `K` with $q \ne 0$ and $1 + q^2 \ne 0$:
$C(L) = (-q^2; q^2)_{L - 2} ((1 + q^L)(1 - q^{2 L}) + q^{L - 1} (1 - q^L)(1 + q^2))$. -/
theorem theorem3_1_variantC_eq {K : Type*} [Field K] [CharZero K] {q : K} (hq : q ≠ 0)
    (hq2 : 1 + q ^ 2 ≠ 0) (L : ℕ) :
    variantC q L =
      qPochhammerZ (-q ^ 2) (q ^ 2) ((L : ℤ) - 2) *
        ((1 + q ^ L) * (1 - q ^ (2 * L)) + q ^ ((L : ℤ) - 1) * (1 - q ^ L) * (1 + q ^ 2)) := by
  have hfac1 : 1 - (-q ^ 2) * (q ^ 2) ^ (-1 : ℤ) ≠ 0 := by
    rw [one_sub_neg_sq_zpow_neg_one hq]; exact two_ne_zero
  rcases L with _ | _ | m
  · have hfac2 : 1 - (-q ^ 2) * (q ^ 2) ^ (-2 : ℤ) ≠ 0 := by
      have hval : 1 - (-q ^ 2) * (q ^ 2) ^ (-2 : ℤ) = (q ^ 2 + 1) / q ^ 2 := by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
        field_simp [hq]; ring
      rw [hval]
      exact div_ne_zero (by rwa [add_comm]) (pow_ne_zero 2 hq)
    refine mul_right_cancel₀ (mul_ne_zero hfac2 hfac1) ?_
    simp
  · refine mul_right_cancel₀ hfac1 ?_
    have hsucc := qPochhammerZ_succ (-q ^ 2) (q ^ 2) (pow_ne_zero 2 hq) (-1) (fun _ ↦ hfac1)
    have hC1 := two_mul_variantC_succ_eq q 0
    rw [zero_add, qPochhammer_zero, one_mul, pow_zero, pow_one, mul_zero, zero_add, one_mul] at hC1
    rw [show ((0 + 1 : ℕ) : ℤ) - 2 = -1 by omega, show ((0 + 1 : ℕ) : ℤ) - 1 = 0 by omega,
      zpow_zero, zero_add, pow_one, one_mul, mul_right_comm (qPochhammerZ (-q ^ 2) (q ^ 2) (-1)),
      ← hsucc, show (-1 : ℤ) + 1 = 0 by omega, qPochhammerZ_zero, one_mul,
      one_sub_neg_sq_zpow_neg_one hq]
    linear_combination hC1
  · rw [show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega,
      show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega,
      qPochhammerZ_natCast, zpow_natCast]
    simpa [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega] using
      variantC_eq_of_two_le q (by omega : 2 ≤ m + 2)

end Theorem3_1

end Papers.arxiv_2111_13994
