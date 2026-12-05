module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian H. A. Streib,
   "Minimal Presentation of PSL(2, Z) Using Continuant Matrices with Integer Coefficients",
   arXiv:2104.01274 (v1), https://arxiv.org/abs/2104.01274. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_01274.Continuants
public import Papers.arxiv_2104_01274.ContinuedFractions

import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Expressing `PSL(2, ℤ)` in Terms of Continuant Matrices

This module formalizes Section 3 ("Expressing $PSL(2,\mathbb{Z})$ in Terms of Continuant Matrices",
`01_ordner/04_Presentation.tex`) of Christian H. A. Streib, *Minimal Presentation of
$PSL(2,\mathbb{Z})$ Using Continuant Matrices with Integer Coefficients* (`arXiv:2104.01274v1`).
All declarations reside in `namespace Papers.arxiv_2104_01274` (names below are given relative
to that namespace).

Every element of `PSL(2, ℤ)` admits a unique negative continued fraction (NCF) continuant
presentation ending in `0` of length at least `2` whose interior entries (all entries except the
first and the last two) are at least `2`:
* when `c = A 1 0 ≠ 0`, `[A] = M(q₁, …, qₖ, m + 1, 1, 1) = M(q₁, …, qₖ, m, 0)` where
  `[[q₁, …, qₖ]] = a / c` and `m = ⌈d / c⌉`;
* when `c = 0`, `[A] = M(m + 1, 1, 1) = M(m, 0)` where `m = b / a = b / d = a * b`.

## Main declarations

* `Matrix.SpecialLinearGroup.ceil_div_eq_ceil_div_of_mul_pos`,
  `Matrix.SpecialLinearGroup.ceil_div_eq_ceil_div_of_same_sign`: ceiling equality
  `⌈(A 0 1 : ℚ) / A 0 0⌉ = ⌈(A 1 1 : ℚ) / A 1 0⌉` when `1 < |A 0 0|` and `A 0 0`, `A 1 0` share
  the same strict sign.
* `Matrix.SpecialLinearGroup.continuant_one_zero_pos_of_isNegContFractSeq`,
  `Matrix.SpecialLinearGroup.continuant_div_eq_evalNegContFract`,
  `Matrix.SpecialLinearGroup.continuant_one_one_bounds_of_isNegContFractSeq`: left-column continued
  fraction evaluation and lower-row bounds for `SpecialLinearGroup.continuant q`.
* `Matrix.ProjectiveSpecialLinearGroup.IsPresentation`,
  `Matrix.ProjectiveSpecialLinearGroup.IsNCFNormalSeq`,
  `Matrix.ProjectiveSpecialLinearGroup.IsNCFPresentation`,
  `Matrix.ProjectiveSpecialLinearGroup.isNCFNormalSeq_iff_eq_pair_or_append`,
  `Matrix.ProjectiveSpecialLinearGroup.isNCFNormalSeq_iff_append_zero`: continuant presentations
  and NCF normal-form sequences in `PSL(2, ℤ)`.
* `Matrix.ProjectiveSpecialLinearGroup.ncfPresentationSL`,
  `Matrix.ProjectiveSpecialLinearGroup.ncfPresentation`,
  `Matrix.ProjectiveSpecialLinearGroup.isNCFPresentation_ncfPresentation`,
  `Matrix.ProjectiveSpecialLinearGroup.eq_ncfPresentation_of_isNCFPresentation`,
  `Matrix.ProjectiveSpecialLinearGroup.existsUnique_isNCFPresentation`: canonical computable NCF
  presentation on `PSL(2, ℤ)` and existence/uniqueness of the NCF normal presentation.
* `Matrix.ProjectiveSpecialLinearGroup.two_le_head_ncf_iff`,
  `Matrix.ProjectiveSpecialLinearGroup.head_ncf_eq_zero_or_one_iff`,
  `Matrix.ProjectiveSpecialLinearGroup.firstSeq`,
  `Matrix.ProjectiveSpecialLinearGroup.forall_pos_firstSeq_iff`,
  `Matrix.ProjectiveSpecialLinearGroup.forall_pos_firstSeq_iff_ceil`,
  `Matrix.ProjectiveSpecialLinearGroup.pos_firstSeq_counterexample`: characterizations of the
  initial coefficient `q₁` and sharp positivity criteria for the `(…, m + 1, 1, 1)` expression.
* `Matrix.ProjectiveSpecialLinearGroup.ncfPresentation_example_seventeen_seven`,
  `Matrix.ProjectiveSpecialLinearGroup.ncfPresentation_example_neg_sixty_twentythree`,
  `Matrix.ProjectiveSpecialLinearGroup.ncfPresentation_example_neg_four_nine`: worked matrix
  examples.
* `Matrix.ProjectiveSpecialLinearGroup.mk_eq_continuant_ncf_of_all_pos_of_gt`,
  `Matrix.ProjectiveSpecialLinearGroup.mk_eq_continuant_ncf_of_neg_right_col`,
  `Matrix.ProjectiveSpecialLinearGroup.mk_eq_continuant_ncf_of_all_pos_of_lt`: positive-entry and
  alternating-column continuant corollaries.

## Source correspondence

From `01_ordner/04_Presentation.tex` (``,
`arXiv:2104.01274v1`):

* Lemma 3.1 (``, ``):
  `Matrix.SpecialLinearGroup.ceil_div_eq_ceil_div_of_mul_pos`,
  `Matrix.SpecialLinearGroup.ceil_div_eq_ceil_div_of_same_sign`.
* Theorem 3.2 (``, ``,
  ``–``):
  `Matrix.ProjectiveSpecialLinearGroup.mk_eq_continuant_ncf_append_add_one_one_one`,
  `Matrix.ProjectiveSpecialLinearGroup.mk_eq_continuant_ncf_append_zero`,
  `Matrix.ProjectiveSpecialLinearGroup.isNCFPresentation_mk_of_ne_zero`,
  `Matrix.ProjectiveSpecialLinearGroup.div_eq_mul_of_one_zero_eq_zero`,
  `Matrix.ProjectiveSpecialLinearGroup.mk_eq_continuant_add_one_one_one_of_eq_zero`,
  `Matrix.ProjectiveSpecialLinearGroup.mk_eq_continuant_pair_zero_of_eq_zero`,
  `Matrix.ProjectiveSpecialLinearGroup.isNCFPresentation_mk_of_eq_zero`,
  `Matrix.ProjectiveSpecialLinearGroup.ncfPresentation`,
  `Matrix.ProjectiveSpecialLinearGroup.isNCFPresentation_ncfPresentation`,
  `Matrix.ProjectiveSpecialLinearGroup.eq_ncfPresentation_of_isNCFPresentation`,
  `Matrix.ProjectiveSpecialLinearGroup.existsUnique_isNCFPresentation`,
  `Matrix.ProjectiveSpecialLinearGroup.two_le_head_ncf_iff`,
  `Matrix.ProjectiveSpecialLinearGroup.head_ncf_eq_zero_or_one_iff`,
  `Matrix.ProjectiveSpecialLinearGroup.head_ncf_eq_zero_or_one_iff_of_pos`,
  `Matrix.ProjectiveSpecialLinearGroup.forall_pos_firstSeq_iff`,
  `Matrix.ProjectiveSpecialLinearGroup.forall_pos_firstSeq_iff_ceil`.
* Example 3.3: `Matrix.ProjectiveSpecialLinearGroup.ncfPresentation_example_seventeen_seven`.
* Example 3.4(a), (b):
  `Matrix.ProjectiveSpecialLinearGroup.ncfPresentation_example_neg_sixty_twentythree`,
  `Matrix.ProjectiveSpecialLinearGroup.ncfPresentation_example_neg_four_nine`.
* Remark 3.5: `Matrix.ProjectiveSpecialLinearGroup.isNCFNormalSeq_iff_append_zero`.
* Corollary 3.6 (``, parts (i)–(iii)):
  `Matrix.ProjectiveSpecialLinearGroup.mk_eq_continuant_ncf_of_pos_of_gt`,
  `Matrix.ProjectiveSpecialLinearGroup.mk_eq_continuant_ncf_of_all_pos_of_gt`,
  `Matrix.ProjectiveSpecialLinearGroup.mk_eq_continuant_ncf_of_neg_right_col`,
  `Matrix.ProjectiveSpecialLinearGroup.mk_eq_continuant_ncf_of_matrix_neg_right_col`,
  `Matrix.ProjectiveSpecialLinearGroup.mk_eq_continuant_ncf_of_pos_of_lt`,
  `Matrix.ProjectiveSpecialLinearGroup.mk_eq_continuant_ncf_of_all_pos_of_lt`.

## Formalization Notes

* In `01_ordner/04_Presentation.tex` line 38 (`arXiv:2104.01274v1`), the closing remark of
  Theorem 3.2 (``) states that all coefficients in `(q₁, …, qₖ, m + 1, 1, 1)`
  (with `m = ⌈d / c⌉`) are positive iff `⌈d / c⌉` and `⌈a / c⌉` are positive, i.e., iff all
  non-zero entries of `A` have the same sign. Since the sequence contains `m + 1` rather than `m`,
  positivity requires `0 ≤ ⌈d / c⌉` (`-1 < d / c`) rather than `0 < ⌈d / c⌉`: for
  `A = [[3, -2], [2, -1]] ∈ SL(2, ℤ)`, the sequence is `[2, 2, 1, 1, 1]` with all positive
  coefficients while `⌈d / c⌉ = 0` and the entries of `±A` have mixed signs
  (`Matrix.ProjectiveSpecialLinearGroup.pos_firstSeq_counterexample`). The sharp equivalence is
  `Matrix.ProjectiveSpecialLinearGroup.forall_pos_firstSeq_iff` /
  `Matrix.ProjectiveSpecialLinearGroup.forall_pos_firstSeq_iff_ceil`.
* In `01_ordner/04_Presentation.tex` line 37 (`arXiv:2104.01274v1`), the remark states
  `q₁ ∈ {0, 1}` iff `|a| < |c|` or `a = c = 1`. On `SL(2, ℤ)` lifts of `PSL(2, ℤ)`, the negated
  lift `-A` has `a = c = -1`; the sign-invariant condition on `SL(2, ℤ)` is `|a| < |c| ∨ a = c`
  (with `a = c ↔ (a = 1 ∧ c = 1) ∨ (a = -1 ∧ c = -1)` on `SL(2, ℤ)`, reducing to `a = 1 ∧ c = 1`
  when `0 < c`), proved in `Matrix.ProjectiveSpecialLinearGroup.head_ncf_eq_zero_or_one_iff` and
  `Matrix.ProjectiveSpecialLinearGroup.head_ncf_eq_zero_or_one_iff_of_pos`.
-/

public section

open scoped MatrixGroups

namespace Papers.arxiv_2104_01274.Matrix.SpecialLinearGroup

open _root_.Matrix _root_.Matrix.SpecialLinearGroup

/-! ### Ceiling Equality and Negative Continued Fraction Continuants in `SL(2, ℤ)` -/

/-- If the two left-column entries of `A ∈ SL(2, ℤ)` are equal, then both equal `1` or both equal
`-1`. -/
theorem col_zero_eq_iff (A : SL(2, ℤ)) :
    A 0 0 = A 1 0 ↔ (A 0 0 = 1 ∧ A 1 0 = 1) ∨ (A 0 0 = -1 ∧ A 1 0 = -1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega⟩
  have hdet := A.fin_two_mul_sub_mul_eq_one
  rw [← h] at hdet
  have hunit : IsUnit (A 0 0) := IsUnit.of_mul_eq_one (A 1 1 - A 0 1) (by linarith)
  rcases Int.isUnit_iff.mp hunit with h1 | h1
  · exact Or.inl ⟨h1, h ▸ h1⟩
  · exact Or.inr ⟨h1, h ▸ h1⟩

/-- If `A ∈ SL(2, ℤ)` satisfies `1 < |A 0 0|` and `0 < A 0 0 * A 1 0`, then
`⌈(A 0 1 : ℚ) / A 0 0⌉ = ⌈(A 1 1 : ℚ) / A 1 0⌉`. -/
theorem ceil_div_eq_ceil_div_of_mul_pos (A : SL(2, ℤ)) (ha : 1 < |A 0 0|)
    (hac : 0 < A 0 0 * A 1 0) :
    ⌈(A 0 1 : ℚ) / A 0 0⌉ = ⌈(A 1 1 : ℚ) / A 1 0⌉ := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := A.fin_two_mul_sub_mul_eq_one
  have ha0 : A 0 0 ≠ 0 := fun h ↦ by simp [h] at hac
  have hc0 : A 1 0 ≠ 0 := fun h ↦ by simp [h] at hac
  have hac_q : (0 : ℚ) < (A 0 0 : ℚ) * A 1 0 := by exact_mod_cast hac
  have ha0_q : (A 0 0 : ℚ) ≠ 0 := by exact_mod_cast ha0
  have hc0_q : (A 1 0 : ℚ) ≠ 0 := by exact_mod_cast hc0
  have hdiff : (A 1 1 : ℚ) / A 1 0 - (A 0 1 : ℚ) / A 0 0 = 1 / ((A 0 0 : ℚ) * A 1 0) := by
    field_simp [ha0_q, hc0_q]
    have hdet_q : (A 0 0 : ℚ) * A 1 1 - (A 0 1 : ℚ) * A 1 0 = 1 := by exact_mod_cast hdet
    linarith
  have hlt_frac : (A 0 1 : ℚ) / A 0 0 < (A 1 1 : ℚ) / A 1 0 := by
    linarith [one_div_pos.mpr hac_q]
  by_contra hne
  have hlt_ceil : ⌈(A 0 1 : ℚ) / A 0 0⌉ < ⌈(A 1 1 : ℚ) / A 1 0⌉ :=
    lt_of_le_of_ne (Int.ceil_mono hlt_frac.le) hne
  set n : ℤ := ⌈(A 0 1 : ℚ) / A 0 0⌉
  have hn_lo : (A 0 1 : ℚ) / A 0 0 ≤ n := Int.le_ceil _
  have hn_hi : (n : ℚ) < (A 1 1 : ℚ) / A 1 0 := by
    by_contra hnot
    exact absurd (Int.ceil_le.mpr (not_lt.mp hnot)) (not_le.mpr hlt_ceil)
  have hlo_z : A 0 1 * A 1 0 ≤ n * A 0 0 * A 1 0 := by
    exact_mod_cast (show (A 0 1 : ℚ) * A 1 0 ≤ (n : ℚ) * A 0 0 * A 1 0 by
      have h1 := mul_le_mul_of_nonneg_right hn_lo hac_q.le
      have h2 : (A 0 1 : ℚ) / A 0 0 * ((A 0 0 : ℚ) * A 1 0) = (A 0 1 : ℚ) * A 1 0 := by
        field_simp [ha0_q]
      linarith)
  have hhi_z : n * A 0 0 * A 1 0 < A 0 0 * A 1 1 := by
    exact_mod_cast (show (n : ℚ) * A 0 0 * A 1 0 < (A 0 0 : ℚ) * A 1 1 by
      have h1 := mul_lt_mul_of_pos_right hn_hi hac_q
      have h2 : (A 1 1 : ℚ) / A 1 0 * ((A 0 0 : ℚ) * A 1 0) = (A 0 0 : ℚ) * A 1 1 := by
        field_simp [hc0_q]
      linarith)
  have heq_mul : (A 0 1 - n * A 0 0) * A 1 0 = 0 := by linarith
  have hb_eq : A 0 1 = n * A 0 0 := sub_eq_zero.mp ((mul_eq_zero.mp heq_mul).resolve_right hc0)
  have hunit_eq : A 0 0 * (A 1 1 - n * A 1 0) = 1 := by linear_combination hdet + A 1 0 * hb_eq
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hunit_eq) with h1 | h1 <;>
    (rw [h1] at ha; norm_num at ha)

/-- If `A ∈ SL(2, ℤ)` satisfies `1 < |A 0 0|` and `A 0 0`, `A 1 0` have the same strict sign,
then `⌈(A 0 1 : ℚ) / A 0 0⌉ = ⌈(A 1 1 : ℚ) / A 1 0⌉`. -/
theorem ceil_div_eq_ceil_div_of_same_sign (A : SL(2, ℤ)) (ha : 1 < |A 0 0|)
    (hsign : (0 < A 0 0 ∧ 0 < A 1 0) ∨ (A 0 0 < 0 ∧ A 1 0 < 0)) :
    ⌈(A 0 1 : ℚ) / A 0 0⌉ = ⌈(A 1 1 : ℚ) / A 1 0⌉ :=
  ceil_div_eq_ceil_div_of_mul_pos A ha (mul_pos_iff.mpr hsign)

private lemma matrix_continuant_tail_invariant {t : List ℤ} (hne : t ≠ [])
    (ht : ∀ x ∈ t, 2 ≤ x) :
    let M := Matrix.continuant t
    1 ≤ M 1 0 ∧ M 1 0 < M 0 0 ∧ M 0 1 < M 1 1 ∧ M 1 1 ≤ 0 ∧
      1 ≤ M 1 0 + M 1 1 ∧ M 1 0 + M 1 1 ≤ M 0 0 + M 0 1 ∧
      (M 0 0 : ℚ) / M 1 0 = Rat.evalNegContFract t := by
  induction t with
  | nil => exact absurd rfl hne
  | cons d u ih =>
    have hd : 2 ≤ d := ht d List.mem_cons_self
    rcases u with _ | ⟨e, rest⟩
    · simp only [Matrix.continuant_cons, Matrix.continuant_nil, mul_one,
        Matrix.singleContinuant_apply_zero_zero, Matrix.singleContinuant_apply_zero_one,
        Matrix.singleContinuant_apply_one_zero, Matrix.singleContinuant_apply_one_one,
        Rat.evalNegContFract_singleton, Int.cast_one, div_one]
      exact ⟨le_rfl, by omega, by omega, le_rfl, by omega, by omega, trivial⟩
    · have hu_mem : ∀ x ∈ e :: rest, 2 ≤ x := fun x hx ↦ ht x (List.mem_cons_of_mem d hx)
      obtain ⟨hc1, hca, hbd, hd0, hsum1, hsum_le, hrat⟩ := ih (List.cons_ne_nil e rest) hu_mem
      set U := Matrix.continuant (e :: rest)
      have hM : Matrix.continuant (d :: e :: rest) =
          Matrix.of ![![d * U 0 0 - U 1 0, d * U 0 1 - U 1 1], ![U 0 0, U 0 1]] := by
        rw [Matrix.continuant_cons, Matrix.singleContinuant_mul]
      simp only [hM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hu00_pos : (0 : ℚ) < U 0 0 := by exact_mod_cast (by omega : 0 < U 0 0)
      refine ⟨by omega, by nlinarith, by nlinarith, by omega, by omega, by nlinarith, ?_⟩
      rw [Rat.evalNegContFract_cons_cons, ← hrat, one_div_div]
      field_simp [hu00_pos.ne']
      push_cast; ring

private lemma continuant_ncf_props {q : List ℤ} (hq : Rat.IsNegContFractSeq q) :
    0 < (continuant q) 1 0 ∧
      ((continuant q) 0 0 : ℚ) / (continuant q) 1 0 = Rat.evalNegContFract q ∧
      -(continuant q) 1 0 < (continuant q) 1 1 ∧ (continuant q) 1 1 ≤ 0 := by
  rw [Rat.isNegContFractSeq_iff] at hq
  rcases q with _ | ⟨q₁, tail⟩
  · exact absurd rfl hq.1
  rw [coe_continuant]
  rcases tail with _ | ⟨q₂, rest⟩
  · simp only [Matrix.continuant_cons, Matrix.continuant_nil, mul_one,
      Matrix.singleContinuant_apply_zero_zero, Matrix.singleContinuant_apply_one_zero,
      Matrix.singleContinuant_apply_one_one, Rat.evalNegContFract_singleton, Int.cast_one, div_one]
    exact ⟨zero_lt_one, trivial, by omega, le_rfl⟩
  · obtain ⟨hc1, hca, hbd, hd0, hsum1, hsum_le, hrat⟩ :=
      matrix_continuant_tail_invariant (List.cons_ne_nil q₂ rest) hq.2
    set U := Matrix.continuant (q₂ :: rest)
    have hM : Matrix.continuant (q₁ :: q₂ :: rest) =
        Matrix.of ![![q₁ * U 0 0 - U 1 0, q₁ * U 0 1 - U 1 1], ![U 0 0, U 0 1]] := by
      rw [Matrix.continuant_cons, Matrix.singleContinuant_mul]
    simp only [hM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hu00_pos : (0 : ℚ) < U 0 0 := by exact_mod_cast (by omega : 0 < U 0 0)
    refine ⟨by omega, ?_, by omega, by omega⟩
    rw [Rat.evalNegContFract_cons_cons, ← hrat, one_div_div]
    field_simp [hu00_pos.ne']
    push_cast; ring

/-- For any valid negative continued fraction sequence `q`, the `(1, 0)` entry of
`SpecialLinearGroup.continuant q` is strictly positive. -/
theorem continuant_one_zero_pos_of_isNegContFractSeq {q : List ℤ} (hq : Rat.IsNegContFractSeq q) :
    0 < (continuant q) 1 0 :=
  (continuant_ncf_props hq).1

/-- For any valid negative continued fraction sequence `q`, the ratio of the left-column entries of
`SpecialLinearGroup.continuant q` equals `Rat.evalNegContFract q`. -/
theorem continuant_div_eq_evalNegContFract {q : List ℤ} (hq : Rat.IsNegContFractSeq q) :
    ((continuant q) 0 0 : ℚ) / (continuant q) 1 0 = Rat.evalNegContFract q :=
  (continuant_ncf_props hq).2.1

/-- For any valid negative continued fraction sequence `q`, the lower-row entries of
`SpecialLinearGroup.continuant q` satisfy `-(continuant q) 1 0 < (continuant q) 1 1 ≤ 0`. -/
theorem continuant_one_one_bounds_of_isNegContFractSeq {q : List ℤ}
    (hq : Rat.IsNegContFractSeq q) :
    -(continuant q) 1 0 < (continuant q) 1 1 ∧ (continuant q) 1 1 ≤ 0 :=
  (continuant_ncf_props hq).2.2

end Papers.arxiv_2104_01274.Matrix.SpecialLinearGroup

namespace Papers.arxiv_2104_01274.Matrix.ProjectiveSpecialLinearGroup

open _root_.Matrix _root_.Matrix.ProjectiveSpecialLinearGroup

/-! ### Continuant Presentations and NCF Normal Form in `PSL(2, ℤ)` -/

/-- A nonempty integer sequence `c` is a **continuant presentation** of `g ∈ PSL(2, ℤ)` if
`continuant c = g`. -/
def IsPresentation (g : PSL(2, ℤ)) (c : List ℤ) : Prop :=
  c ≠ [] ∧ continuant c = g

/-- Defining equivalence for `Matrix.ProjectiveSpecialLinearGroup.IsPresentation`. -/
theorem isPresentation_def (g : PSL(2, ℤ)) (c : List ℤ) :
    IsPresentation g c ↔ c ≠ [] ∧ continuant c = g := by rfl

@[simp, grind =]
theorem isPresentation_iff (g : PSL(2, ℤ)) (c : List ℤ) :
    IsPresentation g c ↔ c ≠ [] ∧ continuant c = g := by rfl

/-- Every continuant presentation is a nonempty list. -/
theorem IsPresentation.ne_nil {g : PSL(2, ℤ)} {c : List ℤ} (h : IsPresentation g c) : c ≠ [] := h.1

/-- A continuant presentation of `g` evaluates to `g` under `continuant`. -/
theorem IsPresentation.continuant_eq {g : PSL(2, ℤ)} {c : List ℤ} (h : IsPresentation g c) :
    continuant c = g := h.2

/-- Every nonempty integer list `c` is a presentation of `continuant c`. -/
theorem isPresentation_continuant_of_ne_nil {c : List ℤ} (hc : c ≠ []) :
    IsPresentation (continuant c) c := ⟨hc, rfl⟩

/-- An integer sequence `c` is in **negative continued fraction (NCF) normal form** if it has
length at least `2`, ends with `0`, and every entry strictly between the first entry and the last
two entries is at least `2`. -/
def IsNCFNormalSeq (c : List ℤ) : Prop :=
  2 ≤ c.length ∧ c.getLast? = some 0 ∧ ∀ i (hi : i + 2 < c.length), 1 ≤ i → 2 ≤ c[i]

/-- Defining equivalence for `Matrix.ProjectiveSpecialLinearGroup.IsNCFNormalSeq`. -/
theorem isNCFNormalSeq_def (c : List ℤ) :
    IsNCFNormalSeq c ↔
      2 ≤ c.length ∧ c.getLast? = some 0 ∧ ∀ i (hi : i + 2 < c.length), 1 ≤ i → 2 ≤ c[i] := by rfl

@[simp, grind =]
theorem isNCFNormalSeq_iff (c : List ℤ) :
    IsNCFNormalSeq c ↔
      2 ≤ c.length ∧ c.getLast? = some 0 ∧ ∀ i (hi : i + 2 < c.length), 1 ≤ i → 2 ≤ c[i] := by rfl

/-- Every pair `[m, 0]` is in NCF normal form. -/
theorem isNCFNormalSeq_pair_zero (m : ℤ) : IsNCFNormalSeq [m, 0] :=
  ⟨by simp, by simp, fun _ hi _ ↦ by simp at hi⟩

/-- Appending `[m, 0]` to any valid negative continued fraction sequence produces an NCF normal
sequence. -/
theorem isNCFNormalSeq_append_pair_zero {q : List ℤ} (hq : Rat.IsNegContFractSeq q) (m : ℤ) :
    IsNCFNormalSeq (q ++ [m, 0]) := by
  rw [Rat.isNegContFractSeq_iff] at hq
  rcases q with _ | ⟨q₁, tail⟩
  · exact absurd rfl hq.1
  refine ⟨by simp, ?_, fun i hi hi1 ↦ ?_⟩
  · rw [List.getLast?_append_of_ne_nil _ (by simp : ([m, 0] : List ℤ) ≠ [])]; rfl
  · simp only [List.length_cons, List.length_append, List.length_nil] at hi
    have hlt : i < (q₁ :: tail).length := by simp; omega
    rw [List.getElem_append_left hlt]
    rcases i with _ | j
    · omega
    · have hj : j < tail.length := by simp at hlt; omega
      exact hq.2 tail[j] (List.getElem_mem hj)

/-- Decomposition of NCF normal sequences: `IsNCFNormalSeq c` holds if and only if either
`c = [m, 0]` for some `m : ℤ` or `c = q ++ [m, 0]` for some valid negative continued fraction
sequence `q` and integer `m`. -/
theorem isNCFNormalSeq_iff_eq_pair_or_append (c : List ℤ) :
    IsNCFNormalSeq c ↔
      (∃ m : ℤ, c = [m, 0]) ∨
        ∃ q : List ℤ, ∃ m : ℤ, Rat.IsNegContFractSeq q ∧ c = q ++ [m, 0] := by
  constructor
  · rintro ⟨hlen, hlast, hmid⟩
    have hc_ne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast_eq : c.getLast hc_ne = 0 :=
      Option.some.inj ((List.getLast?_eq_some_getLast hc_ne).symm.trans hlast)
    set u := c.dropLast
    have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by simp [u, List.length_dropLast]; omega)
    have hc_u : c = u ++ [0] := hlast_eq ▸ (List.dropLast_append_getLast hc_ne).symm
    set q := u.dropLast
    set m := u.getLast hu_ne
    have hc_qm : c = q ++ [m, 0] := by
      rw [hc_u, ← List.dropLast_append_getLast hu_ne, List.append_assoc]; rfl
    rcases q with _ | ⟨q₁, tail⟩
    · exact Or.inl ⟨m, by simpa using hc_qm⟩
    · refine Or.inr ⟨q₁ :: tail, m, (Rat.isNegContFractSeq_iff _).mpr ⟨List.cons_ne_nil _ _, ?_⟩,
        hc_qm⟩
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (by simpa using hx : x ∈ tail)
      have hi2 : (j + 1) + 2 < c.length := by
        simp only [hc_qm, List.length_cons, List.length_append, List.length_nil]; omega
      have hge := hmid (j + 1) hi2 (by omega)
      have hget : c[j + 1]'(by omega) = tail[j] := by
        simp only [hc_qm]; rw [List.getElem_append_left (by simp only [List.length_cons]; omega)]
        rfl
      rwa [hget] at hge
  · rintro (⟨m, rfl⟩ | ⟨q, m, hq, rfl⟩)
    · exact isNCFNormalSeq_pair_zero m
    · exact isNCFNormalSeq_append_pair_zero hq m

/-- Unified empty-or-NCF prefix characterization of `IsNCFNormalSeq` (corresponding to interpreting
the `c = 0` case as the empty continued fraction prefix `q = []`). -/
theorem isNCFNormalSeq_iff_append_zero (c : List ℤ) :
    IsNCFNormalSeq c ↔
      ∃ q : List ℤ, ∃ m : ℤ, (q = [] ∨ Rat.IsNegContFractSeq q) ∧ c = q ++ [m, 0] := by
  rw [isNCFNormalSeq_iff_eq_pair_or_append]
  exact ⟨fun h ↦ h.elim (fun ⟨m, hm⟩ ↦ ⟨[], m, Or.inl rfl, hm⟩)
      fun ⟨q, m, hq, hm⟩ ↦ ⟨q, m, Or.inr hq, hm⟩,
    fun ⟨q, m, hq, hm⟩ ↦ hq.elim (fun h0 ↦ Or.inl ⟨m, by simpa [h0] using hm⟩)
      fun hncf ↦ Or.inr ⟨q, m, hncf, hm⟩⟩

/-- A sequence `c` is the **negative continued fraction (NCF) presentation** of `g ∈ PSL(2, ℤ)` if
`c` presents `g` and satisfies `IsNCFNormalSeq c`. -/
def IsNCFPresentation (g : PSL(2, ℤ)) (c : List ℤ) : Prop :=
  IsPresentation g c ∧ IsNCFNormalSeq c

/-- Defining equivalence for `Matrix.ProjectiveSpecialLinearGroup.IsNCFPresentation`. -/
theorem isNCFPresentation_def (g : PSL(2, ℤ)) (c : List ℤ) :
    IsNCFPresentation g c ↔ IsPresentation g c ∧ IsNCFNormalSeq c := by rfl

@[simp, grind =]
theorem isNCFPresentation_iff (g : PSL(2, ℤ)) (c : List ℤ) :
    IsNCFPresentation g c ↔ IsPresentation g c ∧ IsNCFNormalSeq c := by rfl

/-- Underlying presentation of an NCF presentation. -/
theorem IsNCFPresentation.isPresentation {g : PSL(2, ℤ)} {c : List ℤ}
    (h : IsNCFPresentation g c) : IsPresentation g c := h.1

/-- Normal-form property of an NCF presentation. -/
theorem IsNCFPresentation.isNCFNormalSeq {g : PSL(2, ℤ)} {c : List ℤ}
    (h : IsNCFPresentation g c) : IsNCFNormalSeq c := h.2

/-! ### Existence and Uniqueness of the NCF Presentation -/

private lemma sl_continuant_mul_T_zpow_props {q : List ℤ} (hq : Rat.IsNegContFractSeq q) (m : ℤ) :
    let C : SL(2, ℤ) := SpecialLinearGroup.continuant q * ModularGroup.T ^ m
    SpecialLinearGroup.continuant (q ++ [m, 0]) = -C ∧
      0 < C 1 0 ∧
      (C 0 0 : ℚ) / C 1 0 = Rat.evalNegContFract q ∧
      ⌈(C 1 1 : ℚ) / C 1 0⌉ = m := by
  set Q := SpecialLinearGroup.continuant q
  set C : SL(2, ℤ) := Q * ModularGroup.T ^ m
  have hc_pos : 0 < Q 1 0 := SpecialLinearGroup.continuant_one_zero_pos_of_isNegContFractSeq hq
  have hdiv : (Q 0 0 : ℚ) / Q 1 0 = Rat.evalNegContFract q :=
    SpecialLinearGroup.continuant_div_eq_evalNegContFract hq
  obtain ⟨hd_lo, hd_hi⟩ := SpecialLinearGroup.continuant_one_one_bounds_of_isNegContFractSeq hq
  have hcont : SpecialLinearGroup.continuant (q ++ [m, 0]) = -C := by
    rw [SpecialLinearGroup.continuant_append, SpecialLinearGroup.continuant_pair_zero, mul_neg]
  have hC : C 0 0 = Q 0 0 ∧ C 1 0 = Q 1 0 ∧ C 1 1 = Q 1 0 * m + Q 1 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [C, SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
        Fin.sum_univ_two]
  refine ⟨hcont, hC.2.1 ▸ hc_pos, by rw [hC.1, hC.2.1, hdiv], ?_⟩
  rw [hC.2.2, hC.2.1]
  have hq10_pos : (0 : ℚ) < Q 1 0 := by exact_mod_cast hc_pos
  have hsplit : ((Q 1 0 * m + Q 1 1 : ℤ) : ℚ) / Q 1 0 = (m : ℚ) + (Q 1 1 : ℚ) / Q 1 0 := by
    field_simp [hq10_pos.ne']; push_cast; ring
  rw [hsplit]
  refine Int.ceil_eq_iff.mpr ⟨?_, ?_⟩
  · have h1 : (-1 : ℚ) < (Q 1 1 : ℚ) / Q 1 0 := by
      rw [lt_div_iff₀ hq10_pos]
      linarith [show -(Q 1 0 : ℚ) < Q 1 1 by exact_mod_cast (show -Q 1 0 < Q 1 1 by omega)]
    linarith
  · have h2 : (Q 1 1 : ℚ) / Q 1 0 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hd_hi) hq10_pos.le
    linarith

private lemma sl_eq_T_zpow_of_col_zero {D : SL(2, ℤ)} (h00 : D 0 0 = 1) (h10 : D 1 0 = 0) :
    D = ModularGroup.T ^ (D 0 1) := by
  have hdet := D.fin_two_mul_sub_mul_eq_one
  rw [h00, h10] at hdet
  have h11 : D 1 1 = 1 := by linarith
  ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, h00, h10, h11]

private lemma sl_col_zero_eq_of_pos_of_div_eq {P B : SL(2, ℤ)} (hP : 0 < P 1 0) (hB : 0 < B 1 0)
    (hdiv : (P 0 0 : ℚ) / P 1 0 = (B 0 0 : ℚ) / B 1 0) :
    P 0 0 = B 0 0 ∧ P 1 0 = B 1 0 := by
  have hP0 : (P 1 0 : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
  have hB0 : (B 1 0 : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  have hmul : P 0 0 * B 1 0 = B 0 0 * P 1 0 := by
    exact_mod_cast (show (P 0 0 : ℚ) * B 1 0 = (B 0 0 : ℚ) * P 1 0 by
      field_simp [hP0, hB0] at hdiv; linarith)
  have hcopP : IsCoprime (P 1 0) (P 0 0) :=
    ⟨-P 0 1, P 1 1, by linear_combination P.fin_two_mul_sub_mul_eq_one⟩
  have hcopB : IsCoprime (B 1 0) (B 0 0) :=
    ⟨-B 0 1, B 1 1, by linear_combination B.fin_two_mul_sub_mul_eq_one⟩
  have hc_eq : P 1 0 = B 1 0 :=
    Int.dvd_antisymm hP.le hB.le
      (hcopP.dvd_of_dvd_mul_left ⟨B 0 0, by linarith⟩)
      (hcopB.dvd_of_dvd_mul_left ⟨P 0 0, by linarith⟩)
  rw [hc_eq] at hmul
  exact ⟨mul_right_cancel₀ hB.ne' hmul, hc_eq⟩

private lemma diag_eq_of_one_zero_eq_zero {A : SL(2, ℤ)} (hc : A 1 0 = 0) :
    (A 0 0 = 1 ∧ A 1 1 = 1) ∨ (A 0 0 = -1 ∧ A 1 1 = -1) := by
  have hdet := A.fin_two_mul_sub_mul_eq_one
  rw [hc] at hdet
  have hunit : IsUnit (A 0 0) := IsUnit.of_mul_eq_one (A 1 1) (by linarith)
  rcases Int.isUnit_iff.mp hunit with h1 | h1
  · rw [h1] at hdet; exact Or.inl ⟨h1, by linarith⟩
  · rw [h1] at hdet; exact Or.inr ⟨h1, by linarith⟩

/-- For `A ∈ SL(2, ℤ)` with `A 1 0 ≠ 0`, `[A] = continuant (q ++ [m, 0])` in `PSL(2, ℤ)`, where
`q = Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0)` and `m = ⌈(A 1 1 : ℚ) / A 1 0⌉`. -/
theorem mk_eq_continuant_ncf_append_zero (A : SL(2, ℤ)) (hc : A 1 0 ≠ 0) :
    (A : PSL(2, ℤ)) =
      continuant (Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0) ++
        [⌈(A 1 1 : ℚ) / A 1 0⌉, 0]) := by
  set B : SL(2, ℤ) := if 0 < A 1 0 then A else -A
  have hB_pos : 0 < B 1 0 := by
    by_cases h : 0 < A 1 0
    · simp [B, h]
    · have hlt : A 1 0 < 0 := lt_of_le_of_ne (not_lt.mp h) hc
      simp [B, h]; omega
  have hB_mk : (B : PSL(2, ℤ)) = (A : PSL(2, ℤ)) := by by_cases h : 0 < A 1 0 <;> simp [B, h]
  have hB_div0 : (B 0 0 : ℚ) / B 1 0 = (A 0 0 : ℚ) / A 1 0 := by
    by_cases h : 0 < A 1 0 <;> simp [B, h, neg_div_neg_eq]
  have hB_div1 : (B 1 1 : ℚ) / B 1 0 = (A 1 1 : ℚ) / A 1 0 := by
    by_cases h : 0 < A 1 0 <;> simp [B, h, neg_div_neg_eq]
  set q := Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0)
  have hq : Rat.IsNegContFractSeq q := Rat.isNegContFractSeq_negContFractOfRat _
  set Q := SpecialLinearGroup.continuant q
  have hQ_pos : 0 < Q 1 0 := SpecialLinearGroup.continuant_one_zero_pos_of_isNegContFractSeq hq
  have hQ_div : (Q 0 0 : ℚ) / Q 1 0 = (B 0 0 : ℚ) / B 1 0 := by
    rw [SpecialLinearGroup.continuant_div_eq_evalNegContFract hq, hB_div0]
    exact Rat.evalNegContFract_negContFractOfRat _
  obtain ⟨h00, h10⟩ := sl_col_zero_eq_of_pos_of_div_eq hQ_pos hB_pos hQ_div
  set D : SL(2, ℤ) := Q⁻¹ * B
  have hD00 : D 0 0 = 1 := by
    change ((Q⁻¹ * B : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      SpecialLinearGroup.inv_apply_zero_zero, SpecialLinearGroup.inv_apply_zero_one, ← h00, ← h10]
    linear_combination Q.fin_two_mul_sub_mul_eq_one
  have hD10 : D 1 0 = 0 := by
    change ((Q⁻¹ * B : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      SpecialLinearGroup.inv_apply_one_zero, SpecialLinearGroup.inv_apply_one_one, ← h00, ← h10]
    ring
  have hB_eq : B = Q * ModularGroup.T ^ (D 0 1) := by
    rw [← sl_eq_T_zpow_of_col_zero hD00 hD10]; simp [D]
  obtain ⟨hcont_neg, _, _, hceil_eq⟩ := sl_continuant_mul_T_zpow_props hq (D 0 1)
  have hm_eq : D 0 1 = ⌈(A 1 1 : ℚ) / A 1 0⌉ := by rw [← hB_div1, hB_eq]; exact hceil_eq.symm
  rw [← hB_mk, ← hm_eq, ← mk_continuant, hcont_neg, mk_neg, ← hB_eq]

/-- For `A ∈ SL(2, ℤ)` with `A 1 0 ≠ 0`, `[A] = continuant (q ++ [m + 1, 1, 1])` in `PSL(2, ℤ)`,
where `q = Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0)` and `m = ⌈(A 1 1 : ℚ) / A 1 0⌉`. -/
theorem mk_eq_continuant_ncf_append_add_one_one_one (A : SL(2, ℤ)) (hc : A 1 0 ≠ 0) :
    (A : PSL(2, ℤ)) =
      continuant (Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0) ++
        [⌈(A 1 1 : ℚ) / A 1 0⌉ + 1, 1, 1]) := by
  rw [mk_eq_continuant_ncf_append_zero A hc, continuant_append, continuant_append,
    continuant_add_one_one_one_eq_pair_zero]

/-- For `A ∈ SL(2, ℤ)` with `A 1 0 ≠ 0`, `q ++ [⌈(A 1 1 : ℚ) / A 1 0⌉, 0]` is an NCF presentation
of `(A : PSL(2, ℤ))`. -/
theorem isNCFPresentation_mk_of_ne_zero (A : SL(2, ℤ)) (hc : A 1 0 ≠ 0) :
    IsNCFPresentation (A : PSL(2, ℤ))
      (Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0) ++ [⌈(A 1 1 : ℚ) / A 1 0⌉, 0]) :=
  ⟨⟨by simp, (mk_eq_continuant_ncf_append_zero A hc).symm⟩,
    isNCFNormalSeq_append_pair_zero (Rat.isNegContFractSeq_negContFractOfRat _) _⟩

/-- For an upper-triangular matrix `A ∈ SL(2, ℤ)` (`A 1 0 = 0`), the diagonal entries satisfy
`A 0 0 = A 1 1` and `(A 0 1 : ℚ) / A 0 0 = (A 0 1 : ℚ) / A 1 1 = A 0 0 * A 0 1`. -/
theorem div_eq_mul_of_one_zero_eq_zero (A : SL(2, ℤ)) (hc : A 1 0 = 0) :
    (A 0 1 : ℚ) / A 0 0 = ((A 0 0 * A 0 1 : ℤ) : ℚ) ∧
      (A 0 1 : ℚ) / A 1 1 = ((A 0 0 * A 0 1 : ℤ) : ℚ) := by
  rcases diag_eq_of_one_zero_eq_zero hc with ⟨h1, hd⟩ | ⟨h1, hd⟩ <;> simp [h1, hd, div_neg]

/-- For `A ∈ SL(2, ℤ)` with `A 1 0 = 0`, `[A] = continuant [A 0 0 * A 0 1, 0]` in `PSL(2, ℤ)`. -/
theorem mk_eq_continuant_pair_zero_of_eq_zero (A : SL(2, ℤ)) (hc : A 1 0 = 0) :
    (A : PSL(2, ℤ)) = continuant [A 0 0 * A 0 1, 0] := by
  rw [← mk_continuant, SpecialLinearGroup.continuant_pair_zero, mk_neg]
  rcases diag_eq_of_one_zero_eq_zero hc with ⟨h1, hd⟩ | ⟨h1, hd⟩
  · congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, h1, hc, hd]
  · rw [← mk_neg (ModularGroup.T ^ (A 0 0 * A 0 1))]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, h1, hc, hd]

/-- For `A ∈ SL(2, ℤ)` with `A 1 0 = 0`, `[A] = continuant [A 0 0 * A 0 1 + 1, 1, 1]` in
`PSL(2, ℤ)`. -/
theorem mk_eq_continuant_add_one_one_one_of_eq_zero (A : SL(2, ℤ)) (hc : A 1 0 = 0) :
    (A : PSL(2, ℤ)) = continuant [A 0 0 * A 0 1 + 1, 1, 1] := by
  rw [mk_eq_continuant_pair_zero_of_eq_zero A hc, continuant_add_one_one_one_eq_pair_zero]

/-- For `A ∈ SL(2, ℤ)` with `A 1 0 = 0`, `[A 0 0 * A 0 1, 0]` is an NCF presentation of
`(A : PSL(2, ℤ))`. -/
theorem isNCFPresentation_mk_of_eq_zero (A : SL(2, ℤ)) (hc : A 1 0 = 0) :
    IsNCFPresentation (A : PSL(2, ℤ)) [A 0 0 * A 0 1, 0] :=
  ⟨⟨by simp, (mk_eq_continuant_pair_zero_of_eq_zero A hc).symm⟩, isNCFNormalSeq_pair_zero _⟩

/-- Canonical computable negative continued fraction presentation sequence associated to a lift
`A ∈ SL(2, ℤ)`. -/
def ncfPresentationSL (A : SL(2, ℤ)) : List ℤ :=
  if A 1 0 = 0 then [A 0 0 * A 0 1, 0]
  else Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0) ++ [⌈(A 1 1 : ℚ) / A 1 0⌉, 0]

/-- Defining formula for `Matrix.ProjectiveSpecialLinearGroup.ncfPresentationSL`. -/
theorem ncfPresentationSL_def (A : SL(2, ℤ)) :
    ncfPresentationSL A =
      if A 1 0 = 0 then [A 0 0 * A 0 1, 0]
      else Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0) ++ [⌈(A 1 1 : ℚ) / A 1 0⌉, 0] := by rfl

/-- Evaluation of `ncfPresentationSL A` when `A 1 0 = 0`. -/
theorem ncfPresentationSL_of_eq_zero (A : SL(2, ℤ)) (hc : A 1 0 = 0) :
    ncfPresentationSL A = [A 0 0 * A 0 1, 0] := by simp [ncfPresentationSL, hc]

/-- Evaluation of `ncfPresentationSL A` when `A 1 0 ≠ 0`. -/
theorem ncfPresentationSL_of_ne_zero (A : SL(2, ℤ)) (hc : A 1 0 ≠ 0) :
    ncfPresentationSL A =
      Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0) ++ [⌈(A 1 1 : ℚ) / A 1 0⌉, 0] := by
  simp [ncfPresentationSL, hc]

/-- Negating `A ∈ SL(2, ℤ)` leaves `ncfPresentationSL` invariant. -/
@[simp, grind =]
theorem ncfPresentationSL_neg (A : SL(2, ℤ)) :
    ncfPresentationSL (-A) = ncfPresentationSL A := by
  by_cases hc : A 1 0 = 0
  · have hc' : (-A : SL(2, ℤ)) 1 0 = 0 := by change -A 1 0 = 0; omega
    rw [ncfPresentationSL_of_eq_zero (-A) hc', ncfPresentationSL_of_eq_zero A hc]
    change [-A 0 0 * -A 0 1, 0] = [A 0 0 * A 0 1, 0]; ring_nf
  · have hc' : (-A : SL(2, ℤ)) 1 0 ≠ 0 := by change -A 1 0 ≠ 0; omega
    rw [ncfPresentationSL_of_ne_zero (-A) hc', ncfPresentationSL_of_ne_zero A hc]
    change Rat.negContFractOfRat ((-A 0 0 : ℤ) / (-A 1 0 : ℤ)) ++
        [⌈((-A 1 1 : ℤ) : ℚ) / (-A 1 0 : ℤ)⌉, 0] = _
    simp [neg_div_neg_eq]

/-- Canonical computable negative continued fraction presentation of an element `g ∈ PSL(2, ℤ)`. -/
def ncfPresentation (g : PSL(2, ℤ)) : List ℤ :=
  Quotient.liftOn' g ncfPresentationSL fun A B hAB ↦ by
    have hmem : A⁻¹ * B ∈ Subgroup.center SL(2, ℤ) := QuotientGroup.leftRel_apply.mp hAB
    rcases SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hmem with h1 | h1
    · rw [(inv_mul_eq_one.mp h1).symm]
    · have hBA : B = -A := by
        calc
          B = A * (A⁻¹ * B) := (mul_inv_cancel_left A B).symm
          _ = A * (-1) := by rw [h1]
          _ = -A := mul_neg_one A
      rw [hBA, ncfPresentationSL_neg]

@[simp, grind =]
theorem ncfPresentation_mk (A : SL(2, ℤ)) :
    ncfPresentation (A : PSL(2, ℤ)) = ncfPresentationSL A := by rfl

/-- Defining characterization of `Matrix.ProjectiveSpecialLinearGroup.ncfPresentation` on quotient
representatives. -/
theorem ncfPresentation_def (A : SL(2, ℤ)) :
    ncfPresentation (A : PSL(2, ℤ)) = ncfPresentationSL A := by rfl

/-- The canonical NCF presentation of the identity in `PSL(2, ℤ)` is `[0, 0]`. -/
@[simp, grind =]
theorem ncfPresentation_one : ncfPresentation 1 = [0, 0] := by
  rw [← QuotientGroup.mk_one, ncfPresentation_mk, ncfPresentationSL_of_eq_zero 1 rfl]
  simp

/-- For every `g ∈ PSL(2, ℤ)`, `ncfPresentation g` is an NCF presentation of `g`. -/
theorem isNCFPresentation_ncfPresentation (g : PSL(2, ℤ)) :
    IsNCFPresentation g (ncfPresentation g) := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  rw [ncfPresentation_mk]
  by_cases hc : A 1 0 = 0
  · rw [ncfPresentationSL_of_eq_zero A hc]; exact isNCFPresentation_mk_of_eq_zero A hc
  · rw [ncfPresentationSL_of_ne_zero A hc]; exact isNCFPresentation_mk_of_ne_zero A hc

/-- Evaluating `continuant` on `ncfPresentation g` recovers `g`. -/
@[simp, grind =]
theorem continuant_ncfPresentation (g : PSL(2, ℤ)) :
    continuant (ncfPresentation g) = g :=
  (isNCFPresentation_ncfPresentation g).1.2

/-- `ncfPresentation g` is always a valid continuant presentation of `g`. -/
theorem isPresentation_ncfPresentation (g : PSL(2, ℤ)) :
    IsPresentation g (ncfPresentation g) :=
  (isNCFPresentation_ncfPresentation g).1

/-- `ncfPresentation g` is always in NCF normal form. -/
theorem isNCFNormalSeq_ncfPresentation (g : PSL(2, ℤ)) :
    IsNCFNormalSeq (ncfPresentation g) :=
  (isNCFPresentation_ncfPresentation g).2

/-- Uniqueness of the NCF normal-form presentation: any NCF presentation of `g ∈ PSL(2, ℤ)` equals
`ncfPresentation g`. -/
theorem eq_ncfPresentation_of_isNCFPresentation {g : PSL(2, ℤ)} {c : List ℤ}
    (h : IsNCFPresentation g c) : c = ncfPresentation g := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  rw [ncfPresentation_mk]
  obtain ⟨⟨_, hcont⟩, hnorm⟩ := h
  rcases (isNCFNormalSeq_iff_eq_pair_or_append c).mp hnorm with ⟨m, rfl⟩ | ⟨q, m, hq, rfl⟩
  · have hmk : ((ModularGroup.T ^ m : SL(2, ℤ)) : PSL(2, ℤ)) = (A : PSL(2, ℤ)) := by
      rw [← mk_neg, ← SpecialLinearGroup.continuant_pair_zero, mk_continuant, hcont]
    rcases mk_eq_mk_iff.mp hmk with rfl | rfl
    · rw [ncfPresentationSL_of_eq_zero _ (by simp [ModularGroup.coe_T_zpow])]
      simp [ModularGroup.coe_T_zpow]
    · rw [ncfPresentationSL_neg,
        ncfPresentationSL_of_eq_zero _ (by simp [ModularGroup.coe_T_zpow])]
      simp [ModularGroup.coe_T_zpow]
  · obtain ⟨hcont_neg, hc_pos, hdiv, hceil⟩ := sl_continuant_mul_T_zpow_props hq m
    set C : SL(2, ℤ) := SpecialLinearGroup.continuant q * ModularGroup.T ^ m
    have hmk : (C : PSL(2, ℤ)) = (A : PSL(2, ℤ)) := by
      rw [← mk_neg, ← hcont_neg, mk_continuant, hcont]
    rcases mk_eq_mk_iff.mp hmk with rfl | rfl
    · rw [ncfPresentationSL_of_ne_zero C hc_pos.ne', hceil,
        ← Rat.eq_negContFractOfRat_of_evalNegContFract hq hdiv.symm]
    · rw [ncfPresentationSL_neg, ncfPresentationSL_of_ne_zero C hc_pos.ne', hceil,
        ← Rat.eq_negContFractOfRat_of_evalNegContFract hq hdiv.symm]

/-- Characterization of `IsNCFPresentation` as equality with `ncfPresentation g`. -/
theorem isNCFPresentation_iff_eq_ncfPresentation (g : PSL(2, ℤ)) (c : List ℤ) :
    IsNCFPresentation g c ↔ c = ncfPresentation g :=
  ⟨eq_ncfPresentation_of_isNCFPresentation, fun h ↦ h ▸ isNCFPresentation_ncfPresentation g⟩

/-- Every element of `PSL(2, ℤ)` admits a unique NCF normal-form presentation. -/
theorem existsUnique_isNCFPresentation (g : PSL(2, ℤ)) :
    ∃! c : List ℤ, IsNCFPresentation g c :=
  ⟨ncfPresentation g, isNCFPresentation_ncfPresentation g,
    fun _ hc ↦ eq_ncfPresentation_of_isNCFPresentation hc⟩

/-! ### Initial Coefficient Bounds and Positivity of the `(…, m + 1, 1, 1)` Expression -/

/-- The head of `Rat.negContFractOfRat x` equals `⌈x⌉` for every rational `x`. -/
theorem head_negContFractOfRat_eq_ceil (x : ℚ)
    (hn : Rat.negContFractOfRat x ≠ [] := (Rat.isNegContFractSeq_negContFractOfRat x).1) :
    (Rat.negContFractOfRat x).head hn = ⌈x⌉ := by
  have hseq := Rat.isNegContFractSeq_negContFractOfRat x
  have heval := Rat.evalNegContFract_negContFractOfRat x
  rw [Rat.isNegContFractSeq_iff] at hseq
  revert hn
  rcases h : Rat.negContFractOfRat x with _ | ⟨d₁, tail⟩
  · intro hn; exact absurd rfl hn
  · intro _
    simp only [h, List.tail_cons] at hseq heval
    exact (Rat.ceil_evalNegContFract_cons d₁ hseq.2).symm.trans (congrArg Int.ceil heval)

/-- For `A ∈ SL(2, ℤ)` with `A 1 0 ≠ 0`, the initial negative continued fraction coefficient `q₁`
of `(A 0 0 : ℚ) / A 1 0` is at least `2` if and only if `0 < A 0 0 * A 1 0` and
`|A 1 0| < |A 0 0|`. -/
theorem two_le_head_ncf_iff (A : SL(2, ℤ)) (hc : A 1 0 ≠ 0) :
    2 ≤ (Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0)).head
          (Rat.isNegContFractSeq_negContFractOfRat _).1 ↔
      0 < A 0 0 * A 1 0 ∧ |A 1 0| < |A 0 0| := by
  rw [head_negContFractOfRat_eq_ceil,
    show (2 : ℤ) ≤ ⌈(A 0 0 : ℚ) / A 1 0⌉ ↔ (1 : ℤ) < ⌈(A 0 0 : ℚ) / A 1 0⌉ by omega,
    Int.lt_ceil, Int.cast_one]
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hcq : (A 1 0 : ℚ) < 0 := by exact_mod_cast hc_neg
    rw [lt_div_iff_of_neg hcq, one_mul, show ((A 0 0 : ℚ) < A 1 0) ↔ A 0 0 < A 1 0 by norm_cast]
    refine ⟨fun hlt ↦ ?_, fun ⟨hmul, habs⟩ ↦ ?_⟩
    · have ha_neg : A 0 0 < 0 := lt_trans hlt hc_neg
      exact ⟨mul_pos_of_neg_of_neg ha_neg hc_neg,
        by rw [abs_of_neg hc_neg, abs_of_neg ha_neg]; omega⟩
    · have ha_neg : A 0 0 < 0 := by nlinarith
      rw [abs_of_neg hc_neg, abs_of_neg ha_neg] at habs; omega
  · have hcq : (0 : ℚ) < A 1 0 := by exact_mod_cast hc_pos
    rw [one_lt_div hcq, show ((A 1 0 : ℚ) < A 0 0) ↔ A 1 0 < A 0 0 by norm_cast]
    refine ⟨fun hlt ↦ ?_, fun ⟨hmul, habs⟩ ↦ ?_⟩
    · have ha_pos : 0 < A 0 0 := lt_trans hc_pos hlt
      exact ⟨mul_pos ha_pos hc_pos, by rw [abs_of_pos hc_pos, abs_of_pos ha_pos]; omega⟩
    · have ha_pos : 0 < A 0 0 := by nlinarith
      rw [abs_of_pos hc_pos, abs_of_pos ha_pos] at habs; omega

/-- For `A ∈ SL(2, ℤ)` with `A 1 0 ≠ 0`, the initial negative continued fraction coefficient `q₁`
of `(A 0 0 : ℚ) / A 1 0` lies in `{0, 1}` if and only if `|A 0 0| < |A 1 0|` or `A 0 0 = A 1 0`.
-/
theorem head_ncf_eq_zero_or_one_iff (A : SL(2, ℤ)) (hc : A 1 0 ≠ 0) :
    let q₁ := (Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0)).head
      (Rat.isNegContFractSeq_negContFractOfRat _).1
    q₁ = 0 ∨ q₁ = 1 ↔ |A 0 0| < |A 1 0| ∨ A 0 0 = A 1 0 := by
  dsimp only
  rw [head_negContFractOfRat_eq_ceil,
    show ∀ z : ℤ, z = 0 ∨ z = 1 ↔ (-1 : ℤ) < z ∧ z ≤ 1 from fun _ ↦ by omega,
    Int.lt_ceil, Int.ceil_le, Int.cast_neg, Int.cast_one]
  have hcq_ne : (A 1 0 : ℚ) ≠ 0 := by exact_mod_cast hc
  have heq1 : (A 0 0 : ℚ) / A 1 0 = 1 ↔ A 0 0 = A 1 0 := by
    rw [div_eq_one_iff_eq hcq_ne]; norm_cast
  have hlt1 : (-1 : ℚ) < (A 0 0 : ℚ) / A 1 0 ∧ (A 0 0 : ℚ) / A 1 0 < 1 ↔ |A 0 0| < |A 1 0| := by
    rw [← abs_lt, abs_div, div_lt_one (abs_pos.mpr hcq_ne)]; norm_cast
  exact ⟨fun ⟨hlo, hhi⟩ ↦ (lt_or_eq_of_le hhi).elim (fun h ↦ Or.inl (hlt1.mp ⟨hlo, h⟩))
      fun h ↦ Or.inr (heq1.mp h),
    fun h ↦ h.elim (fun habs ↦ let ⟨hlo, hlt⟩ := hlt1.mpr habs; ⟨hlo, hlt.le⟩)
      fun heq ↦ by rw [heq1.mpr heq]; exact ⟨by norm_num, le_rfl⟩⟩

/-- When `0 < A 1 0`, the initial negative continued fraction coefficient `q₁` of
`(A 0 0 : ℚ) / A 1 0` lies in `{0, 1}` if and only if `|A 0 0| < |A 1 0|` or
`A 0 0 = 1 ∧ A 1 0 = 1`. -/
theorem head_ncf_eq_zero_or_one_iff_of_pos (A : SL(2, ℤ)) (hc : 0 < A 1 0) :
    let q₁ := (Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0)).head
      (Rat.isNegContFractSeq_negContFractOfRat _).1
    q₁ = 0 ∨ q₁ = 1 ↔ |A 0 0| < |A 1 0| ∨ (A 0 0 = 1 ∧ A 1 0 = 1) := by
  have h := head_ncf_eq_zero_or_one_iff A hc.ne'
  dsimp only at h ⊢
  rw [h, SpecialLinearGroup.col_zero_eq_iff]
  exact or_congr_right ⟨fun h' ↦ h'.elim id fun ⟨_, hneg⟩ ↦ by omega, Or.inl⟩

/-- The `(…, m + 1, 1, 1)` continuant sequence associated to `A ∈ SL(2, ℤ)`:
`[A 0 0 * A 0 1 + 1, 1, 1]` if `A 1 0 = 0`, and
`Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0) ++ [⌈(A 1 1 : ℚ) / A 1 0⌉ + 1, 1, 1]` otherwise. -/
def firstSeq (A : SL(2, ℤ)) : List ℤ :=
  if A 1 0 = 0 then [A 0 0 * A 0 1 + 1, 1, 1]
  else Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0) ++ [⌈(A 1 1 : ℚ) / A 1 0⌉ + 1, 1, 1]

/-- Defining formula for `Matrix.ProjectiveSpecialLinearGroup.firstSeq`. -/
theorem firstSeq_def (A : SL(2, ℤ)) :
    firstSeq A =
      if A 1 0 = 0 then [A 0 0 * A 0 1 + 1, 1, 1]
      else Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0) ++
        [⌈(A 1 1 : ℚ) / A 1 0⌉ + 1, 1, 1] := by rfl

/-- Evaluation of `firstSeq A` when `A 1 0 = 0`. -/
theorem firstSeq_of_eq_zero (A : SL(2, ℤ)) (hc : A 1 0 = 0) :
    firstSeq A = [A 0 0 * A 0 1 + 1, 1, 1] := by simp [firstSeq, hc]

/-- Evaluation of `firstSeq A` when `A 1 0 ≠ 0`. -/
theorem firstSeq_of_ne_zero (A : SL(2, ℤ)) (hc : A 1 0 ≠ 0) :
    firstSeq A =
      Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0) ++ [⌈(A 1 1 : ℚ) / A 1 0⌉ + 1, 1, 1] := by
  simp [firstSeq, hc]

/-- Negating `A ∈ SL(2, ℤ)` leaves `firstSeq` invariant. -/
@[simp, grind =]
theorem firstSeq_neg (A : SL(2, ℤ)) : firstSeq (-A) = firstSeq A := by
  by_cases hc : A 1 0 = 0
  · have hc' : (-A : SL(2, ℤ)) 1 0 = 0 := by change -A 1 0 = 0; omega
    rw [firstSeq_of_eq_zero (-A) hc', firstSeq_of_eq_zero A hc]
    change [-A 0 0 * -A 0 1 + 1, 1, 1] = [A 0 0 * A 0 1 + 1, 1, 1]; ring_nf
  · have hc' : (-A : SL(2, ℤ)) 1 0 ≠ 0 := by change -A 1 0 ≠ 0; omega
    rw [firstSeq_of_ne_zero (-A) hc', firstSeq_of_ne_zero A hc]
    change Rat.negContFractOfRat ((-A 0 0 : ℤ) / (-A 1 0 : ℤ)) ++
        [⌈((-A 1 1 : ℤ) : ℚ) / (-A 1 0 : ℤ)⌉ + 1, 1, 1] = _
    simp [neg_div_neg_eq]

/-- Evaluating `continuant` on `firstSeq A` recovers `(A : PSL(2, ℤ))`. -/
@[simp, grind =]
theorem continuant_firstSeq (A : SL(2, ℤ)) : continuant (firstSeq A) = (A : PSL(2, ℤ)) := by
  by_cases hc : A 1 0 = 0
  · rw [firstSeq_of_eq_zero A hc, ← mk_eq_continuant_add_one_one_one_of_eq_zero A hc]
  · rw [firstSeq_of_ne_zero A hc, ← mk_eq_continuant_ncf_append_add_one_one_one A hc]

/-- `firstSeq A` is always a valid continuant presentation of `(A : PSL(2, ℤ))`. -/
theorem isPresentation_firstSeq (A : SL(2, ℤ)) :
    IsPresentation (A : PSL(2, ℤ)) (firstSeq A) := by
  refine ⟨?_, continuant_firstSeq A⟩
  by_cases hc : A 1 0 = 0 <;> simp [firstSeq_of_eq_zero, firstSeq_of_ne_zero, hc]

/-- Sharp ceiling characterization of when all entries of `firstSeq A` are strictly positive:
`0 < ⌈(A 0 0 : ℚ) / A 1 0⌉` and `0 ≤ ⌈(A 1 1 : ℚ) / A 1 0⌉` when `A 1 0 ≠ 0`, or
`0 ≤ A 0 0 * A 0 1` when `A 1 0 = 0`. -/
theorem forall_pos_firstSeq_iff_ceil (A : SL(2, ℤ)) :
    (∀ x ∈ firstSeq A, 0 < x) ↔
      (A 1 0 ≠ 0 ∧ 0 < ⌈(A 0 0 : ℚ) / A 1 0⌉ ∧ 0 ≤ ⌈(A 1 1 : ℚ) / A 1 0⌉) ∨
        (A 1 0 = 0 ∧ 0 ≤ A 0 0 * A 0 1) := by
  by_cases hc : A 1 0 = 0
  · rw [firstSeq_of_eq_zero A hc]
    simp only [hc, ne_eq, not_true_eq_false, false_and, true_and, false_or, List.mem_cons,
      List.not_mem_nil, or_false]
    exact ⟨fun h ↦ by have := h _ (Or.inl rfl); omega,
      fun hm x hx ↦ by rcases hx with rfl | rfl | rfl <;> omega⟩
  · rw [firstSeq_of_ne_zero A hc]
    simp only [hc, ne_eq, not_false_eq_true, true_and, false_and, or_false]
    have hseq := Rat.isNegContFractSeq_negContFractOfRat ((A 0 0 : ℚ) / A 1 0)
    have hhead := head_negContFractOfRat_eq_ceil ((A 0 0 : ℚ) / A 1 0)
    rw [Rat.isNegContFractSeq_iff] at hseq
    cases hq : Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0) with
    | nil => exact absurd hq hseq.1
    | cons q₁ tail =>
      simp only [hq, List.tail_cons, List.head_cons] at hseq hhead
      subst hhead
      refine ⟨fun hall ↦ ⟨hall (⌈(A 0 0 : ℚ) / A 1 0⌉) (by simp), ?_⟩, ?_⟩
      · have hm1 := hall (⌈(A 1 1 : ℚ) / A 1 0⌉ + 1) (by simp); omega
      rintro ⟨hq₁, hm⟩ x hx
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | htail | rfl | rfl | rfl
      · exact hq₁
      · have := hseq.2 x htail; omega
      · omega
      · omega
      · omega

/-- Sharp rational-inequality characterization of when all entries of `firstSeq A` are strictly
positive: `0 < (A 0 0 : ℚ) / A 1 0` and `-1 < (A 1 1 : ℚ) / A 1 0` when `A 1 0 ≠ 0`, or
`0 ≤ A 0 0 * A 0 1` when `A 1 0 = 0`. -/
theorem forall_pos_firstSeq_iff (A : SL(2, ℤ)) :
    (∀ x ∈ firstSeq A, 0 < x) ↔
      (A 1 0 ≠ 0 ∧ 0 < (A 0 0 : ℚ) / A 1 0 ∧ -1 < (A 1 1 : ℚ) / A 1 0) ∨
        (A 1 0 = 0 ∧ 0 ≤ A 0 0 * A 0 1) := by
  rw [forall_pos_firstSeq_iff_ceil,
    show (0 : ℤ) ≤ ⌈(A 1 1 : ℚ) / A 1 0⌉ ↔ (-1 : ℤ) < ⌈(A 1 1 : ℚ) / A 1 0⌉ by omega,
    Int.lt_ceil, Int.lt_ceil, Int.cast_zero, Int.cast_neg, Int.cast_one]

private lemma negContFractOfRat_eq_of_eval {d : List ℤ} {q : ℚ}
    (hd : d ≠ [] ∧ ∀ x ∈ d.tail, 2 ≤ x) (heq : Rat.evalNegContFract d = q) :
    Rat.negContFractOfRat q = d :=
  (Rat.eq_negContFractOfRat_of_evalNegContFract ((Rat.isNegContFractSeq_iff d).mpr hd) heq).symm

private lemma ncfPresentation_mk_of_eq {A : SL(2, ℤ)} (hc : A 1 0 ≠ 0) {q : List ℤ} {m : ℤ}
    (hq : Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0) = q)
    (hm : ⌈(A 1 1 : ℚ) / A 1 0⌉ = m) :
    ncfPresentation (A : PSL(2, ℤ)) = q ++ [m, 0] ∧
      (A : PSL(2, ℤ)) = continuant (q ++ [m, 0]) := by
  have hp : ncfPresentation (A : PSL(2, ℤ)) = q ++ [m, 0] := by
    rw [ncfPresentation_mk, ncfPresentationSL_of_ne_zero A hc, hq, hm]
  exact ⟨hp, by rw [← hp, continuant_ncfPresentation]⟩

/-- Counterexample showing that `firstSeq A` can have all positive coefficients even when
`⌈(A 1 1 : ℚ) / A 1 0⌉ = 0` and the entries of `A` have mixed signs: for
`A = [[3, -2], [2, -1]] ∈ SL(2, ℤ)`, `firstSeq A = [2, 2, 1, 1, 1]`. -/
theorem pos_firstSeq_counterexample :
    let A : SL(2, ℤ) := ⟨Matrix.of ![![3, -2], ![2, -1]], by decide⟩
    firstSeq A = [2, 2, 1, 1, 1] ∧
      (∀ x ∈ firstSeq A, 0 < x) ∧
      0 < A 0 0 ∧ 0 < A 1 0 ∧ A 0 1 < 0 ∧ A 1 1 < 0 ∧
      ⌈(A 1 1 : ℚ) / A 1 0⌉ = 0 := by
  set A : SL(2, ℤ) := ⟨Matrix.of ![![3, -2], ![2, -1]], by decide⟩
  have hncf : Rat.negContFractOfRat ((3 : ℚ) / 2) = [2, 2] :=
    negContFractOfRat_eq_of_eval ⟨by simp, by decide⟩
      (by simp only [Rat.evalNegContFract_cons_cons, Rat.evalNegContFract_singleton]; norm_num)
  have hceil : ⌈(-1 : ℚ) / 2⌉ = 0 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfs : firstSeq A = [2, 2, 1, 1, 1] := by
    rw [firstSeq_of_ne_zero A (by decide)]
    change Rat.negContFractOfRat ((3 : ℚ) / 2) ++ [⌈(-1 : ℚ) / 2⌉ + 1, 1, 1] = [2, 2, 1, 1, 1]
    rw [hncf, hceil]; rfl
  exact ⟨hfs, by rw [hfs]; decide, by decide, by decide, by decide, by decide, hceil⟩

/-! ### Worked Examples -/

/-- Explicit NCF presentation of `[[17, 12], [7, 5]] ∈ SL(2, ℤ)`:
`17 / 7 = [[3, 2, 4]]`, `ncfPresentation [A] = [3, 2, 4, 1, 0]`, and
`[A] = continuant [3, 2, 4, 1, 0] = continuant [3, 2, 3, -1]` in `PSL(2, ℤ)`. -/
theorem ncfPresentation_example_seventeen_seven :
    let A : SL(2, ℤ) := ⟨Matrix.of ![![17, 12], ![7, 5]], by decide⟩
    Rat.negContFractOfRat ((17 : ℚ) / 7) = [3, 2, 4] ∧
      ncfPresentation (A : PSL(2, ℤ)) = [3, 2, 4, 1, 0] ∧
      (A : PSL(2, ℤ)) = continuant [3, 2, 4, 1, 0] ∧
      (A : PSL(2, ℤ)) = continuant [3, 2, 3, -1] := by
  set A : SL(2, ℤ) := ⟨Matrix.of ![![17, 12], ![7, 5]], by decide⟩
  have hncf : Rat.negContFractOfRat ((17 : ℚ) / 7) = [3, 2, 4] :=
    negContFractOfRat_eq_of_eval ⟨by simp, by decide⟩
      (by simp only [Rat.evalNegContFract_cons_cons, Rat.evalNegContFract_singleton]; norm_num)
  obtain ⟨hpres, hcont1⟩ := ncfPresentation_mk_of_eq (A := A) (by decide) hncf
    (Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩ : ⌈(5 : ℚ) / 7⌉ = 1)
  have hcont2 : continuant ([3, 2, 4, 1, 0] : List ℤ) = continuant [3, 2, 3, -1] := by
    simpa using (continuant_append_pair_eq_add_one ([3, 2] : List ℤ) [] 3 (-1)).symm
  exact ⟨hncf, hpres, hcont1, hcont1.trans hcont2⟩

/-- Explicit NCF presentation of `[[-60, 13], [23, -5]] ∈ SL(2, ℤ)`:
`-60 / 23 = [[-2, 2, 3, 5]]`, `ncfPresentation [A] = [-2, 2, 3, 5, 0, 0]`, and
`[A] = continuant [-2, 2, 3, 5, 0, 0] = continuant [-2, 2, 3, 5]` in `PSL(2, ℤ)`. -/
theorem ncfPresentation_example_neg_sixty_twentythree :
    let A : SL(2, ℤ) := ⟨Matrix.of ![![-60, 13], ![23, -5]], by decide⟩
    Rat.negContFractOfRat ((-60 : ℚ) / 23) = [-2, 2, 3, 5] ∧
      ncfPresentation (A : PSL(2, ℤ)) = [-2, 2, 3, 5, 0, 0] ∧
      (A : PSL(2, ℤ)) = continuant [-2, 2, 3, 5, 0, 0] ∧
      (A : PSL(2, ℤ)) = continuant [-2, 2, 3, 5] := by
  set A : SL(2, ℤ) := ⟨Matrix.of ![![-60, 13], ![23, -5]], by decide⟩
  have hncf : Rat.negContFractOfRat ((-60 : ℚ) / 23) = [-2, 2, 3, 5] :=
    negContFractOfRat_eq_of_eval ⟨by simp, by decide⟩
      (by simp only [Rat.evalNegContFract_cons_cons, Rat.evalNegContFract_singleton]; norm_num)
  obtain ⟨hpres, hcont1⟩ := ncfPresentation_mk_of_eq (A := A) (by decide) hncf
    (Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩ : ⌈(-5 : ℚ) / 23⌉ = 0)
  have hcont2 : continuant ([-2, 2, 3, 5, 0, 0] : List ℤ) = continuant [-2, 2, 3, 5] := by
    rw [show ([-2, 2, 3, 5, 0, 0] : List ℤ) = [-2, 2, 3, 5] ++ [0, 0] from rfl,
      continuant_append, continuant_zero_zero, mul_one]
  exact ⟨hncf, hpres, hcont1, hcont1.trans hcont2⟩

/-- Explicit NCF presentation of `[[-4, -9], [9, 20]] ∈ SL(2, ℤ)`:
`-4 / 9 = [[0, 3, 2, 2, 2]]` and `ncfPresentation [B] = [0, 3, 2, 2, 2, 3, 0]`. -/
theorem ncfPresentation_example_neg_four_nine :
    let B : SL(2, ℤ) := ⟨Matrix.of ![![-4, -9], ![9, 20]], by decide⟩
    Rat.negContFractOfRat ((-4 : ℚ) / 9) = [0, 3, 2, 2, 2] ∧
      ncfPresentation (B : PSL(2, ℤ)) = [0, 3, 2, 2, 2, 3, 0] ∧
      (B : PSL(2, ℤ)) = continuant [0, 3, 2, 2, 2, 3, 0] := by
  set B : SL(2, ℤ) := ⟨Matrix.of ![![-4, -9], ![9, 20]], by decide⟩
  have hncf : Rat.negContFractOfRat ((-4 : ℚ) / 9) = [0, 3, 2, 2, 2] :=
    negContFractOfRat_eq_of_eval ⟨by simp, by decide⟩
      (by simp only [Rat.evalNegContFract_cons_cons, Rat.evalNegContFract_singleton]; norm_num)
  obtain ⟨hpres, hcont1⟩ := ncfPresentation_mk_of_eq (A := B) (by decide) hncf
    (Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩ : ⌈(20 : ℚ) / 9⌉ = 3)
  exact ⟨hncf, hpres, hcont1⟩

/-! ### Corollaries for Positive and Alternating-Column Matrices -/

/-- If `A ∈ SL(2, ℤ)` has `0 < A 0 1`, `0 < A 1 0`, and `A 0 1 < A 0 0`, then with
`q = Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0)` we have
`[A] = continuant (q ++ [1, 0]) = continuant (q ++ [2, 1, 1])` in `PSL(2, ℤ)`. -/
theorem mk_eq_continuant_ncf_of_pos_of_gt (A : SL(2, ℤ)) (hb : 0 < A 0 1) (hc : 0 < A 1 0)
    (hab : A 0 1 < A 0 0) :
    let q := Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0)
    (A : PSL(2, ℤ)) = continuant (q ++ [1, 0]) ∧
      (A : PSL(2, ℤ)) = continuant (q ++ [2, 1, 1]) := by
  have ha : 0 < A 0 0 := lt_trans hb hab
  have ha_abs : 1 < |A 0 0| := by rw [abs_of_pos ha]; omega
  have hceil_eq : ⌈(A 1 1 : ℚ) / A 1 0⌉ = ⌈(A 0 1 : ℚ) / A 0 0⌉ :=
    (SpecialLinearGroup.ceil_div_eq_ceil_div_of_same_sign A ha_abs (Or.inl ⟨ha, hc⟩)).symm
  have ha_q : (0 : ℚ) < A 0 0 := by exact_mod_cast ha
  have hb_q : (0 : ℚ) < A 0 1 := by exact_mod_cast hb
  have hab_q : (A 0 1 : ℚ) < A 0 0 := by exact_mod_cast hab
  have hm : ⌈(A 1 1 : ℚ) / A 1 0⌉ = 1 :=
    hceil_eq.trans
      (Int.ceil_eq_iff.mpr ⟨by simpa using div_pos hb_q ha_q, ((div_lt_one ha_q).mpr hab_q).le⟩)
  exact ⟨by simpa [hm] using mk_eq_continuant_ncf_append_zero A hc.ne',
    by simpa [hm] using mk_eq_continuant_ncf_append_add_one_one_one A hc.ne'⟩

/-- If all entries of `A ∈ SL(2, ℤ)` are strictly positive and `A 0 1 < A 0 0`, then with
`q = Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0)` we have
`[A] = continuant (q ++ [1, 0]) = continuant (q ++ [2, 1, 1])` in `PSL(2, ℤ)`. -/
theorem mk_eq_continuant_ncf_of_all_pos_of_gt (A : SL(2, ℤ)) (hpos : ∀ i j, 0 < A i j)
    (hab : A 0 1 < A 0 0) :
    let q := Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0)
    (A : PSL(2, ℤ)) = continuant (q ++ [1, 0]) ∧
      (A : PSL(2, ℤ)) = continuant (q ++ [2, 1, 1]) :=
  mk_eq_continuant_ncf_of_pos_of_gt A (hpos 0 1) (hpos 1 0) hab

/-- If `A ∈ SL(2, ℤ)` satisfies `0 < A 0 0`, `0 < A 1 0`, `A 1 1 < 0`, and `-A 0 1 < A 0 0`, then
`[A] = continuant (Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0))` in `PSL(2, ℤ)`. -/
theorem mk_eq_continuant_ncf_of_neg_right_col (A : SL(2, ℤ)) (ha : 0 < A 0 0) (hc : 0 < A 1 0)
    (hd : A 1 1 < 0) (hab : -A 0 1 < A 0 0) :
    (A : PSL(2, ℤ)) = continuant (Rat.negContFractOfRat ((A 0 0 : ℚ) / A 1 0)) := by
  have hdet := A.fin_two_mul_sub_mul_eq_one
  have hbc : (-A 0 1) * A 1 0 < A 0 0 * A 1 0 := mul_lt_mul_of_pos_right hab hc
  have had : A 0 0 * (-A 1 1) < A 0 0 * A 1 0 := by linarith
  have hdc : -A 1 1 < A 1 0 := lt_of_mul_lt_mul_left had ha.le
  have hc_q : (0 : ℚ) < A 1 0 := by exact_mod_cast hc
  have hm : ⌈(A 1 1 : ℚ) / A 1 0⌉ = 0 := by
    refine Int.ceil_eq_iff.mpr ⟨?_, ?_⟩
    · rw [Int.cast_zero, zero_sub, lt_div_iff₀ hc_q]
      linarith [show -(A 1 0 : ℚ) < A 1 1 by exact_mod_cast (show -A 1 0 < A 1 1 by omega)]
    · exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hd.le) hc_q.le
  have h0 := mk_eq_continuant_ncf_append_zero A hc.ne'
  rwa [hm, continuant_append, continuant_zero_zero, mul_one] at h0

/-- Parameterized form for `A = [[a, -b], [c, -d]] ∈ SL(2, ℤ)` with `a, b, c, d > 0` and `b < a`:
`[A] = continuant (Rat.negContFractOfRat ((a : ℚ) / c))` in `PSL(2, ℤ)`. -/
theorem mk_eq_continuant_ncf_of_matrix_neg_right_col {a b c d : ℤ}
    (hpos : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d) (hab : b < a) (A : SL(2, ℤ))
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![a, -b], ![c, -d]]) :
    (A : PSL(2, ℤ)) = continuant (Rat.negContFractOfRat ((a : ℚ) / c)) := by
  have ha0 : A 0 0 = a := by simp [hA]
  have hb0 : A 0 1 = -b := by simp [hA]
  have hc0 : A 1 0 = c := by simp [hA]
  have hd0 : A 1 1 = -d := by simp [hA]
  have h := mk_eq_continuant_ncf_of_neg_right_col A (ha0 ▸ hpos.1) (hc0 ▸ hpos.2.2.1)
    (by omega) (by omega)
  rwa [ha0, hc0] at h

/-- If `A ∈ SL(2, ℤ)` satisfies `0 < A 0 1`, `0 < A 1 0`, `0 < A 1 1`, and `A 0 0 < A 0 1`, then
with `p = Rat.negContFractOfRat ((A 0 1 : ℚ) / A 1 1)` we have
`[A] = continuant (p ++ [0]) = continuant (p.dropLast ++ [p.getLast hp + 1, 1, 1])` in
`PSL(2, ℤ)`. -/
theorem mk_eq_continuant_ncf_of_pos_of_lt (A : SL(2, ℤ)) (hb : 0 < A 0 1) (hc : 0 < A 1 0)
    (hd : 0 < A 1 1) (hab : A 0 0 < A 0 1) :
    let p := Rat.negContFractOfRat ((A 0 1 : ℚ) / A 1 1)
    have hp : p ≠ [] := (Rat.isNegContFractSeq_negContFractOfRat _).1
    (A : PSL(2, ℤ)) = continuant (p ++ [0]) ∧
      (A : PSL(2, ℤ)) = continuant (p.dropLast ++ [p.getLast hp + 1, 1, 1]) := by
  dsimp only
  set p := Rat.negContFractOfRat ((A 0 1 : ℚ) / A 1 1)
  have hp : p ≠ [] := (Rat.isNegContFractSeq_negContFractOfRat _).1
  set B : SL(2, ℤ) := A * ModularGroup.S
  have hB : B 0 0 = A 0 1 ∧ B 0 1 = -A 0 0 ∧ B 1 0 = A 1 1 ∧ B 1 1 = -A 1 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [B, SpecialLinearGroup.coe_mul, ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]
  have hB_cont : (B : PSL(2, ℤ)) = continuant p := by
    simpa [hB.1, hB.2.2.1, p] using
      mk_eq_continuant_ncf_of_neg_right_col B (hB.1 ▸ hb) (hB.2.2.1 ▸ hd) (by omega) (by omega)
  have hS_cont : (ModularGroup.S : PSL(2, ℤ)) = continuant [0] := by
    rw [← SpecialLinearGroup.singleContinuant_zero, mk_singleContinuant, continuant_singleton]
  have hA_eq : (A : PSL(2, ℤ)) = continuant (p ++ [0]) := by
    calc
      (A : PSL(2, ℤ))
        = (A : PSL(2, ℤ)) * ((ModularGroup.S : PSL(2, ℤ)) * (ModularGroup.S : PSL(2, ℤ))) := by
            rw [ModularGroup.S_mul_S_PSL2Z, mul_one]
      _ = ((A * ModularGroup.S : SL(2, ℤ)) : PSL(2, ℤ)) * (ModularGroup.S : PSL(2, ℤ)) := by
            rw [QuotientGroup.mk_mul, mul_assoc]
      _ = continuant p * continuant [0] := by rw [hB_cont, hS_cont]
      _ = continuant (p ++ [0]) := (continuant_append p [0]).symm
  have hp_split : p ++ [0] = p.dropLast ++ [p.getLast hp, 0] ++ [] := by
    conv_lhs => rw [← List.dropLast_append_getLast hp]
    simp [List.append_assoc]
  have h_expand : continuant (p ++ [0]) = continuant (p.dropLast ++ [p.getLast hp + 1, 1, 1]) := by
    rw [hp_split, continuant_append_pair_eq_add_one]; simp
  exact ⟨hA_eq, hA_eq.trans h_expand⟩

/-- If all entries of `A ∈ SL(2, ℤ)` are strictly positive and `A 0 0 < A 0 1`, then with
`p = Rat.negContFractOfRat ((A 0 1 : ℚ) / A 1 1)` we have
`[A] = continuant (p ++ [0]) = continuant (p.dropLast ++ [p.getLast hp + 1, 1, 1])` in
`PSL(2, ℤ)`. -/
theorem mk_eq_continuant_ncf_of_all_pos_of_lt (A : SL(2, ℤ)) (hpos : ∀ i j, 0 < A i j)
    (hab : A 0 0 < A 0 1) :
    let p := Rat.negContFractOfRat ((A 0 1 : ℚ) / A 1 1)
    have hp : p ≠ [] := (Rat.isNegContFractSeq_negContFractOfRat _).1
    (A : PSL(2, ℤ)) = continuant (p ++ [0]) ∧
      (A : PSL(2, ℤ)) = continuant (p.dropLast ++ [p.getLast hp + 1, 1, 1]) :=
  mk_eq_continuant_ncf_of_pos_of_lt A (hpos 0 1) (hpos 1 0) (hpos 1 1) hab

end Papers.arxiv_2104_01274.Matrix.ProjectiveSpecialLinearGroup
