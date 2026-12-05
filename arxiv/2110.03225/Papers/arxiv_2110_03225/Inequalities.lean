module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinglensana Phanjoubam, Sainkupar Mn
   Mawiong, "On general Sombor index", arXiv:2110.03225, https://arxiv.org/abs/2110.03225, DOI:
   https://doi.org/10.1142/S1793557123500523. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Degree

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Analytic Preliminaries and Zagreb/Forgotten Bounds (`arXiv:2110.03225v1`, §§2–3.1)

This module formalizes the analytic inequalities of Section 2 (Jensen's inequality, Corollary 2.4,
and Radon's inequality, Lemma 2.5) and the cited Cauchy–Schwarz lower bounds on the first Zagreb
index $M_1(G)$ and the forgotten index $F(G)$ used in Section 3.1 of Phanjoubam and Mawiong,
*On general Sombor index* (`arXiv:2110.03225v1`), under standard Lean axioms.

## Main declarations

- **Section 2 (Jensen, Corollary 2.4, and Radon, Lemma 2.5)**:
  `Papers.arxiv_2110_03225.jensen_ineq_Ioo`,
  `Papers.arxiv_2110_03225.strictConvexOn_finset_mean_le`,
  `Papers.arxiv_2110_03225.strictConvexOn_finset_mean_eq_iff`,
  `Papers.arxiv_2110_03225.strictConvexOn_neg_finset_mean_ge`,
  `Papers.arxiv_2110_03225.strictConvexOn_neg_finset_mean_eq_iff`,
  `Papers.arxiv_2110_03225.corollary1_strictConvex_mean_le`,
  `Papers.arxiv_2110_03225.corollary1_strictConvex_mean_eq_iff`,
  `Papers.arxiv_2110_03225.corollary1_strictConvex_neg_mean_ge`,
  `Papers.arxiv_2110_03225.corollary1_strictConvex_neg_mean_eq_iff`,
  `Papers.arxiv_2110_03225.radon_ineq_finset`,
  `Papers.arxiv_2110_03225.radon_eq_iff_finset`,
  `Papers.arxiv_2110_03225.lemma2_radon_ineq`,
  `Papers.arxiv_2110_03225.lemma2_radon_eq_of_div_eq`,
  `Papers.arxiv_2110_03225.lemma2_radon_eq_iff`.
- **Section 3.1 cited Cauchy–Schwarz bounds**:
  `Papers.arxiv_2110_03225.four_mul_sq_card_edgeFinset_div_le_firstZagrebIndex`,
  `Papers.arxiv_2110_03225.firstZagrebIndex_eq_four_mul_sq_div_iff_isRegular`,
  `Papers.arxiv_2110_03225.sq_firstZagrebIndex_div_two_mul_le_forgottenIndex`,
  `Papers.arxiv_2110_03225.eight_mul_pow_three_div_sq_le_forgottenIndex`,
  `Papers.arxiv_2110_03225.forgottenIndex_eq_eight_mul_pow_three_div_sq_iff_isRegular`.

## Source correspondence

- `main.tex` lines 134–135: `jensen_ineq_Ioo`.
- `main.tex` lines 136–137 (``): `corollary1_strictConvex_mean_le`,
  `corollary1_strictConvex_mean_eq_iff`, `corollary1_strictConvex_neg_mean_ge`,
  `corollary1_strictConvex_neg_mean_eq_iff`.
- `main.tex` lines 139–141 (``): `lemma2_radon_ineq`,
  `lemma2_radon_eq_of_div_eq`, `lemma2_radon_eq_iff`.
- `main.tex` line 170: `four_mul_sq_card_edgeFinset_div_le_firstZagrebIndex`,
  `firstZagrebIndex_eq_four_mul_sq_div_iff_isRegular`,
  `sq_firstZagrebIndex_div_two_mul_le_forgottenIndex`,
  `eight_mul_pow_three_div_sq_le_forgottenIndex`,
  `forgottenIndex_eq_eight_mul_pow_three_div_sq_iff_isRegular`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_03225

open SimpleGraph
open scoped Finset

/-! ### 1. Jensen's Inequality and Corollary 2.4 -/

section JensenAndCorollary

/-- **Lemma 2.3** (Jensen's inequality, `main.tex` lines 134–135): for a function `f` convex on
`(a, b)`, positive weights `α_i ∈ (0, 1)` summing to `1`, and points `x_i ∈ (a, b)`,
$$f\left(\sum_{i=1}^n \alpha_i x_i\right) \le \sum_{i=1}^n \alpha_i f(x_i).$$ -/
theorem jensen_ineq_Ioo {a b : ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioo a b) f)
    {n : ℕ} {α x : Fin n → ℝ} (hα : ∀ i, α i ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : ∑ i : Fin n, α i = 1) (hx : ∀ i, x i ∈ Set.Ioo a b) :
    f (∑ i : Fin n, α i * x i) ≤ ∑ i : Fin n, α i * f (x i) := by
  simpa only [smul_eq_mul] using
    hf.map_sum_le (t := Finset.univ) (fun i _ ↦ (hα i).1.le) hsum (fun i _ ↦ hx i)

/-- Finset form of Corollary 2.4 (``): strict convexity inequality for the
arithmetic mean over any nonempty `Finset`. -/
theorem strictConvexOn_finset_mean_le {ι : Type*} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) {t : Finset ι} (ht : t.Nonempty) {x : ι → ℝ}
    (hx : ∀ i ∈ t, x i ∈ s) :
    f (∑ i ∈ t, x i / (#t : ℝ)) ≤ (1 / (#t : ℝ)) * ∑ i ∈ t, f (x i) := by
  have hk : (0 : ℝ) < #t := Nat.cast_pos.mpr ht.card_pos
  have hw₀ : ∀ _ ∈ t, (0 : ℝ) ≤ (#t : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw₁ : ∑ _ ∈ t, (#t : ℝ)⁻¹ = 1 := by simp [hk.ne']
  have hj := hf.convexOn.map_sum_le hw₀ hw₁ hx
  simp only [smul_eq_mul] at hj
  have h1 : (∑ i ∈ t, x i / (#t : ℝ)) = ∑ i ∈ t, (#t : ℝ)⁻¹ * x i :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (1 / (#t : ℝ)) * ∑ i ∈ t, f (x i) = ∑ i ∈ t, (#t : ℝ)⁻¹ * f (x i) := by
    rw [one_div, Finset.mul_sum]
  rwa [h1, h2]

/-- Equality characterization in `strictConvexOn_finset_mean_le`: equality holds if and only if
`x` is constant on `t`. -/
theorem strictConvexOn_finset_mean_eq_iff {ι : Type*} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) {t : Finset ι} (ht : t.Nonempty) {x : ι → ℝ}
    (hx : ∀ i ∈ t, x i ∈ s) :
    f (∑ i ∈ t, x i / (#t : ℝ)) = (1 / (#t : ℝ)) * ∑ i ∈ t, f (x i) ↔
      ∀ i ∈ t, ∀ j ∈ t, x i = x j := by
  have hk : (0 : ℝ) < #t := Nat.cast_pos.mpr ht.card_pos
  have hw₀ : ∀ _ ∈ t, (0 : ℝ) < (#t : ℝ)⁻¹ := fun _ _ ↦ inv_pos.mpr hk
  have hw₁ : ∑ _ ∈ t, (#t : ℝ)⁻¹ = 1 := by simp [hk.ne']
  have hj := hf.map_sum_eq_iff_of_pos hw₀ hw₁ hx
  simp only [smul_eq_mul] at hj
  have h1 : (∑ i ∈ t, x i / (#t : ℝ)) = ∑ i ∈ t, (#t : ℝ)⁻¹ * x i :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (1 / (#t : ℝ)) * ∑ i ∈ t, f (x i) = ∑ i ∈ t, (#t : ℝ)⁻¹ * f (x i) := by
    rw [one_div, Finset.mul_sum]
  rw [h1, h2]
  exact hj

/-- Reversed Finset form of Corollary 2.4 when `-f` is strictly convex. -/
theorem strictConvexOn_neg_finset_mean_ge {ι : Type*} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s (fun y ↦ -f y)) {t : Finset ι} (ht : t.Nonempty) {x : ι → ℝ}
    (hx : ∀ i ∈ t, x i ∈ s) :
    (1 / (#t : ℝ)) * ∑ i ∈ t, f (x i) ≤ f (∑ i ∈ t, x i / (#t : ℝ)) := by
  have h := strictConvexOn_finset_mean_le hf ht hx
  simp only [Finset.sum_neg_distrib, mul_neg] at h
  linarith

/-- Equality characterization when `-f` is strictly convex on `t`. -/
theorem strictConvexOn_neg_finset_mean_eq_iff {ι : Type*} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s (fun y ↦ -f y)) {t : Finset ι} (ht : t.Nonempty) {x : ι → ℝ}
    (hx : ∀ i ∈ t, x i ∈ s) :
    f (∑ i ∈ t, x i / (#t : ℝ)) = (1 / (#t : ℝ)) * ∑ i ∈ t, f (x i) ↔
      ∀ i ∈ t, ∀ j ∈ t, x i = x j := by
  rw [← strictConvexOn_finset_mean_eq_iff hf ht hx]
  simp only [Finset.sum_neg_distrib, mul_neg]
  constructor <;> intro h <;> linarith

/-- **Corollary 2.4** (``, `main.tex` lines 136–137): for `k > 0` and strictly
convex `f` on `s`, $f(\sum_{i=1}^k x_i / k) \le \frac{1}{k} \sum_{i=1}^k f(x_i)$. -/
theorem corollary1_strictConvex_mean_le {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    {k : ℕ} (hk : 0 < k) {x : Fin k → ℝ} (hx : ∀ i, x i ∈ s) :
    f (∑ i : Fin k, x i / (k : ℝ)) ≤ (1 / (k : ℝ)) * ∑ i : Fin k, f (x i) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  simpa using strictConvexOn_finset_mean_le hf Finset.univ_nonempty (fun i _ ↦ hx i)

/-- **Corollary 2.4** (``), equality case: equality holds if and only if
$x_1 = x_2 = \dots = x_k$. -/
theorem corollary1_strictConvex_mean_eq_iff {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    {k : ℕ} (hk : 0 < k) {x : Fin k → ℝ} (hx : ∀ i, x i ∈ s) :
    f (∑ i : Fin k, x i / (k : ℝ)) = (1 / (k : ℝ)) * ∑ i : Fin k, f (x i) ↔
      ∀ i j : Fin k, x i = x j := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  simpa using strictConvexOn_finset_mean_eq_iff hf Finset.univ_nonempty (fun i _ ↦ hx i)

/-- **Corollary 2.4** (``), reversed case when `-f` is strictly convex. -/
theorem corollary1_strictConvex_neg_mean_ge {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s (fun y ↦ -f y)) {k : ℕ} (hk : 0 < k) {x : Fin k → ℝ}
    (hx : ∀ i, x i ∈ s) :
    (1 / (k : ℝ)) * ∑ i : Fin k, f (x i) ≤ f (∑ i : Fin k, x i / (k : ℝ)) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  simpa using strictConvexOn_neg_finset_mean_ge hf Finset.univ_nonempty (fun i _ ↦ hx i)

/-- **Corollary 2.4** (``), equality characterization when `-f` is strictly
convex. -/
theorem corollary1_strictConvex_neg_mean_eq_iff {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s (fun y ↦ -f y)) {k : ℕ} (hk : 0 < k) {x : Fin k → ℝ}
    (hx : ∀ i, x i ∈ s) :
    f (∑ i : Fin k, x i / (k : ℝ)) = (1 / (k : ℝ)) * ∑ i : Fin k, f (x i) ↔
      ∀ i j : Fin k, x i = x j := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  simpa using strictConvexOn_neg_finset_mean_eq_iff hf Finset.univ_nonempty (fun i _ ↦ hx i)

end JensenAndCorollary

/-! ### 2. Radon's Inequality (Lemma 2.5) -/

section RadonInequality

/-- Finset form of Radon's inequality (``): for positive families `a, b` on a
nonempty `Finset` and `p > 0`,
$$\frac{(\sum_{i \in t} a_i)^{p + 1}}{(\sum_{i \in t} b_i)^p}
  \le \sum_{i \in t} \frac{a_i^{p + 1}}{b_i^p}.$$ -/
theorem radon_ineq_finset {ι : Type*} {t : Finset ι} (ht : t.Nonempty) {a b : ι → ℝ}
    (ha : ∀ i ∈ t, 0 < a i) (hb : ∀ i ∈ t, 0 < b i) {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ t, a i) ^ (p + 1) / (∑ i ∈ t, b i) ^ p ≤
      ∑ i ∈ t, a i ^ (p + 1) / b i ^ p := by
  let B : ℝ := ∑ i ∈ t, b i
  have hB : 0 < B := Finset.sum_pos hb ht
  have hBp : 0 < B ^ p := Real.rpow_pos_of_pos hB p
  have hconv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (p + 1)) :=
    strictConvexOn_rpow (by linarith)
  let w : ι → ℝ := fun i ↦ B⁻¹ * b i
  have hw₀ : ∀ i ∈ t, 0 ≤ w i := fun i hi ↦ mul_nonneg (inv_nonneg.mpr hB.le) (hb i hi).le
  have hw₁ : ∑ i ∈ t, w i = 1 := by
    dsimp [w]; rw [← Finset.mul_sum, inv_mul_cancel₀ hB.ne']
  have hmem : ∀ i ∈ t, a i / b i ∈ Set.Ici (0 : ℝ) :=
    fun i hi ↦ div_nonneg (ha i hi).le (hb i hi).le
  have hj := hconv.convexOn.map_sum_le hw₀ hw₁ hmem
  simp only [smul_eq_mul] at hj
  have hlhs : ∑ i ∈ t, w i * (a i / b i) = (∑ i ∈ t, a i) / B := by
    have hcongr : ∑ i ∈ t, w i * (a i / b i) = ∑ i ∈ t, B⁻¹ * a i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hbi : b i ≠ 0 := (hb i hi).ne'
      dsimp [w]; field_simp
    rw [hcongr, ← Finset.mul_sum, div_eq_inv_mul]
  have hrhs : ∑ i ∈ t, w i * (a i / b i) ^ (p + 1) =
      (∑ i ∈ t, a i ^ (p + 1) / b i ^ p) / B := by
    have hcongr : ∑ i ∈ t, w i * (a i / b i) ^ (p + 1) =
        ∑ i ∈ t, B⁻¹ * (a i ^ (p + 1) / b i ^ p) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hai : 0 ≤ a i := (ha i hi).le
      have hbi : 0 < b i := hb i hi
      dsimp [w]
      rw [Real.div_rpow hai hbi.le, Real.rpow_add hbi, Real.rpow_one]
      field_simp
    rw [hcongr, ← Finset.mul_sum, div_eq_inv_mul]
  rw [hlhs, hrhs, Real.div_rpow (Finset.sum_nonneg fun i hi ↦ (ha i hi).le) hB.le,
    Real.rpow_add hB, Real.rpow_one] at hj
  change (∑ i ∈ t, a i) ^ (p + 1) / B ^ p ≤ ∑ i ∈ t, a i ^ (p + 1) / b i ^ p
  rw [div_le_iff₀ hBp]
  have hj' := mul_le_mul_of_nonneg_right hj (mul_nonneg hBp.le hB.le)
  have h1 : (∑ i ∈ t, a i) ^ (p + 1) / (B ^ p * B) * (B ^ p * B) =
      (∑ i ∈ t, a i) ^ (p + 1) := by field_simp
  have h2 : (∑ i ∈ t, a i ^ (p + 1) / b i ^ p) / B * (B ^ p * B) =
      (∑ i ∈ t, a i ^ (p + 1) / b i ^ p) * B ^ p := by field_simp
  linarith

/-- Equality characterization in `radon_ineq_finset`. -/
theorem radon_eq_iff_finset {ι : Type*} {t : Finset ι} (ht : t.Nonempty) {a b : ι → ℝ}
    (ha : ∀ i ∈ t, 0 < a i) (hb : ∀ i ∈ t, 0 < b i) {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ t, a i ^ (p + 1) / b i ^ p) =
      (∑ i ∈ t, a i) ^ (p + 1) / (∑ i ∈ t, b i) ^ p ↔
      ∀ i ∈ t, ∀ j ∈ t, a i / b i = a j / b j := by
  let B : ℝ := ∑ i ∈ t, b i
  have hB : 0 < B := Finset.sum_pos hb ht
  have hBp : B ^ p ≠ 0 := (Real.rpow_pos_of_pos hB p).ne'
  have hconv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (p + 1)) :=
    strictConvexOn_rpow (by linarith)
  let w : ι → ℝ := fun i ↦ B⁻¹ * b i
  have hw₀ : ∀ i ∈ t, 0 < w i := fun i hi ↦ mul_pos (inv_pos.mpr hB) (hb i hi)
  have hw₁ : ∑ i ∈ t, w i = 1 := by
    dsimp [w]; rw [← Finset.mul_sum, inv_mul_cancel₀ hB.ne']
  have hmem : ∀ i ∈ t, a i / b i ∈ Set.Ici (0 : ℝ) :=
    fun i hi ↦ div_nonneg (ha i hi).le (hb i hi).le
  have hj := hconv.map_sum_eq_iff_of_pos hw₀ hw₁ hmem
  simp only [smul_eq_mul] at hj
  have hlhs : ∑ i ∈ t, w i * (a i / b i) = (∑ i ∈ t, a i) / B := by
    have hcongr : ∑ i ∈ t, w i * (a i / b i) = ∑ i ∈ t, B⁻¹ * a i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hbi : b i ≠ 0 := (hb i hi).ne'
      dsimp [w]; field_simp
    rw [hcongr, ← Finset.mul_sum, div_eq_inv_mul]
  have hrhs : ∑ i ∈ t, w i * (a i / b i) ^ (p + 1) =
      (∑ i ∈ t, a i ^ (p + 1) / b i ^ p) / B := by
    have hcongr : ∑ i ∈ t, w i * (a i / b i) ^ (p + 1) =
        ∑ i ∈ t, B⁻¹ * (a i ^ (p + 1) / b i ^ p) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hai : 0 ≤ a i := (ha i hi).le
      have hbi : 0 < b i := hb i hi
      dsimp [w]
      rw [Real.div_rpow hai hbi.le, Real.rpow_add hbi, Real.rpow_one]
      field_simp
    rw [hcongr, ← Finset.mul_sum, div_eq_inv_mul]
  rw [hlhs, hrhs, Real.div_rpow (Finset.sum_nonneg fun i hi ↦ (ha i hi).le) hB.le,
    Real.rpow_add hB, Real.rpow_one] at hj
  change (∑ i ∈ t, a i ^ (p + 1) / b i ^ p) = (∑ i ∈ t, a i) ^ (p + 1) / B ^ p ↔ _
  rw [← hj]
  constructor
  · intro heq; rw [heq]; field_simp
  · intro heq
    have hmul := congrArg (· * B) heq
    field_simp at hmul ⊢
    linarith

/-- **Lemma 2.5** (Radon's inequality, ``, `main.tex` lines 139–141): for `m > 0`,
`a_k, b_k > 0`, and `p > 0`,
$$\sum_{k=1}^m \frac{a_k^{p + 1}}{b_k^p} \ge
  \frac{(\sum_{k=1}^m a_k)^{p + 1}}{(\sum_{k=1}^m b_k)^p}.$$ -/
theorem lemma2_radon_ineq {m : ℕ} (hm : 0 < m) {a b : Fin m → ℝ}
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) {p : ℝ} (hp : 0 < p) :
    (∑ k : Fin m, a k) ^ (p + 1) / (∑ k : Fin m, b k) ^ p ≤
      ∑ k : Fin m, a k ^ (p + 1) / b k ^ p := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact radon_ineq_finset Finset.univ_nonempty (fun k _ ↦ ha k) (fun k _ ↦ hb k) hp

/-- **Lemma 2.5** (``), equality sufficiency: equality holds if all ratios `a_k / b_k`
are equal. -/
theorem lemma2_radon_eq_of_div_eq {m : ℕ} (hm : 0 < m) {a b : Fin m → ℝ}
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) {p : ℝ} (hp : 0 < p)
    (hratio : ∀ i j : Fin m, a i / b i = a j / b j) :
    (∑ k : Fin m, a k ^ (p + 1) / b k ^ p) =
      (∑ k : Fin m, a k) ^ (p + 1) / (∑ k : Fin m, b k) ^ p := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact (radon_eq_iff_finset Finset.univ_nonempty (fun k _ ↦ ha k) (fun k _ ↦ hb k) hp).mpr
    fun i _ j _ ↦ hratio i j

/-- **Lemma 2.5** (``), sharp equality characterization (`iff`). -/
theorem lemma2_radon_eq_iff {m : ℕ} (hm : 0 < m) {a b : Fin m → ℝ}
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) {p : ℝ} (hp : 0 < p) :
    (∑ k : Fin m, a k ^ (p + 1) / b k ^ p) =
      (∑ k : Fin m, a k) ^ (p + 1) / (∑ k : Fin m, b k) ^ p ↔
      ∀ i j : Fin m, a i / b i = a j / b j := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  simpa using radon_eq_iff_finset Finset.univ_nonempty (fun k _ ↦ ha k) (fun k _ ↦ hb k) hp

end RadonInequality

/-! ### 3. Classical Cauchy–Schwarz Bounds on $M_1(G)$ and $F(G)$ -/

section CauchySchwarzBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma isRegular_iff_degree_eq' [Nonempty V] :
    G.IsRegular ↔ ∀ u v : V, G.degree u = G.degree v := by
  constructor
  · rintro ⟨d, hd⟩ u v; rw [hd.degree_eq u, hd.degree_eq v]
  · intro h; obtain ⟨v₀⟩ := ‹Nonempty V›; exact ⟨G.degree v₀, fun u ↦ h u v₀⟩

/-- Cauchy–Schwarz lower bound on the first Zagreb index:
$4 |E(G)|^2 / |V(G)| \le M_1(G)$. -/
theorem four_mul_sq_card_edgeFinset_div_le_firstZagrebIndex [Nonempty V] :
    4 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ) ≤ G.firstZagrebIndex := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ u : V, (G.degree u : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hconv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (2 : ℕ)) :=
    strictConvexOn_pow (by decide : 2 ≤ 2)
  have hw₀ : ∀ _ ∈ (Finset.univ : Finset V), (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ :=
    fun _ _ ↦ by positivity
  have hw₁ : ∑ _ ∈ (Finset.univ : Finset V), (Fintype.card V : ℝ)⁻¹ = 1 := by simp [hn.ne']
  have hj := hconv.convexOn.map_sum_le hw₀ hw₁
    (p := fun u : V ↦ (G.degree u : ℝ)) (fun u _ ↦ Nat.cast_nonneg _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rw [hsum, ← G.firstZagrebIndex_eq_sum_degree_sq] at hj
  rw [div_le_iff₀ hn]
  have hj' := mul_le_mul_of_nonneg_right hj (sq_nonneg (Fintype.card V : ℝ))
  have h1 : ((Fintype.card V : ℝ)⁻¹ * (2 * (#G.edgeFinset : ℝ))) ^ 2 * (Fintype.card V : ℝ) ^ 2 =
      4 * (#G.edgeFinset : ℝ) ^ 2 := by field_simp; ring
  have h2 : (Fintype.card V : ℝ)⁻¹ * G.firstZagrebIndex * (Fintype.card V : ℝ) ^ 2 =
      G.firstZagrebIndex * Fintype.card V := by field_simp
  linarith

/-- Equality $M_1(G) = 4 |E(G)|^2 / |V(G)|$ holds if and only if `G` is regular. -/
theorem firstZagrebIndex_eq_four_mul_sq_div_iff_isRegular [Nonempty V] :
    G.firstZagrebIndex = 4 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ) ↔ G.IsRegular := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ u : V, (G.degree u : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hconv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (2 : ℕ)) :=
    strictConvexOn_pow (by decide : 2 ≤ 2)
  have hw₀ : ∀ _ ∈ (Finset.univ : Finset V), (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ :=
    fun _ _ ↦ inv_pos.mpr hn
  have hw₁ : ∑ _ ∈ (Finset.univ : Finset V), (Fintype.card V : ℝ)⁻¹ = 1 := by simp [hn.ne']
  have heq_iff := hconv.map_sum_eq_iff_of_pos hw₀ hw₁
    (p := fun u : V ↦ (G.degree u : ℝ)) (fun u _ ↦ Nat.cast_nonneg _)
  simp only [smul_eq_mul, ← Finset.mul_sum, Finset.mem_univ, forall_true_left] at heq_iff
  rw [hsum, ← G.firstZagrebIndex_eq_sum_degree_sq] at heq_iff
  rw [isRegular_iff_degree_eq']
  constructor
  · intro heq u v
    have h1 : ((Fintype.card V : ℝ)⁻¹ * (2 * (#G.edgeFinset : ℝ))) ^ 2 =
        (Fintype.card V : ℝ)⁻¹ * G.firstZagrebIndex := by rw [heq]; field_simp; ring
    have h2 := heq_iff.mp h1
    exact Nat.cast_injective (@h2 u v)
  · intro hreg
    have h1 : ((Fintype.card V : ℝ)⁻¹ * (2 * (#G.edgeFinset : ℝ))) ^ 2 =
        (Fintype.card V : ℝ)⁻¹ * G.firstZagrebIndex :=
      heq_iff.mpr fun u v ↦ congrArg Nat.cast (hreg u v)
    have h2 := congrArg (· * (Fintype.card V : ℝ)) h1
    field_simp at h2 ⊢
    linarith

/-- Furtula–Gutman lower bound on the forgotten index:
$M_1(G)^2 / (2 |E(G)|) \le F(G)$ for any graph with at least one edge. -/
theorem sq_firstZagrebIndex_div_two_mul_le_forgottenIndex (hm : 1 ≤ #G.edgeFinset) :
    G.firstZagrebIndex ^ 2 / (2 * (#G.edgeFinset : ℝ)) ≤ G.forgottenIndex := by
  classical
  let D : ℝ := 2 * (#G.edgeFinset : ℝ)
  have hm_pos : 0 < D := by dsimp [D]; positivity
  let S : Finset V := Finset.univ.filter fun u : V ↦ 0 < G.degree u
  have hS_sum_deg : ∑ u ∈ S, (G.degree u : ℝ) = D := by
    have hsup : S = G.support.toFinset := by ext u; simp [S, degree_pos_iff_mem_support]
    rw [hsup]
    dsimp [D]
    exact_mod_cast G.sum_degrees_support_eq_twice_card_edges
  have hS_M1 : ∑ u ∈ S, (G.degree u : ℝ) ^ 2 = G.firstZagrebIndex := by
    rw [G.firstZagrebIndex_eq_sum_degree_sq, ← Finset.sum_subset (s₁ := S) (s₂ := Finset.univ)
      (Finset.filter_subset _ _)]
    intro u _ hu
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hu
    simp [hu]
  have hS_F : ∑ u ∈ S, (G.degree u : ℝ) ^ 3 = G.forgottenIndex := by
    rw [G.forgottenIndex_eq_sum_degree_cube, ← Finset.sum_subset (s₁ := S) (s₂ := Finset.univ)
      (Finset.filter_subset _ _)]
    intro u _ hu
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hu
    simp [hu]
  have hconv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (2 : ℕ)) :=
    strictConvexOn_pow (by decide : 2 ≤ 2)
  let w : V → ℝ := fun u ↦ D⁻¹ * (G.degree u : ℝ)
  have hw₀ : ∀ u ∈ S, 0 ≤ w u := fun _ _ ↦ by dsimp [w]; positivity
  have hw₁ : ∑ u ∈ S, w u = 1 := by
    dsimp [w]; rw [← Finset.mul_sum, hS_sum_deg, inv_mul_cancel₀ hm_pos.ne']
  have hj := hconv.convexOn.map_sum_le hw₀ hw₁
    (p := fun u : V ↦ (G.degree u : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
  have h_lhs : (∑ u ∈ S, w u • (G.degree u : ℝ)) = D⁻¹ * G.firstZagrebIndex := by
    have : ∀ u : V, w u • (G.degree u : ℝ) = D⁻¹ * (G.degree u : ℝ) ^ 2 :=
      fun u ↦ by dsimp [w]; ring
    simp_rw [this, ← Finset.mul_sum, hS_M1]
  have h_rhs : (∑ u ∈ S, w u • (G.degree u : ℝ) ^ 2) = D⁻¹ * G.forgottenIndex := by
    have : ∀ u : V, w u • (G.degree u : ℝ) ^ 2 = D⁻¹ * (G.degree u : ℝ) ^ 3 :=
      fun u ↦ by dsimp [w]; ring
    simp_rw [this, ← Finset.mul_sum, hS_F]
  rw [h_lhs, h_rhs] at hj
  rw [div_le_iff₀ hm_pos]
  have hj' := mul_le_mul_of_nonneg_right hj (sq_nonneg D)
  have h1 : (D⁻¹ * G.firstZagrebIndex) ^ 2 * D ^ 2 = G.firstZagrebIndex ^ 2 := by field_simp
  have h2 : D⁻¹ * G.forgottenIndex * D ^ 2 = G.forgottenIndex * D := by field_simp
  linarith

/-- Combined Cauchy–Schwarz lower bound on the forgotten index in terms of `|V|` and `|E|`:
$8 |E(G)|^3 / |V(G)|^2 \le F(G)$. -/
theorem eight_mul_pow_three_div_sq_le_forgottenIndex [Nonempty V] :
    8 * (#G.edgeFinset : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 2 ≤ G.forgottenIndex := by
  by_cases hm : #G.edgeFinset = 0
  · simp [hm, G.forgottenIndex_nonneg]
  · have hm1 : 1 ≤ #G.edgeFinset := Nat.one_le_iff_ne_zero.mpr hm
    have h1 := four_mul_sq_card_edgeFinset_div_le_firstZagrebIndex G
    have h2 := sq_firstZagrebIndex_div_two_mul_le_forgottenIndex G hm1
    have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hme : (0 : ℝ) < #G.edgeFinset := Nat.cast_pos.mpr hm1
    have hsq : (4 * (#G.edgeFinset : ℝ) ^ 2 / Fintype.card V) ^ 2 ≤ G.firstZagrebIndex ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hdiv : (4 * (#G.edgeFinset : ℝ) ^ 2 / Fintype.card V) ^ 2 / (2 * (#G.edgeFinset : ℝ)) ≤
        G.firstZagrebIndex ^ 2 / (2 * (#G.edgeFinset : ℝ)) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    have hsimp : (4 * (#G.edgeFinset : ℝ) ^ 2 / Fintype.card V) ^ 2 / (2 * (#G.edgeFinset : ℝ)) =
        8 * (#G.edgeFinset : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 2 := by field_simp; ring
    linarith

/-- Equality $F(G) = 8 |E(G)|^3 / |V(G)|^2$ holds if and only if `G` is regular. -/
theorem forgottenIndex_eq_eight_mul_pow_three_div_sq_iff_isRegular [Nonempty V] :
    G.forgottenIndex = 8 * (#G.edgeFinset : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 2 ↔ G.IsRegular := by
  constructor
  · intro heq
    by_cases hm : #G.edgeFinset = 0
    · rw [G.edgeFinset_card, Fintype.card_eq_zero_iff] at hm
      refine ⟨0, fun v ↦ ?_⟩
      rw [G.degree_eq_zero_iff_notMem_support]
      rintro ⟨w, hvw⟩
      exact hm.false ⟨s(v, w), hvw⟩
    · have hm1 : 1 ≤ #G.edgeFinset := Nat.one_le_iff_ne_zero.mpr hm
      have h1 := four_mul_sq_card_edgeFinset_div_le_firstZagrebIndex G
      have h2 := sq_firstZagrebIndex_div_two_mul_le_forgottenIndex G hm1
      have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
      have hme : (0 : ℝ) < #G.edgeFinset := Nat.cast_pos.mpr hm1
      have hsq : (4 * (#G.edgeFinset : ℝ) ^ 2 / Fintype.card V) ^ 2 ≤ G.firstZagrebIndex ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have hdiv : (4 * (#G.edgeFinset : ℝ) ^ 2 / Fintype.card V) ^ 2 / (2 * (#G.edgeFinset : ℝ)) ≤
          G.firstZagrebIndex ^ 2 / (2 * (#G.edgeFinset : ℝ)) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      have hsimp : (4 * (#G.edgeFinset : ℝ) ^ 2 / Fintype.card V) ^ 2 / (2 * (#G.edgeFinset : ℝ)) =
          8 * (#G.edgeFinset : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 2 := by field_simp; ring
      have hsq_eq :
          G.firstZagrebIndex ^ 2 = (4 * (#G.edgeFinset : ℝ) ^ 2 / Fintype.card V) ^ 2 := by
        have hdiv_eq : G.firstZagrebIndex ^ 2 / (2 * (#G.edgeFinset : ℝ)) =
            (4 * (#G.edgeFinset : ℝ) ^ 2 / Fintype.card V) ^ 2 / (2 * (#G.edgeFinset : ℝ)) := by
          linarith
        exact (div_left_inj₀ (by positivity : (2 * (#G.edgeFinset : ℝ)) ≠ 0)).mp hdiv_eq
      have hM1_eq : G.firstZagrebIndex = 4 * (#G.edgeFinset : ℝ) ^ 2 / Fintype.card V := by
        nlinarith [G.firstZagrebIndex_nonneg,
          (show 0 ≤ 4 * (#G.edgeFinset : ℝ) ^ 2 / Fintype.card V by positivity)]
      exact (firstZagrebIndex_eq_four_mul_sq_div_iff_isRegular G).mp hM1_eq
  · rintro ⟨d, hd⟩
    have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have h2m : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * d := by
      have h := G.sum_degrees_eq_twice_card_edges
      have h' : ∑ v : V, G.degree v = Fintype.card V * d := by simp [hd.degree_eq]
      have h'' : (2 * #G.edgeFinset : ℕ) = Fintype.card V * d := by omega
      exact_mod_cast h''
    have hF : G.forgottenIndex = (Fintype.card V : ℝ) * (d : ℝ) ^ 3 := by
      rw [G.forgottenIndex_eq_sum_degree_cube]
      simp [hd.degree_eq]
    rw [hF]
    have h8 : 8 * (#G.edgeFinset : ℝ) ^ 3 = (2 * (#G.edgeFinset : ℝ)) ^ 3 := by ring
    rw [h8, h2m]
    field_simp

end CauchySchwarzBounds

end Papers.arxiv_2110_03225
