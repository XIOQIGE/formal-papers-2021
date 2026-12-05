module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoming Duan, Zhe Xu, Rui Yan, Ufuk Topcu,
   "Privacy-Utility Trade-Offs Against Limited Adversaries", arXiv:2106.14643 (v1),
   https://arxiv.org/abs/2106.14643. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14643.DCDecomposition

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.Hessian
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Convexity Analysis and Ratio Bounds for Limited-Adversary Information Leakage

Formalization of Section 4.3 (Theorem 3, Remark 2) and Appendices A–B (Lemma 4 and Hessian
analysis) of Duan–Xu–Yan–Topcu (`arXiv:2106.14643v1`) under standard Lean axioms, together with
Lean counterexamples and sharp repaired theorems for Lemma 4 and Theorem 3.

## Main declarations

- Ratio bounds and Appendix B erratum (Lemma 4): `ratioSupport`, `ratioLower`, `ratioUpper`,
  `ratioLower_pos`, `ratioLower_le_ratioUpper`, `ratio_upper_bound`, `ratio_bounds`,
  `lemma4_erratum_lower_bound`, `exists_ratio_eq`.
- Sufficient convexity condition (Theorem 3): `RatioCond24`.
- Ternary counterexample to unconditional convexity: `errPCounts`, `errPhatCounts`, `errP`,
  `errPhat`, `errDist`, `errM1Mat`, `errM2Mat`, `errM1`, `errM2`, `thm3_erratum_card_Y_three`,
  `exists_thm3_erratum_card_Y_three`.
- Repaired convexity theorems: `adLeakage_convex_of_card_le_two`, `adLeakage_convex_of_mem_span`,
  `witness_biased_card_le_two_convex`.
- Omniscient specialization (Remark 2): `ratioLower_self`, `ratioUpper_self`, `ratioCond24_self`,
  `infoLeakage_convex_channelMix`, `infoLeakage_convex_channelMix_of_assump1`.

## Source correspondence

In `main.tex` (`arXiv:2106.14643v1`):
- Appendix B, Lemma 4: `ratioLower`, `ratioUpper`, `ratio_upper_bound`,
  `ratio_bounds`, `lemma4_erratum_lower_bound`, `exists_ratio_eq`.
- Section 4.3, Theorem 3 (`\label{thm:convexity}`, `\eqref{eq:convexitycondition}`,
  `\eqref{eq:ratio}`) and Appendix A: `RatioCond24`,
  `thm3_erratum_card_Y_three`, `exists_thm3_erratum_card_Y_three`,
  `adLeakage_convex_of_card_le_two`, `adLeakage_convex_of_mem_span`.
- Section 4.3, Remark 2 (lines 676–678): `ratioLower_self`, `ratioUpper_self`,
  `ratioCond24_self`, `infoLeakage_convex_channelMix`, `infoLeakage_convex_channelMix_of_assump1`.

## Formalization Notes

See `README.md#formalization-notes` for two mathematical discrepancies in `arXiv:2106.14643v1`:
1. Appendix B, Lemma 4: the lower bound
   `r^L \le (w^\top u) / (w^\top v)` fails when `u_i = 0`, `v_i > 0`, and `w_i > 0`
   (witnessed by `lemma4_erratum_lower_bound`), and holds once `w_i = 0` whenever `u_i = 0 < v_i`
   (`ratio_bounds`).
2. Section 4.3, Theorem 3 and Appendix A:
   checking `v^\top \nabla^2 h_1(t) v \ge 0` only for `v \perp u` and `v = u` omits mixed
   directions `\alpha u + z` (`z \perp u`) when `|\mathcal{Y}| \ge 3` and
   `P_{x,*} \notin \mathrm{span}(\hat{P}_{x,*}, \hat{P}_Y)`. Theorem 3 fails on `|\mathcal{Y}| = 3`
   (`thm3_erratum_card_Y_three`) and holds under either `|\mathcal{Y}| \le 2`
   (`adLeakage_convex_of_card_le_two`) or `P_{x,*} \in \mathrm{span}(\hat{P}_{x,*}, \hat{P}_Y)`
   (`adLeakage_convex_of_mem_span`).
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2106_14643

noncomputable section

/-! ### Ratio bounds lemma (Appendix B) -/

section RatioBounds

variable {ι : Type*}

/-- Positive support `{i : ι | 0 < u i}` used in `ratioLower` and `ratioUpper`. -/
def ratioSupport [Fintype ι] (u : ι → ℝ) : Finset ι := by
  classical exact Finset.univ.filter (fun i ↦ 0 < u i)

/-- Definitional unfolding of `ratioSupport`. -/
lemma ratioSupport_def [Fintype ι] (u : ι → ℝ) :
    ratioSupport u = by classical exact Finset.univ.filter (fun i ↦ 0 < u i) := rfl

/-- Membership characterization for `ratioSupport u`. -/
@[simp, grind =]
theorem mem_ratioSupport_iff [Fintype ι] {u : ι → ℝ} {i : ι} :
    i ∈ ratioSupport u ↔ 0 < u i := by
  classical simp [ratioSupport_def]

/-- Nonemptiness of `ratioSupport u` when `0 ≤ u i` everywhere and `u ≠ 0`. -/
theorem ratioSupport_nonempty [Fintype ι] {u : ι → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hu_ne : u ≠ 0) :
    (ratioSupport u).Nonempty := by
  by_contra h; apply hu_ne; funext i
  have hi : i ∉ ratioSupport u := fun hm ↦ h ⟨i, hm⟩
  rw [mem_ratioSupport_iff] at hi; exact le_antisymm (not_lt.1 hi) (hu_nn i)

/-- Minimum pointwise ratio `r^L = min_{i : u i > 0} (u i / v i)`. -/
def ratioLower [Fintype ι] (u v : ι → ℝ) : ℝ := by
  classical
  exact if h : (ratioSupport u).Nonempty then (ratioSupport u).inf' h (fun i ↦ u i / v i) else 0

/-- Definitional unfolding of `ratioLower`. -/
lemma ratioLower_def [Fintype ι] (u v : ι → ℝ) :
    ratioLower u v = by
      classical
      exact if h : (ratioSupport u).Nonempty then
        (ratioSupport u).inf' h (fun i ↦ u i / v i)
      else 0 := rfl

/-- Maximum pointwise ratio `r^U = max_{i : u i > 0} (u i / v i)`. -/
def ratioUpper [Fintype ι] (u v : ι → ℝ) : ℝ := by
  classical
  exact if h : (ratioSupport u).Nonempty then (ratioSupport u).sup' h (fun i ↦ u i / v i) else 0

/-- Definitional unfolding of `ratioUpper`. -/
lemma ratioUpper_def [Fintype ι] (u v : ι → ℝ) :
    ratioUpper u v = by
      classical
      exact if h : (ratioSupport u).Nonempty then
        (ratioSupport u).sup' h (fun i ↦ u i / v i)
      else 0 := rfl

/-- When `ratioSupport u` is nonempty, `ratioLower u v` equals `inf'` over `ratioSupport u`. -/
theorem ratioLower_eq_inf' [Fintype ι] {u v : ι → ℝ} (h : (ratioSupport u).Nonempty) :
    ratioLower u v = (ratioSupport u).inf' h (fun i ↦ u i / v i) := by
  classical dsimp only [ratioLower]; split_ifs; rfl

/-- When `ratioSupport u` is nonempty, `ratioUpper u v` equals `sup'` over `ratioSupport u`. -/
theorem ratioUpper_eq_sup' [Fintype ι] {u v : ι → ℝ} (h : (ratioSupport u).Nonempty) :
    ratioUpper u v = (ratioSupport u).sup' h (fun i ↦ u i / v i) := by
  classical dsimp only [ratioUpper]; split_ifs; rfl

/-- Positivity of `ratioLower u v` under support inclusion and nonnegativity. -/
theorem ratioLower_pos [Fintype ι] {u v : ι → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hu_ne : u ≠ 0)
    (hsupp : ∀ i, 0 < u i → 0 < v i) : 0 < ratioLower u v := by
  have hs := ratioSupport_nonempty hu_nn hu_ne
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hs (fun j ↦ u j / v j)
  rw [ratioLower_eq_inf' hs, heq]
  exact div_pos (mem_ratioSupport_iff.1 hi) (hsupp i (mem_ratioSupport_iff.1 hi))

/-- Ordering `ratioLower u v ≤ ratioUpper u v` for any `u, v : ι → ℝ`. -/
theorem ratioLower_le_ratioUpper [Fintype ι] (u v : ι → ℝ) :
    ratioLower u v ≤ ratioUpper u v := by
  classical
  by_cases hs : (ratioSupport u).Nonempty
  · have hs' := hs
    obtain ⟨i, hi⟩ := hs'
    rw [ratioLower_eq_inf' hs, ratioUpper_eq_sup' hs]
    exact (Finset.inf'_le (fun j ↦ u j / v j) hi).trans (Finset.le_sup' (fun j ↦ u j / v j) hi)
  · simp [ratioLower_def, ratioUpper_def, hs]

/-- Upper weighted ratio bound `(∑ i, w i * u i) / (∑ i, w i * v i) ≤ ratioUpper u v` under
`0 ≤ u`, `0 ≤ v`, `u ≠ 0`, support inclusion, and `0 ≤ w` with `0 < ∑ i, w i * u i`. -/
theorem ratio_upper_bound [Fintype ι] {u v : ι → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hv_nn : ∀ i, 0 ≤ v i)
    (hu_ne : u ≠ 0) (hsupp : ∀ i, 0 < u i → 0 < v i)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hwu : 0 < ∑ i : ι, w i * u i) :
    0 < ∑ i : ι, w i * v i ∧ (∑ i : ι, w i * u i) / (∑ i : ι, w i * v i) ≤ ratioUpper u v := by
  have hs := ratioSupport_nonempty hu_nn hu_ne
  have hrU_pos := lt_of_lt_of_le (ratioLower_pos hu_nn hu_ne hsupp) (ratioLower_le_ratioUpper u v)
  obtain ⟨i₀, _, hi₀⟩ := exists_pos_of_sum_pos hwu
  have hwv_pos : 0 < ∑ i : ι, w i * v i := lt_of_lt_of_le
    (mul_pos (pos_of_mul_pos_left hi₀ (hu_nn i₀)) (hsupp i₀ (pos_of_mul_pos_right hi₀ (hw i₀))))
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw j) (hv_nn j)) (Finset.mem_univ i₀))
  have hpt : ∀ j : ι, u j ≤ ratioUpper u v * v j := fun j ↦ by
    rcases (hu_nn j).eq_or_lt with hj0 | hj_pos
    · rw [← hj0]; exact mul_nonneg hrU_pos.le (hv_nn j)
    · rw [ratioUpper_eq_sup' hs]
      exact (div_le_iff₀ (hsupp j hj_pos)).1
        (Finset.le_sup' (fun k ↦ u k / v k) (mem_ratioSupport_iff.2 hj_pos))
  have hhi : ∑ i : ι, w i * u i ≤ ratioUpper u v * ∑ i : ι, w i * v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left (hpt i) (hw i)).trans_eq (by ring)
  exact ⟨hwv_pos, (div_le_iff₀ hwv_pos).2 hhi⟩

/-- Two-sided weighted ratio bounds `ratioLower u v ≤ (∑ w u)/(∑ w v) ≤ ratioUpper u v` when
`w` vanishes on any index where `u i = 0` and `v i ≠ 0` (in particular whenever `0 < u i`
everywhere). -/
theorem ratio_bounds [Fintype ι] {u v : ι → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hv_nn : ∀ i, 0 ≤ v i)
    (hu_ne : u ≠ 0) (hsupp : ∀ i, 0 < u i → 0 < v i)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_supp : ∀ i, 0 < w i → u i = 0 → v i = 0)
    (hwu : 0 < ∑ i : ι, w i * u i) :
    0 < ∑ i : ι, w i * v i ∧
      ratioLower u v ≤ (∑ i : ι, w i * u i) / (∑ i : ι, w i * v i) ∧
      (∑ i : ι, w i * u i) / (∑ i : ι, w i * v i) ≤ ratioUpper u v := by
  have hs := ratioSupport_nonempty hu_nn hu_ne
  obtain ⟨hwv_pos, hhi⟩ := ratio_upper_bound hu_nn hv_nn hu_ne hsupp hw hwu
  have hlo : ratioLower u v * ∑ i : ι, w i * v i ≤ ∑ i : ι, w i * u i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases (hw i).eq_or_lt with hwi0 | hwi_pos
    · simp [← hwi0]
    · rcases (hu_nn i).eq_or_lt with hui0 | hui_pos
      · simp [← hui0, hw_supp i hwi_pos hui0.symm]
      · have hle : ratioLower u v * v i ≤ u i := by
          rw [ratioLower_eq_inf' hs]
          exact (le_div_iff₀ (hsupp i hui_pos)).1
            (Finset.inf'_le (fun k ↦ u k / v k) (mem_ratioSupport_iff.2 hui_pos))
        calc ratioLower u v * (w i * v i) = w i * (ratioLower u v * v i) := by ring
          _ ≤ w i * u i := mul_le_mul_of_nonneg_left hle hwi_pos.le
  exact ⟨hwv_pos, (le_div_iff₀ hwv_pos).2 hlo, hhi⟩

/-- Counterexample showing the lower bound `ratioLower u v ≤ (wᵀ u)/(wᵀ v)` in Appendix B
(`lemma:maxratio`) fails without requiring `0 < u i` (or `w i = 0` when `u i = 0, v i > 0`):
for `u = (1, 0)`, `v = (1, 1)`, `w = (1, 1)`, all standing hypotheses hold yet
`(wᵀ u)/(wᵀ v) = 1/2 < 1 = ratioLower u v`. -/
theorem lemma4_erratum_lower_bound :
    ∃ (u v w : Fin 2 → ℝ), (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧ u ≠ 0 ∧ v ≠ 0 ∧
      (∀ i, 0 < u i → 0 < v i) ∧ (∀ i, 0 ≤ w i) ∧ 0 < ∑ i, w i * u i ∧
      (∑ i, w i * u i) / (∑ i, w i * v i) < ratioLower u v := by
  classical
  let u : Fin 2 → ℝ := ![1, 0]; let v : Fin 2 → ℝ := ![1, 1]; let w : Fin 2 → ℝ := ![1, 1]
  have hS : ratioSupport u = {0} := by
    ext i; fin_cases i <;> simp [mem_ratioSupport_iff, u]
  have hrL : ratioLower u v = 1 := by
    rw [ratioLower_eq_inf' (by rw [hS]; simp)]
    simp [hS, u, v]
  refine ⟨u, v, w, fun i ↦ by fin_cases i <;> norm_num [u],
    fun i ↦ by fin_cases i <;> norm_num [v], fun h ↦ by simpa [u] using congrFun h 0,
    fun h ↦ by simpa [v] using congrFun h 0, fun i ↦ by fin_cases i <;> norm_num [u, v],
    fun i ↦ by fin_cases i <;> norm_num [w], ?_, ?_⟩
  · simp [Fin.sum_univ_two, u, w]
  · rw [hrL]; simp [Fin.sum_univ_two, u, v, w]; norm_num

/-- Intermediate value attainment for weighted ratios in `[ratioLower u v, ratioUpper u v]`. -/
theorem exists_ratio_eq [Fintype ι] {u v : ι → ℝ} (hu_nn : ∀ i, 0 ≤ u i)
    (hu_ne : u ≠ 0) (hsupp : ∀ i, 0 < u i → 0 < v i)
    {r : ℝ} (hr : r ∈ Set.Icc (ratioLower u v) (ratioUpper u v)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ 0 < ∑ i : ι, w i * u i ∧
      (∑ i : ι, w i * u i) / (∑ i : ι, w i * v i) = r := by
  classical
  have hs := ratioSupport_nonempty hu_nn hu_ne
  obtain ⟨jstar, hjstar, hL_eq⟩ := Finset.exists_mem_eq_inf' hs (fun i ↦ u i / v i)
  obtain ⟨istar, histar, hU_eq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ u i / v i)
  rw [← ratioLower_eq_inf' hs] at hL_eq; rw [← ratioUpper_eq_sup' hs] at hU_eq
  have huj := mem_ratioSupport_iff.1 hjstar; have hui := mem_ratioSupport_iff.1 histar
  have hvj := hsupp jstar huj; have hvi := hsupp istar hui
  rcases hr.1.eq_or_lt with rfl | hrL_lt
  · exact ⟨fun k ↦ if k = jstar then 1 else 0, fun k ↦ by dsimp only; split_ifs <;> norm_num,
      by simpa using huj, by simp [hL_eq]⟩
  rcases hr.2.eq_or_lt with rfl | hr_ltU
  · exact ⟨fun k ↦ if k = istar then 1 else 0, fun k ↦ by dsimp only; split_ifs <;> norm_num,
      by simpa using hui, by simp [hU_eq]⟩
  · have hne : istar ≠ jstar := fun heq ↦ by rw [heq, ← hL_eq] at hU_eq; linarith
    let a := ratioUpper u v - r; let b := r - ratioLower u v
    have ha : 0 < a := sub_pos.2 hr_ltU; have hb : 0 < b := sub_pos.2 hrL_lt
    let w : ι → ℝ := fun k ↦ if k = jstar then a / v jstar else if k = istar then b / v istar else 0
    have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by
      dsimp [w]; split_ifs <;> [exact div_nonneg ha.le hvj.le; exact div_nonneg hb.le hvi.le; rfl]
    have hsplit : ∀ f : ι → ℝ, (∑ k : ι, w k * f k) =
        (a / v jstar) * f jstar + (b / v istar) * f istar := fun f ↦ by
      have hw' : ∀ k, w k * f k = (if k = jstar then (a / v jstar) * f jstar else 0) +
          (if k = istar then (b / v istar) * f istar else 0) := fun k ↦ by
        dsimp [w]
        by_cases h1 : k = jstar
        · have hne_i : k ≠ istar := fun h2 ↦ hne (h2.symm.trans h1)
          split_ifs; rw [h1]; ring
        · by_cases h2 : k = istar
          · split_ifs; rw [h2]; ring
          · split_ifs; ring
      simp_rw [hw', Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ,
        ite_true]
    have hsum_v : ∑ k : ι, w k * v k = ratioUpper u v - ratioLower u v := by
      rw [hsplit, div_mul_cancel₀ _ hvj.ne', div_mul_cancel₀ _ hvi.ne']; dsimp [a, b]; ring
    have hsum_u : ∑ k : ι, w k * u k = r * (ratioUpper u v - ratioLower u v) := by
      rw [hsplit, show u jstar = ratioLower u v * v jstar by rw [hL_eq, div_mul_cancel₀ _ hvj.ne'],
        show u istar = ratioUpper u v * v istar by rw [hU_eq, div_mul_cancel₀ _ hvi.ne']]
      have h1 : a / v jstar * (ratioLower u v * v jstar) = a * ratioLower u v := by field_simp
      have h2 : b / v istar * (ratioUpper u v * v istar) = b * ratioUpper u v := by field_simp
      rw [h1, h2]; dsimp [a, b]; ring
    have hgap : 0 < ratioUpper u v - ratioLower u v := sub_pos.2 (lt_trans hrL_lt hr_ltU)
    have hr_pos : 0 < r := lt_trans (ratioLower_pos hu_nn hu_ne hsupp) hrL_lt
    refine ⟨w, hw_nn, ?_, ?_⟩
    · rw [hsum_u]; exact mul_pos hr_pos hgap
    · rw [hsum_u, hsum_v, mul_div_cancel_right₀ _ hgap.ne']

end RatioBounds

/-! ### Convexity condition, counterexample, repaired theorems, and omniscient case -/

section ConvexityCondition

variable {X Y Z : Type*}

/-- Endpoint quadratic ratio condition on `(pXY, phatXY)` at `r_x^L` and `r_x^U` for all `x : X`.
-/
def RatioCond24 [Fintype Y] (pXY phatXY : PMF (X × Y)) : Prop :=
  ∀ x : X,
    let a : Y → ℝ := fun y ↦ (pXY (x, y)).toReal
    let b : Y → ℝ := fun y ↦ (phatXY (x, y)).toReal
    let c : Y → ℝ := fun y ↦ (margY phatXY y).toReal
    let rL := ratioLower a b
    let rU := ratioUpper a b
    (2 * (∑ y : Y, a y * b y) - rL * ∑ y : Y, b y * b y) * (rL * ∑ y : Y, c y * c y) ≥
      (∑ y : Y, a y * c y) ^ 2 ∧
    (2 * (∑ y : Y, a y * b y) - rU * ∑ y : Y, b y * b y) * (rU * ∑ y : Y, c y * c y) ≥
      (∑ y : Y, a y * c y) ^ 2

/-- Definitional unfolding of `RatioCond24`. -/
lemma ratioCond24_def [Fintype Y] (pXY phatXY : PMF (X × Y)) :
    RatioCond24 pXY phatXY ↔ ∀ x : X,
      let a : Y → ℝ := fun y ↦ (pXY (x, y)).toReal
      let b : Y → ℝ := fun y ↦ (phatXY (x, y)).toReal
      let c : Y → ℝ := fun y ↦ (margY phatXY y).toReal
      let rL := ratioLower a b
      let rU := ratioUpper a b
      (2 * (∑ y : Y, a y * b y) - rL * ∑ y : Y, b y * b y) * (rL * ∑ y : Y, c y * c y) ≥
        (∑ y : Y, a y * c y) ^ 2 ∧
      (2 * (∑ y : Y, a y * b y) - rU * ∑ y : Y, b y * b y) * (rU * ∑ y : Y, c y * c y) ≥
        (∑ y : Y, a y * c y) ^ 2 := Iff.rfl

section ErratumCounterexample

/-- True integer counts for the `2 × 3` counterexample (`total = 12`). -/
def errPCounts : Fin 2 × Fin 3 → ℕ
  | (0, 0) => 3 | (0, 1) => 1 | (0, 2) => 1
  | (1, 0) => 1 | (1, 1) => 4 | (1, 2) => 2

/-- Biased integer counts for the `2 × 3` counterexample (`total = 14`). -/
def errPhatCounts : Fin 2 × Fin 3 → ℕ
  | (0, 0) => 4 | (0, 1) => 2 | (0, 2) => 1
  | (1, 0) => 1 | (1, 1) => 3 | (1, 2) => 3

/-- True joint law on `Fin 2 × Fin 3` in the counterexample. -/
def errP : PMF (Fin 2 × Fin 3) := pmfOfCounts errPCounts (by decide)

/-- Biased joint law on `Fin 2 × Fin 3` in the counterexample. -/
def errPhat : PMF (Fin 2 × Fin 3) := pmfOfCounts errPhatCounts (by decide)

/-- Discrete distortion function `0`-if-equal, `1`-otherwise on `Fin 3`. -/
def errDist (y z : Fin 3) : ℝ := if y = z then 0 else 1

/-- Row-stochastic matrix for `errM1`. -/
def errM1Mat : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 4 / 10 | 0, 1 => 5 / 10 | 0, 2 => 1 / 10
  | 1, 0 => 8 / 10 | 1, 1 => 1 / 10 | 1, 2 => 1 / 10
  | 2, 0 => 1 / 10 | 2, 1 => 8 / 10 | 2, 2 => 1 / 10

/-- Row-stochastic matrix for `errM2`. -/
def errM2Mat : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 1 / 10 | 0, 1 => 8 / 10 | 0, 2 => 1 / 10
  | 1, 0 => 1 / 10 | 1, 1 => 8 / 10 | 1, 2 => 1 / 10
  | 2, 0 => 8 / 10 | 2, 1 => 1 / 10 | 2, 2 => 1 / 10

/-- Simplex-row proof for `errM1Mat`. -/
lemma errM1Mat_simplex : IsSimplexRowMatrix errM1Mat := by
  refine ⟨fun y z ↦ by fin_cases y <;> fin_cases z <;> norm_num [errM1Mat], fun y ↦ ?_⟩
  fin_cases y <;> simp [Fin.sum_univ_three, errM1Mat] <;> norm_num

/-- Simplex-row proof for `errM2Mat`. -/
lemma errM2Mat_simplex : IsSimplexRowMatrix errM2Mat := by
  refine ⟨fun y z ↦ by fin_cases y <;> fin_cases z <;> norm_num [errM2Mat], fun y ↦ ?_⟩
  fin_cases y <;> simp [Fin.sum_univ_three, errM2Mat] <;> norm_num

/-- First feasible privacy mapping `M₁` in the counterexample. -/
def errM1 : DiscreteChannel (Fin 3) (Fin 3) := channelOfMatrix errM1Mat errM1Mat_simplex

/-- Second feasible privacy mapping `M₂` in the counterexample. -/
def errM2 : DiscreteChannel (Fin 3) (Fin 3) := channelOfMatrix errM2Mat errM2Mat_simplex

/-- Mixing weights `(1/2, 1/2)` summing to `1` in `ℝ≥0`. -/
lemma halfAddHalfNNReal : (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1 := by ext; norm_num

private lemma errP_apply (x : Fin 2) (y : Fin 3) :
    (errP (x, y)).toReal = (errPCounts (x, y) : ℝ) / 12 := by
  rw [errP, toReal_pmfOfCounts_apply, show (∑ b : Fin 2 × Fin 3, errPCounts b) = 12 by decide]
  norm_num

private lemma errPhat_apply (x : Fin 2) (y : Fin 3) :
    (errPhat (x, y)).toReal = (errPhatCounts (x, y) : ℝ) / 14 := by
  rw [errPhat, toReal_pmfOfCounts_apply,
    show (∑ b : Fin 2 × Fin 3, errPhatCounts b) = 14 by decide]
  norm_num

private lemma errP_assump1 : Assump1 errP := by
  rw [assump1_iff]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [toReal_margX_apply]
    fin_cases x <;> simp [Fin.sum_univ_three, errP_apply, errPCounts] <;> norm_num
  · rw [toReal_margY_apply]
    fin_cases y <;> simp [Fin.sum_univ_two, errP_apply, errPCounts] <;> norm_num

private lemma errPhat_assump2c : Assump2c errP errPhat := by
  rw [assump2c_iff]
  intro x y _
  fin_cases x <;> fin_cases y <;> norm_num [errPhat_apply, errPhatCounts]

private lemma err_ratio_bounds_row (x : Fin 2) (rL rU : ℝ)
    (hrL : Finset.univ.inf' Finset.univ_nonempty
      (fun y : Fin 3 ↦ (errP (x, y)).toReal / (errPhat (x, y)).toReal) = rL)
    (hrU : Finset.univ.sup' Finset.univ_nonempty
      (fun y : Fin 3 ↦ (errP (x, y)).toReal / (errPhat (x, y)).toReal) = rU) :
    ratioLower (fun y ↦ (errP (x, y)).toReal) (fun y ↦ (errPhat (x, y)).toReal) = rL ∧
    ratioUpper (fun y ↦ (errP (x, y)).toReal) (fun y ↦ (errPhat (x, y)).toReal) = rU := by
  have hRS : ratioSupport (fun y ↦ (errP (x, y)).toReal) = Finset.univ := by
    ext y
    simp only [Finset.mem_univ, iff_true, mem_ratioSupport_iff]
    fin_cases x <;> fin_cases y <;> norm_num [errP_apply, errPCounts]
  refine ⟨?_, ?_⟩
  · rw [ratioLower_eq_inf' (by rw [hRS]; exact Finset.univ_nonempty)]
    convert hrL using 2
  · rw [ratioUpper_eq_sup' (by rw [hRS]; exact Finset.univ_nonempty)]
    convert hrU using 2

private lemma errRatioCond24 : RatioCond24 errP errPhat := by
  have hmarg : ∀ y : Fin 3, (margY errPhat y).toReal =
      ((errPhatCounts (0, y) : ℝ) + errPhatCounts (1, y)) / 14 := fun y ↦ by
    rw [toReal_margY_apply, Fin.sum_univ_two, errPhat_apply, errPhat_apply, add_div]
  have h0 :
      let a : Fin 3 → ℝ := fun y ↦ (errP (0, y)).toReal
      let b : Fin 3 → ℝ := fun y ↦ (errPhat (0, y)).toReal
      let c : Fin 3 → ℝ := fun y ↦ (margY errPhat y).toReal
      (2 * ∑ y, a y * b y - ratioLower a b * ∑ y, b y * b y) * (ratioLower a b * ∑ y, c y * c y) ≥
        (∑ y, a y * c y) ^ 2 ∧
      (2 * ∑ y, a y * b y - ratioUpper a b * ∑ y, b y * b y) * (ratioUpper a b * ∑ y, c y * c y) ≥
        (∑ y, a y * c y) ^ 2 := by
    obtain ⟨hrL, hrU⟩ := err_ratio_bounds_row 0 (7 / 12) (7 / 6)
      (le_antisymm
        ((Finset.inf'_le _ (Finset.mem_univ (1 : Fin 3))).trans_eq
          (by norm_num [errP_apply, errPhat_apply, errPCounts, errPhatCounts]))
        (Finset.le_inf' _ _ fun y _ ↦ by
          fin_cases y <;> norm_num [errP_apply, errPhat_apply, errPCounts, errPhatCounts]))
      (le_antisymm
        (Finset.sup'_le _ _ fun y _ ↦ by
          fin_cases y <;> norm_num [errP_apply, errPhat_apply, errPCounts, errPhatCounts])
        ((Finset.le_sup' _ (Finset.mem_univ (2 : Fin 3))).trans_eq'
          (by norm_num [errP_apply, errPhat_apply, errPCounts, errPhatCounts])))
    dsimp only; rw [hrL, hrU]
    simp only [Fin.sum_univ_three, errP_apply, errPhat_apply, hmarg, errPCounts, errPhatCounts]
    norm_num
  have h1 :
      let a : Fin 3 → ℝ := fun y ↦ (errP (1, y)).toReal
      let b : Fin 3 → ℝ := fun y ↦ (errPhat (1, y)).toReal
      let c : Fin 3 → ℝ := fun y ↦ (margY errPhat y).toReal
      (2 * ∑ y, a y * b y - ratioLower a b * ∑ y, b y * b y) * (ratioLower a b * ∑ y, c y * c y) ≥
        (∑ y, a y * c y) ^ 2 ∧
      (2 * ∑ y, a y * b y - ratioUpper a b * ∑ y, b y * b y) * (ratioUpper a b * ∑ y, c y * c y) ≥
        (∑ y, a y * c y) ^ 2 := by
    obtain ⟨hrL, hrU⟩ := err_ratio_bounds_row 1 (7 / 9) (14 / 9)
      (le_antisymm
        ((Finset.inf'_le _ (Finset.mem_univ (2 : Fin 3))).trans_eq
          (by norm_num [errP_apply, errPhat_apply, errPCounts, errPhatCounts]))
        (Finset.le_inf' _ _ fun y _ ↦ by
          fin_cases y <;> norm_num [errP_apply, errPhat_apply, errPCounts, errPhatCounts]))
      (le_antisymm
        (Finset.sup'_le _ _ fun y _ ↦ by
          fin_cases y <;> norm_num [errP_apply, errPhat_apply, errPCounts, errPhatCounts])
        ((Finset.le_sup' _ (Finset.mem_univ (1 : Fin 3))).trans_eq'
          (by norm_num [errP_apply, errPhat_apply, errPCounts, errPhatCounts])))
    dsimp only; rw [hrL, hrU]
    simp only [Fin.sum_univ_three, errP_apply, errPhat_apply, hmarg, errPCounts, errPhatCounts]
    norm_num
  rw [ratioCond24_def]; intro x; fin_cases x <;> [exact h0; exact h1]

private lemma errDist_isValid : IsValidDistortion (Equiv.refl (Fin 3)).toEmbedding errDist :=
  ⟨fun y z ↦ by dsimp [errDist]; split_ifs <;> norm_num, fun y ↦ by simp [errDist]⟩

private lemma errChannel_isFeasible (m : DiscreteChannel (Fin 3) (Fin 3)) :
    IsFeasibleMapping errP errDist 1 m := by
  rw [isFeasibleMapping_def, expectedDistortion_def]
  calc ∑ y : Fin 3, ∑ z : Fin 3, (margY errP y).toReal * (m y z).toReal * errDist y z
      ≤ ∑ y : Fin 3, ∑ z : Fin 3, (margY errP y).toReal * (m y z).toReal * 1 := by
        refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left (by dsimp [errDist]; split_ifs <;> norm_num)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = 1 := by
        simp_rw [mul_one, ← Finset.mul_sum, (m _).sum_toReal_eq_one, mul_one,
          (margY errP).sum_toReal_eq_one]

private lemma errM1_toReal (y z : Fin 3) : (errM1 y z).toReal = errM1Mat y z :=
  toReal_channelOfMatrix_apply errM1Mat errM1Mat_simplex y z

private lemma errM2_toReal (y z : Fin 3) : (errM2 y z).toReal = errM2Mat y z :=
  toReal_channelOfMatrix_apply errM2Mat errM2Mat_simplex y z

private lemma errMix_toReal (y z : Fin 3) :
    (channelMix halfAddHalfNNReal errM1 errM2 y z).toReal = (errM1Mat y z + errM2Mat y z) / 2 := by
  rw [channelMix_apply, PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ((errM1 y).apply_ne_top z))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ((errM2 y).apply_ne_top z)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, errM1_toReal, errM2_toReal]
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hhalf]; ring

private lemma errAdPostCost_M1 :
    adPostCostReal errP errPhat errM1 =
      (7 / 40 : ℝ) * Real.log (64 / 33) + (1 / 5) * Real.log (31 / 15) +
      (1 / 24) * Real.log 2 + ((19 / 60) * Real.log (64 / 31) +
      (5 / 24) * Real.log (31 / 16) + (7 / 120) * Real.log 2) := by
  rw [adPostCostReal_def]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, toReal_jointXZ_apply,
    toReal_margZ_apply_eq_sum_jointXZ, errP_apply, errPhat_apply, errM1_toReal, errPCounts,
    errPhatCounts, errM1Mat]
  norm_num

private lemma errAdPostCost_M2 :
    adPostCostReal errP errPhat errM2 =
      (1 / 10 : ℝ) * Real.log 3 + (11 / 40) * Real.log (12 / 7) +
      (1 / 24) * Real.log 2 + ((7 / 40) * Real.log (3 / 2) +
      (7 / 20) * Real.log (12 / 5) + (7 / 120) * Real.log 2) := by
  rw [adPostCostReal_def]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, toReal_jointXZ_apply,
    toReal_margZ_apply_eq_sum_jointXZ, errP_apply, errPhat_apply, errM2_toReal, errPCounts,
    errPhatCounts, errM2Mat]
  norm_num

private lemma errAdPostCost_Mix :
    adPostCostReal errP errPhat (channelMix halfAddHalfNNReal errM1 errM2) =
      (11 / 80 : ℝ) * Real.log (106 / 47) + (19 / 80) * Real.log (146 / 79) +
      (1 / 24) * Real.log 2 + ((59 / 240) * Real.log (106 / 59) +
      (67 / 240) * Real.log (146 / 67) + (7 / 120) * Real.log 2) := by
  rw [adPostCostReal_def]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, toReal_jointXZ_apply,
    toReal_margZ_apply_eq_sum_jointXZ, errP_apply, errPhat_apply, errMix_toReal, errPCounts,
    errPhatCounts, errM1Mat, errM2Mat]
  norm_num

private lemma errAdPostCost_gap_pos :
    adPostCostReal errP errPhat (channelMix halfAddHalfNNReal errM1 errM2) <
      (1 / 2 : ℝ) * adPostCostReal errP errPhat errM1 +
        (1 / 2 : ℝ) * adPostCostReal errP errPhat errM2 := by
  have hdiff : 240 * ((1 / 2 : ℝ) * adPostCostReal errP errPhat errM1 +
      (1 / 2 : ℝ) * adPostCostReal errP errPhat errM2 -
      adPostCostReal errP errPhat (channelMix halfAddHalfNNReal errM1 errM2)) =
      (21 : ℝ) * Real.log (64 / 33) + (24 : ℝ) * Real.log (31 / 15) +
      (38 : ℝ) * Real.log (64 / 31) + (25 : ℝ) * Real.log (31 / 16) +
      (12 : ℝ) * Real.log 3 + (33 : ℝ) * Real.log (12 / 7) +
      (21 : ℝ) * Real.log (3 / 2) + (42 : ℝ) * Real.log (12 / 5) -
      ((33 : ℝ) * Real.log (106 / 47) + (57 : ℝ) * Real.log (146 / 79) +
      (59 : ℝ) * Real.log (106 / 59) + (67 : ℝ) * Real.log (146 / 67)) := by
    rw [errAdPostCost_M1, errAdPostCost_M2, errAdPostCost_Mix]; ring
  suffices hpos : 0 < 240 * ((1 / 2 : ℝ) * adPostCostReal errP errPhat errM1 +
      (1 / 2 : ℝ) * adPostCostReal errP errPhat errM2 -
      adPostCostReal errP errPhat (channelMix halfAddHalfNNReal errM1 errM2)) by linarith
  rw [hdiff]
  let N : ℕ := 64 ^ 59 * 31 ^ 49 * 3 ^ 33 * 12 ^ 75 * 47 ^ 33 * 79 ^ 57 * 59 ^ 59 * 67 ^ 67
  let D : ℕ := 33 ^ 21 * 15 ^ 24 * 31 ^ 38 * 16 ^ 25 * 7 ^ 33 * 2 ^ 21 * 5 ^ 42 *
    106 ^ 92 * 146 ^ 124
  have hN_pos : (0 : ℝ) < N := by positivity
  have hD_pos : (0 : ℝ) < D := by positivity
  have hlog_eq :
      (21 : ℝ) * Real.log (64 / 33) + (24 : ℝ) * Real.log (31 / 15) +
      (38 : ℝ) * Real.log (64 / 31) + (25 : ℝ) * Real.log (31 / 16) +
      (12 : ℝ) * Real.log 3 + (33 : ℝ) * Real.log (12 / 7) +
      (21 : ℝ) * Real.log (3 / 2) + (42 : ℝ) * Real.log (12 / 5) -
      ((33 : ℝ) * Real.log (106 / 47) + (57 : ℝ) * Real.log (146 / 79) +
      (59 : ℝ) * Real.log (106 / 59) + (67 : ℝ) * Real.log (146 / 67)) =
      Real.log ((N : ℝ) / D) := by
    rw [Real.log_div hN_pos.ne' hD_pos.ne']
    have hmul_nat : ∀ a b : ℕ, 0 < a → 0 < b →
        Real.log ((a * b : ℕ) : ℝ) = Real.log (a : ℝ) + Real.log (b : ℝ) :=
      fun a b ha hb ↦ by rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hpow : ∀ a n : ℕ, Real.log ((a ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log (a : ℝ) :=
      fun a n ↦ by rw [Nat.cast_pow, Real.log_pow]
    have hN_log : Real.log (N : ℝ) =
        59 * Real.log 64 + 49 * Real.log 31 + 33 * Real.log 3 + 75 * Real.log 12 +
        33 * Real.log 47 + 57 * Real.log 79 + 59 * Real.log 59 + 67 * Real.log 67 := by
      dsimp only [N]
      repeat' rw [hmul_nat _ _ (by positivity) (by positivity)]
      simp only [hpow, Nat.cast_ofNat]
    have hD_log : Real.log (D : ℝ) =
        21 * Real.log 33 + 24 * Real.log 15 + 38 * Real.log 31 + 25 * Real.log 16 +
        33 * Real.log 7 + 21 * Real.log 2 + 42 * Real.log 5 + 92 * Real.log 106 +
        124 * Real.log 146 := by
      dsimp only [D]
      repeat' rw [hmul_nat _ _ (by positivity) (by positivity)]
      simp only [hpow, Nat.cast_ofNat]
    rw [hN_log, hD_log]
    repeat' rw [Real.log_div (by norm_num) (by norm_num)]
    ring
  rw [hlog_eq]
  refine Real.log_pos ((one_lt_div hD_pos).2 ?_)
  exact_mod_cast (by norm_num [N, D] : D < N)

/-- Concrete `2 × 3` counterexample disproving the unconditional ternary convexity claim:
`errP` and `errPhat` satisfy `Assump1`, `Assump2c`, and `RatioCond24`, `errM1` and `errM2` and
their `1/2`-mixture are feasible for `errDist` and tolerance `1`, yet `adLeakageReal` strictly
violates Jensen's inequality at the midpoint. -/
theorem thm3_erratum_card_Y_three :
    Assump1 errP ∧ Assump2c errP errPhat ∧ RatioCond24 errP errPhat ∧
      IsValidDistortion (Equiv.refl (Fin 3)).toEmbedding errDist ∧
      IsFeasibleMapping errP errDist 1 errM1 ∧ IsFeasibleMapping errP errDist 1 errM2 ∧
      IsFeasibleMapping errP errDist 1 (channelMix halfAddHalfNNReal errM1 errM2) ∧
      (1 / 2 : ℝ) * adLeakageReal errP errPhat errM1 +
        (1 / 2 : ℝ) * adLeakageReal errP errPhat errM2 <
        adLeakageReal errP errPhat (channelMix halfAddHalfNNReal errM1 errM2) := by
  refine ⟨errP_assump1, errPhat_assump2c, errRatioCond24, errDist_isValid,
    errChannel_isFeasible errM1, errChannel_isFeasible errM2, errChannel_isFeasible _, ?_⟩
  simp only [adLeakageReal_def]
  linarith [errAdPostCost_gap_pos]

/-- Existential counterexample showing the hypotheses of `Assump1`, `Assump2c`, `RatioCond24`, and
distortion feasibility do not force convexity of `adLeakageReal` on a three-element useful
alphabet `Fin 3`. -/
theorem exists_thm3_erratum_card_Y_three :
    ∃ (pXY phatXY : PMF (Fin 2 × Fin 3)) (d : Fin 3 → Fin 3 → ℝ)
      (m₁ m₂ : DiscreteChannel (Fin 3) (Fin 3)),
      Assump1 pXY ∧ Assump2c pXY phatXY ∧ RatioCond24 pXY phatXY ∧
        IsValidDistortion (Equiv.refl (Fin 3)).toEmbedding d ∧
        IsFeasibleMapping pXY d 1 m₁ ∧ IsFeasibleMapping pXY d 1 m₂ ∧
        IsFeasibleMapping pXY d 1 (channelMix halfAddHalfNNReal m₁ m₂) ∧
        (1 / 2 : ℝ) * adLeakageReal pXY phatXY m₁ +
          (1 / 2 : ℝ) * adLeakageReal pXY phatXY m₂ <
          adLeakageReal pXY phatXY (channelMix halfAddHalfNNReal m₁ m₂) :=
  ⟨errP, errPhat, errDist, errM1, errM2, thm3_erratum_card_Y_three⟩

end ErratumCounterexample

section RepairedConvexity

private def h1Fun [Fintype Y] (a b c : Y → ℝ) (t : EuclideanSpace ℝ Y) : ℝ :=
  (∑ y : Y, a y * t y) * Real.log ((∑ y : Y, b y * t y) / (∑ y : Y, c y * t y))

private def h1Grad [Fintype Y] (a b c : EuclideanSpace ℝ Y) (t : EuclideanSpace ℝ Y) :
    EuclideanSpace ℝ Y :=
  Real.log (inner ℝ b t / inner ℝ c t) • a +
    (inner ℝ a t / inner ℝ b t) • b - (inner ℝ a t / inner ℝ c t) • c

private def h1Hess [Fintype Y] (a b c : EuclideanSpace ℝ Y) (t : EuclideanSpace ℝ Y) :
    EuclideanSpace ℝ Y →L[ℝ] EuclideanSpace ℝ Y :=
  let A := inner ℝ a t; let B := inner ℝ b t; let C := inner ℝ c t
  ((B⁻¹ • _root_.innerSL ℝ b - C⁻¹ • _root_.innerSL ℝ c).smulRight a) +
  ((B⁻¹ • _root_.innerSL ℝ a - (A / B ^ 2) • _root_.innerSL ℝ b).smulRight b) -
  ((C⁻¹ • _root_.innerSL ℝ a - (A / C ^ 2) • _root_.innerSL ℝ c).smulRight c)

private lemma inner_toLp_eq [Fintype Y] (u : Y → ℝ) (t : EuclideanSpace ℝ Y) :
    inner ℝ (WithLp.toLp 2 u) t = ∑ y : Y, u y * t y := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _

private lemma inner_pos_of_posOrthant [Fintype Y] {u : Y → ℝ} (hu_nn : ∀ y, 0 ≤ u y)
    (hu_ne : u ≠ 0) {t : EuclideanSpace ℝ Y} (ht : ∀ y, 0 < t y) :
    0 < inner ℝ (WithLp.toLp 2 u) t := by
  rw [inner_toLp_eq]
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hu_ne
  exact lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (hu_nn y₀) hy₀.symm) (ht y₀))
    (Finset.single_le_sum (fun y _ ↦ mul_nonneg (hu_nn y) (ht y).le) (Finset.mem_univ y₀))

private lemma isOpen_posOrthant [Finite Y] :
    IsOpen {t : EuclideanSpace ℝ Y | ∀ y, 0 < t y} := by
  have heq : {t : EuclideanSpace ℝ Y | ∀ y, 0 < t y} =
      ⋂ y : Y, {t : EuclideanSpace ℝ Y | 0 < t y} := by ext t; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun y ↦
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Y ↦ ℝ) y)

private lemma convex_posOrthant : Convex ℝ {t : EuclideanSpace ℝ Y | ∀ y, 0 < t y} := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab y
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [show b = 1 by linarith, ht₂ y]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (ht₁ y)) (mul_nonneg hb (ht₂ y).le)

private lemma hasGradientAt_h1Fun [Fintype Y] {a b c : Y → ℝ}
    (hb_nn : ∀ y, 0 ≤ b y) (hb_ne : b ≠ 0) (hc_pos : ∀ y, 0 < c y) [Nonempty Y]
    {t : EuclideanSpace ℝ Y} (ht : ∀ y, 0 < t y) :
    HasGradientAt (h1Fun a b c)
      (h1Grad (WithLp.toLp 2 a) (WithLp.toLp 2 b) (WithLp.toLp 2 c) t) t := by
  let aE := WithLp.toLp 2 a; let bE := WithLp.toLp 2 b; let cE := WithLp.toLp 2 c
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hc_nn : ∀ y, 0 ≤ c y := fun y ↦ (hc_pos y).le
  have hc_ne : c ≠ 0 := fun h ↦ (hc_pos y₀).ne' (congrFun h y₀)
  have hB_pos := inner_pos_of_posOrthant hb_nn hb_ne ht
  have hC_pos := inner_pos_of_posOrthant hc_nn hc_ne ht
  have hA := (_root_.innerSL ℝ aE).hasFDerivAt (x := t)
  have hB := (_root_.innerSL ℝ bE).hasFDerivAt (x := t)
  have hC := (_root_.innerSL ℝ cE).hasFDerivAt (x := t)
  have hev : (fun s : EuclideanSpace ℝ Y ↦
        _root_.innerSL ℝ aE s * Real.log (_root_.innerSL ℝ bE s) -
          _root_.innerSL ℝ aE s * Real.log (_root_.innerSL ℝ cE s)) =ᶠ[𝓝 t]
      h1Fun a b c := by
    filter_upwards [isOpen_posOrthant.mem_nhds ht] with s hs
    have hBs := inner_pos_of_posOrthant hb_nn hb_ne hs
    have hCs := inner_pos_of_posOrthant hc_nn hc_ne hs
    simp only [_root_.innerSL_apply_apply, h1Fun, aE, bE, cE, ← inner_toLp_eq,
      Real.log_div hBs.ne' hCs.ne', mul_sub]
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hA.mul (hB.log hB_pos.ne')).sub (hA.mul (hC.log hC_pos.ne'))).congr_of_eventuallyEq
    hev.symm).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply, smul_apply,
    _root_.innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, h1Grad, inner_sub_left,
    inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  rw [Real.log_div hB_pos.ne' hC_pos.ne']
  have hB' : inner ℝ bE t ≠ 0 := hB_pos.ne'; have hC' : inner ℝ cE t ≠ 0 := hC_pos.ne'
  field_simp; ring

private lemma hasFDerivAt_h1Grad [Fintype Y] {a b c : Y → ℝ}
    (hb_nn : ∀ y, 0 ≤ b y) (hb_ne : b ≠ 0) (hc_pos : ∀ y, 0 < c y) [Nonempty Y]
    {t : EuclideanSpace ℝ Y} (ht : ∀ y, 0 < t y) :
    HasFDerivAt (h1Grad (WithLp.toLp 2 a) (WithLp.toLp 2 b) (WithLp.toLp 2 c))
      (h1Hess (WithLp.toLp 2 a) (WithLp.toLp 2 b) (WithLp.toLp 2 c) t) t := by
  let aE := WithLp.toLp 2 a; let bE := WithLp.toLp 2 b; let cE := WithLp.toLp 2 c
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hc_nn : ∀ y, 0 ≤ c y := fun y ↦ (hc_pos y).le
  have hc_ne : c ≠ 0 := fun h ↦ (hc_pos y₀).ne' (congrFun h y₀)
  have hB_pos := inner_pos_of_posOrthant hb_nn hb_ne ht
  have hC_pos := inner_pos_of_posOrthant hc_nn hc_ne ht
  have hA := (_root_.innerSL ℝ aE).hasFDerivAt (x := t)
  have hB := (_root_.innerSL ℝ bE).hasFDerivAt (x := t)
  have hC := (_root_.innerSL ℝ cE).hasFDerivAt (x := t)
  have ht1 := ((hB.log hB_pos.ne').sub (hC.log hC_pos.ne')).smul_const aE
  have ht2 := (hA.mul ((hasDerivAt_inv hB_pos.ne').comp_hasFDerivAt t hB)).smul_const bE
  have ht3 := (hA.mul ((hasDerivAt_inv hC_pos.ne').comp_hasFDerivAt t hC)).smul_const cE
  have hev : (fun s : EuclideanSpace ℝ Y ↦
        (Real.log (_root_.innerSL ℝ bE s) - Real.log (_root_.innerSL ℝ cE s)) • aE +
          (_root_.innerSL ℝ aE s * (_root_.innerSL ℝ bE s)⁻¹) • bE -
          (_root_.innerSL ℝ aE s * (_root_.innerSL ℝ cE s)⁻¹) • cE) =ᶠ[𝓝 t]
      h1Grad aE bE cE := by
    filter_upwards [isOpen_posOrthant.mem_nhds ht] with s hs
    have hBs := inner_pos_of_posOrthant hb_nn hb_ne hs
    have hCs := inner_pos_of_posOrthant hc_nn hc_ne hs
    simp only [_root_.innerSL_apply_apply, h1Grad, bE, cE]
    rw [Real.log_div hBs.ne' hCs.ne', div_eq_mul_inv, div_eq_mul_inv]
  refine (((ht1.add ht2).sub ht3).congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, _root_.innerSL_apply_apply, smul_eq_mul,
    h1Hess, Function.comp_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, aE, bE, cE]
  ring

private lemma inner_h1Hess_eq [Fintype Y] (a b c t v : EuclideanSpace ℝ Y)
    (hB : inner ℝ b t ≠ 0) (hC : inner ℝ c t ≠ 0) :
    let u := inner ℝ c t • b - inner ℝ b t • c
    let w := (2 * inner ℝ b t * inner ℝ c t) • a - (inner ℝ a t * inner ℝ c t) • b -
      (inner ℝ a t * inner ℝ b t) • c
    inner ℝ (h1Hess a b c t v) v =
      (inner ℝ u v * inner ℝ w v) / (inner ℝ b t ^ 2 * inner ℝ c t ^ 2) := by
  intro u w
  simp only [h1Hess, FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, _root_.innerSL_apply_apply, smul_eq_mul,
    inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  dsimp [u, w]
  simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  field_simp; ring

private lemma quad_cond_on_Icc [Fintype Y] {a b c : EuclideanSpace ℝ Y} {rL rU : ℝ}
    (h1 : (2 * inner ℝ a b - rL * inner ℝ b b) * (rL * inner ℝ c c) ≥ (inner ℝ a c) ^ 2)
    (h2 : (2 * inner ℝ a b - rU * inner ℝ b b) * (rU * inner ℝ c c) ≥ (inner ℝ a c) ^ 2)
    {r : ℝ} (hr : r ∈ Set.Icc rL rU) :
    (2 * inner ℝ a b - r * inner ℝ b b) * (r * inner ℝ c c) ≥ (inner ℝ a c) ^ 2 := by
  rcases (hr.1.trans hr.2).eq_or_lt with heq | hlt
  · rwa [show r = rL by linarith [hr.1, hr.2]]
  · let lam := (r - rL) / (rU - rL)
    have hgap : 0 < rU - rL := sub_pos.2 hlt
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.2 hr.1) hgap.le
    have hlam1 : lam ≤ 1 := (div_le_one hgap).2 (by linarith [hr.2])
    have hr_rep : r = (1 - lam) * rL + lam * rU := by dsimp [lam]; field_simp; ring
    have hdiff : (2 * inner ℝ a b - r * inner ℝ b b) * (r * inner ℝ c c) -
        ((1 - lam) * ((2 * inner ℝ a b - rL * inner ℝ b b) * (rL * inner ℝ c c)) +
        lam * ((2 * inner ℝ a b - rU * inner ℝ b b) * (rU * inner ℝ c c))) =
        lam * (1 - lam) * (rU - rL) ^ 2 * inner ℝ b b * inner ℝ c c := by
      rw [hr_rep]; ring
    have hnn : 0 ≤ lam * (1 - lam) * (rU - rL) ^ 2 * inner ℝ b b * inner ℝ c c :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hlam0 (sub_nonneg.2 hlam1)) (sq_nonneg _))
        real_inner_self_nonneg) real_inner_self_nonneg
    nlinarith

private lemma wu_nonneg_of_quad_at [Fintype Y] {a b c t : EuclideanSpace ℝ Y}
    (hA_pos : 0 < inner ℝ a t) (hB_pos : 0 < inner ℝ b t) (hc_ne : c ≠ 0)
    (hquad : (2 * inner ℝ a b - (inner ℝ a t / inner ℝ b t) * inner ℝ b b) *
      ((inner ℝ a t / inner ℝ b t) * inner ℝ c c) ≥ (inner ℝ a c) ^ 2) :
    0 ≤ inner ℝ ((2 * inner ℝ b t * inner ℝ c t) • a - (inner ℝ a t * inner ℝ c t) • b -
      (inner ℝ a t * inner ℝ b t) • c) (inner ℝ c t • b - inner ℝ b t • c) := by
  let A := inner ℝ a t; let B := inner ℝ b t; let C := inner ℝ c t; let r := A / B
  have hcc : 0 < inner ℝ c c := inner_self_ne_zero.2 hc_ne |>.lt_of_le' real_inner_self_nonneg
  have hs_pos : 0 < r * inner ℝ c c := mul_pos (div_pos hA_pos hB_pos) hcc
  have hform : (r * inner ℝ c c) * ((2 * inner ℝ a b - r * inner ℝ b b) * C ^ 2 -
      2 * inner ℝ a c * B * C + (r * inner ℝ c c) * B ^ 2) =
      (r * inner ℝ c c * B - inner ℝ a c * C) ^ 2 +
      ((2 * inner ℝ a b - r * inner ℝ b b) * (r * inner ℝ c c) - (inner ℝ a c) ^ 2) *
        C ^ 2 := by ring
  have hpoly_nn : 0 ≤ (2 * inner ℝ a b - r * inner ℝ b b) * C ^ 2 -
      2 * inner ℝ a c * B * C + (r * inner ℝ c c) * B ^ 2 := by
    have hrhs_nn : 0 ≤ (r * inner ℝ c c * B - inner ℝ a c * C) ^ 2 +
        ((2 * inner ℝ a b - r * inner ℝ b b) * (r * inner ℝ c c) - (inner ℝ a c) ^ 2) *
          C ^ 2 := add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 hquad) (sq_nonneg _))
    rw [← hform] at hrhs_nn; exact nonneg_of_mul_nonneg_right hrhs_nn hs_pos
  have hB_wu : B * inner ℝ ((2 * B * C) • a - (A * C) • b - (A * B) • c)
      (C • b - B • c) = B ^ 2 * ((2 * inner ℝ a b - r * inner ℝ b b) * C ^ 2 -
        2 * inner ℝ a c * B * C + (r * inner ℝ c c) * B ^ 2) := by
    dsimp [r, A, B, C]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    have hB' : inner ℝ b t ≠ 0 := hB_pos.ne'
    rw [real_inner_comm b a, real_inner_comm c a, real_inner_comm c b]
    field_simp; ring
  exact nonneg_of_mul_nonneg_right (hB_wu ▸ mul_nonneg (sq_nonneg _) hpoly_nn) hB_pos

private lemma h1Fun_convexOn_pos_of_mem_span [Fintype Y]
    {a b c : Y → ℝ} (ha_nn : ∀ y, 0 ≤ a y) (hb_nn : ∀ y, 0 ≤ b y) (ha_ne : a ≠ 0) (hb_ne : b ≠ 0)
    (hsupp : ∀ y, 0 < a y → 0 < b y) (hc_pos : ∀ y, 0 < c y) [Nonempty Y]
    (hcond : (2 * (∑ y : Y, a y * b y) - ratioLower a b * ∑ y : Y, b y * b y) *
      (ratioLower a b * ∑ y : Y, c y * c y) ≥ (∑ y : Y, a y * c y) ^ 2 ∧
      (2 * (∑ y : Y, a y * b y) - ratioUpper a b * ∑ y : Y, b y * b y) *
      (ratioUpper a b * ∑ y : Y, c y * c y) ≥ (∑ y : Y, a y * c y) ^ 2)
    (hspan : a ∈ Submodule.span ℝ {b, c}) :
    ConvexOn ℝ {t : EuclideanSpace ℝ Y | ∀ y, 0 < t y} (h1Fun a b c) := by
  classical
  let aE := WithLp.toLp 2 a; let bE := WithLp.toLp 2 b; let cE := WithLp.toLp 2 c
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hc_nn : ∀ y, 0 ≤ c y := fun y ↦ (hc_pos y).le
  have hc_ne : c ≠ 0 := fun h ↦ (hc_pos y₀).ne' (congrFun h y₀)
  have hcE_ne : cE ≠ 0 := fun h ↦ hc_ne (funext fun y ↦ by
    simpa [cE] using congrArg (fun v ↦ v y) h)
  have heq_in : ∀ p q : Y → ℝ, inner ℝ (WithLp.toLp 2 p) (WithLp.toLp 2 q) = ∑ y, p y * q y :=
    fun p q ↦ by simp [PiLp.inner_apply, mul_comm]
  have h1c : (2 * inner ℝ aE bE - ratioLower a b * inner ℝ bE bE) *
      (ratioLower a b * inner ℝ cE cE) ≥ (inner ℝ aE cE) ^ 2 := by
    simpa only [heq_in] using hcond.1
  have h2c : (2 * inner ℝ aE bE - ratioUpper a b * inner ℝ bE bE) *
      (ratioUpper a b * inner ℝ cE cE) ≥ (inner ℝ aE cE) ^ 2 := by
    simpa only [heq_in] using hcond.2
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_posOrthant isOpen_posOrthant
    (H := h1Hess aE bE cE)
    (fun t ht ↦ (hasGradientAt_h1Fun hb_nn hb_ne hc_pos ht).differentiableAt)
    (fun t ht ↦ ?_) (fun t ht v ↦ ?_)
  · have hev : gradient (h1Fun a b c) =ᶠ[𝓝 t] h1Grad aE bE cE := by
      filter_upwards [isOpen_posOrthant.mem_nhds ht] with s hs
      exact (hasGradientAt_h1Fun hb_nn hb_ne hc_pos hs).gradient
    exact (hasFDerivAt_h1Grad hb_nn hb_ne hc_pos ht).congr_of_eventuallyEq hev
  · have hA_pos := inner_pos_of_posOrthant ha_nn ha_ne ht
    have hB_pos := inner_pos_of_posOrthant hb_nn hb_ne ht
    have hC_pos := inner_pos_of_posOrthant hc_nn hc_ne ht
    rw [inner_h1Hess_eq aE bE cE t v hB_pos.ne' hC_pos.ne']
    refine div_nonneg ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    by_cases hcol : ∃ k : ℝ, bE = k • cE
    · obtain ⟨k, hk⟩ := hcol
      have hu0 : inner ℝ cE t • bE - inner ℝ bE t • cE = 0 := by
        rw [hk, inner_smul_left, RCLike.conj_to_real]; module
      simp [hu0]
    · push Not at hcol
      obtain ⟨μ₁, μ₂, hμ⟩ := Submodule.mem_span_pair.1 hspan
      have haE_span : aE = μ₁ • bE + μ₂ • cE := by ext y; exact (congrFun hμ y).symm
      let u := inner ℝ cE t • bE - inner ℝ bE t • cE
      let w := (2 * inner ℝ bE t * inner ℝ cE t) • aE - (inner ℝ aE t * inner ℝ cE t) • bE -
        (inner ℝ aE t * inner ℝ bE t) • cE
      let lam := μ₁ * inner ℝ bE t - μ₂ * inner ℝ cE t
      have hw_eq : w = lam • u := by
        have hA_eq : inner ℝ aE t = μ₁ * inner ℝ bE t + μ₂ * inner ℝ cE t := by
          rw [haE_span, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
            RCLike.conj_to_real]
        dsimp only [w, u, lam]
        rw [hA_eq, haE_span]
        ext y
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hlam_nn : 0 ≤ lam := by
        have hs := ratioSupport_nonempty ha_nn ha_ne
        obtain ⟨jstar, hjstar, hL_eq⟩ := Finset.exists_mem_eq_inf' hs (fun y ↦ a y / b y)
        rw [← ratioLower_eq_inf' hs] at hL_eq
        have haj : 0 < a jstar := mem_ratioSupport_iff.1 hjstar
        have hbj : 0 < b jstar := hsupp jstar haj
        have hcj : 0 < c jstar := hc_pos jstar
        let e : EuclideanSpace ℝ Y := WithLp.toLp 2 fun y ↦ if y = jstar then 1 else 0
        have he_in : ∀ p : Y → ℝ, inner ℝ (WithLp.toLp 2 p) e = p jstar := fun p ↦ by
          simp [e, PiLp.inner_apply]
        have hwu₀ : 0 ≤ inner ℝ ((2 * inner ℝ bE e * inner ℝ cE e) • aE -
            (inner ℝ aE e * inner ℝ cE e) • bE - (inner ℝ aE e * inner ℝ bE e) • cE)
            (inner ℝ cE e • bE - inner ℝ bE e • cE) := by
          refine wu_nonneg_of_quad_at (by simpa [he_in] using haj) (by simpa [he_in] using hbj)
            hcE_ne ?_
          simpa [he_in, hL_eq] using h1c
        have hu₀_ne : inner ℝ cE e • bE - inner ℝ bE e • cE ≠ 0 := fun h0 ↦
          hcol (b jstar / c jstar) <| by
            have h0' : c jstar • bE = b jstar • cE := sub_eq_zero.1 (by simpa [he_in] using h0)
            have h1' := congrArg (fun x ↦ (c jstar)⁻¹ • x) h0'
            rw [smul_smul, inv_mul_cancel₀ hcj.ne', one_smul, smul_smul, ← div_eq_inv_mul] at h1'
            exact h1'
        have hw₀_eq : (2 * inner ℝ bE e * inner ℝ cE e) • aE - (inner ℝ aE e * inner ℝ cE e) • bE -
            (inner ℝ aE e * inner ℝ bE e) • cE =
            (μ₁ * b jstar - μ₂ * c jstar) • (inner ℝ cE e • bE - inner ℝ bE e • cE) := by
          have hA_eq : inner ℝ aE e = μ₁ * b jstar + μ₂ * c jstar := by
            rw [he_in]; exact (congrFun hμ jstar).symm
          have hB_eq : inner ℝ bE e = b jstar := he_in b
          have hC_eq : inner ℝ cE e = c jstar := he_in c
          rw [hA_eq, hB_eq, hC_eq, haE_span]
          ext y
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hw₀_eq, inner_smul_left, RCLike.conj_to_real] at hwu₀
        have hcoeff₀ : 0 ≤ μ₁ * b jstar - μ₂ * c jstar :=
          nonneg_of_mul_nonneg_left hwu₀ (inner_self_ne_zero.2 hu₀_ne |>.lt_of_le'
            real_inner_self_nonneg)
        by_cases hμ₂ : μ₂ ≤ 0
        · have hμ₁ : 0 ≤ μ₁ := by
            by_contra hlt; push Not at hlt
            have hneg : a jstar < 0 := by
              rw [← congrFun hμ jstar]; dsimp; nlinarith
            linarith
          dsimp [lam]; nlinarith [hB_pos, hC_pos]
        · push Not at hμ₂
          have hμ₁ : 0 < μ₁ := by nlinarith
          have ha_pos : ∀ y, 0 < a y := fun y ↦ by
            rw [← congrFun hμ y]; dsimp; nlinarith [hb_nn y, hc_pos y]
          have hrb := ratio_bounds ha_nn hb_nn ha_ne hsupp (w := fun y ↦ t y)
            (fun y ↦ (ht y).le) (fun i _ ha0 ↦ absurd ha0 (ha_pos i).ne')
            (by simpa only [inner_toLp_eq, mul_comm] using hA_pos)
          have hwu := wu_nonneg_of_quad_at hA_pos hB_pos hcE_ne
            (quad_cond_on_Icc h1c h2c (by
              rw [inner_toLp_eq, inner_toLp_eq]; simp_rw [mul_comm _ (t _)]; exact hrb.2))
          have hw_eq' :
              (2 * inner ℝ bE t * inner ℝ cE t) • aE - (inner ℝ aE t * inner ℝ cE t) • bE -
                (inner ℝ aE t * inner ℝ bE t) • cE =
                lam • (inner ℝ cE t • bE - inner ℝ bE t • cE) :=
            hw_eq
          rw [hw_eq', inner_smul_left, RCLike.conj_to_real] at hwu
          by_cases hu0 : inner ℝ cE t • bE - inner ℝ bE t • cE = 0
          · have : bE = (inner ℝ bE t / inner ℝ cE t) • cE := by
              have h0' := sub_eq_zero.1 hu0
              have := congrArg (fun x ↦ (inner ℝ cE t)⁻¹ • x) h0'
              rwa [smul_smul, inv_mul_cancel₀ hC_pos.ne', one_smul, smul_smul,
                ← div_eq_inv_mul] at this
            exact False.elim (hcol _ this)
          · exact nonneg_of_mul_nonneg_left hwu (inner_self_ne_zero.2 hu0 |>.lt_of_le'
              real_inner_self_nonneg)
      change 0 ≤ inner ℝ u v * inner ℝ w v
      rw [hw_eq, inner_smul_left, RCLike.conj_to_real]
      calc 0 ≤ lam * (inner ℝ u v) ^ 2 := mul_nonneg hlam_nn (sq_nonneg _)
        _ = inner ℝ u v * (lam * inner ℝ u v) := by ring

private lemma h1Fun_convexOn_pos_of_card_le_two [Fintype Y] (hcard : Fintype.card Y ≤ 2)
    {a b c : Y → ℝ} (ha_nn : ∀ y, 0 ≤ a y) (hb_nn : ∀ y, 0 ≤ b y) (ha_ne : a ≠ 0) (hb_ne : b ≠ 0)
    (hsupp : ∀ y, 0 < a y → 0 < b y) (hc_pos : ∀ y, 0 < c y) [Nonempty Y]
    (hcond : (2 * (∑ y : Y, a y * b y) - ratioLower a b * ∑ y : Y, b y * b y) *
      (ratioLower a b * ∑ y : Y, c y * c y) ≥ (∑ y : Y, a y * c y) ^ 2 ∧
      (2 * (∑ y : Y, a y * b y) - ratioUpper a b * ∑ y : Y, b y * b y) *
      (ratioUpper a b * ∑ y : Y, c y * c y) ≥ (∑ y : Y, a y * c y) ^ 2) :
    ConvexOn ℝ {t : EuclideanSpace ℝ Y | ∀ y, 0 < t y} (h1Fun a b c) := by
  by_cases hcol : ∃ k : ℝ, b = k • c
  · obtain ⟨k, hk⟩ := hcol
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have hk_pos : 0 < k := by
      obtain ⟨y₁, hy₁⟩ := Function.ne_iff.1 hb_ne
      have hb1 : 0 < b y₁ := lt_of_le_of_ne (hb_nn y₁) hy₁.symm
      rw [hk] at hb1; exact pos_of_mul_pos_left hb1 (hc_pos y₁).le
    refine ⟨convex_posOrthant, fun t₁ ht₁ t₂ ht₂ α β hα hβ hαβ ↦ ?_⟩
    have hlin : ∀ t : EuclideanSpace ℝ Y, (∀ y, 0 < t y) →
        h1Fun a b c t = (∑ y : Y, a y * t y) * Real.log k := fun t ht ↦ by
      have hC_pos : 0 < ∑ y : Y, c y * t y := lt_of_lt_of_le (mul_pos (hc_pos y₀) (ht y₀))
        (Finset.single_le_sum (fun y _ ↦ mul_nonneg (hc_pos y).le (ht y).le) (Finset.mem_univ y₀))
      have hB_eq : ∑ y : Y, b y * t y = k * ∑ y : Y, c y * t y := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by simp [hk, mul_assoc]
      rw [h1Fun, hB_eq, mul_div_cancel_right₀ _ hC_pos.ne']
    rw [hlin _ (convex_posOrthant ht₁ ht₂ hα hβ hαβ), hlin _ ht₁, hlin _ ht₂]
    have hlin_comb : ∑ y : Y, a y * (α * t₁ y + β * t₂ y) =
        α * (∑ y : Y, a y * t₁ y) + β * (∑ y : Y, a y * t₂ y) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y _ ↦ by ring)
        (Finset.sum_congr rfl fun y _ ↦ by ring)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hlin_comb]
    exact le_of_eq (by ring)
  · push Not at hcol
    have hli : LinearIndependent ℝ ![b, c] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 : g 0 • b + g 1 • c = 0 := by simpa [Fin.sum_univ_two] using hg
      have hg0 : g 0 = 0 := by
        by_contra h0ne
        exact hcol (-(g 1 / g 0)) <| funext fun y ↦ by
          have hy := congrFun h0 y
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy ⊢
          field_simp; linarith
      have hg1 : g 1 = 0 := by
        by_contra h1ne
        rw [hg0, zero_smul, zero_add] at h0
        obtain ⟨y₀⟩ := ‹Nonempty Y›
        exact absurd (congrFun h0 y₀) (mul_ne_zero h1ne (hc_pos y₀).ne')
      fin_cases i <;> [exact hg0; exact hg1]
    have hspan_top : Submodule.span ℝ {b, c} = ⊤ := by
      have hle : 2 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range ![b, c])) := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hfin : Module.finrank ℝ (Y → ℝ) = Fintype.card Y := Module.finrank_pi ℝ
      have heq_fr : Module.finrank ℝ (Submodule.span ℝ (Set.range ![b, c])) =
          Module.finrank ℝ (Y → ℝ) :=
        le_antisymm (Submodule.finrank_le _) (by omega)
      have htop1 := Submodule.eq_top_of_finrank_eq heq_fr
      have hr : Set.range ![b, c] = {b, c} := by
        ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rwa [hr] at htop1
    exact h1Fun_convexOn_pos_of_mem_span ha_nn hb_nn ha_ne hb_ne hsupp hc_pos hcond
      (hspan_top ▸ Submodule.mem_top)

private lemma h1Fun_convexOn_nonneg [Fintype Y] {a b c : Y → ℝ}
    (ha_nn : ∀ y, 0 ≤ a y) (hb_nn : ∀ y, 0 ≤ b y)
    (hsupp : ∀ y, 0 < a y → 0 < b y) (hc_pos : ∀ y, 0 < c y)
    (hconv_pos : ConvexOn ℝ {t : EuclideanSpace ℝ Y | ∀ y, 0 < t y} (h1Fun a b c)) :
    ConvexOn ℝ {t : EuclideanSpace ℝ Y | ∀ y, 0 ≤ t y} (h1Fun a b c) := by
  have hcont : ContinuousOn (h1Fun a b c) {t : EuclideanSpace ℝ Y | ∀ y, 0 ≤ t y} := by
    let eHomeo : EuclideanSpace ℝ Y ≃ₜ (Y → ℝ) :=
      { toFun := fun t y ↦ t y, invFun := WithLp.toLp 2
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_pi fun y ↦ PiLp.continuous_apply 2 (fun _ : Y ↦ ℝ) y
        continuous_invFun := PiLp.continuous_toLp 2 (fun _ : Y ↦ ℝ) }
    have hsub : eHomeo '' {t : EuclideanSpace ℝ Y | ∀ y, 0 ≤ t y} ⊆
        {t : Y → ℝ | ∀ y, 0 ≤ t y} := by rintro t ⟨w, hw, rfl⟩ y; exact hw y
    have hc₁ := (continuousOn_linear_mul_log_nonneg a b ha_nn hb_nn hsupp).comp
      eHomeo.continuous.continuousOn (fun t ht ↦ hsub ⟨t, ht, rfl⟩)
    have hc₂ := (continuousOn_linear_mul_log_nonneg a c ha_nn (fun y ↦ (hc_pos y).le)
      (fun y _ ↦ hc_pos y)).comp eHomeo.continuous.continuousOn (fun t ht ↦ hsub ⟨t, ht, rfl⟩)
    refine (hc₁.sub hc₂).congr fun t ht ↦ ?_
    change _ = (∑ y : Y, a y * t y) * Real.log (∑ y : Y, b y * t y) -
      (∑ y : Y, a y * t y) * Real.log (∑ y : Y, c y * t y)
    rcases (Finset.sum_nonneg (s := Finset.univ) fun y _ ↦
        mul_nonneg (ha_nn y) (ht y)).eq_or_lt with hA0 | hA_pos
    · simp only [h1Fun, ← hA0, zero_mul, sub_zero]
    · obtain ⟨y₀, _, hy₀⟩ := exists_pos_of_sum_pos hA_pos
      have hB_pos : 0 < ∑ y : Y, b y * t y := lt_of_lt_of_le
        (mul_pos (hsupp y₀ (pos_of_mul_pos_left hy₀ (ht y₀))) (pos_of_mul_pos_right hy₀ (ha_nn y₀)))
        (Finset.single_le_sum (fun y _ ↦ mul_nonneg (hb_nn y) (ht y)) (Finset.mem_univ y₀))
      have hC_pos : 0 < ∑ y : Y, c y * t y := lt_of_lt_of_le
        (mul_pos (hc_pos y₀) (pos_of_mul_pos_right hy₀ (ha_nn y₀)))
        (Finset.single_le_sum (fun y _ ↦ mul_nonneg (hc_pos y).le (ht y)) (Finset.mem_univ y₀))
      dsimp [h1Fun]; rw [Real.log_div hB_pos.ne' hC_pos.ne', mul_sub]
  exact convexOn_nonneg_of_convexOn_pos (fun t y ↦ t y)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (WithLp.toLp 2 fun _ ↦ 1) (fun _ ↦ rfl) hcont hconv_pos

private lemma adLeakage_convex_of_h1Fun_convex [Fintype X] [Fintype Y] [Fintype Z]
    {pXY phatXY : PMF (X × Y)}
    (hh1 : ∀ x : X, ConvexOn ℝ {t : EuclideanSpace ℝ Y | ∀ y, 0 ≤ t y}
      (h1Fun (fun y ↦ (pXY (x, y)).toReal) (fun y ↦ (phatXY (x, y)).toReal)
        (fun y ↦ (margY phatXY y).toReal)))
    {a b : ℝ≥0} (hab : a + b = 1) (m₁ m₂ : DiscreteChannel Y Z) :
    adLeakageReal pXY phatXY (channelMix hab m₁ m₂) ≤
      (a : ℝ) * adLeakageReal pXY phatXY m₁ + (b : ℝ) * adLeakageReal pXY phatXY m₂ := by
  have hrew : ∀ m : DiscreteChannel Y Z, adLeakageReal pXY phatXY m =
      ∑ x : X, ∑ z : Z, (h1Fun (fun y ↦ (pXY (x, y)).toReal) (fun y ↦ (phatXY (x, y)).toReal)
        (fun y ↦ (margY phatXY y).toReal) (WithLp.toLp 2 fun y ↦ (m y z).toReal) -
        (jointXZ pXY m (x, z)).toReal * Real.log (margX phatXY x).toReal) := fun m ↦ by
    rw [adLeakageReal_def, adOptPriorCostReal_def, priorCostReal_def, adPostCostReal_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmargX : (margX pXY x).toReal = ∑ z : Z, (jointXZ pXY m (x, z)).toReal := by
      rw [← map_fst_jointXZ pXY m, PMF.map_fst_apply_fintype,
        ENNReal.toReal_sum fun z _ ↦ (jointXZ pXY m).apply_ne_top (x, z)]
    have hneg : -((∑ z : Z, (jointXZ pXY m (x, z)).toReal) * Real.log (margX phatXY x).toReal) =
        ∑ z : Z, -((jointXZ pXY m (x, z)).toReal * Real.log (margX phatXY x).toReal) := by
      rw [Finset.sum_mul, Finset.sum_neg_distrib]
    rw [hmargX, neg_mul, hneg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp [h1Fun]
    change -((jointXZ pXY m (x, z)).toReal * Real.log (margX phatXY x).toReal) -
        (jointXZ pXY m (x, z)).toReal * Real.log ((margZ phatXY m z).toReal /
          (jointXZ phatXY m (x, z)).toReal) =
      (∑ y : Y, (pXY (x, y)).toReal * (m y z).toReal) *
        Real.log ((∑ y : Y, (phatXY (x, y)).toReal * (m y z).toReal) /
          ∑ y : Y, (margY phatXY y).toReal * (m y z).toReal) -
        (jointXZ pXY m (x, z)).toReal * Real.log (margX phatXY x).toReal
    have hp_eq : ∑ y : Y, (pXY (x, y)).toReal * (m y z).toReal = (jointXZ pXY m (x, z)).toReal :=
      (toReal_jointXZ_apply pXY m x z).symm
    have hphat_eq : ∑ y : Y, (phatXY (x, y)).toReal * (m y z).toReal =
        (jointXZ phatXY m (x, z)).toReal := (toReal_jointXZ_apply phatXY m x z).symm
    have hmz_eq : ∑ y : Y, (margY phatXY y).toReal * (m y z).toReal =
        (margZ phatXY m z).toReal := (toReal_margZ_apply phatXY m z).symm
    rw [hp_eq, hphat_eq, hmz_eq]
    by_cases hxz : jointXZ pXY m (x, z) = 0
    · simp [hxz]
    · rw [← inv_div (margZ phatXY m z).toReal (jointXZ phatXY m (x, z)).toReal, Real.log_inv]
      ring
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  rw [hrew (channelMix hab m₁ m₂), hrew m₁, hrew m₂, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  let v₁ : EuclideanSpace ℝ Y := WithLp.toLp 2 fun y ↦ (m₁ y z).toReal
  let v₂ : EuclideanSpace ℝ Y := WithLp.toLp 2 fun y ↦ (m₂ y z).toReal
  have hv₁ : ∀ y, 0 ≤ v₁ y := fun _ ↦ ENNReal.toReal_nonneg
  have hv₂ : ∀ y, 0 ≤ v₂ y := fun _ ↦ ENNReal.toReal_nonneg
  have hmix_vec : (WithLp.toLp 2 fun y ↦ (channelMix hab m₁ m₂ y z).toReal) =
      (a : ℝ) • v₁ + (b : ℝ) • v₂ := by
    ext y
    simp only [v₁, v₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, channelMix_apply,
      PMF.mix_apply,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ((m₁ y).apply_ne_top z))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ((m₂ y).apply_ne_top z)),
      ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hcvx := (hh1 x).2 hv₁ hv₂ a.coe_nonneg b.coe_nonneg hab_r
  rw [← hmix_vec, smul_eq_mul, smul_eq_mul] at hcvx
  have hlin : (jointXZ pXY (channelMix hab m₁ m₂) (x, z)).toReal =
      (a : ℝ) * (jointXZ pXY m₁ (x, z)).toReal + (b : ℝ) * (jointXZ pXY m₂ (x, z)).toReal := by
    rw [jointXZ_channelMix, PMF.mix_apply,
      ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ((jointXZ pXY m₁).apply_ne_top (x, z)))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ((jointXZ pXY m₂).apply_ne_top (x, z))),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  rw [hlin]
  linarith [hcvx]

private lemma assump1_row_data [Finite Y] {pXY phatXY : PMF (X × Y)}
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) (x : X) :
    (fun y ↦ (pXY (x, y)).toReal) ≠ 0 ∧ (fun y ↦ (phatXY (x, y)).toReal) ≠ 0 ∧
      (∀ y, 0 < (pXY (x, y)).toReal → 0 < (phatXY (x, y)).toReal) ∧
      (∀ y, 0 < (margY phatXY y).toReal) := by
  let _ : Fintype Y := Fintype.ofFinite Y
  have h2ab := assump2c_implies_assump2a_and_assump2b h1 h2c
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_, (assump2c_iff pXY phatXY).1 h2c x,
    (assump2a_iff phatXY).1 h2ab.1⟩
  · have hx : 0 < (margX pXY x).toReal := (assump1_iff pXY).1 h1 |>.1 x
    rw [toReal_margX_apply] at hx; simp [congrFun h0] at hx
  · have hx : 0 < (margX phatXY x).toReal := (assump2b_iff phatXY).1 h2ab.2 x
    rw [toReal_margX_apply] at hx; simp [congrFun h0] at hx

/-- Repaired convexity theorem for `|Y| ≤ 2`: under `Assump1`, `Assump2c`, and `RatioCond24`,
`adLeakageReal pXY phatXY` is convex under convex channel mixtures. -/
theorem adLeakage_convex_of_card_le_two [Fintype X] [Fintype Y] [Fintype Z]
    (hcard : Fintype.card Y ≤ 2) {pXY phatXY : PMF (X × Y)} (h1 : Assump1 pXY)
    (h2c : Assump2c pXY phatXY) (hcond : RatioCond24 pXY phatXY)
    {a b : ℝ≥0} (hab : a + b = 1) (m₁ m₂ : DiscreteChannel Y Z) :
    adLeakageReal pXY phatXY (channelMix hab m₁ m₂) ≤
      (a : ℝ) * adLeakageReal pXY phatXY m₁ + (b : ℝ) * adLeakageReal pXY phatXY m₂ := by
  have _ : Nonempty Y := ⟨pXY.support_nonempty.choose.2⟩
  refine adLeakage_convex_of_h1Fun_convex (fun x ↦ ?_) hab m₁ m₂
  obtain ⟨ha_ne, hb_ne, hsupp, hc_pos⟩ := assump1_row_data h1 h2c x
  exact h1Fun_convexOn_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    hsupp hc_pos (h1Fun_convexOn_pos_of_card_le_two hcard (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ ENNReal.toReal_nonneg) ha_ne hb_ne hsupp hc_pos (hcond x))

/-- Repaired convexity theorem for arbitrary finite `Y` under the linear-span condition
`P_{x,*} ∈ span{Phat_{x,*}, Phat_Y}`: under `Assump1`, `Assump2c`, `RatioCond24`, and the span
hypothesis, `adLeakageReal pXY phatXY` is convex under convex channel mixtures. -/
theorem adLeakage_convex_of_mem_span [Fintype X] [Fintype Y] [Fintype Z]
    {pXY phatXY : PMF (X × Y)} (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY)
    (hcond : RatioCond24 pXY phatXY)
    (hspan : ∀ x : X, (fun y ↦ (pXY (x, y)).toReal) ∈
      Submodule.span ℝ {fun y ↦ (phatXY (x, y)).toReal, fun y ↦ (margY phatXY y).toReal})
    {a b : ℝ≥0} (hab : a + b = 1) (m₁ m₂ : DiscreteChannel Y Z) :
    adLeakageReal pXY phatXY (channelMix hab m₁ m₂) ≤
      (a : ℝ) * adLeakageReal pXY phatXY m₁ + (b : ℝ) * adLeakageReal pXY phatXY m₂ := by
  have _ : Nonempty Y := ⟨pXY.support_nonempty.choose.2⟩
  refine adLeakage_convex_of_h1Fun_convex (fun x ↦ ?_) hab m₁ m₂
  obtain ⟨ha_ne, hb_ne, hsupp, hc_pos⟩ := assump1_row_data h1 h2c x
  exact h1Fun_convexOn_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    hsupp hc_pos (h1Fun_convexOn_pos_of_mem_span (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ ENNReal.toReal_nonneg) ha_ne hb_ne hsupp hc_pos (hcond x) (hspan x))

private def biasedCvxPCounts : Fin 2 × Fin 2 → ℕ
  | (0, 0) => 4 | (0, 1) => 1
  | (1, 0) => 1 | (1, 1) => 4

private def biasedCvxPhatCounts : Fin 2 × Fin 2 → ℕ
  | (0, 0) => 7 | (0, 1) => 3
  | (1, 0) => 3 | (1, 1) => 7

/-- Joint non-vacuity witness on `Fin 2 × Fin 2` for `adLeakage_convex_of_card_le_two` with a
genuinely biased prior `phatXY ≠ pXY`: `Assump1`, `Assump2c`, `RatioCond24`, and channel-mixture
convexity all hold jointly. -/
theorem witness_biased_card_le_two_convex :
    ∃ (pXY phatXY : PMF (Fin 2 × Fin 2)),
      Assump1 pXY ∧ Assump2c pXY phatXY ∧ phatXY ≠ pXY ∧ RatioCond24 pXY phatXY ∧
        ∀ {Z : Type*} [Fintype Z] {a b : ℝ≥0} (hab : a + b = 1)
          (m₁ m₂ : DiscreteChannel (Fin 2) Z),
          adLeakageReal pXY phatXY (channelMix hab m₁ m₂) ≤
            (a : ℝ) * adLeakageReal pXY phatXY m₁ +
              (b : ℝ) * adLeakageReal pXY phatXY m₂ := by
  classical
  let pXY : PMF (Fin 2 × Fin 2) := pmfOfCounts biasedCvxPCounts (by decide)
  let phatXY : PMF (Fin 2 × Fin 2) := pmfOfCounts biasedCvxPhatCounts (by decide)
  have hp : ∀ x y, (pXY (x, y)).toReal = (biasedCvxPCounts (x, y) : ℝ) / 10 := fun x y ↦ by
    rw [toReal_pmfOfCounts_apply, show (∑ b, biasedCvxPCounts b) = 10 by decide]
    norm_num
  have hph : ∀ x y, (phatXY (x, y)).toReal = (biasedCvxPhatCounts (x, y) : ℝ) / 20 :=
    fun x y ↦ by
      rw [toReal_pmfOfCounts_apply, show (∑ b, biasedCvxPhatCounts b) = 20 by decide]
      norm_num
  have h1 : Assump1 pXY := by
    rw [assump1_iff]
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [toReal_margX_apply]
      fin_cases x <;> simp [Fin.sum_univ_two, hp, biasedCvxPCounts] <;> norm_num
    · rw [toReal_margY_apply]
      fin_cases y <;> simp [Fin.sum_univ_two, hp, biasedCvxPCounts] <;> norm_num
  have h2c : Assump2c pXY phatXY := by
    rw [assump2c_iff]; intro x y _
    fin_cases x <;> fin_cases y <;> norm_num [hph, biasedCvxPhatCounts]
  have hne : phatXY ≠ pXY := fun h ↦ by
    have h00 := congrArg (fun q : PMF (Fin 2 × Fin 2) ↦ (q (0, 0)).toReal) h
    rw [hp, hph] at h00; norm_num [biasedCvxPCounts, biasedCvxPhatCounts] at h00
  have hcond : RatioCond24 pXY phatXY := by
    have hmarg : ∀ y : Fin 2, (margY phatXY y).toReal = 1 / 2 := fun y ↦ by
      rw [toReal_margY_apply, Fin.sum_univ_two]
      fin_cases y <;> norm_num [hph, biasedCvxPhatCounts]
    rw [ratioCond24_def]; intro x
    have hRS : ratioSupport (fun y ↦ (pXY (x, y)).toReal) = Finset.univ := by
      ext y; simp only [Finset.mem_univ, iff_true, mem_ratioSupport_iff]
      fin_cases x <;> fin_cases y <;> norm_num [hp, biasedCvxPCounts]
    have hrL : ratioLower (fun y ↦ (pXY (x, y)).toReal) (fun y ↦ (phatXY (x, y)).toReal) =
        2 / 3 := by
      rw [ratioLower_eq_inf' (by rw [hRS]; exact Finset.univ_nonempty)]
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun y _ ↦ ?_)
      · fin_cases x
        · exact (Finset.inf'_le _ (by rw [hRS]; exact Finset.mem_univ (1 : Fin 2))).trans_eq
            (by norm_num [hp, hph, biasedCvxPCounts, biasedCvxPhatCounts])
        · exact (Finset.inf'_le _ (by rw [hRS]; exact Finset.mem_univ (0 : Fin 2))).trans_eq
            (by norm_num [hp, hph, biasedCvxPCounts, biasedCvxPhatCounts])
      · fin_cases x <;> fin_cases y <;> norm_num [hp, hph, biasedCvxPCounts, biasedCvxPhatCounts]
    have hrU : ratioUpper (fun y ↦ (pXY (x, y)).toReal) (fun y ↦ (phatXY (x, y)).toReal) =
        8 / 7 := by
      rw [ratioUpper_eq_sup' (by rw [hRS]; exact Finset.univ_nonempty)]
      refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ ?_) ?_
      · fin_cases x <;> fin_cases y <;> norm_num [hp, hph, biasedCvxPCounts, biasedCvxPhatCounts]
      · fin_cases x
        · exact (Finset.le_sup' _ (by rw [hRS]; exact Finset.mem_univ (0 : Fin 2))).trans_eq'
            (by norm_num [hp, hph, biasedCvxPCounts, biasedCvxPhatCounts])
        · exact (Finset.le_sup' _ (by rw [hRS]; exact Finset.mem_univ (1 : Fin 2))).trans_eq'
            (by norm_num [hp, hph, biasedCvxPCounts, biasedCvxPhatCounts])
    dsimp only; rw [hrL, hrU]
    fin_cases x <;>
      simp only [Fin.sum_univ_two, hp, hph, hmarg, biasedCvxPCounts, biasedCvxPhatCounts] <;>
      norm_num
  exact ⟨pXY, phatXY, h1, h2c, hne, hcond, fun {_} _ {_ _} hab m₁ m₂ ↦
    adLeakage_convex_of_card_le_two (by decide) h1 h2c hcond hab m₁ m₂⟩

end RepairedConvexity

section Remark2Omniscient

/-- In the omniscient case `phatXY = pXY` under `Assump1 pXY`, the lower ratio bound equals `1`.
-/
theorem ratioLower_self [Fintype Y] {pXY : PMF (X × Y)} (h1 : Assump1 pXY) (x : X) :
    ratioLower (fun y ↦ (pXY (x, y)).toReal) (fun y ↦ (pXY (x, y)).toReal) = 1 := by
  have ha_ne : (fun y ↦ (pXY (x, y)).toReal) ≠ 0 := fun h0 ↦ by
    have hx : 0 < (margX pXY x).toReal := (assump1_iff pXY).1 h1 |>.1 x
    rw [toReal_margX_apply] at hx; simp [congrFun h0] at hx
  have hs := ratioSupport_nonempty (fun _ ↦ ENNReal.toReal_nonneg) ha_ne
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hs
    (fun y ↦ (pXY (x, y)).toReal / (pXY (x, y)).toReal)
  rw [ratioLower_eq_inf' hs, heq]; exact div_self (mem_ratioSupport_iff.1 hi).ne'

/-- In the omniscient case `phatXY = pXY` under `Assump1 pXY`, the upper ratio bound equals `1`.
-/
theorem ratioUpper_self [Fintype Y] {pXY : PMF (X × Y)} (h1 : Assump1 pXY) (x : X) :
    ratioUpper (fun y ↦ (pXY (x, y)).toReal) (fun y ↦ (pXY (x, y)).toReal) = 1 := by
  have ha_ne : (fun y ↦ (pXY (x, y)).toReal) ≠ 0 := fun h0 ↦ by
    have hx : 0 < (margX pXY x).toReal := (assump1_iff pXY).1 h1 |>.1 x
    rw [toReal_margX_apply] at hx; simp [congrFun h0] at hx
  have hs := ratioSupport_nonempty (fun _ ↦ ENNReal.toReal_nonneg) ha_ne
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hs
    (fun y ↦ (pXY (x, y)).toReal / (pXY (x, y)).toReal)
  rw [ratioUpper_eq_sup' hs, heq]; exact div_self (mem_ratioSupport_iff.1 hi).ne'

/-- Automatic satisfaction of `RatioCond24 pXY pXY` by the Cauchy–Schwarz inequality. -/
theorem ratioCond24_self [Fintype Y] (pXY : PMF (X × Y)) : RatioCond24 pXY pXY := by
  classical
  rw [ratioCond24_def]
  intro x
  let a : Y → ℝ := fun y ↦ (pXY (x, y)).toReal
  let c : Y → ℝ := fun y ↦ (margY pXY y).toReal
  by_cases ha0 : a = 0
  · have ha0' : ∀ y, (pXY (x, y)).toReal = 0 := congrFun ha0
    simp [ratioLower_def, ratioUpper_def, ha0']
  · have hs := ratioSupport_nonempty (u := a) (fun _ ↦ ENNReal.toReal_nonneg) ha0
    have hrL : ratioLower a a = 1 := by
      obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hs (fun y ↦ a y / a y)
      rw [ratioLower_eq_inf' hs, heq]; exact div_self (mem_ratioSupport_iff.1 hi).ne'
    have hrU : ratioUpper a a = 1 := by
      obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hs (fun y ↦ a y / a y)
      rw [ratioUpper_eq_sup' hs, heq]; exact div_self (mem_ratioSupport_iff.1 hi).ne'
    have hcs : (∑ y : Y, a y * c y) ^ 2 ≤ (∑ y : Y, a y * a y) * ∑ y : Y, c y * c y := by
      simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a c
    have hsimp : (2 * ∑ y : Y, a y * a y - 1 * ∑ y : Y, a y * a y) * (1 * ∑ y : Y, c y * c y) =
        (∑ y : Y, a y * a y) * ∑ y : Y, c y * c y := by ring
    dsimp only; rw [hrL, hrU, hsimp]; exact ⟨hcs, hcs⟩

/-- Unconditional convexity of omniscient information leakage `infoLeakage pXY` under convex
channel mixtures. -/
theorem infoLeakage_convex_channelMix [Fintype X] [Fintype Z] (pXY : PMF (X × Y))
    {a b : ℝ≥0} (hab : a + b = 1) (m₁ m₂ : DiscreteChannel Y Z) :
    infoLeakage pXY (channelMix hab m₁ m₂) ≤
      (a : ℝ) * infoLeakage pXY m₁ + (b : ℝ) * infoLeakage pXY m₂ := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  have htr := klDiv_pmf_convex_channelMix pXY hab m₁ m₂ (jointProdXZ pXY pXY) (by
    have hpmf : jointProdXZ pXY pXY (channelMix hab m₁ m₂) =
        (jointProdXZ pXY pXY m₁).mix hab (jointProdXZ pXY pXY m₂) := by
      ext ⟨x, z⟩; simp only [jointProdXZ_apply, margZ_channelMix, PMF.mix_apply, mul_add]; ring
    rw [hpmf, PMF.toMeasure_mix]) fun m x z hq ↦ by
      rw [jointProdXZ_apply, mul_eq_zero] at hq
      rcases hq with hx0 | hz0
      · rw [← map_fst_jointXZ pXY m, PMF.map_fst_apply_fintype] at hx0
        exact Finset.sum_eq_zero_iff.1 hx0 z (Finset.mem_univ z)
      · rw [margZ_apply_eq_sum_jointXZ] at hz0
        exact Finset.sum_eq_zero_iff.1 hz0 x (Finset.mem_univ x)
  simpa only [infoLeakage_eq_toReal_klDiv] using htr

/-- Convexity of omniscient `infoLeakage pXY` under `Assump1 pXY`, derived directly from
`adLeakage_convex_of_mem_span` and `ratioCond24_self`. -/
theorem infoLeakage_convex_channelMix_of_assump1 [Fintype X] [Finite Y] [Fintype Z]
    {pXY : PMF (X × Y)} (h1 : Assump1 pXY) {a b : ℝ≥0} (hab : a + b = 1)
    (m₁ m₂ : DiscreteChannel Y Z) :
    infoLeakage pXY (channelMix hab m₁ m₂) ≤
      (a : ℝ) * infoLeakage pXY m₁ + (b : ℝ) * infoLeakage pXY m₂ := by
  let _ : Fintype Y := Fintype.ofFinite Y
  have heq : ∀ m : DiscreteChannel Y Z, infoLeakage pXY m = adLeakageReal pXY pXY m := fun m ↦ by
    rw [infoLeakage_eq_sum, adLeakageReal_eq_dc_sub h1 (fun _ _ h ↦ h), dcFirstTerm_eq_sum
      (fun _ _ h ↦ h), dcSecondTerm_eq_sum (fun _ _ h ↦ h)]
    have hself : ∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal *
        Real.log ((jointXZ pXY m (x, z)).toReal / (jointXZ pXY m (x, z)).toReal) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun z _ ↦ by
        by_cases h : (jointXZ pXY m (x, z)).toReal = 0
        · rw [h, zero_mul]
        · rw [div_self h, Real.log_one, mul_zero]
    rw [hself, sub_zero]
  rw [heq, heq m₁, heq m₂]
  exact adLeakage_convex_of_mem_span h1 (fun _ _ h ↦ h) (ratioCond24_self pXY)
    (fun x ↦ Submodule.subset_span (Set.mem_insert _ _)) hab m₁ m₂

end Remark2Omniscient

end ConvexityCondition

end

end Papers.arxiv_2106_14643
