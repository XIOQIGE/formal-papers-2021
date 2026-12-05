module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessica K. Thompson, Ojas Parekh, Kunal
   Marwaha, "An explicit vector algorithm for high-girth MaxCut", arXiv:2108.12477,
   https://arxiv.org/abs/2108.12477, DOI: https://doi.org/10.1137/1.9781611977066.17. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12477.MainTheorem
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison with Lyons (2017), Theorem 2, and Non-Vacuity Witnesses

Formalization of Section 4 (`sec:bounds`, `main.tex`, lines 408–480) of `arXiv:2108.12477`:
proving Theorem 2 (`thm:comparison`, that the explicit vector solution — and even its closed-form
approximation using `w` — strictly outperforms the guarantee of Lyons 2017 for every `k ≥ 3` and
`d ≥ 3`), the exact algebraic formulas underlying Table 1, the large-`d` normalized limit `√2 / π`
at `k = 3`, and concrete unconditional non-degenerate graph witnesses via the Heawood graph
(`14` vertices, `21` edges, `3`-regular, girth `6`).

## Main definitions

* `Papers.arxiv_2108_12477.heawoodGraph`: the Heawood graph on `ZMod 7 ⊕ ZMod 7` constructed
  from the Singer difference set `{0, 1, 3} ⊆ ZMod 7`, serving as a non-degenerate `3`-regular
  girth-`6` witness for Theorems 1 and 2.

## Main results

* `Papers.arxiv_2108_12477.lyonsRelativeExpectation_lt_closedForm`: strict relative-expectation
  dominance `ξ_L(d, k) < ξ_EV^{(w)}(d, k)` for all `3 ≤ d` and `3 ≤ k`.
* `Papers.arxiv_2108_12477.theorem_comparison_cutFraction`,
  `Papers.arxiv_2108_12477.theorem_comparison_closedForm`,
  `Papers.arxiv_2108_12477.theorem_comparison`: **Theorem 2 (`thm:comparison`, `main.tex`,
  lines 412–450)** in cut-fraction, closed-form, and graph expected-cut-size forms.
* `Papers.arxiv_2108_12477.tendsto_normalizedValue_three`: large-`d` normalized value limit
  `(closedFormCutFraction d 3 - 1 / 2) * √d → √2 / π > 0.45` (`main.tex`, lines 454–455).
* `Papers.arxiv_2108_12477.isRegularOfDegree_heawoodGraph`, `six_le_egirth_heawoodGraph`,
  `nonvacuity_theorem_main`, `nonvacuity_theorem_comparison`: unconditional non-degenerate
  intended-domain joint-hypothesis witnesses.
-/

public section

open Filter Real SimpleGraph
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2108_12477

/-! ### Relative expectation algebra and comparison with Lyons (2017) -/

/-- Equivalence of the two forms of Lyons' relative expectation (`main.tex`, line 430):
`(1 + (d - 1) / (d (k - 1)))⁻¹ = (k - 1) / (k - 1 / d)`. -/
theorem lyonsRelativeExpectation_eq_div {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    lyonsRelativeExpectation d k = ((k : ℝ) - 1) / ((k : ℝ) - 1 / (d : ℝ)) := by
  rw [lyonsRelativeExpectation_eq_inv]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by linarith
  have hden : (d : ℝ) * (k : ℝ) - 1 ≠ 0 := by nlinarith
  have hden2 : (k : ℝ) - 1 / (d : ℝ) ≠ 0 := by
    rw [ne_eq, sub_eq_zero]
    have h1d : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hd1
    linarith
  have h1 :
      1 + ((d : ℝ) - 1) / ((d : ℝ) * ((k : ℝ) - 1)) =
        ((d : ℝ) * (k : ℝ) - 1) / ((d : ℝ) * ((k : ℝ) - 1)) := by
    field_simp [hd0, hk1]
    ring
  rw [h1, inv_div]
  field_simp [hd0, hk1, hden, hden2]

/-- Rational form of Lyons' relative expectation: `ξ_L = d (k - 1) / (d k - 1)`. -/
theorem lyonsRelativeExpectation_eq_rat {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    lyonsRelativeExpectation d k = ((d : ℝ) * ((k : ℝ) - 1)) / ((d : ℝ) * (k : ℝ) - 1) := by
  rw [lyonsRelativeExpectation_eq_div hd hk]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hden : (d : ℝ) * (k : ℝ) - 1 ≠ 0 := by nlinarith
  have hden2 : (k : ℝ) - 1 / (d : ℝ) ≠ 0 := by
    rw [ne_eq, sub_eq_zero]
    have h1d : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hd1
    linarith
  field_simp [hd0, hden, hden2]

/-- The argument `-2 b ξ_L` of `arccos` in Lyons' cut fraction lies in `[-1, 1]`. -/
theorem lyons_inner_mem_Icc {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    -2 * paramB d * lyonsRelativeExpectation d k ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [lyonsRelativeExpectation_eq_rat (by omega) hk]
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hden_pos : 0 < (d : ℝ) * (k : ℝ) - 1 := by nlinarith
  have hxi_nonneg : 0 ≤ (d : ℝ) * ((k : ℝ) - 1) / ((d : ℝ) * (k : ℝ) - 1) := by
    have hnum : 0 ≤ (d : ℝ) * ((k : ℝ) - 1) := by nlinarith
    exact div_nonneg hnum hden_pos.le
  have hxi_le_one : (d : ℝ) * ((k : ℝ) - 1) / ((d : ℝ) * (k : ℝ) - 1) ≤ 1 := by
    rw [div_le_one hden_pos]
    nlinarith
  have h2b_pos : 0 < 2 * paramB d := by linarith [paramB_pos hd]
  have h2b_le : 2 * paramB d ≤ 1 := two_mul_paramB_le_one (by omega)
  constructor <;> nlinarith

/-- Explicit formula for the relative expectation of the closed-form solution `wᵀ A_k w`
(`main.tex`, lines 423–427, Table 1 caption). -/
theorem relativeExpectation_closedFormInner {d k : ℕ} (hd : 2 ≤ d) :
    relativeExpectation d (closedFormInner d k) =
      cos (π / ((k : ℝ) + 1)) +
        (√((d : ℝ) / ((d : ℝ) - 1)) - 1) * (2 / ((k : ℝ) + 1)) *
          sin (π / ((k : ℝ) + 1)) * sin (2 * π / ((k : ℝ) + 1)) := by
  rw [relativeExpectation_eq, closedFormInner_eq, paramB_eq]
  have h2b : -2 * (√((d : ℝ) - 1) / (d : ℝ)) ≠ 0 := by
    have hpos := paramB_pos hd
    rw [paramB_eq] at hpos
    linarith
  have heq : -2 * √((d : ℝ) - 1) / (d : ℝ) = -2 * (√((d : ℝ) - 1) / (d : ℝ)) := by ring
  rw [heq, mul_div_cancel_left₀ _ h2b]

/-- `relativeExpectation` inverts multiplication by `-2 * paramB d` for `2 ≤ d`. -/
theorem neg_two_paramB_mul_relativeExpectation {d : ℕ} (hd : 2 ≤ d) (σ : ℝ) :
    -2 * paramB d * relativeExpectation d σ = σ := by
  rw [relativeExpectation_eq]
  have h2b : -2 * paramB d ≠ 0 := by linarith [paramB_pos hd]
  exact mul_div_cancel₀ σ h2b

/-- Relative expectation chain (`main.tex`, line 426):
`1 - (1 / 2) (π / (k + 1))² ≤ cos (π / (k + 1)) < ξ_EV^{(w)} ≤ ξ_EV`. -/
theorem relativeExpectation_chain {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    1 - (1 / 2 : ℝ) * (π / ((k : ℝ) + 1)) ^ 2 ≤ cos (π / ((k : ℝ) + 1)) ∧
      cos (π / ((k : ℝ) + 1)) < relativeExpectation d (closedFormInner d k) ∧
      relativeExpectation d (closedFormInner d k) ≤ relativeExpectation d (sigma d k) := by
  have h2b_neg : -2 * paramB d < 0 := by linarith [paramB_pos hd]
  refine ⟨?_, ?_, ?_⟩
  · have hcos := Real.one_sub_sq_div_two_le_cos (x := π / ((k : ℝ) + 1))
    linarith
  · have hlt := closedFormInner_lt_pathBoundInner hd hk
    have hpath : relativeExpectation d (pathBoundInner d k) = cos (π / ((k : ℝ) + 1)) := by
      rw [relativeExpectation_eq, pathBoundInner_eq, paramB_eq]
      have hne : -2 * (√((d : ℝ) - 1) / (d : ℝ)) ≠ 0 := by
        have hpos := paramB_pos hd
        rw [paramB_eq] at hpos
        linarith
      rw [show -2 * √((d : ℝ) - 1) / (d : ℝ) = -2 * (√((d : ℝ) - 1) / (d : ℝ)) by ring,
        mul_div_cancel_left₀ _ hne]
    rw [← hpath, relativeExpectation_eq, relativeExpectation_eq, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right hlt (inv_neg''.mpr h2b_neg)
  · rw [relativeExpectation_eq, relativeExpectation_eq, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (sigma_le_closedFormInner hd hk) (inv_nonpos.mpr h2b_neg.le)

/-- Asymptotic quadratic bound from the proof of Theorem 2 (`main.tex`, lines 433–446):
`ξ_L(d, k) < 1 - (1 / 2) (π / (k + 1))²` whenever `(k ≥ 5, d ≥ 3)`, `(k = 4, d ≥ 4)`, or
`(k = 3, d ≥ 10)`. -/
theorem lyonsRelativeExpectation_lt_quadratic {d k : ℕ}
    (h : (5 ≤ k ∧ 3 ≤ d) ∨ (k = 4 ∧ 4 ≤ d) ∨ (k = 3 ∧ 10 ≤ d)) :
    lyonsRelativeExpectation d k < 1 - (1 / 2 : ℝ) * (π / ((k : ℝ) + 1)) ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  have hk2 : 2 ≤ k := by omega
  rw [lyonsRelativeExpectation_eq_rat hd1 hk2]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hden_pos : (0 : ℝ) < (d : ℝ) * (k : ℝ) - 1 := by
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
    nlinarith
  have hpi_sq : π ^ 2 < 9.9225 := by
    have hpi_lt : π < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hpoly : π ^ 2 * ((d : ℝ) * (k : ℝ) - 1) < 2 * ((d : ℝ) - 1) * ((k : ℝ) + 1) ^ 2 := by
    rcases h with ⟨hk5, hd3⟩ | ⟨rfl, hd4⟩ | ⟨rfl, hd10⟩
    · set d' : ℝ := (d : ℝ) - 3
      set k' : ℝ := (k : ℝ) - 5
      have hd' : 0 ≤ d' := by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
        linarith
      have hk' : 0 ≤ k' := by
        have : (5 : ℝ) ≤ k := by exact_mod_cast hk5
        linarith
      have hexp :
          2 * ((d : ℝ) - 1) * ((k : ℝ) + 1) ^ 2 - 10 * ((d : ℝ) * (k : ℝ) - 1) =
            2 * d' * k' ^ 2 + 14 * d' * k' + 22 * d' + 4 * k' ^ 2 + 18 * k' + 4 := by
        simp only [d', k']; ring
      have hpos : 0 < 2 * ((d : ℝ) - 1) * ((k : ℝ) + 1) ^ 2 - 10 * ((d : ℝ) * (k : ℝ) - 1) := by
        rw [hexp]
        have h1 : 0 ≤ d' * k' ^ 2 := mul_nonneg hd' (sq_nonneg k')
        have h2 : 0 ≤ d' * k' := mul_nonneg hd' hk'
        have h3 : 0 ≤ k' ^ 2 := sq_nonneg k'
        linarith
      nlinarith
    · have hd4' : (4 : ℝ) ≤ d := by exact_mod_cast hd4
      push_cast
      nlinarith
    · have hd10' : (10 : ℝ) ≤ d := by exact_mod_cast hd10
      push_cast
      nlinarith
  have hdiv : π ^ 2 / (2 * ((k : ℝ) + 1) ^ 2) < ((d : ℝ) - 1) / ((d : ℝ) * (k : ℝ) - 1) := by
    rw [div_lt_div_iff₀ (by positivity) hden_pos]
    linarith
  have hrewrite1 :
      1 - (1 / 2 : ℝ) * (π / ((k : ℝ) + 1)) ^ 2 = 1 - π ^ 2 / (2 * ((k : ℝ) + 1) ^ 2) := by
    field_simp [hk1_pos.ne']
  have hrewrite2 :
      (d : ℝ) * ((k : ℝ) - 1) / ((d : ℝ) * (k : ℝ) - 1) =
        1 - ((d : ℝ) - 1) / ((d : ℝ) * (k : ℝ) - 1) := by
    field_simp [hden_pos.ne']
    ring
  rw [hrewrite1, hrewrite2]
  linarith

/-- Exact radical closed form for the relative expectation at `k = 3` (Table 1, lines 466–472):
`ξ_EV^{(w)}(d, 3) = (√2 / 4) (1 + √(d / (d - 1)))`. -/
theorem relativeExpectation_closedFormInner_three {d : ℕ} (hd : 2 ≤ d) :
    relativeExpectation d (closedFormInner d 3) =
      (√2 / 4) * (1 + √((d : ℝ) / ((d : ℝ) - 1))) := by
  rw [relativeExpectation_closedFormInner hd]
  have h4 : ((3 : ℕ) : ℝ) + 1 = 4 := by norm_num
  rw [h4, Real.cos_pi_div_four, Real.sin_pi_div_four,
    show 2 * π / 4 = π / 2 by ring, Real.sin_pi_div_two]
  ring

/-- For `k = 3` and every `d ≥ 3` (covering Table 1, lines 466–472, and all larger `d`),
`ξ_L(d, 3) < ξ_EV^{(w)}(d, 3)`. -/
theorem lyonsRelativeExpectation_lt_closedForm_three {d : ℕ} (hd : 3 ≤ d) :
    lyonsRelativeExpectation d 3 < relativeExpectation d (closedFormInner d 3) := by
  rw [lyonsRelativeExpectation_eq_rat (by omega) (by omega),
    relativeExpectation_closedFormInner_three (by omega)]
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hden : (0 : ℝ) < (d : ℝ) * 3 - 1 := by linarith
  have hsqrt2 : (1.414 : ℝ) < √2 := by
    have hsq : (1.414 : ℝ) ^ 2 < 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsqrt_ratio : 1 + 1 / (2 * (d : ℝ)) < √((d : ℝ) / ((d : ℝ) - 1)) := by
    have hpos : 0 ≤ 1 + 1 / (2 * (d : ℝ)) := by positivity
    have hsq : (1 + 1 / (2 * (d : ℝ))) ^ 2 < (d : ℝ) / ((d : ℝ) - 1) := by
      rw [lt_div_iff₀ hd1]
      have hne : (2 * (d : ℝ)) ≠ 0 := by positivity
      have h1 : (1 + 1 / (2 * (d : ℝ))) ^ 2 =
          (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) + 1) / (4 * (d : ℝ) ^ 2) := by
        field_simp [hd0.ne']; ring
      rw [h1, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 4 * (d : ℝ) ^ 2)]
      nlinarith
    have hsq' : (1 + 1 / (2 * (d : ℝ))) ^ 2 < √((d : ℝ) / ((d : ℝ) - 1)) ^ 2 := by
      rwa [Real.sq_sqrt (by positivity : 0 ≤ (d : ℝ) / ((d : ℝ) - 1))]
    nlinarith [Real.sqrt_nonneg ((d : ℝ) / ((d : ℝ) - 1))]
  have hlow :
      ((1.414 : ℝ) / 4) * (2 + 1 / (2 * (d : ℝ))) <
        (√2 / 4) * (1 + √((d : ℝ) / ((d : ℝ) - 1))) := by
    have hsum : 2 + 1 / (2 * (d : ℝ)) < 1 + √((d : ℝ) / ((d : ℝ) - 1)) := by linarith
    have hpos1 : (0 : ℝ) < 1.414 / 4 := by norm_num
    have hpos2 : (0 : ℝ) < 2 + 1 / (2 * (d : ℝ)) := by positivity
    nlinarith
  have hmid :
      ((d : ℝ) * ((3 : ℕ) - 1)) / ((d : ℝ) * (3 : ℕ) - 1) <
        ((1.414 : ℝ) / 4) * (2 + 1 / (2 * (d : ℝ))) := by
    push_cast
    rw [div_lt_iff₀ (by linarith : 0 < (d : ℝ) * 3 - 1)]
    have hne : (d : ℝ) ≠ 0 := hd0.ne'
    have hrew : ((1.414 : ℝ) / 4) * (2 + 1 / (2 * (d : ℝ))) * ((d : ℝ) * 3 - 1) =
        ((1.414 : ℝ) * (4 * (d : ℝ) + 1) * (3 * (d : ℝ) - 1)) / (8 * (d : ℝ)) := by
      field_simp [hne]; ring
    rw [hrew, lt_div_iff₀ (by positivity : 0 < 8 * (d : ℝ))]
    nlinarith [sq_nonneg ((d : ℝ) - 3)]
  linarith

/-- Exact radical closed form for the relative expectation at `k = 4, d = 3` (Table 1, line 473):
`ξ_EV^{(w)}(3, 4) = 1 / 4 + (3 / 20) √5 + (1 / 10) √(3 / 2) √5`. -/
theorem relativeExpectation_closedFormInner_four_three :
    relativeExpectation 3 (closedFormInner 3 4) =
      1 / 4 + (3 / 20 : ℝ) * √5 + (1 / 10 : ℝ) * √(3 / 2) * √5 := by
  rw [relativeExpectation_closedFormInner (by omega)]
  have h5 : ((4 : ℕ) : ℝ) + 1 = 5 := by norm_num
  have h32 : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) = 3 / 2 := by norm_num
  rw [h5, h32, Real.cos_pi_div_five]
  have hsin_prod : sin (π / 5) * sin (2 * π / 5) = √5 / 4 := by
    have hdiff : 2 * (sin (π / 5) * sin (2 * π / 5)) = cos (π / 5) - cos (3 * π / 5) := by
      have ha : cos (π / 5) = cos (2 * π / 5 - π / 5) := by congr 1; ring
      have hb : cos (3 * π / 5) = cos (2 * π / 5 + π / 5) := by congr 1; ring
      rw [ha, hb, Real.cos_sub, Real.cos_add]
      ring
    have hcos3 : cos (3 * π / 5) = -cos (2 * π / 5) := by
      have hang : 3 * π / 5 = π - 2 * π / 5 := by ring
      rw [hang, Real.cos_pi_sub]
    have hcos2 : cos (2 * π / 5) = (√5 - 1) / 4 := by
      have h2 := Real.cos_two_mul (π / 5)
      rw [show 2 * (π / 5) = 2 * π / 5 by ring, Real.cos_pi_div_five] at h2
      have hsq5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [hcos3, hcos2, Real.cos_pi_div_five] at hdiff
    linarith
  have hmul :
      (√(3 / 2 : ℝ) - 1) * (2 / 5) * sin (π / 5) * sin (2 * π / 5) =
        (√(3 / 2 : ℝ) - 1) * (2 / 5) * (sin (π / 5) * sin (2 * π / 5)) := by ring
  rw [hmul, hsin_prod]
  ring

/-- For `k = 4, d = 3` (Table 1, line 473), `ξ_L(3, 4) = 9 / 11 < ξ_EV^{(w)}(3, 4)`. -/
theorem lyonsRelativeExpectation_lt_closedForm_four_three :
    lyonsRelativeExpectation 3 4 < relativeExpectation 3 (closedFormInner 3 4) := by
  rw [lyonsRelativeExpectation_eq_rat (by omega) (by omega),
    relativeExpectation_closedFormInner_four_three]
  have hsqrt5 : (2.236 : ℝ) < √5 := by
    have hsq : (2.236 : ℝ) ^ 2 < 5 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hsqrt32 : (1.224 : ℝ) < √(3 / 2 : ℝ) := by
    have hsq : (1.224 : ℝ) ^ 2 < 3 / 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.sqrt_nonneg (3 / 2)]
  have hrat : ((3 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) - 1) / (((3 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) - 1) =
      9 / 11 := by norm_num
  rw [hrat]
  nlinarith

/-- Strict relative-expectation dominance (`main.tex`, lines 421–450):
for every `3 ≤ d` and `3 ≤ k`, `ξ_L(d, k) < ξ_EV^{(w)}(d, k) ≤ ξ_EV(d, k)`. -/
theorem lyonsRelativeExpectation_lt_closedForm {d k : ℕ} (hd : 3 ≤ d) (hk : 3 ≤ k) :
    lyonsRelativeExpectation d k < relativeExpectation d (closedFormInner d k) := by
  by_cases hk3 : k = 3
  · subst hk3
    exact lyonsRelativeExpectation_lt_closedForm_three hd
  · by_cases hk4 : k = 4
    · subst hk4
      by_cases hd3 : d = 3
      · subst hd3
        exact lyonsRelativeExpectation_lt_closedForm_four_three
      · have hq := lyonsRelativeExpectation_lt_quadratic (d := d) (k := 4)
          (Or.inr (Or.inl ⟨rfl, by omega⟩))
        have hch := relativeExpectation_chain (d := d) (k := 4) (by omega) (by omega)
        linarith
    · have hq := lyonsRelativeExpectation_lt_quadratic (d := d) (k := k)
        (Or.inl ⟨by omega, hd⟩)
      have hch := relativeExpectation_chain (d := d) (k := k) (by omega) (by omega)
      linarith

/-! ### Theorem 2 (`thm:comparison`, `main.tex`, lines 412–450) -/

/-- **Theorem 2 (cut-fraction form, `thm:comparison`, `main.tex`, lines 412–415).**
For every `3 ≤ d` and `3 ≤ k`, both the closed-form explicit vector solution (`w`) and the optimal
explicit vector solution (`σ_{d,k}`) achieve a strictly higher cut-fraction guarantee than the
algorithm of Lyons (2017). -/
theorem theorem_comparison_cutFraction {d k : ℕ} (hd : 3 ≤ d) (hk : 3 ≤ k) :
    lyonsCutFraction d k < closedFormCutFraction d k ∧
      closedFormCutFraction d k ≤ explicitCutFraction d k := by
  have hxi : lyonsRelativeExpectation d k < relativeExpectation d (closedFormInner d k) :=
    lyonsRelativeExpectation_lt_closedForm hd hk
  have h2b_pos : 0 < 2 * paramB d := by linarith [paramB_pos (by omega : 2 ≤ d)]
  have hinner_lt : closedFormInner d k < -2 * paramB d * lyonsRelativeExpectation d k := by
    have hrew := neg_two_paramB_mul_relativeExpectation (by omega : 2 ≤ d) (closedFormInner d k)
    nlinarith
  have harccos_lt :
      arccos (-2 * paramB d * lyonsRelativeExpectation d k) < arccos (closedFormInner d k) :=
    Real.strictAntiOn_arccos (closedFormInner_mem_Icc (by omega) (by omega))
      (lyons_inner_mem_Icc (by omega) (by omega)) hinner_lt
  refine ⟨?_, (pathBound_lt_closedFormCutFraction_le_explicit (by omega) (by omega)).2⟩
  rw [lyonsCutFraction_eq, closedFormCutFraction_eq]
  exact div_lt_div_of_pos_right harccos_lt Real.pi_pos

/-- Every nonempty finite `d`-regular graph with `1 ≤ d` has at least one edge. -/
theorem card_edgeFinset_pos_of_regular {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    0 < G.edgeFinset.card := by
  have hhand : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := by
    convert G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, G.degree v = Fintype.card V * d := by
    calc
      ∑ v : V, G.degree v = ∑ _v : V, d := Finset.sum_congr rfl fun v _ ↦ hreg v
      _ = Fintype.card V * d := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard : 0 < Fintype.card V := Fintype.card_pos
  have hmul : 0 < Fintype.card V * d := Nat.mul_pos hcard (by omega)
  omega

/-- **Theorem 2 (closed-form graph expected cut size, `thm:comparison`, `main.tex`,
lines 412–415).**
On every nonempty finite `d`-regular graph of girth at least `2k` (`3 ≤ d`, `3 ≤ k`), the
closed-form explicit vector solution (`w`) has strictly larger expected cut size than Lyons'
guarantee `m * lyonsCutFraction d k`. -/
theorem theorem_comparison_closedForm {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] {d k : ℕ} (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hreg : G.IsRegularOfDegree d) (hg : (2 * k : ℕ∞) ≤ G.egirth) :
    (G.edgeFinset.card : ℝ) * lyonsCutFraction d k <
      graphExpectedCut G (explicitVecFromBeta G d k ⇑(closedFormVec k)) := by
  rw [expectedCut_closedFormVec (by omega) (by omega) hreg hg]
  have hm_pos : (0 : ℝ) < G.edgeFinset.card :=
    by exact_mod_cast card_edgeFinset_pos_of_regular (by omega) hreg
  have hlt := (theorem_comparison_cutFraction hd hk).1
  rw [closedFormCutFraction_eq] at hlt
  calc
    (G.edgeFinset.card : ℝ) * lyonsCutFraction d k
      < (G.edgeFinset.card : ℝ) * (arccos (closedFormInner d k) / π) :=
        mul_lt_mul_of_pos_left hlt hm_pos
    _ = (G.edgeFinset.card : ℝ) / π * arccos (closedFormInner d k) := by ring

/-- **Theorem 2 (`thm:comparison`, `main.tex`, lines 412–415).**
Given a nonempty finite `d`-regular graph `G = (V, E)` with girth at least `2k` (`3 ≤ d`, `3 ≤ k`),
the optimal explicit vector solution has a strictly higher expected cut size guarantee than that of
the algorithm of Lyons (2017). -/
theorem theorem_comparison {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] {d k : ℕ} (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hreg : G.IsRegularOfDegree d) (hg : (2 * k : ℕ∞) ≤ G.egirth) :
    ∃ β : EuclideanSpace ℝ (Fin k), ‖β‖ = 1 ∧
      (∀ i, ‖explicitVecFromBeta G d k ⇑β i‖ = 1) ∧
      (G.edgeFinset.card : ℝ) * lyonsCutFraction d k <
        graphExpectedCut G (explicitVecFromBeta G d k ⇑β) := by
  obtain ⟨β, hβ, hv, hexp⟩ :=
    exists_explicitVec_expectedCut_eq_sigma (G := G) (by omega) (by omega) hreg hg
  refine ⟨β, hβ, hv, ?_⟩
  rw [hexp]
  have hm_pos : (0 : ℝ) < G.edgeFinset.card :=
    by exact_mod_cast card_edgeFinset_pos_of_regular (by omega) hreg
  have hcf := theorem_comparison_cutFraction hd hk
  have hlt : lyonsCutFraction d k < explicitCutFraction d k := lt_of_lt_of_le hcf.1 hcf.2
  rw [explicitCutFraction_eq] at hlt
  calc
    (G.edgeFinset.card : ℝ) * lyonsCutFraction d k
      < (G.edgeFinset.card : ℝ) * (arccos (sigma d k) / π) :=
        mul_lt_mul_of_pos_left hlt hm_pos
    _ = (G.edgeFinset.card : ℝ) / π * arccos (sigma d k) := by ring

/-! ### Large-`d` normalized value at `k = 3` (`main.tex`, lines 454–455) -/

/-- The asymptotic normalized value `c_∞ = √2 / π` satisfies `0.45 < √2 / π` (`main.tex`,
line 455). -/
theorem normalizedValue_limit_gt : (0.45 : ℝ) < √2 / π := by
  rw [lt_div_iff₀ Real.pi_pos]
  have hsqrt2 : (1.414 : ℝ) < √2 := by
    have hsq : (1.414 : ℝ) ^ 2 < 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hpi : π < 3.1416 := Real.pi_lt_d4
  nlinarith

/-- At `k = 3`, the normalized cut fraction `(closedFormCutFraction d 3 - 1 / 2) * √d` converges
to `c_∞ = √2 / π` as `d → ∞` (`main.tex`, lines 454–455). -/
theorem tendsto_normalizedValue_three :
    Tendsto (fun d : ℕ ↦ (closedFormCutFraction d 3 - 1 / 2) * √(d : ℝ)) atTop (𝓝 (√2 / π)) := by
  let x : ℕ → ℝ := fun d ↦ (√2 / 2) * (√((d : ℝ) - 1) / (d : ℝ) + 1 / √(d : ℝ))
  have hx_pos : ∀ d : ℕ, 2 ≤ d → 0 < x d := fun d hd ↦ by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (0 : ℝ) < d := by linarith
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    dsimp only [x]
    positivity
  have hinner_eq : ∀ d : ℕ, 2 ≤ d → closedFormInner d 3 = -x d := fun d hd ↦ by
    have hrew := neg_two_paramB_mul_relativeExpectation hd (closedFormInner d 3)
    rw [relativeExpectation_closedFormInner_three hd, paramB_eq] at hrew
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (0 : ℝ) < d := by linarith
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hsd : √(d : ℝ) * √(d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd0.le
    have hsd_ne : √(d : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hd0
    have hsd1_ne : √((d : ℝ) - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr hd1
    rw [← hrew, Real.sqrt_div hd0.le]
    dsimp only [x]
    field_simp [hd0.ne', hsd_ne, hsd1_ne]
    nlinarith [hsd]
  have hx_mul_sqrt : Tendsto (fun d : ℕ ↦ x d * √(d : ℝ)) atTop (𝓝 √2) := by
    have hratio : Tendsto (fun d : ℕ ↦ ((d : ℝ) - 1) / (d : ℝ)) atTop (𝓝 1) := by
      have heq : (fun d : ℕ ↦ ((d : ℝ) - 1) / (d : ℝ)) =ᶠ[atTop] fun d : ℕ ↦ 1 - 1 / (d : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with d hd
        have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        field_simp [hd0]
      refine Tendsto.congr' heq.symm ?_
      have hsub : Tendsto (fun d : ℕ ↦ (1 : ℝ) - 1 / (d : ℝ)) atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
      simpa only [sub_zero] using hsub
    have hsqrt_ratio : Tendsto (fun d : ℕ ↦ √(((d : ℝ) - 1) / (d : ℝ))) atTop (𝓝 1) := by
      have hc : Tendsto (fun d : ℕ ↦ √(((d : ℝ) - 1) / (d : ℝ))) atTop (𝓝 √(1 : ℝ)) :=
        (Real.continuous_sqrt.tendsto 1).comp hratio
      rwa [Real.sqrt_one] at hc
    have htarget : Tendsto (fun d : ℕ ↦ (√2 / 2) * (√(((d : ℝ) - 1) / (d : ℝ)) + 1))
        atTop (𝓝 √2) := by
      have h1 : Tendsto (fun d : ℕ ↦ (√2 / 2) * (√(((d : ℝ) - 1) / (d : ℝ)) + 1))
          atTop (𝓝 ((√2 / 2) * (1 + 1))) :=
        tendsto_const_nhds.mul (hsqrt_ratio.add tendsto_const_nhds)
      simpa [show (√2 / 2 : ℝ) * (1 + 1) = √2 by ring] using h1
    refine Tendsto.congr' ?_ htarget
    filter_upwards [Filter.eventually_ge_atTop 2] with d hd
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (0 : ℝ) < d := by linarith
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hsd : √(d : ℝ) * √(d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd0.le
    have hsd_ne : √(d : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hd0
    dsimp only [x]
    rw [Real.sqrt_div hd1.le]
    field_simp [hd0.ne', hsd_ne]
    linear_combination -√((d : ℝ) - 1) * hsd
  have hx_tendsto_zero : Tendsto x atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ ↦ (x d * √(d : ℝ)) * (1 / √(d : ℝ))) atTop (𝓝 (√2 * 0)) := by
      have hinv : Tendsto (fun d : ℕ ↦ (1 : ℝ) / √(d : ℝ)) atTop (𝓝 0) := by
        have hsqrt_inf : Tendsto (fun d : ℕ ↦ √(d : ℝ)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
        exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt_inf
      exact hx_mul_sqrt.mul hinv
    rw [mul_zero] at h1
    refine Tendsto.congr' ?_ h1
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hsd_ne : √(d : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hd0
    field_simp [hsd_ne]
  have harcsin_ratio : Tendsto (fun t : ℝ ↦ arcsin t / t) (𝓝[≠] 0) (𝓝 1) := by
    have hderiv : HasDerivAt arcsin 1 0 := by
      simpa using Real.hasDerivAt_arcsin (by norm_num : (0 : ℝ) ≠ -1) (by norm_num : (0 : ℝ) ≠ 1)
    have hslope := hderiv.tendsto_slope_zero
    simpa [smul_eq_mul, div_eq_inv_mul, Real.arcsin_zero] using hslope
  have hx_nhds_ne : Tendsto x atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tendsto_zero
      (Filter.eventually_atTop.mpr ⟨2, fun d hd ↦ (hx_pos d hd).ne'⟩)
  have hcomp : Tendsto (fun d : ℕ ↦ arcsin (x d) / x d) atTop (𝓝 1) :=
    harcsin_ratio.comp hx_nhds_ne
  have hprod :
      Tendsto (fun d : ℕ ↦ (1 / π) * (arcsin (x d) / x d) * (x d * √(d : ℝ)))
        atTop (𝓝 ((1 / π) * 1 * √2)) :=
    (tendsto_const_nhds.mul hcomp).mul hx_mul_sqrt
  rw [show (1 / π : ℝ) * 1 * √2 = √2 / π by ring] at hprod
  refine Tendsto.congr' ?_ hprod
  filter_upwards [Filter.eventually_ge_atTop 2] with d hd
  rw [closedFormCutFraction_eq, hinner_eq d hd, Real.arccos_neg,
    Real.arccos_eq_pi_div_two_sub_arcsin]
  have hxd_ne : x d ≠ 0 := (hx_pos d hd).ne'
  field_simp [Real.pi_ne_zero, hxd_ne]
  ring

/-! ### Unconditional non-degenerate witnesses via the Heawood graph (`d = 3`, `k = 3`) -/

/-- Adjacency predicate of the Heawood graph on `ZMod 7 ⊕ ZMod 7`, defined by the Singer
difference set `{0, 1, 3} ⊆ ZMod 7`. -/
@[expose] def heawoodAdj : (ZMod 7 ⊕ ZMod 7) → (ZMod 7 ⊕ ZMod 7) → Prop
  | Sum.inl x, Sum.inr y => y - x = 0 ∨ y - x = 1 ∨ y - x = 3
  | Sum.inr y, Sum.inl x => y - x = 0 ∨ y - x = 1 ∨ y - x = 3
  | _, _ => False

instance instDecidableRelHeawoodAdj : DecidableRel heawoodAdj := fun u v ↦ by
  cases u <;> cases v <;> unfold heawoodAdj <;> infer_instance

/-- The Heawood graph: a `14`-vertex, `21`-edge, `3`-regular bipartite graph of girth `6`. -/
@[expose] def heawoodGraph : SimpleGraph (ZMod 7 ⊕ ZMod 7) where
  Adj := heawoodAdj
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

instance instDecidableRelHeawoodGraphAdj : DecidableRel heawoodGraph.Adj :=
  instDecidableRelHeawoodAdj

/-- The Heawood graph is `3`-regular (`degree v = 3` for all `14` vertices). -/
theorem isRegularOfDegree_heawoodGraph : heawoodGraph.IsRegularOfDegree 3 := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  cases v with
  | inl x =>
    have hnb : heawoodGraph.neighborFinset (Sum.inl x) =
        {Sum.inr x, Sum.inr (x + 1), Sum.inr (x + 3)} := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      cases w with
      | inl _ => simp [heawoodGraph, heawoodAdj]
      | inr y =>
        simp only [heawoodGraph, heawoodAdj, Sum.inr.injEq]
        constructor
        · rintro (h | h | h)
          · left; exact sub_eq_zero.mp h
          · right; left; exact eq_add_of_sub_eq' h
          · right; right; exact eq_add_of_sub_eq' h
        · rintro (rfl | rfl | rfl)
          · left; ring
          · right; left; ring
          · right; right; ring
    have hne01 : x ≠ x + 1 := fun h ↦ by
      have : (0 : ZMod 7) = 1 := by linear_combination h
      exact absurd this (by decide)
    have hne03 : x ≠ x + 3 := fun h ↦ by
      have : (0 : ZMod 7) = 3 := by linear_combination h
      exact absurd this (by decide)
    have hne13 : x + 1 ≠ x + 3 := fun h ↦ by
      have : (1 : ZMod 7) = 3 := by linear_combination h
      exact absurd this (by decide)
    rw [hnb, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne13]
    · simp [hne01, hne03]
  | inr y =>
    have hnb : heawoodGraph.neighborFinset (Sum.inr y) =
        {Sum.inl y, Sum.inl (y - 1), Sum.inl (y - 3)} := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      cases w with
      | inr _ => simp [heawoodGraph, heawoodAdj]
      | inl x =>
        simp only [heawoodGraph, heawoodAdj, Sum.inl.injEq]
        constructor
        · rintro (h | h | h)
          · left; exact (sub_eq_zero.mp h).symm
          · right; left; linear_combination -h
          · right; right; linear_combination -h
        · rintro (rfl | rfl | rfl)
          · left; ring
          · right; left; ring
          · right; right; ring
    have hne01 : y ≠ y - 1 := fun h ↦ by
      have : (0 : ZMod 7) = -1 := by linear_combination h
      exact absurd this (by decide)
    have hne03 : y ≠ y - 3 := fun h ↦ by
      have : (0 : ZMod 7) = -3 := by linear_combination h
      exact absurd this (by decide)
    have hne13 : y - 1 ≠ y - 3 := fun h ↦ by
      have : (-1 : ZMod 7) = -3 := by linear_combination h
      exact absurd this (by decide)
    rw [hnb, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne13]
    · simp [hne01, hne03]

private lemma heawood_walk_parity {u v : ZMod 7 ⊕ ZMod 7} (w : heawoodGraph.Walk u v) :
    (u.isLeft = v.isLeft) ↔ Even w.length := by
  induction w with
  | nil => simp
  | cons hadj p ih =>
    rename_i a b c
    have hflip : a.isLeft ≠ b.isLeft := by
      cases a <;> cases b <;> simp [heawoodGraph, heawoodAdj] at hadj ⊢
    rw [Walk.length_cons, Nat.even_add_one]
    cases ha : a.isLeft <;> cases hb : b.isLeft <;> cases hc : c.isLeft <;>
      simp_all

private lemma zmod7_diffset_no_four_cycle :
    ∀ a ∈ ({0, 1, 3} : Finset (ZMod 7)),
    ∀ b ∈ ({0, 1, 3} : Finset (ZMod 7)),
    ∀ c ∈ ({0, 1, 3} : Finset (ZMod 7)),
    ∀ d ∈ ({0, 1, 3} : Finset (ZMod 7)),
      a - b = c - d → a = b ∨ a = c := by
  decide

private lemma heawood_no_common_pair {x x' y y' : ZMod 7}
    (h1 : y - x = 0 ∨ y - x = 1 ∨ y - x = 3)
    (h2 : y - x' = 0 ∨ y - x' = 1 ∨ y - x' = 3)
    (h3 : y' - x = 0 ∨ y' - x = 1 ∨ y' - x = 3)
    (h4 : y' - x' = 0 ∨ y' - x' = 1 ∨ y' - x' = 3) :
    x = x' ∨ y = y' := by
  have hm1 : y - x ∈ ({0, 1, 3} : Finset (ZMod 7)) := by simpa using h1
  have hm2 : y - x' ∈ ({0, 1, 3} : Finset (ZMod 7)) := by simpa using h2
  have hm3 : y' - x ∈ ({0, 1, 3} : Finset (ZMod 7)) := by simpa using h3
  have hm4 : y' - x' ∈ ({0, 1, 3} : Finset (ZMod 7)) := by simpa using h4
  have heq : (y - x) - (y - x') = (y' - x) - (y' - x') := by ring
  rcases zmod7_diffset_no_four_cycle _ hm1 _ hm2 _ hm3 _ hm4 heq with hab | hac
  · left; exact sub_right_injective hab
  · right; exact sub_left_injective hac

/-- The Heawood graph has extended girth at least `6` (`k = 3`, `2k = 6`). -/
theorem six_le_egirth_heawoodGraph : (6 : ℕ∞) ≤ heawoodGraph.egirth := by
  rw [SimpleGraph.le_egirth]
  intro a c hc
  have hge3 : 3 ≤ c.length := hc.three_le_length
  have heven : Even c.length := (heawood_walk_parity c).mp rfl
  have hne4 : c.length ≠ 4 := fun hlen4 ↦ by
    cases c with
    | nil => simp at hlen4
    | cons h1 w1 =>
      cases w1 with
      | nil => simp at hlen4
      | cons h2 w2 =>
        cases w2 with
        | nil => simp at hlen4
        | cons h3 w3 =>
          cases w3 with
          | nil => simp at hlen4
          | cons h4 w4 =>
            cases w4 with
            | cons _ _ => simp at hlen4
            | nil =>
              rename_i b d e
              have hnodup : [b, d, e, a].Nodup := by
                simpa [Walk.support_cons, Walk.support_nil] using hc.support_nodup
              have hne_ad : a ≠ d := by
                simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
                exact Ne.symm hnodup.2.1.2.1
              have hne_be : b ≠ e := by
                simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
                exact hnodup.1.2.1
              cases a with
              | inl x =>
                cases b with
                | inl _ => exact False.elim h1
                | inr y =>
                  cases d with
                  | inr _ => exact False.elim h2
                  | inl x' =>
                    cases e with
                    | inl _ => exact False.elim h3
                    | inr y' =>
                      rcases heawood_no_common_pair h1 h2 h4 h3 with rfl | rfl
                      · exact hne_ad rfl
                      · exact hne_be rfl
              | inr y =>
                cases b with
                | inr _ => exact False.elim h1
                | inl x =>
                  cases d with
                  | inl _ => exact False.elim h2
                  | inr y' =>
                    cases e with
                    | inr _ => exact False.elim h3
                    | inl x' =>
                      rcases heawood_no_common_pair h1 h4 h2 h3 with rfl | rfl
                      · exact hne_be rfl
                      · exact hne_ad rfl
  have hge6 : 6 ≤ c.length := by
    obtain ⟨m, hm⟩ := heven
    omega
  exact_mod_cast hge6

/-- The Heawood graph has `21` edges. -/
theorem card_edgeFinset_heawoodGraph : heawoodGraph.edgeFinset.card = 21 := by
  have hhand := heawoodGraph.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : ZMod 7 ⊕ ZMod 7, heawoodGraph.degree v = 42 := by
    calc
      ∑ v : ZMod 7 ⊕ ZMod 7, heawoodGraph.degree v
        = ∑ _v : ZMod 7 ⊕ ZMod 7, 3 :=
          Finset.sum_congr rfl fun v _ ↦ isRegularOfDegree_heawoodGraph v
      _ = 42 := by decide
  omega

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 1 (`thm:main`) on the
`14`-vertex, `21`-edge, `3`-regular girth-`6` Heawood graph (`d = 3`, `k = 3`). -/
theorem nonvacuity_theorem_main :
    (∃ side : (ZMod 7 ⊕ ZMod 7) → Bool,
      (21 : ℝ) / π * arccos (sigma 3 3) ≤ graphCutSize heawoodGraph side) ∧
      sigma 3 3 ≤ closedFormInner 3 3 ∧
      closedFormInner 3 3 < pathBoundInner 3 3 := by
  have h := theorem_main (G := heawoodGraph) (d := 3) (k := 3) (by omega) (by omega)
    isRegularOfDegree_heawoodGraph (show (2 * 3 : ℕ∞) ≤ heawoodGraph.egirth from
      six_le_egirth_heawoodGraph)
  rwa [card_edgeFinset_heawoodGraph] at h

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 2 (`thm:comparison`) on the
`14`-vertex, `21`-edge, `3`-regular girth-`6` Heawood graph (`d = 3`, `k = 3`). -/
theorem nonvacuity_theorem_comparison :
    ∃ β : EuclideanSpace ℝ (Fin 3), ‖β‖ = 1 ∧
      (∀ i, ‖explicitVecFromBeta heawoodGraph 3 3 ⇑β i‖ = 1) ∧
      (21 : ℝ) * lyonsCutFraction 3 3 <
        graphExpectedCut heawoodGraph (explicitVecFromBeta heawoodGraph 3 3 ⇑β) := by
  have h := theorem_comparison (G := heawoodGraph) (d := 3) (k := 3) (by omega) (by omega)
    isRegularOfDegree_heawoodGraph (show (2 * 3 : ℕ∞) ≤ heawoodGraph.egirth from
      six_le_egirth_heawoodGraph)
  rwa [card_edgeFinset_heawoodGraph] at h

end Papers.arxiv_2108_12477
