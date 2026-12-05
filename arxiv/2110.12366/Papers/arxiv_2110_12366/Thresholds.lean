module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungjun Choi, Seung-Yeal Ha, Hansol Park,
   "Emergent behaviors of discrete Lohe aggregation flows", arXiv:2110.12366 (v3),
   https://arxiv.org/abs/2110.12366. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2110_12366.MatrixNorms

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Step-Size Thresholds and Depressed Cubic Roots

Establishes the power-series expansions, continuity, strict monotonicity, and unique positive
roots `\beta_0` (`betaZero`) and `\beta_1` (`betaOne`) of the step-size threshold functions
`\Lambda(\beta)` (`lambdaFn`) and `M(\beta)` (`mFn`), together with the roots `\alpha_1, \alpha_2,
\alpha_3` (`cubicAlpha1`, `cubicAlpha2`, `cubicAlpha3`) and Vieta factorization of the depressed
cubic `\Lambda x - x^3 = c`, proved under standard Lean axioms.

## Main declarations

- Power series and root `\beta_0` for `\Lambda(\beta)`: `summable_lambdaFn_series`,
  `two_sub_tsum_eq_lambdaFn`, `continuous_lambdaFn`, `strictAntiOn_lambdaFn`, `betaZero`,
  `lambdaFn_betaZero`, `betaZero_pos`, `betaZero_lt_half`, `lambdaFn_pos_iff`,
  `mul_lambdaFn_lt_one`, `half_mul_lambdaFn_lt_one`.
- Power series and root `\beta_1` for `M(\beta)`: `summable_mFn_series`,
  `two_mul_sub_tsum_eq_six_mul_mFn`, `continuous_mFn`, `strictAntiOn_mFn`, `betaOne`,
  `mFn_betaOne`, `betaOne_pos`, `betaOne_lt_quarter`, `betaOne_lt_betaZero`, `mFn_pos_iff`,
  `mFn_lt_sqrt_lambdaFn_div_three`.
- Depressed cubic roots and Vieta identity: `cubicAlpha1`, `cubicAlpha2`, `cubicAlpha3`,
  `cubicAlpha1_eq`, `cubicAlpha2_eq`, `cubicAlpha3_eq`, `cubic_vieta_factorization`,
  `cubicAlpha2_sub_cubicAlpha3_half_sq_le`.

## Source correspondence

Corresponds to Sections 6.1.1 and 6.1.2 of `main.tex`
(`arXiv:2110.12366v3`):
- Threshold function `\Lambda(\beta)` and root `\beta_0` (Section 6.1.1, lines 1129–1135, 1170).
- Threshold function `M(\beta)` and root `\beta_1` (Section 6.1.2, lines 1334, 1350–1356).
- Depressed cubic roots `\alpha_1, \alpha_2, \alpha_3` (Section 6.1.1, lines 1136–1140,
  1207–1210).

## Formalization notes

None in the statements formalized in this module (note the minor prose typo `M(0) = 2` on line
1334 of `main.tex`, where the defining formula gives `\lim_{\beta \to 0} M(\beta) = 1/3`, matching
`mFn_zero`).
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Topology

/-! ### Analytic Thresholds `betaZero`, `betaOne` and Cubic Roots (Sections 6.1.1–6.1.2) -/

section ThresholdsAndCubicRoots

private theorem hasSum_exp_tail_one (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ (m + 1) / ((m + 1).factorial : ℝ)) (Real.exp x - 1) := by
  rw [hasSum_nat_add_iff (f := fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) 1]
  simpa only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    sub_add_cancel, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

private theorem hasSum_exp_tail_two (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ (m + 2) / ((m + 2).factorial : ℝ)) (Real.exp x - 1 - x) := by
  rw [hasSum_nat_add_iff (f := fun m : ℕ ↦ x ^ (m + 1) / ((m + 1).factorial : ℝ)) 1]
  simpa only [Finset.sum_range_one, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    sub_add_cancel] using hasSum_exp_tail_one x

private theorem hasSum_lambdaFn_series (β : ℝ) :
    HasSum (fun m : ℕ ↦ (2 * β) ^ (m + 1) * ((m + 3 : ℝ) / ((m + 2).factorial : ℝ)))
      (2 - lambdaFn β) := by
  by_cases hβ : β = 0
  · subst hβ; simp [hasSum_zero]
  · have hx : 2 * β ≠ 0 := mul_ne_zero two_ne_zero hβ
    have hadd := (hasSum_exp_tail_one (2 * β)).add
      ((hasSum_exp_tail_two (2 * β)).mul_left (2 * β)⁻¹)
    have hval : (Real.exp (2 * β) - 1) + (2 * β)⁻¹ * (Real.exp (2 * β) - 1 - 2 * β) =
        2 - lambdaFn β := by rw [lambdaFn_of_ne_zero hβ]; field_simp [hx]; ring
    rw [hval] at hadd
    refine hadd.congr_fun fun m ↦ ?_
    have hf1 : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (m + 1)
    have hm1 : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [pow_succ' (2 * β) (m + 1), hf1]; push_cast at *; field_simp [hx, hm1]; ring

/-- Summability of the power-series tail for `\Lambda(\beta)`. -/
theorem summable_lambdaFn_series (β : ℝ) :
    Summable (fun m : ℕ ↦ (2 * β) ^ (m + 1) * ((m + 3 : ℝ) / ((m + 2).factorial : ℝ))) :=
  (hasSum_lambdaFn_series β).summable

/-- Exact power-series representation `2 - \sum_{m=0}^\infty (2\beta)^{m+1} \frac{m+3}{(m+2)!} =
\Lambda(\beta)` for all `\beta : ℝ`. -/
theorem two_sub_tsum_eq_lambdaFn (β : ℝ) :
    2 - ∑' m : ℕ, (2 * β) ^ (m + 1) * ((m + 3 : ℝ) / ((m + 2).factorial : ℝ)) = lambdaFn β := by
  linarith [(hasSum_lambdaFn_series β).tsum_eq]

private theorem tendsto_exp_sub_one_div :
    Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
  simpa only [zero_add, Real.exp_zero, smul_eq_mul, inv_mul_eq_div] using
    (Real.hasDerivAt_exp 0).tendsto_slope_zero

/-- `\Lambda(\beta)` is continuous on all of `ℝ`. -/
theorem continuous_lambdaFn : Continuous lambdaFn := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hmul : Tendsto (fun y : ℝ ↦ 2 * y) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun y : ℝ ↦ 2 * y) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy using mul_ne_zero two_ne_zero hy
    have hexp : Tendsto (fun y : ℝ ↦ 4 - Real.exp (2 * y)) (𝓝[≠] 0) (𝓝 3) := by
      have hc : Continuous (fun y : ℝ ↦ 4 - Real.exp (2 * y)) := by fun_prop
      rw [show (3 : ℝ) = 4 - Real.exp (2 * 0) by norm_num [Real.exp_zero]]
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun y : ℝ ↦ 4 - Real.exp (2 * y) - (Real.exp (2 * y) - 1) / (2 * y))
        (𝓝[≠] 0) (𝓝 (lambdaFn 0)) := by
      have hsub : Tendsto (fun y : ℝ ↦ 4 - Real.exp (2 * y) - (Real.exp (2 * y) - 1) / (2 * y))
          (𝓝[≠] 0) (𝓝 (3 - 1)) := hexp.sub (tendsto_exp_sub_one_div.comp hmul)
      simpa only [lambdaFn_zero, show (3 : ℝ) - 1 = 2 by norm_num] using hsub
    refine continuousAt_iff_punctured_nhds.mpr (hlim.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy using (lambdaFn_of_ne_zero hy).symm
  · have hc : ContinuousAt (fun y : ℝ ↦ 4 - Real.exp (2 * y) - (Real.exp (2 * y) - 1) / (2 * y))
        x := by
      have : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
      fun_prop (disch := assumption)
    exact hc.congr (by filter_upwards [eventually_ne_nhds hx] with y hy
      using (lambdaFn_of_ne_zero hy).symm)

/-- `\Lambda(\beta)` is continuous on `[0, \infty)`. -/
theorem continuousOn_lambdaFn : ContinuousOn lambdaFn (Set.Ici 0) :=
  continuous_lambdaFn.continuousOn

/-- `\Lambda(\beta)` is strictly decreasing on `[0, \infty)`. -/
theorem strictAntiOn_lambdaFn : StrictAntiOn lambdaFn (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  let f : ℝ → ℕ → ℝ := fun x m ↦ (2 * x) ^ (m + 1) * ((m + 3 : ℝ) / ((m + 2).factorial : ℝ))
  have hsum_a :
      HasSum (fun m ↦ f a (m + 1)) ((2 - lambdaFn a) - ∑ i ∈ Finset.range 1, f a i) := by
    rw [hasSum_nat_add_iff 1, sub_add_cancel]; exact hasSum_lambdaFn_series a
  have hsum_b :
      HasSum (fun m ↦ f b (m + 1)) ((2 - lambdaFn b) - ∑ i ∈ Finset.range 1, f b i) := by
    rw [hasSum_nat_add_iff 1, sub_add_cancel]; exact hasSum_lambdaFn_series b
  have hle := hasSum_le (fun m ↦ by dsimp only [f]; gcongr) hsum_a hsum_b
  have hf0 : ∀ x : ℝ, ∑ i ∈ Finset.range 1, f x i = 3 * x := fun x ↦ by
    simp [f, Nat.factorial]; ring
  rw [hf0 a, hf0 b] at hle
  linarith

private theorem one_lt_lambdaFn_quarter : 1 < lambdaFn (1 / 4) := by
  have hexp_half : Real.exp (1 / 2) < 5 / 3 := by
    have hsq : Real.exp (1 / 2) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
      rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2)]
  rw [lambdaFn_of_ne_zero (by norm_num), show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
  linarith

private theorem lambdaFn_half_neg : lambdaFn (1 / 2) < 0 := by
  rw [lambdaFn_of_ne_zero (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num]
  linarith [Real.exp_one_gt_d9]

private theorem exists_lambdaFn_eq_zero : ∃ β ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2), lambdaFn β = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (lambdaFn (1 / 2)) (lambdaFn (1 / 4)) :=
    ⟨lambdaFn_half_neg.le, by linarith [one_lt_lambdaFn_quarter]⟩
  obtain ⟨β, ⟨hβ1, hβ2⟩, hβ0⟩ := intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    continuous_lambdaFn.continuousOn hmem
  refine ⟨β, ⟨lt_of_le_of_ne hβ1 ?_, lt_of_le_of_ne hβ2 ?_⟩, hβ0⟩
  · rintro rfl; linarith [one_lt_lambdaFn_quarter]
  · rintro rfl; linarith [lambdaFn_half_neg]

/-- Unique positive root `\beta_0 \approx 0.437864` of `\Lambda(\beta) = 0`. -/
noncomputable def betaZero : ℝ := Classical.choose exists_lambdaFn_eq_zero

@[simp]
theorem lambdaFn_betaZero : lambdaFn betaZero = 0 :=
  (Classical.choose_spec exists_lambdaFn_eq_zero).2

/-- Lower bound `1 / 4 < betaZero`. -/
theorem quarter_lt_betaZero : 1 / 4 < betaZero :=
  (Classical.choose_spec exists_lambdaFn_eq_zero).1.1

/-- Positivity `0 < betaZero`. -/
theorem betaZero_pos : 0 < betaZero := by linarith [quarter_lt_betaZero]

/-- Upper bound `betaZero < 1 / 2`. -/
theorem betaZero_lt_half : betaZero < 1 / 2 :=
  (Classical.choose_spec exists_lambdaFn_eq_zero).1.2

/-- Uniqueness of `betaZero`: any `\beta ≥ 0` with `\Lambda(\beta) = 0` equals `betaZero`. -/
theorem eq_betaZero_of_lambdaFn_eq_zero {β : ℝ} (hβ : 0 ≤ β) (h : lambdaFn β = 0) :
    β = betaZero :=
  strictAntiOn_lambdaFn.injOn hβ betaZero_pos.le (by rw [h, lambdaFn_betaZero])

/-- On `[0, \infty)`, `\Lambda(\beta) > 0` holds if and only if `\beta < betaZero`. -/
theorem lambdaFn_pos_iff {β : ℝ} (hβ : 0 ≤ β) : 0 < lambdaFn β ↔ β < betaZero := by
  rw [← lambdaFn_betaZero]; exact strictAntiOn_lambdaFn.lt_iff_gt betaZero_pos.le hβ

/-- On `[0, \infty)`, `\Lambda(\beta) ≥ 0` holds if and only if `\beta ≤ betaZero`. -/
theorem lambdaFn_nonneg_iff {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ lambdaFn β ↔ β ≤ betaZero := by
  rw [← lambdaFn_betaZero]; exact strictAntiOn_lambdaFn.le_iff_ge betaZero_pos.le hβ

/-- Global product bound `\beta \Lambda(\beta) < 1` for all `\beta ≥ 0`. -/
theorem mul_lambdaFn_lt_one {β : ℝ} (hβ : 0 ≤ β) : β * lambdaFn β < 1 := by
  rcases lt_or_ge β betaZero with hlt | hge
  · have hlam_le : lambdaFn β ≤ 2 := by
      simpa only [lambdaFn_zero] using
        strictAntiOn_lambdaFn.antitoneOn (Set.mem_Ici.mpr le_rfl) hβ hβ
    have hlam_pos : 0 < lambdaFn β := (lambdaFn_pos_iff hβ).mpr hlt
    have hβ_lt : β < 1 / 2 := hlt.trans betaZero_lt_half
    nlinarith
  · have hlam_nonpos : lambdaFn β ≤ 0 := by
      simpa only [lambdaFn_betaZero] using
        strictAntiOn_lambdaFn.antitoneOn betaZero_pos.le hβ hge
    linarith [mul_nonpos_of_nonneg_of_nonpos hβ hlam_nonpos]

/-- Step-size contraction bound `\frac{\beta}{2} \Lambda(\beta) < 1` for all `\beta ≥ 0`. -/
theorem half_mul_lambdaFn_lt_one {β : ℝ} (hβ : 0 ≤ β) : β / 2 * lambdaFn β < 1 := by
  rcases lt_or_ge β betaZero with hlt | hge
  · have hlam_pos : 0 < lambdaFn β := (lambdaFn_pos_iff hβ).mpr hlt
    nlinarith [mul_lambdaFn_lt_one hβ]
  · have hlam_nonpos : lambdaFn β ≤ 0 := by
      simpa only [lambdaFn_betaZero] using
        strictAntiOn_lambdaFn.antitoneOn betaZero_pos.le hβ hge
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ β / 2 by positivity) hlam_nonpos]

private theorem hasSum_mFn_aux (β : ℝ) :
    HasSum (fun m : ℕ ↦ β ^ (m + 1) / ((m + 2).factorial : ℝ) *
        (2 ^ (2 * m + 3) + (m + 2 : ℝ) * 2 ^ (m + 2))) (2 - 6 * mFn β) := by
  by_cases hβ : β = 0
  · subst hβ
    simp only [zero_pow (Nat.succ_ne_zero _), zero_div, zero_mul, mFn_zero,
      show (2 : ℝ) - 6 * (1 / 3) = 0 by norm_num]
    exact hasSum_zero
  · have h2β : 2 * β ≠ 0 := mul_ne_zero two_ne_zero hβ
    have hadd := ((hasSum_exp_tail_one (2 * β)).mul_left 2).add
      ((hasSum_exp_tail_two (4 * β)).mul_left (2 * β)⁻¹)
    have hval : 2 * (Real.exp (2 * β) - 1) + (2 * β)⁻¹ * (Real.exp (4 * β) - 1 - 4 * β) =
        2 - 6 * mFn β := by rw [mFn_of_ne_zero hβ]; field_simp [h2β]; ring
    rw [hval] at hadd
    refine hadd.congr_fun fun m ↦ ?_
    have hf1 : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (m + 1)
    have hm1 : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hp2 : (4 * β) ^ (m + 2) = (2 * β) * (2 ^ (2 * m + 3) * β ^ (m + 1)) := by
      have h4 : (4 : ℝ) ^ (m + 2) = 2 * 2 ^ (2 * m + 3) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
          show 2 * (m + 2) = (2 * m + 3) + 1 by omega, pow_succ']
      rw [mul_pow, h4, pow_succ' β (m + 1)]; ring
    rw [mul_pow 2 β (m + 1), hp2, hf1]; push_cast at *; field_simp [h2β, hm1]; ring

/-- Summability of the power-series tail for `6 \beta M(\beta)`. -/
theorem summable_mFn_series (β : ℝ) :
    Summable (fun m : ℕ ↦ β ^ (m + 2) / ((m + 2).factorial : ℝ) *
      (2 ^ (2 * m + 3) + (m + 2 : ℝ) * 2 ^ (m + 2))) :=
  ((hasSum_mFn_aux β).mul_left β).summable.congr fun m ↦ by rw [pow_succ' β (m + 1)]; ring

/-- Exact power-series identity for `6 \beta M(\beta)` valid for all `\beta : ℝ`. -/
theorem two_mul_sub_tsum_eq_six_mul_mFn (β : ℝ) :
    2 * β - ∑' m : ℕ, β ^ (m + 2) / ((m + 2).factorial : ℝ) *
      (2 ^ (2 * m + 3) + (m + 2 : ℝ) * 2 ^ (m + 2)) = 6 * β * mFn β := by
  have hcongr : HasSum (fun m : ℕ ↦ β ^ (m + 2) / ((m + 2).factorial : ℝ) *
      (2 ^ (2 * m + 3) + (m + 2 : ℝ) * 2 ^ (m + 2))) (β * (2 - 6 * mFn β)) :=
    ((hasSum_mFn_aux β).mul_left β).congr_fun fun m ↦ by rw [pow_succ' β (m + 1)]; ring
  linarith [hcongr.tsum_eq]

/-- `M(\beta)` is continuous on all of `ℝ`. -/
theorem continuous_mFn : Continuous mFn := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hmul : Tendsto (fun y : ℝ ↦ 4 * y) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun y : ℝ ↦ 4 * y) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy using mul_ne_zero (by norm_num) hy
    have hquot : Tendsto (fun y : ℝ ↦ (Real.exp (4 * y) - 1) / (2 * y)) (𝓝[≠] 0) (𝓝 2) := by
      have h21 : Tendsto (fun y : ℝ ↦ 2 * ((Real.exp (4 * y) - 1) / (4 * y))) (𝓝[≠] 0)
          (𝓝 (2 * 1)) := (tendsto_exp_sub_one_div.comp hmul).const_mul 2
      rw [mul_one] at h21
      refine h21.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      field_simp [hy]; ring
    have hexp : Tendsto (fun y : ℝ ↦ 6 - 2 * Real.exp (2 * y)) (𝓝[≠] 0) (𝓝 4) := by
      have hc : Continuous (fun y : ℝ ↦ 6 - 2 * Real.exp (2 * y)) := by fun_prop
      rw [show (4 : ℝ) = 6 - 2 * Real.exp (2 * 0) by norm_num [Real.exp_zero]]
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto
        (fun y : ℝ ↦ (1 / 6) * (6 - 2 * Real.exp (2 * y) - (Real.exp (4 * y) - 1) / (2 * y)))
        (𝓝[≠] 0) (𝓝 (mFn 0)) := by
      rw [mFn_zero]
      convert (hexp.sub hquot).const_mul (1 / 6) using 2
      norm_num
    refine continuousAt_iff_punctured_nhds.mpr (hlim.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy using (mFn_of_ne_zero hy).symm
  · have hc : ContinuousAt
        (fun y : ℝ ↦ (1 / 6) * (6 - 2 * Real.exp (2 * y) - (Real.exp (4 * y) - 1) / (2 * y)))
        x := by
      have : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
      fun_prop (disch := assumption)
    exact hc.congr (by filter_upwards [eventually_ne_nhds hx] with y hy
      using (mFn_of_ne_zero hy).symm)

/-- `M(\beta)` is continuous on `[0, \infty)`. -/
theorem continuousOn_mFn : ContinuousOn mFn (Set.Ici 0) := continuous_mFn.continuousOn

/-- `M(\beta)` is strictly decreasing on `[0, \infty)`. -/
theorem strictAntiOn_mFn : StrictAntiOn mFn (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  let g : ℝ → ℕ → ℝ := fun x m ↦
    x ^ (m + 1) / ((m + 2).factorial : ℝ) * (2 ^ (2 * m + 3) + (m + 2 : ℝ) * 2 ^ (m + 2))
  have hsum_a : HasSum (fun m ↦ g a (m + 1)) ((2 - 6 * mFn a) - ∑ i ∈ Finset.range 1, g a i) := by
    rw [hasSum_nat_add_iff 1, sub_add_cancel]; exact hasSum_mFn_aux a
  have hsum_b : HasSum (fun m ↦ g b (m + 1)) ((2 - 6 * mFn b) - ∑ i ∈ Finset.range 1, g b i) := by
    rw [hasSum_nat_add_iff 1, sub_add_cancel]; exact hasSum_mFn_aux b
  have hle := hasSum_le (fun m ↦ by dsimp only [g]; gcongr) hsum_a hsum_b
  have hg0 : ∀ x : ℝ, ∑ i ∈ Finset.range 1, g x i = 8 * x := fun x ↦ by
    simp [g, Nat.factorial]; ring
  rw [hg0 a, hg0 b] at hle
  linarith

private theorem mFn_quarter_neg : mFn (1 / 4) < 0 := by
  rw [mFn_of_ne_zero (by norm_num), show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
    show (4 : ℝ) * (1 / 4) = 1 by norm_num]
  linarith [Real.add_one_le_exp (1 / 2 : ℝ), Real.exp_one_gt_d9]

private theorem exists_mFn_eq_zero : ∃ β ∈ Set.Ioo (0 : ℝ) (1 / 4), mFn β = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (mFn (1 / 4)) (mFn 0) := by
    rw [mFn_zero]; exact ⟨mFn_quarter_neg.le, by norm_num⟩
  obtain ⟨β, ⟨hβ1, hβ2⟩, hβ0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 4)
    continuous_mFn.continuousOn hmem
  refine ⟨β, ⟨lt_of_le_of_ne hβ1 ?_, lt_of_le_of_ne hβ2 ?_⟩, hβ0⟩
  · rintro rfl; rw [mFn_zero] at hβ0; norm_num at hβ0
  · rintro rfl; linarith [mFn_quarter_neg]

/-- Unique positive root `\beta_1 \approx 0.196302` of `M(\beta) = 0`. -/
noncomputable def betaOne : ℝ := Classical.choose exists_mFn_eq_zero

@[simp]
theorem mFn_betaOne : mFn betaOne = 0 := (Classical.choose_spec exists_mFn_eq_zero).2

/-- Positivity `0 < betaOne`. -/
theorem betaOne_pos : 0 < betaOne := (Classical.choose_spec exists_mFn_eq_zero).1.1

/-- Upper bound `betaOne < 1 / 4`. -/
theorem betaOne_lt_quarter : betaOne < 1 / 4 := (Classical.choose_spec exists_mFn_eq_zero).1.2

/-- Ordering of step-size thresholds: `betaOne < betaZero`. -/
theorem betaOne_lt_betaZero : betaOne < betaZero := betaOne_lt_quarter.trans quarter_lt_betaZero

/-- Uniqueness of `betaOne`: any `\beta ≥ 0` with `M(\beta) = 0` equals `betaOne`. -/
theorem eq_betaOne_of_mFn_eq_zero {β : ℝ} (hβ : 0 ≤ β) (h : mFn β = 0) : β = betaOne :=
  strictAntiOn_mFn.injOn hβ betaOne_pos.le (by rw [h, mFn_betaOne])

/-- On `[0, \infty)`, `M(\beta) > 0` holds if and only if `\beta < betaOne`. -/
theorem mFn_pos_iff {β : ℝ} (hβ : 0 ≤ β) : 0 < mFn β ↔ β < betaOne := by
  rw [← mFn_betaOne]; exact strictAntiOn_mFn.lt_iff_gt betaOne_pos.le hβ

/-- On `[0, \infty)`, `M(\beta) ≥ 0` holds if and only if `\beta ≤ betaOne`. -/
theorem mFn_nonneg_iff {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ mFn β ↔ β ≤ betaOne := by
  rw [← mFn_betaOne]; exact strictAntiOn_mFn.le_iff_ge betaOne_pos.le hβ

/-- Comparison `M(\beta) < \sqrt{\Lambda(\beta) / 3}` for all `\beta \in [0, betaOne)`. -/
theorem mFn_lt_sqrt_lambdaFn_div_three {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < betaOne) :
    mFn β < Real.sqrt (lambdaFn β / 3) := by
  have hm_le : mFn β ≤ 1 / 3 := by
    simpa only [mFn_zero] using strictAntiOn_mFn.antitoneOn (Set.mem_Ici.mpr le_rfl) hβ₀ hβ₀
  have hlam_gt : 1 < lambdaFn β := one_lt_lambdaFn_quarter.trans
    (strictAntiOn_lambdaFn hβ₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (hβ₁.trans betaOne_lt_quarter))
  have hsqrt : (1 / 3 : ℝ) < Real.sqrt (lambdaFn β / 3) := by
    rw [show (1 / 3 : ℝ) = Real.sqrt ((1 / 3 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num; linarith)
  exact hm_le.trans_lt hsqrt

/-! ### Depressed Cubic Roots `cubicAlpha1`, `cubicAlpha2`, `cubicAlpha3` -/

/-- The depressed cubic `x \mapsto \Lambda x - x^3` is strictly increasing on
`[0, \sqrt{\Lambda / 3}]` for `\Lambda ≥ 0`. -/
theorem strictMonoOn_cubicDepressed {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    StrictMonoOn (fun x ↦ Λ * x - x ^ 3) (Set.Icc 0 (Real.sqrt (Λ / 3))) := by
  rintro x ⟨hx0, hxs⟩ y ⟨_hy0, hys⟩ hxy
  dsimp only
  have hs2 : Real.sqrt (Λ / 3) ^ 2 = Λ / 3 := Real.sq_sqrt (by positivity)
  have hx_lt : x < Real.sqrt (Λ / 3) := hxy.trans_le hys
  have hx2 : x ^ 2 < Λ / 3 := by nlinarith [hs2]
  have hy2 : y ^ 2 ≤ Λ / 3 := by nlinarith [hs2]
  have hxy_p : x * y < Λ / 3 := by nlinarith [hs2]
  have hdiff : (Λ * y - y ^ 3) - (Λ * x - x ^ 3) = (y - x) * (Λ - (x ^ 2 + x * y + y ^ 2)) := by
    ring
  nlinarith

private theorem strictAntiOn_cubicDepressed {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    StrictAntiOn (fun x ↦ Λ * x - x ^ 3) (Set.Ici (Real.sqrt (Λ / 3))) := by
  intro x hx y hy hxy
  dsimp only
  have hs0 : 0 ≤ Real.sqrt (Λ / 3) := Real.sqrt_nonneg _
  have hx0 : Real.sqrt (Λ / 3) ≤ x := hx
  have hs2 : Real.sqrt (Λ / 3) ^ 2 = Λ / 3 := Real.sq_sqrt (by positivity)
  have hx2 : Λ / 3 ≤ x ^ 2 := by nlinarith [hs2]
  have hy2 : Λ / 3 < y ^ 2 := by nlinarith [hs2]
  have hxy_p : Λ / 3 ≤ x * y := by
    have hm := mul_le_mul hx0 (hx0.trans hxy.le) hs0 (hs0.trans hx0)
    linarith [hs2, sq (Real.sqrt (Λ / 3))]
  have hdiff : (Λ * y - y ^ 3) - (Λ * x - x ^ 3) = (y - x) * (Λ - (x ^ 2 + x * y + y ^ 2)) := by
    ring
  nlinarith

private theorem cubicDepressed_at_sqrt_div_three {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    Λ * Real.sqrt (Λ / 3) - Real.sqrt (Λ / 3) ^ 3 = 2 * (Λ / 3) ^ ((3 : ℝ) / 2) := by
  have hs2 : Real.sqrt (Λ / 3) ^ 2 = Λ / 3 := Real.sq_sqrt (by positivity)
  have hs3 : Real.sqrt (Λ / 3) ^ 3 = (Λ / 3) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  calc Λ * Real.sqrt (Λ / 3) - Real.sqrt (Λ / 3) ^ 3
      = 3 * Real.sqrt (Λ / 3) ^ 2 * Real.sqrt (Λ / 3) - Real.sqrt (Λ / 3) ^ 3 := by rw [hs2]; ring
    _ = 2 * (Λ / 3) ^ ((3 : ℝ) / 2) := by rw [← hs3]; ring

private theorem cubicDepressed_at_sqrt {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    Λ * Real.sqrt Λ - Real.sqrt Λ ^ 3 = 0 := by
  have hr2 : Real.sqrt Λ ^ 2 = Λ := Real.sq_sqrt hΛ
  calc Λ * Real.sqrt Λ - Real.sqrt Λ ^ 3
      = Λ * Real.sqrt Λ - Real.sqrt Λ ^ 2 * Real.sqrt Λ := by ring
    _ = 0 := by rw [hr2]; ring

private theorem exists_cubicAlpha1 {Λ c : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) :
    ∃ x ∈ Set.Ico (0 : ℝ) (Real.sqrt (Λ / 3)), Λ * x - x ^ 3 = c := by
  let p : ℝ → ℝ := fun x ↦ Λ * x - x ^ 3
  have hs_pos : 0 < Real.sqrt (Λ / 3) := Real.sqrt_pos.mpr (by positivity)
  have hps : p (Real.sqrt (Λ / 3)) = 2 * (Λ / 3) ^ ((3 : ℝ) / 2) :=
    cubicDepressed_at_sqrt_div_three hΛ.le
  have hcont : ContinuousOn p (Set.Icc 0 (Real.sqrt (Λ / 3))) := by fun_prop
  have hmem : c ∈ Set.Icc (p 0) (p (Real.sqrt (Λ / 3))) := by
    simp only [p, mul_zero, zero_pow (by norm_num : 3 ≠ 0), sub_zero]
    exact ⟨hc₀, by linarith [hps]⟩
  obtain ⟨x, ⟨hx0, hxs⟩, hpx⟩ := intermediate_value_Icc hs_pos.le hcont hmem
  refine ⟨x, ⟨hx0, lt_of_le_of_ne hxs ?_⟩, hpx⟩
  rintro rfl; linarith [hps, hpx]

private theorem exists_cubicAlpha2 {Λ c : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) :
    ∃ x ∈ Set.Ioc (Real.sqrt (Λ / 3)) (Real.sqrt Λ), Λ * x - x ^ 3 = c := by
  let p : ℝ → ℝ := fun x ↦ Λ * x - x ^ 3
  have hs_lt_r : Real.sqrt (Λ / 3) < Real.sqrt Λ :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hpr : p (Real.sqrt Λ) = 0 := cubicDepressed_at_sqrt hΛ.le
  have hps : p (Real.sqrt (Λ / 3)) = 2 * (Λ / 3) ^ ((3 : ℝ) / 2) :=
    cubicDepressed_at_sqrt_div_three hΛ.le
  have hcont : ContinuousOn p (Set.Icc (Real.sqrt (Λ / 3)) (Real.sqrt Λ)) := by fun_prop
  have hmem : c ∈ Set.Icc (p (Real.sqrt Λ)) (p (Real.sqrt (Λ / 3))) := by
    rw [hpr, hps]; exact ⟨hc₀, hc.le⟩
  obtain ⟨x, ⟨hxs, hxr⟩, hpx⟩ := intermediate_value_Icc' hs_lt_r.le hcont hmem
  refine ⟨x, ⟨lt_of_le_of_ne hxs ?_, hxr⟩, hpx⟩
  rintro rfl; linarith [hps, hpx]

/-- Smaller nonnegative root `\alpha_1 \in [0, \sqrt{\Lambda / 3})` of `\Lambda x - x^3 = c` when
`0 < \Lambda` and `0 ≤ c < 2 (\Lambda / 3)^{3/2}` (and `0` outside that parameter regime). -/
noncomputable def cubicAlpha1 (Λ c : ℝ) : ℝ :=
  if h : 0 < Λ ∧ 0 ≤ c ∧ c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2) then
    Classical.choose (exists_cubicAlpha1 h.1 h.2.1 h.2.2)
  else 0

/-- Larger positive root `\alpha_2 \in (\sqrt{\Lambda / 3}, \sqrt{\Lambda}]` of
`\Lambda x - x^3 = c` when `0 < \Lambda` and `0 ≤ c < 2 (\Lambda / 3)^{3/2}` (and `0` outside that
parameter regime). -/
noncomputable def cubicAlpha2 (Λ c : ℝ) : ℝ :=
  if h : 0 < Λ ∧ 0 ≤ c ∧ c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2) then
    Classical.choose (exists_cubicAlpha2 h.1 h.2.1 h.2.2)
  else 0

/-- Negative root `\alpha_3 := -(\alpha_1 + \alpha_2)` of `\Lambda x - x^3 = c`. -/
noncomputable def cubicAlpha3 (Λ c : ℝ) : ℝ := -(cubicAlpha1 Λ c + cubicAlpha2 Λ c)

theorem cubicAlpha3_def (Λ c : ℝ) :
    cubicAlpha3 Λ c = -(cubicAlpha1 Λ c + cubicAlpha2 Λ c) := by rfl

private theorem cubicAlpha1_spec {Λ c : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) :
    cubicAlpha1 Λ c ∈ Set.Ico (0 : ℝ) (Real.sqrt (Λ / 3)) ∧
      Λ * cubicAlpha1 Λ c - cubicAlpha1 Λ c ^ 3 = c := by
  have heq : cubicAlpha1 Λ c = Classical.choose (exists_cubicAlpha1 hΛ hc₀ hc) := by
    unfold cubicAlpha1; split_ifs with h
    · rfl
    · exact False.elim (h ⟨hΛ, hc₀, hc⟩)
  rw [heq]; exact Classical.choose_spec (exists_cubicAlpha1 hΛ hc₀ hc)

private theorem cubicAlpha2_spec {Λ c : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) :
    cubicAlpha2 Λ c ∈ Set.Ioc (Real.sqrt (Λ / 3)) (Real.sqrt Λ) ∧
      Λ * cubicAlpha2 Λ c - cubicAlpha2 Λ c ^ 3 = c := by
  have heq : cubicAlpha2 Λ c = Classical.choose (exists_cubicAlpha2 hΛ hc₀ hc) := by
    unfold cubicAlpha2; split_ifs with h
    · rfl
    · exact False.elim (h ⟨hΛ, hc₀, hc⟩)
  rw [heq]; exact Classical.choose_spec (exists_cubicAlpha2 hΛ hc₀ hc)

/-- Nonnegativity `0 ≤ cubicAlpha1 Λ c` in the admissible cubic regime. -/
theorem cubicAlpha1_nonneg {Λ c : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) : 0 ≤ cubicAlpha1 Λ c :=
  (cubicAlpha1_spec hΛ hc₀ hc).1.1

/-- Strict upper bound `cubicAlpha1 Λ c < \sqrt{\Lambda / 3}`. -/
theorem cubicAlpha1_lt_sqrt_div_three {Λ c : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) : cubicAlpha1 Λ c < Real.sqrt (Λ / 3) :=
  (cubicAlpha1_spec hΛ hc₀ hc).1.2

/-- Root equation `\Lambda \alpha_1 - \alpha_1^3 = c`. -/
theorem cubicAlpha1_eq {Λ c : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) : Λ * cubicAlpha1 Λ c - cubicAlpha1 Λ c ^ 3 = c :=
  (cubicAlpha1_spec hΛ hc₀ hc).2

/-- Uniqueness of `cubicAlpha1 Λ c` in `[0, \sqrt{\Lambda / 3})`. -/
theorem eq_cubicAlpha1_of_mem_Ico {Λ c x : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) (hx : x ∈ Set.Ico 0 (Real.sqrt (Λ / 3)))
    (heq : Λ * x - x ^ 3 = c) : x = cubicAlpha1 Λ c :=
  (strictMonoOn_cubicDepressed hΛ.le).injOn ⟨hx.1, hx.2.le⟩
    ⟨cubicAlpha1_nonneg hΛ hc₀ hc, (cubicAlpha1_lt_sqrt_div_three hΛ hc₀ hc).le⟩
    (by rw [heq, cubicAlpha1_eq hΛ hc₀ hc])

/-- `cubicAlpha1 Λ c` is strictly positive if and only if `c > 0`. -/
theorem cubicAlpha1_pos_iff {Λ c : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) : 0 < cubicAlpha1 Λ c ↔ 0 < c := by
  have hm := strictMonoOn_cubicDepressed hΛ.le
  have hiff := hm.lt_iff_lt ⟨le_rfl, Real.sqrt_nonneg _⟩
    ⟨cubicAlpha1_nonneg hΛ hc₀ hc, (cubicAlpha1_lt_sqrt_div_three hΛ hc₀ hc).le⟩
  simpa only [mul_zero, zero_pow (by norm_num : 3 ≠ 0), sub_zero,
    cubicAlpha1_eq hΛ hc₀ hc] using hiff.symm

/-- Comparison lemma: if `0 ≤ y ≤ \sqrt{\Lambda / 3}` and `c < \Lambda y - y^3`, then
`cubicAlpha1 Λ c < y`. -/
theorem cubicAlpha1_lt_of_lt_eval {Λ c y : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hy₀ : 0 ≤ y) (hy : y ≤ Real.sqrt (Λ / 3)) (hlt : c < Λ * y - y ^ 3) :
    cubicAlpha1 Λ c < y := by
  have hm := strictMonoOn_cubicDepressed hΛ.le
  have hys : Λ * y - y ^ 3 ≤ 2 * (Λ / 3) ^ ((3 : ℝ) / 2) := by
    rw [← cubicDepressed_at_sqrt_div_three hΛ.le]
    exact hm.monotoneOn ⟨hy₀, hy⟩ ⟨Real.sqrt_nonneg _, le_rfl⟩ hy
  have hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2) := hlt.trans_le hys
  exact (hm.lt_iff_lt ⟨cubicAlpha1_nonneg hΛ hc₀ hc, (cubicAlpha1_lt_sqrt_div_three hΛ hc₀ hc).le⟩
    ⟨hy₀, hy⟩).mp (by rwa [cubicAlpha1_eq hΛ hc₀ hc])

/-- Strict lower bound `\sqrt{\Lambda / 3} < cubicAlpha2 Λ c`. -/
theorem sqrt_div_three_lt_cubicAlpha2 {Λ c : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) : Real.sqrt (Λ / 3) < cubicAlpha2 Λ c :=
  (cubicAlpha2_spec hΛ hc₀ hc).1.1

/-- Upper bound `cubicAlpha2 Λ c ≤ \sqrt{\Lambda}`. -/
theorem cubicAlpha2_le_sqrt {Λ c : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) : cubicAlpha2 Λ c ≤ Real.sqrt Λ :=
  (cubicAlpha2_spec hΛ hc₀ hc).1.2

/-- Root equation `\Lambda \alpha_2 - \alpha_2^3 = c`. -/
theorem cubicAlpha2_eq {Λ c : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) : Λ * cubicAlpha2 Λ c - cubicAlpha2 Λ c ^ 3 = c :=
  (cubicAlpha2_spec hΛ hc₀ hc).2

/-- Strict upper bound `cubicAlpha2 Λ c < \sqrt{\Lambda}` when `c > 0`. -/
theorem cubicAlpha2_lt_sqrt {Λ c : ℝ} (hΛ : 0 < Λ) (hc_pos : 0 < c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) : cubicAlpha2 Λ c < Real.sqrt Λ := by
  refine lt_of_le_of_ne (cubicAlpha2_le_sqrt hΛ hc_pos.le hc) fun heq ↦ ?_
  have hroot := cubicAlpha2_eq hΛ hc_pos.le hc
  rw [heq, cubicDepressed_at_sqrt hΛ.le] at hroot
  linarith

/-- Uniqueness of `cubicAlpha2 Λ c` in `(\sqrt{\Lambda / 3}, \sqrt{\Lambda}]`. -/
theorem eq_cubicAlpha2_of_mem_Ioc {Λ c x : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2))
    (hx : x ∈ Set.Ioc (Real.sqrt (Λ / 3)) (Real.sqrt Λ)) (heq : Λ * x - x ^ 3 = c) :
    x = cubicAlpha2 Λ c :=
  (strictAntiOn_cubicDepressed hΛ.le).injOn hx.1.le (sqrt_div_three_lt_cubicAlpha2 hΛ hc₀ hc).le
    (by rw [heq, cubicAlpha2_eq hΛ hc₀ hc])

/-- Strict root separation `cubicAlpha1 Λ c < cubicAlpha2 Λ c`. -/
theorem cubicAlpha1_lt_cubicAlpha2 {Λ c : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) : cubicAlpha1 Λ c < cubicAlpha2 Λ c :=
  (cubicAlpha1_lt_sqrt_div_three hΛ hc₀ hc).trans (sqrt_div_three_lt_cubicAlpha2 hΛ hc₀ hc)

/-- Negativity `cubicAlpha3 Λ c < 0` in the admissible cubic regime. -/
theorem cubicAlpha3_neg {Λ c : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) : cubicAlpha3 Λ c < 0 := by
  rw [cubicAlpha3_def]
  have h1 := cubicAlpha1_nonneg hΛ hc₀ hc
  have h2 := (Real.sqrt_pos.mpr (by positivity)).trans (sqrt_div_three_lt_cubicAlpha2 hΛ hc₀ hc)
  linarith

private theorem cubicAlpha_quad_eq {Λ c : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) :
    cubicAlpha1 Λ c ^ 2 + cubicAlpha1 Λ c * cubicAlpha2 Λ c + cubicAlpha2 Λ c ^ 2 = Λ := by
  have h1 := cubicAlpha1_eq hΛ hc₀ hc
  have h2 := cubicAlpha2_eq hΛ hc₀ hc
  have hlt := cubicAlpha1_lt_cubicAlpha2 hΛ hc₀ hc
  have hdiff : (cubicAlpha2 Λ c - cubicAlpha1 Λ c) *
      (Λ - (cubicAlpha1 Λ c ^ 2 + cubicAlpha1 Λ c * cubicAlpha2 Λ c + cubicAlpha2 Λ c ^ 2)) =
      0 := by linear_combination h2 - h1
  rcases mul_eq_zero.mp hdiff with hzero | hquad <;> linarith

/-- Vieta factorization `x^3 - \Lambda x + c = (x - \alpha_3)(x - \alpha_1)(x - \alpha_2)`. -/
theorem cubic_vieta_factorization {Λ c : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) (x : ℝ) :
    x ^ 3 - Λ * x + c =
      (x - cubicAlpha3 Λ c) * (x - cubicAlpha1 Λ c) * (x - cubicAlpha2 Λ c) := by
  rw [cubicAlpha3_def]
  linear_combination (x - cubicAlpha1 Λ c) * cubicAlpha_quad_eq hΛ hc₀ hc -
    cubicAlpha1_eq hΛ hc₀ hc

/-- Root equation `\Lambda \alpha_3 - \alpha_3^3 = c`. -/
theorem cubicAlpha3_eq {Λ c : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) : Λ * cubicAlpha3 Λ c - cubicAlpha3 Λ c ^ 3 = c := by
  have hv := cubic_vieta_factorization hΛ hc₀ hc (cubicAlpha3 Λ c)
  rw [sub_self, zero_mul, zero_mul] at hv
  linarith

/-- Root-spread bound `((\alpha_2 - \alpha_3) / 2)^2 ≤ \Lambda`. -/
theorem cubicAlpha2_sub_cubicAlpha3_half_sq_le {Λ c : ℝ} (hΛ : 0 < Λ) (hc₀ : 0 ≤ c)
    (hc : c < 2 * (Λ / 3) ^ ((3 : ℝ) / 2)) :
    ((cubicAlpha2 Λ c - cubicAlpha3 Λ c) / 2) ^ 2 ≤ Λ := by
  rw [cubicAlpha3_def]
  nlinarith [sq_nonneg (cubicAlpha1 Λ c), cubicAlpha_quad_eq hΛ hc₀ hc]

end ThresholdsAndCubicRoots

end Papers.arxiv_2110_12366
