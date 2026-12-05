module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Płociniczak, "On a discrete
   composition of the fractional integral and Caputo derivative", arXiv:2107.10489,
   https://arxiv.org/abs/2107.10489, DOI: https://doi.org/10.1016/j.cnsns.2021.106234. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10489.MainIntegral

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Source Discrepancy Witnesses and Repaired Statements

Formal counterexamples and repaired statements for the compiled manuscript discrepancies in
`main.tex` (`arXiv:2107.10489`) other than the $K_0$ residual order
(treated in `Papers.arxiv_2107_10489.LeftHalfErratum`):

1. **Euler–Maclaurin regularity hypothesis** (`main.tex:82-89`, Eq. (9)):
   continuity on $[0, m]$ alone (even paired with almost-everywhere differentiability and
   $f' = 0 \in L^1$) does not yield the first-order Euler–Maclaurin formula, and the paper's
   kernel `emKernel (1 / 2) 2` is not differentiable at $x = 1$. Repaired by
   `Asymptotics.sum_Icc_one_eq_integral_first_order_of_continuousOn`.
2. **Non-monotonicity of the scaled kernel sequence** (`main.tex:154`):
   $m \mapsto m^2\,\mathrm{scaledEMKernel}_{1/2}(m, y)$ is strictly decreasing at $y = 1 / 2$ and
   strictly increasing from $m = 4$ to $m = 5$ at $y = 3 / 4$, refuting the appeal to the
   Lebesgue Monotone Convergence Theorem. The limit holds via
   `Papers.arxiv_2107_10489.DiscreteFractional.tendsto_mul_integral_emKernel`.
3. **Missing $(1 - \alpha)$ factor in $K_1$** (`main.tex:190, 196`):
   both expressions omit the factor $1 - \alpha$, whereas $K_1(\alpha, m)$ converges to
   $\alpha(1 - \alpha) \int_{1/2}^1 (1 - y)^{\alpha - 1} y^{-\alpha}\,dy$
   (`Papers.arxiv_2107_10489.DiscreteFractional.tendsto_half_scaledEMKernel_right`).
4. **Sign of the second remainder integral** (`main.tex:208`):
   the printed sign $-(1-\alpha) m \int \cdots$ vanishes identically at $\alpha = 1 / 2$, whereas
   at $\alpha = 1 / 2, m = 2$ the true integral is strictly positive; repaired with the
   $+(1-\alpha) m \int \cdots$ sign.

## Main declarations

* `Papers.arxiv_2107_10489.DiscreteFractional.eulerMaclaurin_continuousOn_counterexample`,
  `Papers.arxiv_2107_10489.DiscreteFractional.not_differentiableAt_emKernel_one`: counterexample
  and kernel endpoint non-differentiability for Eq. (9).
* `Papers.arxiv_2107_10489.DiscreteFractional.scaledEMKernel_sq_antitone_half_half`,
  `Papers.arxiv_2107_10489.DiscreteFractional.scaledEMKernel_sq_gt_at_three_quarters`:
  non-monotonicity of $m \mapsto m^2\,\mathrm{scaledEMKernel}_{1/2}(m, y)$.
* `Papers.arxiv_2107_10489.DiscreteFractional.rightHalfKernel`,
  `Papers.arxiv_2107_10489.DiscreteFractional.printedRightHalfApprox`,
  `Papers.arxiv_2107_10489.DiscreteFractional.not_tendsto_rightHalfKernel_without_one_sub`,
  `Papers.arxiv_2107_10489.DiscreteFractional.tendsto_printedRightHalfApprox`: refutation of the
  missing-$(1-\alpha)$ expressions in `main.tex:190, 196`.
* `Papers.arxiv_2107_10489.DiscreteFractional.printedEMDerivRemainder`,
  `Papers.arxiv_2107_10489.DiscreteFractional.printedEMDerivRemainder_half_eq_zero`,
  `Papers.arxiv_2107_10489.DiscreteFractional.mul_integral_emKernelDeriv_half_two_pos`,
  `Papers.arxiv_2107_10489.DiscreteFractional.printedEMDerivRemainder_ne_half_two`,
  `Papers.arxiv_2107_10489.DiscreteFractional.mul_integral_emKernelDeriv_mul_periodicBernoulli_eq`:
  refutation of the printed sign in `main.tex:208` and exact repaired decomposition.

## Source correspondence

* `main.tex` (`arXiv:2107.10489`):
  * Lines 82–89 (Eq. (9)): `eulerMaclaurin_continuousOn_counterexample`,
    `not_differentiableAt_emKernel_one`.
  * Line 154: `scaledEMKernel_sq_antitone_half_half`,
    `scaledEMKernel_sq_gt_at_three_quarters`.
  * Lines 190, 196: `not_tendsto_rightHalfKernel_without_one_sub`,
    `tendsto_printedRightHalfApprox`.
  * Line 208: `printedEMDerivRemainder_half_eq_zero`,
    `mul_integral_emKernelDeriv_half_two_pos`, `printedEMDerivRemainder_ne_half_two`,
    `mul_integral_emKernelDeriv_mul_periodicBernoulli_eq`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set Topology intervalIntegral

namespace Papers.arxiv_2107_10489.DiscreteFractional

/-! ### 1. Theorem 1 (Eq. (9)): Continuity Alone and Non-Differentiability -/

/-- **Counterexample to literal `main.tex:82-89`**: the Cantor–Lebesgue staircase
$f(x) = C(4(x - 1))$ is continuous on $[0, 2]$ and differentiable almost everywhere with
$f'(x) = 0$ a.e. (so $f' \in L^1([1, 2])$), yet fails the first-order Euler–Maclaurin formula
on $[1, 2]$. Repaired in `Asymptotics.sum_Icc_one_eq_integral_first_order_of_continuousOn`. -/
theorem eulerMaclaurin_continuousOn_counterexample :
    let f : ℝ → ℝ := fun x ↦ TauCeti.cantorFunction (4 * (x - 1))
    ContinuousOn f (Icc 0 2) ∧ (∀ᵐ x, HasDerivAt f 0 x) ∧
      ∑ k ∈ Finset.Icc (1 : ℕ) 2, f k ≠
        (∫ x in (1 : ℝ)..2, f x) + (f 1 + f 2) / 2 +
          ∫ x in (1 : ℝ)..2, deriv f x * periodicBernoulli 1 x :=
  Asymptotics.not_euler_maclaurin_of_continuousOn_ae_deriv

/-- At $\alpha = 1 / 2$ and $m = 2$, the paper's Euler–Maclaurin kernel `emKernel (1 / 2) 2`
is not differentiable at the left endpoint $x = 1$. -/
theorem not_differentiableAt_emKernel_one :
    ¬ DifferentiableAt ℝ (emKernel (1 / 2) 2) 1 := by
  intro hd
  have hslope := hd.hasDerivAt.tendsto_slope_zero_right
  have ht_pos : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n : ℝ) + 3) ^ 2)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨?_, Eventually.of_forall fun n ↦ mem_Ioi.mpr (by positivity)⟩
    have hinv : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 3) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hinv
  have hcomp := hslope.comp ht_pos
  have hbound : ∀ᶠ n : ℕ in atTop,
      ((1 : ℝ) / (2 * ((n : ℝ) + 3) ^ 2))⁻¹ •
          (emKernel (1 / 2) 2 (1 + 1 / (2 * ((n : ℝ) + 3) ^ 2)) - emKernel (1 / 2) 2 1) ≤
        3 - ((n : ℝ) + 3) / 4 := by
    refine Eventually.of_forall fun n ↦ ?_
    set t : ℝ := 1 / (2 * ((n : ℝ) + 3) ^ 2)
    have hn3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have ht_pos' : 0 < t := by positivity
    have ht_le : t ≤ 1 / 18 := by
      dsimp only [t]; rw [one_div_le (by positivity) (by norm_num)]; nlinarith
    have ht_half : t < 1 / 2 := by linarith
    have heval1 : emKernel (1 / 2) 2 1 = (1 - √(1 / 2)) * √(1 / 2) := by
      simp only [emKernel_def, Nat.cast_ofNat]
      norm_num
      simp only [← Real.sqrt_eq_rpow]
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
    have heval_t : emKernel (1 / 2) 2 (1 + t) =
        (√(1 - t / 2) - √((1 - t) / 2)) * (√((1 + t) / 2) - √(t / 2)) := by
      simp only [emKernel_def, Nat.cast_ofNat]
      have h1 : 1 - (1 + t) / 2 + 1 / 2 = 1 - t / 2 := by ring
      have h2 : 1 - (1 + t) / 2 = (1 - t) / 2 := by ring
      have h3 : (1 + t) / 2 - 1 / 2 = t / 2 := by ring
      rw [h1, h2, h3, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
      simp only [← Real.sqrt_eq_rpow]
    set a0 : ℝ := 1 - √(1 / 2)
    set at' : ℝ := √(1 - t / 2) - √((1 - t) / 2)
    have ha_ge : 1 / 4 ≤ at' := by
      have hsum_pos : 0 < √(1 - t / 2) + √((1 - t) / 2) := by
        have hpos1 : 0 < √(1 - t / 2) := Real.sqrt_pos.mpr (by linarith)
        linarith [Real.sqrt_nonneg ((1 - t) / 2)]
      have hsum_le : √(1 - t / 2) + √((1 - t) / 2) ≤ 2 := by
        have h1 : √(1 - t / 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
        have h2 : √((1 - t) / 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
        linarith
      have hdiff_sq : (√(1 - t / 2) - √((1 - t) / 2)) * (√(1 - t / 2) + √((1 - t) / 2)) =
          1 / 2 := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
      rw [show at' = (1 / 2) / (√(1 - t / 2) + √((1 - t) / 2)) from
        eq_div_of_mul_eq hsum_pos.ne' hdiff_sq, le_div_iff₀ hsum_pos]
      linarith
    have ha_diff : at' - a0 ≤ 2 * t := by
      have h1 : √(1 - t / 2) - 1 ≤ 0 := by
        linarith [Real.sqrt_le_one.mpr (by linarith : 1 - t / 2 ≤ 1)]
      have hsum_ge : (1 / 2 : ℝ) ≤ √(1 / 2) + √((1 - t) / 2) := by
        have hhalf : (1 / 2 : ℝ) ≤ √(1 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
        linarith [Real.sqrt_nonneg ((1 - t) / 2)]
      have hdiff_sq : (√(1 / 2) - √((1 - t) / 2)) * (√(1 / 2) + √((1 - t) / 2)) = t / 2 := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]; ring
      have h2 : √(1 / 2) - √((1 - t) / 2) ≤ t := by
        have hsum_pos : 0 < √(1 / 2) + √((1 - t) / 2) := by linarith
        rw [eq_div_of_mul_eq hsum_pos.ne' hdiff_sq, div_le_iff₀ hsum_pos]; nlinarith
      dsimp only [at', a0]; linarith
    have hb_diff : √((1 + t) / 2) - √(1 / 2) ≤ t := by
      have hsum_ge : (1 / 2 : ℝ) ≤ √((1 + t) / 2) + √(1 / 2) := by
        have hhalf : (1 / 2 : ℝ) ≤ √(1 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
        linarith [Real.sqrt_nonneg ((1 + t) / 2)]
      have hdiff_sq : (√((1 + t) / 2) - √(1 / 2)) * (√((1 + t) / 2) + √(1 / 2)) = t / 2 := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num)]; ring
      have hsum_pos : 0 < √((1 + t) / 2) + √(1 / 2) := by linarith
      rw [eq_div_of_mul_eq hsum_pos.ne' hdiff_sq, div_le_iff₀ hsum_pos]; nlinarith
    have ha0_nn : 0 ≤ a0 := by
      dsimp only [a0]; linarith [Real.sqrt_le_one.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    have hsqrt_t : t⁻¹ * √(t / 2) = (n : ℝ) + 3 := by
      have h2t : t / 2 = (1 / (2 * ((n : ℝ) + 3))) ^ 2 := by
        dsimp only [t]; rw [div_pow, one_pow]; field_simp
      rw [h2t, Real.sqrt_sq (by positivity)]
      dsimp only [t]; field_simp
    have hsplit : emKernel (1 / 2) 2 (1 + t) - emKernel (1 / 2) 2 1 =
        (at' - a0) * √((1 + t) / 2) + a0 * (√((1 + t) / 2) - √(1 / 2)) - at' * √(t / 2) := by
      rw [heval_t, heval1]; dsimp only [at', a0]; ring
    have h1_le : (at' - a0) * √((1 + t) / 2) ≤ 2 * t := by
      have hsq1 : √((1 + t) / 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have hsq0 : 0 ≤ √((1 + t) / 2) := Real.sqrt_nonneg _
      nlinarith
    have h2_le : a0 * (√((1 + t) / 2) - √(1 / 2)) ≤ t := by
      have ha0_le : a0 ≤ 1 := by dsimp only [a0]; linarith [Real.sqrt_nonneg (1 / 2 : ℝ)]
      have hbd_pos : 0 ≤ √((1 + t) / 2) - √(1 / 2) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
      nlinarith
    have hnum_le : emKernel (1 / 2) 2 (1 + t) - emKernel (1 / 2) 2 1 ≤
        3 * t - (1 / 4) * √(t / 2) := by
      have h3 : (1 / 4 : ℝ) * √(t / 2) ≤ at' * √(t / 2) :=
        mul_le_mul_of_nonneg_right ha_ge (Real.sqrt_nonneg _)
      linarith
    rw [smul_eq_mul]
    calc
      t⁻¹ * (emKernel (1 / 2) 2 (1 + t) - emKernel (1 / 2) 2 1)
        ≤ t⁻¹ * (3 * t - (1 / 4) * √(t / 2)) :=
          mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr ht_pos'.le)
      _ = 3 * (t⁻¹ * t) - (1 / 4) * (t⁻¹ * √(t / 2)) := by ring
      _ = 3 - ((n : ℝ) + 3) / 4 := by rw [inv_mul_cancel₀ ht_pos'.ne', hsqrt_t]; ring
  have hlim_neg : Tendsto (fun n : ℕ ↦ (3 : ℝ) - ((n : ℝ) + 3) / 4) atTop atBot := by
    have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3) / 4) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
    simpa only [sub_eq_add_neg, Function.comp_def] using
      tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hdiv)
  have hcomp_bot : Tendsto (fun n : ℕ ↦
      ((1 : ℝ) / (2 * ((n : ℝ) + 3) ^ 2))⁻¹ •
        (emKernel (1 / 2) 2 (1 + 1 / (2 * ((n : ℝ) + 3) ^ 2)) - emKernel (1 / 2) 2 1))
      atTop atBot :=
    tendsto_atBot_mono' atTop hbound hlim_neg
  exact not_tendsto_nhds_of_tendsto_atBot hcomp_bot _ hcomp

/-! ### 2. Non-Monotonicity of $m^2\,\mathrm{scaledEMKernel}_{1/2}(m, y)$ (`main.tex:154`) -/

private lemma scaledEMKernel_half_eq_inv {m : ℕ} (hm : 2 ≤ m) {y : ℝ}
    (hy0 : 1 / (m : ℝ) ≤ y) (hy1 : y ≤ 1 - 1 / (m : ℝ)) :
    (m : ℝ) ^ 2 * scaledEMKernel (1 / 2) m y =
      ((√(1 - y + 1 / (m : ℝ)) + √(1 - y)) * (√y + √(y - 1 / (m : ℝ))))⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsumA : 0 < √(1 - y + 1 / (m : ℝ)) + √(1 - y) := by
    have hp : 0 < √(1 - y + 1 / (m : ℝ)) := Real.sqrt_pos.mpr (by linarith [div_pos one_pos hm_pos])
    linarith [Real.sqrt_nonneg (1 - y)]
  have hsumB : 0 < √y + √(y - 1 / (m : ℝ)) := by
    have hp : 0 < √y := Real.sqrt_pos.mpr (by linarith [div_pos one_pos hm_pos])
    linarith [Real.sqrt_nonneg (y - 1 / (m : ℝ))]
  have hA : (√(1 - y + 1 / (m : ℝ)) - √(1 - y)) * (√(1 - y + 1 / (m : ℝ)) + √(1 - y)) =
      1 / (m : ℝ) := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by linarith [div_pos one_pos hm_pos]),
      Real.sq_sqrt (by linarith [div_pos one_pos hm_pos])]
    ring
  have hB : (√y - √(y - 1 / (m : ℝ))) * (√y + √(y - 1 / (m : ℝ))) = 1 / (m : ℝ) := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by linarith [div_pos one_pos hm_pos]),
      Real.sq_sqrt (by linarith)]
    ring
  rw [scaledEMKernel_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
  simp only [← Real.sqrt_eq_rpow]
  rw [eq_div_of_mul_eq hsumA.ne' hA, eq_div_of_mul_eq hsumB.ne' hB]
  field_simp [hm_pos.ne', hsumA.ne', hsumB.ne']

/-- **Refutation of monotonicity (`main.tex:154`, decreasing direction)**: at $\alpha = 1 / 2$
and $y = 1 / 2$, the sequence $m \mapsto m^2\,\mathrm{scaledEMKernel}_{1/2}(m, 1/2)$ is strictly
decreasing for $m \ge 2$ (and in particular at $m = 4$ vs $m = 5$). -/
theorem scaledEMKernel_sq_antitone_half_half {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm : m₁ < m₂) :
    (m₂ : ℝ) ^ 2 * scaledEMKernel (1 / 2) m₂ (1 / 2) <
      (m₁ : ℝ) ^ 2 * scaledEMKernel (1 / 2) m₁ (1 / 2) := by
  have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
  have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (by omega : 0 < m₂)
  have hm12 : (m₁ : ℝ) < (m₂ : ℝ) := by exact_mod_cast hm
  set h₁ : ℝ := 1 / (m₁ : ℝ)
  set h₂ : ℝ := 1 / (m₂ : ℝ)
  have hh_lt : h₂ < h₁ := one_div_lt_one_div_of_lt hm1_pos hm12
  have hh1_le : h₁ ≤ 1 / 2 := by
    have hm1_2 : (2 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
    dsimp only [h₁]; rw [div_le_div_iff₀ hm1_pos two_pos]; linarith
  have hh2_pos : 0 < h₂ := div_pos one_pos hm2_pos
  have hh2_lt : h₂ < 1 / 2 := lt_of_lt_of_le hh_lt hh1_le
  rw [scaledEMKernel_half_eq_inv hm₁ (by linarith) (by linarith),
    scaledEMKernel_half_eq_inv (by omega) (by linarith) (by linarith)]
  have hexp (h : ℝ) (hh0 : 0 ≤ h) (hh12 : h ≤ 1 / 2) :
      (√(1 - 1 / 2 + h) + √(1 - 1 / 2)) * (√(1 / 2) + √(1 / 2 - h)) =
        1 / 2 + √(1 / 2) * (√(1 / 2 + h) + √(1 / 2 - h)) + √(1 / 4 - h ^ 2) := by
    rw [show (1 : ℝ) - 1 / 2 + h = 1 / 2 + h by ring, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
    have hsq : √(1 / 2 + h) * √(1 / 2 - h) = √(1 / 4 - h ^ 2) := by
      rw [← Real.sqrt_mul (by linarith), show (1 / 2 + h) * (1 / 2 - h) = 1 / 4 - h ^ 2 by ring]
    have h2 : √(1 / 2) * √(1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
    linarith [hsq, h2]
  rw [hexp h₁ (by positivity) hh1_le, hexp h₂ hh2_pos.le hh2_lt.le]
  have hprod_lt : √(1 / 4 - h₁ ^ 2) < √(1 / 4 - h₂ ^ 2) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hsum_lt : √(1 / 2 + h₁) + √(1 / 2 - h₁) < √(1 / 2 + h₂) + √(1 / 2 - h₂) := by
    have hnn1 : 0 ≤ √(1 / 2 + h₁) + √(1 / 2 - h₁) := by positivity
    have hnn2 : 0 ≤ √(1 / 2 + h₂) + √(1 / 2 - h₂) := by positivity
    have ha (h : ℝ) (hh0 : 0 ≤ h) (hh12 : h ≤ 1 / 2) :
        (√(1 / 2 + h) + √(1 / 2 - h)) ^ 2 = 1 + 2 * √(1 / 4 - h ^ 2) := by
      rw [add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      have hmul : √(1 / 2 + h) * √(1 / 2 - h) = √(1 / 4 - h ^ 2) := by
        rw [← Real.sqrt_mul (by linarith)]; ring_nf
      linarith
    have hsq_lt : (√(1 / 2 + h₁) + √(1 / 2 - h₁)) ^ 2 <
        (√(1 / 2 + h₂) + √(1 / 2 - h₂)) ^ 2 := by
      rw [ha h₁ (by positivity) hh1_le, ha h₂ hh2_pos.le hh2_lt.le]; linarith
    nlinarith
  have hsqrt2 : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < 1 / 2 + √(1 / 2) * (√(1 / 2 + h₁) + √(1 / 2 - h₁)) + √(1 / 4 - h₁ ^ 2) := by
    positivity
  have hden_lt : 1 / 2 + √(1 / 2) * (√(1 / 2 + h₁) + √(1 / 2 - h₁)) + √(1 / 4 - h₁ ^ 2) <
      1 / 2 + √(1 / 2) * (√(1 / 2 + h₂) + √(1 / 2 - h₂)) + √(1 / 4 - h₂ ^ 2) := by
    nlinarith
  exact inv_strictAnti₀ hden_pos hden_lt

/-- **Refutation of monotonicity (`main.tex:154`, increasing direction)**: at $\alpha = 1 / 2$
and $y = 3 / 4$, we have
$4^2\,\mathrm{scaledEMKernel}_{1/2}(4, 3/4) < 5^2\,\mathrm{scaledEMKernel}_{1/2}(5, 3/4)$.
Together with `scaledEMKernel_sq_antitone_half_half`, this shows that the scaled kernel is neither
monotone increasing nor monotone decreasing in $m$, even on $m \ge 4$ and interior points. -/
theorem scaledEMKernel_sq_gt_at_three_quarters :
    (4 : ℝ) ^ 2 * scaledEMKernel (1 / 2) 4 (3 / 4) <
      (5 : ℝ) ^ 2 * scaledEMKernel (1 / 2) 5 (3 / 4) := by
  have h4 := scaledEMKernel_half_eq_inv (m := 4) (y := 3 / 4) (by omega) (by norm_num) (by norm_num)
  have h5 := scaledEMKernel_half_eq_inv (m := 5) (y := 3 / 4) (by omega) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at h4 h5
  rw [h4, h5]
  have ha1 : (0.707 : ℝ) < √(1 / 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have ha2 : (0.866 : ℝ) < √(3 / 4) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hb1 : √(9 / 20 : ℝ) < 0.671 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hb2 : √(3 / 4 : ℝ) < 0.867 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hb3 : √(11 / 20 : ℝ) < 0.742 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h14 : √(1 / 4 : ℝ) = 0.5 := by
    rw [show (1 / 4 : ℝ) = 0.5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hden5_pos : 0 < (√(9 / 20 : ℝ) + 0.5) * (√(3 / 4 : ℝ) + √(11 / 20 : ℝ)) := by positivity
  have hden5_lt : (√(9 / 20 : ℝ) + 0.5) * (√(3 / 4 : ℝ) + √(11 / 20 : ℝ)) < 1.8842 := by
    nlinarith [Real.sqrt_nonneg (9 / 20 : ℝ), Real.sqrt_nonneg (3 / 4 : ℝ),
      Real.sqrt_nonneg (11 / 20 : ℝ)]
  have hden4_gt : (1.8986 : ℝ) < (√(1 / 2 : ℝ) + √(1 / 4 : ℝ)) * (√(3 / 4 : ℝ) + √(1 / 2 : ℝ)) := by
    rw [h14]; nlinarith
  rw [show 1 - (3 / 4 : ℝ) + 1 / 5 = 9 / 20 by norm_num,
    show (3 / 4 : ℝ) - 1 / 5 = 11 / 20 by norm_num,
    show 1 - (3 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
    show (3 / 4 : ℝ) - 1 / 4 = 1 / 2 by norm_num,
    show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num]
  rw [← h14] at hden5_pos hden5_lt
  exact inv_strictAnti₀ hden5_pos (by linarith)

/-! ### 3. Missing $(1 - \alpha)$ Factor in $K_1$ (`main.tex:190, 196`) -/

/-- Right half-integral
$K_1(\alpha, m) := m^2 \int_{1/2}^1 \mathrm{scaledEMKernel}_\alpha(m, y)\,dy$
(`main.tex:161`). -/
noncomputable def rightHalfKernel (α : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) ^ 2 * ∫ y in (1 / 2 : ℝ)..1, scaledEMKernel α m y

/-- Definitional unfolding of `DiscreteFractional.rightHalfKernel`. -/
lemma rightHalfKernel_def (α : ℝ) (m : ℕ) :
    rightHalfKernel α m = (m : ℝ) ^ 2 * ∫ y in (1 / 2 : ℝ)..1, scaledEMKernel α m y := rfl

/-- Printed expression from `main.tex:190` without the factor $(1 - \alpha)$. -/
noncomputable def printedRightHalfApprox (α : ℝ) (m : ℕ) : ℝ :=
  α * (m : ℝ) * ∫ z in (0 : ℝ)..(1 / (m : ℝ)),
    ∫ y in (1 / 2 : ℝ)..1, (1 + z - y) ^ (α - 1) * y ^ (-α)

/-- Definitional unfolding of `DiscreteFractional.printedRightHalfApprox`. -/
lemma printedRightHalfApprox_def (α : ℝ) (m : ℕ) :
    printedRightHalfApprox α m =
      α * (m : ℝ) * ∫ z in (0 : ℝ)..(1 / (m : ℝ)),
        ∫ y in (1 / 2 : ℝ)..1, (1 + z - y) ^ (α - 1) * y ^ (-α) := rfl

private lemma integral_beta_right_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hpow : IntervalIntegrable (fun y : ℝ ↦ (1 - y) ^ (α - 1)) volume (1 / 2) 1 := by
    have hs := (h0.comp_sub_left 1).symm
    simpa only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] using hs
  have hcy : ContinuousOn (fun y : ℝ ↦ y ^ (-α)) (uIcc (1 / 2 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num)]
    exact ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.1])
  have hint : IntervalIntegrable (fun y : ℝ ↦ (1 - y) ^ (α - 1) * y ^ (-α))
      volume (1 / 2) 1 := hpow.mul_continuousOn hcy
  have hmono : ∫ _ in (1 / 2 : ℝ)..(3 / 4 : ℝ), (1 / 2 : ℝ) ^ (α - 1) * (1 : ℝ) ^ (-α) ≤
      ∫ y in (1 / 2 : ℝ)..(3 / 4 : ℝ), (1 - y) ^ (α - 1) * y ^ (-α) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_const (μ := volume))
      (hint.mono_set (by
        rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4), uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc_right (by norm_num))) fun y hy ↦ ?_
    have h1y_pos : 0 < 1 - y := by linarith [hy.2]
    have h1 : (1 / 2 : ℝ) ^ (α - 1) ≤ (1 - y) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos h1y_pos (by linarith [hy.1]) (by linarith)
    have h2 : (1 : ℝ) ^ (-α) ≤ y ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hy.1]) (by linarith [hy.2]) (by linarith)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hsplit : ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α) =
      (∫ y in (1 / 2 : ℝ)..(3 / 4 : ℝ), (1 - y) ^ (α - 1) * y ^ (-α)) +
        ∫ y in (3 / 4 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by
        rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4), uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc_right (by norm_num)))
      (hint.mono_set (by
        rw [uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1), uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc_left (by norm_num)))).symm
  have htail_nn : 0 ≤ ∫ y in (3 / 4 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α) := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun y hy ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [hy.2]) _) (Real.rpow_nonneg (by linarith [hy.1]) _)
  have hconst_pos :
      0 < ∫ _ in (1 / 2 : ℝ)..(3 / 4 : ℝ), (1 / 2 : ℝ) ^ (α - 1) * (1 : ℝ) ^ (-α) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; positivity
  linarith

/-- **Refutation of `main.tex:196`**: for every $\alpha \in (0, 1)$, $K_1(\alpha, m)$ does not
converge to $\alpha \int_{1/2}^1 (1 - y)^{\alpha - 1} y^{-\alpha}\,dy$ (the formula omits the
factor $1 - \alpha$). The true limit is
$\alpha(1-\alpha)\int_{1/2}^1 (1-y)^{\alpha-1}y^{-\alpha}\,dy$
(`tendsto_half_scaledEMKernel_right`). -/
theorem not_tendsto_rightHalfKernel_without_one_sub {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ Tendsto (rightHalfKernel α) atTop
        (𝓝 (α * ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α))) := by
  intro hwrong
  have htrue := tendsto_half_scaledEMKernel_right hα0 hα1
  have heq := tendsto_nhds_unique htrue hwrong
  have hI_pos := integral_beta_right_pos hα0 hα1
  have hdiff : α * (1 - α) = α := by nlinarith [heq, hI_pos]
  nlinarith

private lemma printedRightHalfApprox_integrable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℝ} (hz : 0 ≤ z) :
    IntervalIntegrable (fun y ↦ (1 + z - y) ^ (α - 1) * y ^ (-α)) volume (1 / 2) 1 := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hpow : IntervalIntegrable (fun y : ℝ ↦ (1 - y) ^ (α - 1)) volume (1 / 2) 1 := by
      have hs := (h0.comp_sub_left 1).symm
      simpa only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] using hs
    have hcy : ContinuousOn (fun y : ℝ ↦ y ^ (-α)) (uIcc (1 / 2 : ℝ) 1) := by
      rw [uIcc_of_le (by norm_num)]
      exact ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.1])
    simpa only [add_zero] using hpow.mul_continuousOn hcy
  · refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    exact (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦
        Or.inl (by linarith [hy.2, hz_pos])).mul
      (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.1]))

private lemma printedRightHalfApprox_kernel_err {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 2)) :
    |(∫ y in (1 / 2 : ℝ)..1, (1 + z - y) ^ (α - 1) * y ^ (-α)) -
        ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α)| ≤
      (1 / 2 : ℝ) ^ (-α) * z ^ α / α := by
  let I : ℝ := ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α)
  let φz : ℝ := ∫ y in (1 / 2 : ℝ)..1, (1 + z - y) ^ (α - 1) * y ^ (-α)
  have hi_0 : IntervalIntegrable (fun y : ℝ ↦ (1 - y) ^ (α - 1) * y ^ (-α)) volume (1 / 2) 1 := by
    simpa only [add_zero] using printedRightHalfApprox_integrable hα0 hα1 le_rfl
  have hi_z : IntervalIntegrable (fun y : ℝ ↦ (1 + z - y) ^ (α - 1) * y ^ (-α)) volume (1 / 2) 1 :=
    printedRightHalfApprox_integrable hα0 hα1 hz.1
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hpow : IntervalIntegrable (fun y : ℝ ↦ (1 - y) ^ (α - 1)) volume (1 / 2) 1 := by
    have hs := (h0.comp_sub_left 1).symm
    simpa only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] using hs
  have hdiff_sub : I - φz = ∫ y in (1 / 2 : ℝ)..1,
      ((1 - y) ^ (α - 1) - (1 + z - y) ^ (α - 1)) * y ^ (-α) := by
    rw [show I = ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α) from rfl,
      show φz = ∫ y in (1 / 2 : ℝ)..1, (1 + z - y) ^ (α - 1) * y ^ (-α) from rfl,
      ← intervalIntegral.integral_sub hi_0 hi_z]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  have hg_nonneg : ∀ y ∈ Ioo (1 / 2 : ℝ) 1,
      0 ≤ ((1 - y) ^ (α - 1) - (1 + z - y) ^ (α - 1)) * y ^ (-α) := fun y hy ↦
    mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hy.2)
      (by linarith [hz.1]) (by linarith))) (Real.rpow_nonneg (by linarith [hy.1]) _)
  have hnn_int : 0 ≤ I - φz := by
    rw [hdiff_sub, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo hg_nonneg
  have hle_dom : I - φz ≤ (1 / 2 : ℝ) ^ (-α) * z ^ α / α := by
    rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
    · have hφ0 : φz = I := by dsimp only [φz, I]; simp only [add_zero]
      simp [hφ0, Real.zero_rpow hα0.ne']
    · have hc_add : ContinuousOn (fun y : ℝ ↦ (1 + z - y) ^ (α - 1)) (Icc (1 / 2 : ℝ) 1) :=
        ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.2, hz_pos])
      have hi_g : IntervalIntegrable (fun y : ℝ ↦ (1 - y) ^ (α - 1) - (1 + z - y) ^ (α - 1))
          volume (1 / 2) 1 := hpow.sub (hc_add.intervalIntegrable_of_Icc (by norm_num))
      have hmono : I - φz ≤ (1 / 2 : ℝ) ^ (-α) *
          ∫ y in (1 / 2 : ℝ)..1, ((1 - y) ^ (α - 1) - (1 + z - y) ^ (α - 1)) := by
        rw [hdiff_sub, ← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num),
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun y hy ↦ ?_
        · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
            ((hi_0.sub hi_z).congr (fun x _ ↦ by ring))
        · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
            (hi_g.const_mul _)
        · have hy_pow : y ^ (-α) ≤ (1 / 2 : ℝ) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hy.1.le (by linarith)
          have hdiff_nn : 0 ≤ (1 - y) ^ (α - 1) - (1 + z - y) ^ (α - 1) :=
            sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hy.2)
              (by linarith [hz.1]) (by linarith))
          exact (mul_le_mul_of_nonneg_left hy_pow hdiff_nn).trans_eq (mul_comm _ _)
      have hg_val : ∫ y in (1 / 2 : ℝ)..1, ((1 - y) ^ (α - 1) - (1 + z - y) ^ (α - 1)) ≤
          z ^ α / α := by
        have hs1 : ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) =
            ∫ u in (0 : ℝ)..(1 / 2 : ℝ), u ^ (α - 1) := by
          have hc := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (α - 1)) 1
            (a := 1 / 2) (b := 1)
          rw [sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at hc; exact hc
        have hs2 : ∫ y in (1 / 2 : ℝ)..1, (1 + z - y) ^ (α - 1) =
            ∫ u in z..(1 / 2 + z), u ^ (α - 1) := by
          have hc := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (α - 1))
            (1 + z) (a := 1 / 2) (b := 1)
          rw [show 1 + z - 1 = z by ring, show 1 + z - 1 / 2 = 1 / 2 + z by ring] at hc
          exact hc
        have hi0z : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 z :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have hiz12 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume z (1 / 2) :=
          (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2) (by linarith)).mono_set
            (by
              rw [uIcc_of_le hz.2, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              exact Icc_subset_Icc_left hz.1)
        have hi12top : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume (1 / 2) (1 / 2 + z) :=
          (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦
            Or.inl (by linarith [hu.1])).intervalIntegrable_of_Icc (by linarith [hz.1])
        have hspA : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), u ^ (α - 1) =
            (∫ u in (0 : ℝ)..z, u ^ (α - 1)) + ∫ u in z..(1 / 2 : ℝ), u ^ (α - 1) :=
          (intervalIntegral.integral_add_adjacent_intervals hi0z hiz12).symm
        have hspB : ∫ u in z..(1 / 2 + z), u ^ (α - 1) =
            (∫ u in z..(1 / 2 : ℝ), u ^ (α - 1)) + ∫ u in (1 / 2 : ℝ)..(1 / 2 + z), u ^ (α - 1) :=
          (intervalIntegral.integral_add_adjacent_intervals hiz12 hi12top).symm
        have htop_nn : 0 ≤ ∫ u in (1 / 2 : ℝ)..(1 / 2 + z), u ^ (α - 1) :=
          intervalIntegral.integral_nonneg (by linarith [hz.1])
            fun u hu ↦ Real.rpow_nonneg (by linarith [hu.1]) _
        have hhead : ∫ u in (0 : ℝ)..z, u ^ (α - 1) = z ^ α / α := by
          rw [integral_rpow (Or.inl (by linarith : -1 < α - 1)), show α - 1 + 1 = α by ring,
            Real.zero_rpow hα0.ne', sub_zero]
        rw [intervalIntegral.integral_sub hpow (hc_add.intervalIntegrable_of_Icc (by norm_num)),
          hs1, hs2, hspA, hspB]
        linarith
      calc
        I - φz ≤ (1 / 2 : ℝ) ^ (-α) *
            ∫ y in (1 / 2 : ℝ)..1, ((1 - y) ^ (α - 1) - (1 + z - y) ^ (α - 1)) := hmono
        _ ≤ (1 / 2 : ℝ) ^ (-α) * (z ^ α / α) := by gcongr
        _ = (1 / 2 : ℝ) ^ (-α) * z ^ α / α := by ring
  change |φz - I| ≤ _
  rw [abs_sub_comm, abs_of_nonneg hnn_int]
  exact hle_dom

/-- **Refutation of `main.tex:190`**: the printed integral expression without $(1 - \alpha)$
converges to $\alpha \int_{1/2}^1 (1 - y)^{\alpha - 1} y^{-\alpha}\,dy$ rather than
$\lim_{m \to \infty} K_1(m)$ for every $\alpha \in (0, 1)$. -/
theorem tendsto_printedRightHalfApprox {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (printedRightHalfApprox α) atTop
      (𝓝 (α * ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α))) := by
  let I : ℝ := ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α)
  let φ : ℝ → ℝ := fun z ↦ ∫ y in (1 / 2 : ℝ)..1, (1 + z - y) ^ (α - 1) * y ^ (-α)
  have hφ_err : ∀ z ∈ Icc (0 : ℝ) (1 / 2), |φ z - I| ≤ (1 / 2 : ℝ) ^ (-α) * z ^ α / α :=
    fun _ hz ↦ printedRightHalfApprox_kernel_err hα0 hα1 hz
  have hi_z_fun : ∀ z : ℝ, 0 ≤ z →
      IntervalIntegrable (fun y ↦ (1 + z - y) ^ (α - 1) * y ^ (-α)) volume (1 / 2) 1 :=
    fun _ hz ↦ printedRightHalfApprox_integrable hα0 hα1 hz
  have hφ_anti : AntitoneOn φ (Icc (0 : ℝ) (1 / 2)) := by
    intro z₁ hz₁ z₂ hz₂ hz12
    dsimp only [φ]
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp (hi_z_fun z₂ hz₂.1))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp (hi_z_fun z₁ hz₁.1))
      measurableSet_Ioo fun y hy ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [hy.1]) _)
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hy.2, hz₁.1]) (by linarith) (by linarith)
  have hdiff_lim : ∀ᶠ m : ℕ in atTop,
      |printedRightHalfApprox α m - α * I| ≤ (1 / 2 : ℝ) ^ (-α) * (m : ℝ) ^ (-α) := by
    rw [eventually_atTop]
    refine ⟨2, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1m_le : 1 / (m : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
    have hi_φ : IntervalIntegrable φ volume 0 (1 / (m : ℝ)) :=
      (hφ_anti.mono (by
        rw [uIcc_of_le h1m_pos.le]; exact Icc_subset_Icc_right h1m_le)).intervalIntegrable
    have hconst_I : α * I = α * (m : ℝ) * ∫ _ in (0 : ℝ)..(1 / (m : ℝ)), I := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      field_simp [hm_pos.ne']
    have heq_sub : printedRightHalfApprox α m - α * I =
        α * (m : ℝ) * ∫ z in (0 : ℝ)..(1 / (m : ℝ)), (φ z - I) := by
      rw [printedRightHalfApprox_def, hconst_I, ← mul_sub,
        ← intervalIntegral.integral_sub hi_φ (intervalIntegrable_const (μ := volume))]
    have hdom_bd : ∫ z in (0 : ℝ)..(1 / (m : ℝ)), |φ z - I| ≤
        ∫ _ in (0 : ℝ)..(1 / (m : ℝ)), ((1 / 2 : ℝ) ^ (-α) * (m : ℝ) ^ (-α) / α) := by
      refine intervalIntegral.integral_mono_on h1m_pos.le
        (hi_φ.sub (intervalIntegrable_const (μ := volume))).abs
        (intervalIntegrable_const (μ := volume)) fun z hz ↦ ?_
      have herr := hφ_err z ⟨hz.1, hz.2.trans h1m_le⟩
      have hzpow : z ^ α ≤ (1 / (m : ℝ)) ^ α := Real.rpow_le_rpow hz.1 hz.2 hα0.le
      have h1mpow : (1 / (m : ℝ)) ^ α = (m : ℝ) ^ (-α) := by
        rw [one_div, Real.inv_rpow hm_pos.le, ← Real.rpow_neg hm_pos.le]
      have hc_nn : 0 ≤ (1 / 2 : ℝ) ^ (-α) := by positivity
      calc
        |φ z - I| ≤ (1 / 2 : ℝ) ^ (-α) * z ^ α / α := herr
        _ ≤ (1 / 2 : ℝ) ^ (-α) * (1 / (m : ℝ)) ^ α / α := by gcongr
        _ = (1 / 2 : ℝ) ^ (-α) * (m : ℝ) ^ (-α) / α := by rw [h1mpow]
    have hconst_val : ∫ _ in (0 : ℝ)..(1 / (m : ℝ)), ((1 / 2 : ℝ) ^ (-α) * (m : ℝ) ^ (-α) / α) =
        (1 / 2 : ℝ) ^ (-α) * (m : ℝ) ^ (-α) / (α * (m : ℝ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    rw [heq_sub, abs_mul, abs_of_pos (mul_pos hα0 hm_pos)]
    calc
      α * (m : ℝ) * |∫ z in (0 : ℝ)..(1 / (m : ℝ)), (φ z - I)|
        ≤ α * (m : ℝ) * ∫ z in (0 : ℝ)..(1 / (m : ℝ)), |φ z - I| :=
          mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs h1m_pos.le)
            (mul_pos hα0 hm_pos).le
      _ ≤ α * (m : ℝ) * ((1 / 2 : ℝ) ^ (-α) * (m : ℝ) ^ (-α) / (α * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (hdom_bd.trans_eq hconst_val) (mul_pos hα0 hm_pos).le
      _ = (1 / 2 : ℝ) ^ (-α) * (m : ℝ) ^ (-α) := by field_simp [hα0.ne', hm_pos.ne']
  have hlim0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (-α) * (m : ℝ) ^ (-α)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop).const_mul ((1 / 2 : ℝ) ^ (-α))
  rw [Metric.tendsto_atTop] at hlim0 ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hlim0 ε hε
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hdiff_lim
  refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
  rw [Real.dist_eq]
  have hb := hN₂ m (le_trans (le_max_right N₁ N₂) hm)
  have hN := hN₁ m (le_trans (le_max_left N₁ N₂) hm)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans (abs_nonneg _) hb)] at hN
  exact hb.trans_lt hN

/-! ### 4. Remainder Derivative Sign (`main.tex:208`) -/

/-- Printed expression for $m \int_1^m f'(x) P_1(x)\,dx$ from `main.tex:207-208` with the
erroneous $-(1 - \alpha) m \int \cdots$ sign on the second term. -/
noncomputable def printedEMDerivRemainder (α : ℝ) (m : ℕ) : ℝ :=
  -(α * (m : ℝ)) * (∫ y in (1 / (m : ℝ))..1,
      ((1 - y + 1 / (m : ℝ)) ^ (α - 1) - (1 - y) ^ (α - 1)) *
        (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)) * periodicBernoulli 1 ((m : ℝ) * y)) -
  ((1 - α) * (m : ℝ)) * (∫ y in (1 / (m : ℝ))..1,
      ((1 - y + 1 / (m : ℝ)) ^ α - (1 - y) ^ α) *
        (y ^ (-α) - (y - 1 / (m : ℝ)) ^ (-α)) * periodicBernoulli 1 ((m : ℝ) * y))

/-- Definitional unfolding of `DiscreteFractional.printedEMDerivRemainder`. -/
lemma printedEMDerivRemainder_def (α : ℝ) (m : ℕ) :
    printedEMDerivRemainder α m =
      -(α * (m : ℝ)) * (∫ y in (1 / (m : ℝ))..1,
          ((1 - y + 1 / (m : ℝ)) ^ (α - 1) - (1 - y) ^ (α - 1)) *
            (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)) * periodicBernoulli 1 ((m : ℝ) * y)) -
      ((1 - α) * (m : ℝ)) * (∫ y in (1 / (m : ℝ))..1,
          ((1 - y + 1 / (m : ℝ)) ^ α - (1 - y) ^ α) *
            (y ^ (-α) - (y - 1 / (m : ℝ)) ^ (-α)) * periodicBernoulli 1 ((m : ℝ) * y)) := rfl

private lemma ae_periodicBernoulli_one_reflect {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ y : ℝ, periodicBernoulli 1 ((m : ℝ) * (1 + 1 / (m : ℝ) - y)) =
      -periodicBernoulli 1 ((m : ℝ) * y) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnull : volume (Set.range fun k : ℤ ↦ (k : ℝ) / (m : ℝ)) = 0 :=
    (Set.countable_range _).measure_zero volume
  refine (measure_eq_zero_iff_ae_notMem.mp hnull).mono fun y hy ↦ ?_
  have hnot_int : Int.fract ((m : ℝ) * y) ≠ 0 := by
    intro h0
    rw [Int.fract_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    exact hy ⟨k, (eq_div_of_mul_eq hm_pos.ne' (by linarith)).symm⟩
  have harg : (m : ℝ) * (1 + 1 / (m : ℝ) - y) = -((m : ℝ) * y) + (((m : ℤ) + 1 : ℤ) : ℝ) := by
    push_cast; field_simp [hm_pos.ne']; ring
  rw [harg, periodicBernoulli_add_intCast, periodicBernoulli_one_eq, periodicBernoulli_one_eq,
    Int.fract_neg hnot_int]
  ring

/-- **Consequence of the sign error in `main.tex:208`**: at $\alpha = 1 / 2$ (for every $m \ge 1$),
the printed expression `printedEMDerivRemainder (1 / 2) m` vanishes identically. -/
theorem printedEMDerivRemainder_half_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    printedEMDerivRemainder (1 / 2) m = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let F₁ : ℝ → ℝ := fun y ↦
    ((1 - y + 1 / (m : ℝ)) ^ (-(1 / 2 : ℝ)) - (1 - y) ^ (-(1 / 2 : ℝ))) *
      (y ^ (1 / 2 : ℝ) - (y - 1 / (m : ℝ)) ^ (1 / 2 : ℝ)) * periodicBernoulli 1 ((m : ℝ) * y)
  let F₂ : ℝ → ℝ := fun y ↦
    ((1 - y + 1 / (m : ℝ)) ^ (1 / 2 : ℝ) - (1 - y) ^ (1 / 2 : ℝ)) *
      (y ^ (-(1 / 2 : ℝ)) - (y - 1 / (m : ℝ)) ^ (-(1 / 2 : ℝ))) * periodicBernoulli 1 ((m : ℝ) * y)
  have hcomp := intervalIntegral.integral_comp_sub_left F₂ (1 + 1 / (m : ℝ))
    (a := 1 / (m : ℝ)) (b := 1)
  rw [show 1 + 1 / (m : ℝ) - 1 = 1 / (m : ℝ) by ring,
    show 1 + 1 / (m : ℝ) - 1 / (m : ℝ) = 1 by ring] at hcomp
  have hae : ∀ᵐ y ∂volume, y ∈ uIoc (1 / (m : ℝ)) 1 → F₂ (1 + 1 / (m : ℝ) - y) = -F₁ y := by
    refine (ae_periodicBernoulli_one_reflect hm).mono fun y hy _ ↦ ?_
    dsimp only [F₁, F₂]
    have h0 : 1 + 1 / (m : ℝ) - y = 1 - y + 1 / (m : ℝ) := by ring
    have h1 : 1 - (1 + 1 / (m : ℝ) - y) + 1 / (m : ℝ) = y := by ring
    have h2 : 1 - (1 + 1 / (m : ℝ) - y) = y - 1 / (m : ℝ) := by ring
    have h3 : 1 + 1 / (m : ℝ) - y - 1 / (m : ℝ) = 1 - y := by ring
    rw [h1, h2, h3, hy, h0]
    ring
  have hI2_eq : ∫ y in (1 / (m : ℝ))..1, F₂ y = - ∫ y in (1 / (m : ℝ))..1, F₁ y := by
    rw [← hcomp, intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_neg]
  rw [printedEMDerivRemainder_def]
  have hF1_int : (∫ y in (1 / (m : ℝ))..1,
      ((1 - y + 1 / (m : ℝ)) ^ ((1 / 2 : ℝ) - 1) - (1 - y) ^ ((1 / 2 : ℝ) - 1)) *
        (y ^ (1 - (1 / 2 : ℝ)) - (y - 1 / (m : ℝ)) ^ (1 - (1 / 2 : ℝ))) *
        periodicBernoulli 1 ((m : ℝ) * y)) = ∫ y in (1 / (m : ℝ))..1, F₁ y := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [F₁]
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hF2_int : (∫ y in (1 / (m : ℝ))..1,
      ((1 - y + 1 / (m : ℝ)) ^ (1 / 2 : ℝ) - (1 - y) ^ (1 / 2 : ℝ)) *
        (y ^ (-(1 / 2 : ℝ)) - (y - 1 / (m : ℝ)) ^ (-(1 / 2 : ℝ))) *
        periodicBernoulli 1 ((m : ℝ) * y)) = ∫ y in (1 / (m : ℝ))..1, F₂ y := rfl
  rw [hF1_int, hF2_int, hI2_eq]
  ring

private lemma emKernelDeriv_half_two_eq {x : ℝ} (hx : x ∈ Ioo 1 2) :
    emKernelDeriv (1 / 2) 2 x =
      (1 / 2 : ℝ) * (√((3 - x) / 2) - √((2 - x) / 2)) * (√(x / 2) - √((x - 1) / 2)) *
        ((√((3 - x) * (2 - x)))⁻¹ - (√(x * (x - 1)))⁻¹) := by
  have h3x : 0 < (3 - x) / 2 := by linarith [hx.2]
  have h2x : 0 < (2 - x) / 2 := by linarith [hx.2]
  have hx0 : 0 < x / 2 := by linarith [hx.1]
  have hx1 : 0 < (x - 1) / 2 := by linarith [hx.1]
  have hr1 : ((3 - x) / 2) ^ (-(1 / 2 : ℝ)) - ((2 - x) / 2) ^ (-(1 / 2 : ℝ)) =
      -(√((3 - x) / 2) - √((2 - x) / 2)) / (√((3 - x) / 2) * √((2 - x) / 2)) := by
    rw [Real.rpow_neg h3x.le, Real.rpow_neg h2x.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hs3 : 0 < √((3 - x) / 2) := Real.sqrt_pos.mpr h3x
    have hs2 : 0 < √((2 - x) / 2) := Real.sqrt_pos.mpr h2x
    field_simp [hs3.ne', hs2.ne']
    ring
  have hr2 : (x / 2) ^ (-(1 / 2 : ℝ)) - ((x - 1) / 2) ^ (-(1 / 2 : ℝ)) =
      -(√(x / 2) - √((x - 1) / 2)) / (√(x / 2) * √((x - 1) / 2)) := by
    rw [Real.rpow_neg hx0.le, Real.rpow_neg hx1.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hs0 : 0 < √(x / 2) := Real.sqrt_pos.mpr hx0
    have hs1 : 0 < √((x - 1) / 2) := Real.sqrt_pos.mpr hx1
    field_simp [hs0.ne', hs1.ne']
    ring
  have hmA : √((3 - x) / 2) * √((2 - x) / 2) = (1 / 2 : ℝ) * √((3 - x) * (2 - x)) := by
    rw [← Real.sqrt_mul h3x.le,
      show ((3 - x) / 2) * ((2 - x) / 2) = (1 / 2 : ℝ) ^ 2 * ((3 - x) * (2 - x)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hmB : √(x / 2) * √((x - 1) / 2) = (1 / 2 : ℝ) * √(x * (x - 1)) := by
    rw [← Real.sqrt_mul hx0.le,
      show (x / 2) * ((x - 1) / 2) = (1 / 2 : ℝ) ^ 2 * (x * (x - 1)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [emKernelDeriv_def, Nat.cast_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring,
    show 1 - x / 2 + 1 / 2 = (3 - x) / 2 by ring,
    show 1 - x / 2 = (2 - x) / 2 by ring,
    show x / 2 - 1 / 2 = (x - 1) / 2 by ring]
  simp only [← Real.sqrt_eq_rpow] at *
  rw [hr1, hr2, hmA, hmB]
  have hp1 : 0 < √((3 - x) * (2 - x)) := Real.sqrt_pos.mpr (by nlinarith [hx.2])
  have hp2 : 0 < √(x * (x - 1)) := Real.sqrt_pos.mpr (by nlinarith [hx.1])
  field_simp [hp1.ne', hp2.ne']
  ring

/-- **Strict positivity of the true remainder integral at $\alpha = 1 / 2, m = 2$**:
$2 \int_1^2 f'(x) P_1(x)\,dx > 0$, contradicting `printedEMDerivRemainder (1 / 2) 2 = 0` from
`main.tex:208`. -/
theorem mul_integral_emKernelDeriv_half_two_pos :
    0 < (2 : ℝ) * ∫ x in (1 : ℝ)..2, emKernelDeriv (1 / 2) 2 x * periodicBernoulli 1 x := by
  have hint_deriv : IntervalIntegrable (emKernelDeriv (1 / 2) 2) volume 1 2 := by
    simpa only [Nat.cast_ofNat] using intervalIntegrable_emKernelDeriv (α := 1 / 2)
      (by norm_num) (by norm_num) (m := 2) (by omega)
  have hint : IntervalIntegrable (fun x ↦ emKernelDeriv (1 / 2) 2 x * periodicBernoulli 1 x)
      volume 1 2 :=
    (hint_deriv.periodicBernoulli_mul 1).congr (fun x _ ↦ by rw [mul_comm])
  have hnonneg : ∀ x ∈ Ioo (1 : ℝ) 2, 0 ≤ emKernelDeriv (1 / 2) 2 x * periodicBernoulli 1 x := by
    intro x hx
    rw [emKernelDeriv_half_two_eq hx,
      periodicBernoulli_eq_of_mem_Ioo 1 (k := 1)
        ⟨by norm_num; exact hx.1, by norm_num; exact hx.2⟩,
      bernoulliFun_one]
    have hfac1 : 0 ≤ √((3 - x) / 2) - √((2 - x) / 2) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    have hfac2 : 0 ≤ √(x / 2) - √((x - 1) / 2) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    have hpb_eq : x - (1 : ℤ) - 1 / 2 = x - 3 / 2 := by norm_num; ring
    rw [hpb_eq]
    have hprod_nn : 0 ≤ ((√((3 - x) * (2 - x)))⁻¹ - (√(x * (x - 1)))⁻¹) * (x - 3 / 2) := by
      have ha : 0 < √((3 - x) * (2 - x)) := Real.sqrt_pos.mpr (by nlinarith [hx.2])
      have hb : 0 < √(x * (x - 1)) := Real.sqrt_pos.mpr (by nlinarith [hx.1])
      have hdiff_sq : (3 - x) * (2 - x) - x * (x - 1) = 4 * (3 / 2 - x) := by ring
      rcases le_total x (3 / 2) with hle | hge
      · have hle_sq : x * (x - 1) ≤ (3 - x) * (2 - x) := by linarith
        have hle_inv : (√((3 - x) * (2 - x)))⁻¹ ≤ (√(x * (x - 1)))⁻¹ :=
          inv_anti₀ hb (Real.sqrt_le_sqrt hle_sq)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle_inv) (by linarith)
      · have hge_sq : (3 - x) * (2 - x) ≤ x * (x - 1) := by linarith
        have hge_inv : (√(x * (x - 1)))⁻¹ ≤ (√((3 - x) * (2 - x)))⁻¹ :=
          inv_anti₀ ha (Real.sqrt_le_sqrt hge_sq)
        exact mul_nonneg (sub_nonneg.mpr hge_inv) (by linarith)
    calc
      0 ≤ ((1 / 2 : ℝ) * (√((3 - x) / 2) - √((2 - x) / 2)) * (√(x / 2) - √((x - 1) / 2))) *
          (((√((3 - x) * (2 - x)))⁻¹ - (√(x * (x - 1)))⁻¹) * (x - 3 / 2)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hfac1) hfac2) hprod_nn
      _ = _ := by ring
  have hc_sub : ContinuousOn (fun x ↦ emKernelDeriv (1 / 2) 2 x * periodicBernoulli 1 x)
      (Icc (5 / 4 : ℝ) (11 / 8)) := by
    have hcongr : EqOn (fun x ↦ emKernelDeriv (1 / 2) 2 x * periodicBernoulli 1 x)
        (fun x ↦ (1 / 2 : ℝ) * (√((3 - x) / 2) - √((2 - x) / 2)) * (√(x / 2) - √((x - 1) / 2)) *
          ((√((3 - x) * (2 - x)))⁻¹ - (√(x * (x - 1)))⁻¹) * (x - 3 / 2))
        (Icc (5 / 4 : ℝ) (11 / 8)) := by
      intro x hx
      have hx_ioo : x ∈ Ioo (1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      dsimp only
      rw [emKernelDeriv_half_two_eq hx_ioo,
        periodicBernoulli_eq_of_mem_Ioo 1 (k := 1)
          ⟨by norm_num; exact hx_ioo.1, by norm_num; exact hx_ioo.2⟩,
        bernoulliFun_one, show x - (1 : ℤ) - 1 / 2 = x - 3 / 2 by norm_num; ring]
    refine ContinuousOn.congr ?_ hcongr
    refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul
      continuousOn_const (by fun_prop)) (by fun_prop)) ?_) (by fun_prop)
    refine (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦
      (Real.sqrt_pos.mpr (by nlinarith [hx.2])).ne').sub
      (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦
      (Real.sqrt_pos.mpr (by nlinarith [hx.1])).ne')
  obtain ⟨c_pt, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨5 / 4, by norm_num, by norm_num⟩ hc_sub
  set c : ℝ := emKernelDeriv (1 / 2) 2 c_pt * periodicBernoulli 1 c_pt
  have hc_pos : 0 < c := by
    have hc_ioo : c_pt ∈ Ioo (1 : ℝ) 2 := ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
    dsimp only [c]
    rw [emKernelDeriv_half_two_eq hc_ioo,
      periodicBernoulli_eq_of_mem_Ioo 1 (k := 1)
        ⟨by norm_num; exact hc_ioo.1, by norm_num; exact hc_ioo.2⟩,
      bernoulliFun_one]
    have hfac1 : 0 < √((3 - c_pt) / 2) - √((2 - c_pt) / 2) :=
      sub_pos.mpr (Real.sqrt_lt_sqrt (by linarith [hc_mem.2]) (by linarith))
    have hfac2 : 0 < √(c_pt / 2) - √((c_pt - 1) / 2) :=
      sub_pos.mpr (Real.sqrt_lt_sqrt (by linarith [hc_mem.1]) (by linarith))
    have hinv_neg : (√((3 - c_pt) * (2 - c_pt)))⁻¹ - (√(c_pt * (c_pt - 1)))⁻¹ < 0 := by
      have hb : 0 < √(c_pt * (c_pt - 1)) := Real.sqrt_pos.mpr (by nlinarith [hc_mem.1])
      have hlt : c_pt * (c_pt - 1) < (3 - c_pt) * (2 - c_pt) := by linarith [hc_mem.2]
      exact sub_neg.mpr (inv_strictAnti₀ hb (Real.sqrt_lt_sqrt (by nlinarith [hc_mem.1]) hlt))
    have hpb_neg : c_pt - (1 : ℤ) - 1 / 2 < 0 := by norm_num; linarith [hc_mem.2]
    have hprod_pos : 0 < ((√((3 - c_pt) * (2 - c_pt)))⁻¹ - (√(c_pt * (c_pt - 1)))⁻¹) *
        (c_pt - (1 : ℤ) - 1 / 2) := mul_pos_of_neg_of_neg hinv_neg hpb_neg
    calc
      0 < ((1 / 2 : ℝ) * (√((3 - c_pt) / 2) - √((2 - c_pt) / 2)) *
          (√(c_pt / 2) - √((c_pt - 1) / 2))) *
          (((√((3 - c_pt) * (2 - c_pt)))⁻¹ - (√(c_pt * (c_pt - 1)))⁻¹) *
          (c_pt - (1 : ℤ) - 1 / 2)) :=
        mul_pos (mul_pos (mul_pos (by norm_num) hfac1) hfac2) hprod_pos
      _ = _ := by ring
  have hsub_ge : c * (1 / 8 : ℝ) ≤
      ∫ x in (5 / 4 : ℝ)..(11 / 8 : ℝ), emKernelDeriv (1 / 2) 2 x * periodicBernoulli 1 x := by
    have hconst : ∫ _ in (5 / 4 : ℝ)..(11 / 8 : ℝ), c = c * (1 / 8 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_const (μ := volume))
      (hc_sub.intervalIntegrable_of_Icc (by norm_num)) fun x hx ↦ hc_min hx
  have h1 : IntervalIntegrable (fun x ↦ emKernelDeriv (1 / 2) 2 x * periodicBernoulli 1 x)
      volume 1 (5 / 4) := hint.mono_set (by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 5 / 4), uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    exact Icc_subset_Icc_right (by norm_num))
  have h2 : IntervalIntegrable (fun x ↦ emKernelDeriv (1 / 2) 2 x * periodicBernoulli 1 x)
      volume (5 / 4) (11 / 8) := hc_sub.intervalIntegrable_of_Icc (by norm_num)
  have h3 : IntervalIntegrable (fun x ↦ emKernelDeriv (1 / 2) 2 x * periodicBernoulli 1 x)
      volume (11 / 8) 2 := hint.mono_set (by
    rw [uIcc_of_le (by norm_num : (11 / 8 : ℝ) ≤ 2), uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    exact Icc_subset_Icc_left (by norm_num))
  have hp1 :
      0 ≤ ∫ x in (1 : ℝ)..(5 / 4 : ℝ), emKernelDeriv (1 / 2) 2 x * periodicBernoulli 1 x := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun x hx ↦ hnonneg x ⟨hx.1, by linarith [hx.2]⟩
  have hp3 : 0 ≤ ∫ x in (11 / 8 : ℝ)..2, emKernelDeriv (1 / 2) 2 x * periodicBernoulli 1 x := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun x hx ↦ hnonneg x ⟨by linarith [hx.1], hx.2⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
  have hint_pos : 0 < ∫ x in (1 : ℝ)..2, emKernelDeriv (1 / 2) 2 x * periodicBernoulli 1 x := by
    linarith
  linarith

/-- **Refutation of `main.tex:208`**: at $\alpha = 1 / 2, m = 2$, the true Euler–Maclaurin
remainder integral differs from the printed formula `printedEMDerivRemainder (1 / 2) 2`. -/
theorem printedEMDerivRemainder_ne_half_two :
    (2 : ℝ) * ∫ x in (1 : ℝ)..2, emKernelDeriv (1 / 2) 2 x * periodicBernoulli 1 x ≠
      printedEMDerivRemainder (1 / 2) 2 := by
  rw [printedEMDerivRemainder_half_eq_zero (by omega)]
  exact mul_integral_emKernelDeriv_half_two_pos.ne'

/-- **Repaired Euler–Maclaurin remainder formula (`main.tex:206-208`)**: for all
$\alpha \in (0, 1)$ and $m \ge 1$, the second integral carries a $+$ sign rather than $-$. -/
theorem mul_integral_emKernelDeriv_mul_periodicBernoulli_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (∫ x in (1 : ℝ)..(m : ℝ), periodicBernoulli 1 x * emKernelDeriv α m x) =
      -(α * (m : ℝ)) * (∫ y in (1 / (m : ℝ))..1,
          ((1 - y + 1 / (m : ℝ)) ^ (α - 1) - (1 - y) ^ (α - 1)) *
            (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)) * periodicBernoulli 1 ((m : ℝ) * y)) +
      ((1 - α) * (m : ℝ)) * (∫ y in (1 / (m : ℝ))..1,
          ((1 - y + 1 / (m : ℝ)) ^ α - (1 - y) ^ α) *
            (y ^ (-α) - (y - 1 / (m : ℝ)) ^ (-α)) * periodicBernoulli 1 ((m : ℝ) * y)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1m_le : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm_le hm_pos.le
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hcov : ∫ x in (1 : ℝ)..(m : ℝ), periodicBernoulli 1 x * emKernelDeriv α m x =
      (m : ℝ) * ∫ y in (1 / (m : ℝ))..1,
        periodicBernoulli 1 ((m : ℝ) * y) * emKernelDeriv α m ((m : ℝ) * y) := by
    have hc := intervalIntegral.integral_comp_div
      (fun y ↦ periodicBernoulli 1 ((m : ℝ) * y) * emKernelDeriv α m ((m : ℝ) * y))
      hm_pos.ne' (a := (1 : ℝ)) (b := (m : ℝ))
    simp only [div_self hm_pos.ne', smul_eq_mul] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [mul_div_cancel₀ _ hm_pos.ne']
  have hi_base (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) : IntervalIntegrable (fun y : ℝ ↦
      ((1 - y + 1 / (m : ℝ)) ^ (β - 1) - (1 - y) ^ (β - 1)) *
        (y ^ (1 - β) - (y - 1 / (m : ℝ)) ^ (1 - β))) volume (1 / (m : ℝ)) 1 := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β - 1)) volume 0 (1 - 1 / (m : ℝ)) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hpow : IntervalIntegrable (fun y : ℝ ↦ (1 - y) ^ (β - 1)) volume (1 / (m : ℝ)) 1 := by
      have hs := (h0.comp_sub_left 1).symm
      simpa only [sub_zero, sub_sub_cancel] using hs
    have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
    have hc_add : ContinuousOn (fun y : ℝ ↦ (1 - y + 1 / (m : ℝ)) ^ (β - 1))
        (Icc (1 / (m : ℝ)) 1) :=
      ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.2, h1m_pos])
    have hc_y : ContinuousOn (fun y : ℝ ↦ y ^ (1 - β) - (y - 1 / (m : ℝ)) ^ (1 - β))
        (Icc (1 / (m : ℝ)) 1) :=
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (sub_nonneg.mpr hβ1.le)).continuousOn.sub
        (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (sub_nonneg.mpr hβ1.le)).continuousOn
    exact ((hc_add.intervalIntegrable_of_Icc h1m_le).sub hpow).mul_continuousOn
      (uIcc_of_le h1m_le ▸ hc_y)
  have hpb_meas : AEStronglyMeasurable (fun y : ℝ ↦ periodicBernoulli 1 ((m : ℝ) * y)) volume :=
    ((measurable_periodicBernoulli 1).comp (measurable_const_mul (m : ℝ))).aestronglyMeasurable
  have hpb_bd : ∀ y : ℝ, ‖periodicBernoulli 1 ((m : ℝ) * y)‖ ≤ 1 / 2 := fun y ↦ by
    simpa only [Real.norm_eq_abs] using abs_periodicBernoulli_one_le ((m : ℝ) * y)
  have hi1 : IntervalIntegrable (fun y : ℝ ↦
      ((1 - y + 1 / (m : ℝ)) ^ (α - 1) - (1 - y) ^ (α - 1)) *
        (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)) * periodicBernoulli 1 ((m : ℝ) * y))
      volume (1 / (m : ℝ)) 1 := by
    have hb := hi_base α hα0 hα1
    have hmul : IntervalIntegrable (fun y : ℝ ↦ periodicBernoulli 1 ((m : ℝ) * y) *
        (((1 - y + 1 / (m : ℝ)) ^ (α - 1) - (1 - y) ^ (α - 1)) *
          (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)))) volume (1 / (m : ℝ)) 1 :=
      ⟨hb.1.bdd_mul hpb_meas.restrict (Eventually.of_forall hpb_bd),
        hb.2.bdd_mul hpb_meas.restrict (Eventually.of_forall hpb_bd)⟩
    exact hmul.congr fun y _ ↦ mul_comm _ _
  have hi2 : IntervalIntegrable (fun y : ℝ ↦
      ((1 - y + 1 / (m : ℝ)) ^ α - (1 - y) ^ α) *
        (y ^ (-α) - (y - 1 / (m : ℝ)) ^ (-α)) * periodicBernoulli 1 ((m : ℝ) * y))
      volume (1 / (m : ℝ)) 1 := by
    have hb := (hi_base (1 - α) h1α (by linarith)).comp_sub_left (1 + 1 / (m : ℝ))
    rw [show 1 + 1 / (m : ℝ) - 1 = 1 / (m : ℝ) by ring,
      show 1 + 1 / (m : ℝ) - 1 / (m : ℝ) = 1 by ring] at hb
    have hmul : IntervalIntegrable (fun y : ℝ ↦ periodicBernoulli 1 ((m : ℝ) * y) *
        (((1 - (1 + 1 / (m : ℝ) - y) + 1 / (m : ℝ)) ^ (1 - α - 1) -
            (1 - (1 + 1 / (m : ℝ) - y)) ^ (1 - α - 1)) *
          ((1 + 1 / (m : ℝ) - y) ^ (1 - (1 - α)) -
            (1 + 1 / (m : ℝ) - y - 1 / (m : ℝ)) ^ (1 - (1 - α))))) volume (1 / (m : ℝ)) 1 :=
      ⟨hb.symm.1.bdd_mul hpb_meas.restrict (Eventually.of_forall hpb_bd),
        hb.symm.2.bdd_mul hpb_meas.restrict (Eventually.of_forall hpb_bd)⟩
    refine hmul.congr fun y _ ↦ ?_
    have h0 : 1 - (1 + 1 / (m : ℝ) - y) + 1 / (m : ℝ) = y := by ring
    have h2 : 1 - (1 + 1 / (m : ℝ) - y) = y - 1 / (m : ℝ) := by ring
    have h3 : 1 + 1 / (m : ℝ) - y - 1 / (m : ℝ) = 1 - y := by ring
    have h1 : 1 + 1 / (m : ℝ) - y = 1 - y + 1 / (m : ℝ) := by ring
    rw [show (1 - α) - 1 = -α by ring, show 1 - (1 - α) = α by ring]
    rw [h0, h2, h3, h1]
    ring
  rw [hcov]
  have hsplit : (m : ℝ) * ∫ y in (1 / (m : ℝ))..1,
        periodicBernoulli 1 ((m : ℝ) * y) * emKernelDeriv α m ((m : ℝ) * y) =
      (m : ℝ) * ∫ y in (1 / (m : ℝ))..1,
        (-(α / (m : ℝ)) * (((1 - y + 1 / (m : ℝ)) ^ (α - 1) - (1 - y) ^ (α - 1)) *
            (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)) * periodicBernoulli 1 ((m : ℝ) * y)) +
         ((1 - α) / (m : ℝ)) * (((1 - y + 1 / (m : ℝ)) ^ α - (1 - y) ^ α) *
            (y ^ (-α) - (y - 1 / (m : ℝ)) ^ (-α)) * periodicBernoulli 1 ((m : ℝ) * y))) := by
    congr 1
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [emKernelDeriv_def]
    simp only [mul_div_cancel_left₀ _ hm_pos.ne']
    ring
  rw [hsplit, intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add]
  field_simp [hm_pos.ne']

end Papers.arxiv_2107_10489.DiscreteFractional
