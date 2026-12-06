module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Belardinelli, "A short study of
   generalized Dirichlet Integrals via tempered distributions", arXiv:2110.00638,
   https://arxiv.org/abs/2110.00638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00638.DampedDirichlet

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Theorems for Generalized Dirichlet Integrals (`Eqs. (1)–(4)` and Remark 2.1)

This module formalizes the definitions and main results of Cyril Belardinelli, *A short study of
generalized Dirichlet Integrals via tempered distributions*, `arXiv:2110.00638`:

1. **Definitions (`Eq. (1)`) and absolute convergence ($n \ge m \ge 2$)**:
   `generalizedDirichletIntegral`, `HasImproperDirichletIntegral`, `improperDirichletIntegral`,
   and `integrableOn_sin_pow_div_pow`.
2. **Classical Dirichlet integral (`Eq. (2)`)**:
   `hasImproperDirichletIntegral_one_one` and `improperDirichletIntegral_one_one`:
   $I(1, 1) = \int_0^\infty \frac{\sin x}{x}\,\mathrm{d}x = \frac{1}{2}\pi$.
3. **Main Theorem 1 (`Eq. (3)`)**: for $n \ge m \ge 2$,
   $$I(m, n) = \frac{i^{m-n+1}}{2^n (m-1)!} \sideset{}{'}\sum_{l=0}^n (-1)^l \binom{n}{l}
     (n - 2l)^{m-1} \ln[i(2l - n)].$$
4. **Main Theorem 2 (`Eq. (4)`)**: for $m = 1$, $I(1, n)$ diverges to
   $+\infty$ for even $n \ge 2$, and for odd $n$ converges to
   $$I(1, n) = -\frac{1}{(2i)^n} \sum_{l=0}^n (-1)^l \binom{n}{l} \ln[i(2l - n)].$$
5. **Remark 2.1 parity and unified integral formulas**
   (`generalizedDirichletIntegral_eq_even_parity`, `generalizedDirichletIntegral_eq_odd_parity`,
   `generalizedDirichletIntegral_eq_unified_sum`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2110_00638

open Complex Filter MeasureTheory Set
open scoped BigOperators Finset Topology

/-! ### 1. Definitions and Absolute Convergence for $n \ge m \ge 2$ -/

/-- Lebesgue integral defining the generalized Dirichlet integral $I(m, n)$ for $n \ge m \ge 2$
(`arXiv:2110.00638`, Eq. `(1)`, line 67):
$$I(m, n) := \int_0^\infty \frac{\sin^n x}{x^m}\,\mathrm{d}x.$$ -/
noncomputable def generalizedDirichletIntegral (m n : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), (Real.sin x) ^ n / x ^ m

/-- Improper Riemann/Lebesgue integral convergence predicate
$\lim_{R \to \infty} \int_0^R \frac{\sin^n x}{x^m}\,\mathrm{d}x = v$. -/
def HasImproperDirichletIntegral (m n : ℕ) (v : ℝ) : Prop :=
  Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, (Real.sin x) ^ n / x ^ m) atTop (𝓝 v)

/-- Improper integral value
$I(m, n) = \lim_{R \to \infty} \int_0^R \frac{\sin^n x}{x^m}\,\mathrm{d}x$
(`arXiv:2110.00638`, Eq. `(1)`). -/
noncomputable def improperDirichletIntegral (m n : ℕ) : ℝ :=
  limUnder atTop (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, (Real.sin x) ^ n / x ^ m)

theorem HasImproperDirichletIntegral.improperDirichletIntegral_eq {m n : ℕ} {v : ℝ}
    (h : HasImproperDirichletIntegral m n v) :
    improperDirichletIntegral m n = v :=
  h.limUnder_eq

theorem HasImproperDirichletIntegral.unique {m n : ℕ} {v₁ v₂ : ℝ}
    (h₁ : HasImproperDirichletIntegral m n v₁) (h₂ : HasImproperDirichletIntegral m n v₂) :
    v₁ = v₂ :=
  tendsto_nhds_unique h₁ h₂

/-- **Absolute convergence for $n \ge m \ge 2$** (`arXiv:2110.00638`, Section 1, line 70):
the integrand $x \mapsto \frac{\sin^n x}{x^m}$ is Lebesgue integrable on $(0, \infty)$. -/
theorem integrableOn_sin_pow_div_pow {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    IntegrableOn (fun x : ℝ ↦ (Real.sin x) ^ n / x ^ m) (Set.Ioi (0 : ℝ)) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (Real.sin x) ^ n / x ^ m)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((Real.continuous_sin.pow n).measurable.div
      (measurable_id.pow_const m)).aemeasurable.aestronglyMeasurable
  have hioc :
      IntegrableOn (fun x : ℝ ↦ (Real.sin x) ^ n / x ^ m) (Set.Ioc (0 : ℝ) 1) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_pow, abs_of_pos hx0]
    have hsin : |Real.sin x| ≤ x := by
      simpa [abs_of_pos hx0] using Real.abs_sin_le_abs (x := x)
    have h1 : |Real.sin x| ^ n ≤ x ^ n := pow_le_pow_left₀ (abs_nonneg _) hsin n
    have h2 : x ^ n ≤ x ^ m := pow_le_pow_of_le_one hx0.le hx1 hmn
    exact div_le_one_of_le₀ (h1.trans h2) (pow_nonneg hx0.le m)
  have hioi :
      IntegrableOn (fun x : ℝ ↦ (Real.sin x) ^ n / x ^ m) (Set.Ioi (1 : ℝ)) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).mono'
      (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_pow, abs_of_pos hx0]
    have h1 : |Real.sin x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one x)
    have h2 : x ^ 2 ≤ x ^ m := pow_le_pow_right₀ hx1.le hm
    have hrpow : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast]
    calc
      |Real.sin x| ^ n / x ^ m ≤ 1 / x ^ m :=
        div_le_div_of_nonneg_right h1 (pow_nonneg hx0.le m)
      _ ≤ 1 / x ^ 2 :=
        one_div_le_one_div_of_le (pow_pos hx0 2) h2
      _ = x ^ (-2 : ℝ) := by rw [one_div, hrpow]
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hioc.union hioi

/-- For $n \ge m \ge 2$, the improper integral converges to `generalizedDirichletIntegral m n`. -/
theorem hasImproperDirichletIntegral_of_two_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    HasImproperDirichletIntegral m n (generalizedDirichletIntegral m n) :=
  MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    (integrableOn_sin_pow_div_pow hm hmn) tendsto_id

theorem improperDirichletIntegral_eq_generalizedDirichletIntegral {m n : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) :
    improperDirichletIntegral m n = generalizedDirichletIntegral m n :=
  (hasImproperDirichletIntegral_of_two_le hm hmn).improperDirichletIntegral_eq

/-! ### 2. Classical Dirichlet Integral (`Eq. (2)`) and Main Theorem 1 (`Eq. (3)`) -/

/-- **Equation `(2)` (`\label{formula1}`, line 76)**:
$$I(1, 1) = \int_0^\infty \frac{\sin x}{x}\,\mathrm{d}x = \frac{1}{2}\pi.$$ -/
theorem hasImproperDirichletIntegral_one_one :
    HasImproperDirichletIntegral 1 1 (Real.pi / 2) := by
  have h := tendsto_integral_sin_mul_div_x 1
  simpa [HasImproperDirichletIntegral] using h

theorem improperDirichletIntegral_one_one :
    improperDirichletIntegral 1 1 = Real.pi / 2 :=
  hasImproperDirichletIntegral_one_one.improperDirichletIntegral_eq

/-- **Main Theorem 1 (`Eq. (3)`, line 85)**:
for all $n \ge m \ge 2$,
$$I(m, n) = \frac{i^{m-n+1}}{2^n (m-1)!} \sideset{}{'}\sum_{l=0}^n (-1)^l \binom{n}{l}
  (n - 2l)^{m-1} \ln[i(2l - n)].$$ -/
theorem generalizedDirichletIntegral_eq_closedForm {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ((generalizedDirichletIntegral m n : ℝ) : ℂ) = dirichletClosedForm m n := by
  have hlim_lhs :
      Tendsto (fun ε : ℝ ↦ dampedDirichletIntegral m n ε)
        (𝓝[>] (0 : ℝ)) (𝓝 (((generalizedDirichletIntegral m n : ℝ) : ℂ))) := by
    have hcomm :=
      (Complex.ofRealCLM.integral_comp_comm (integrableOn_sin_pow_div_pow hm hmn)).symm
    change ((∫ x in Set.Ioi (0 : ℝ), (Real.sin x) ^ n / x ^ m : ℝ) : ℂ) =
        ∫ x in Set.Ioi (0 : ℝ), (((Real.sin x) ^ n / x ^ m : ℝ) : ℂ) at hcomm
    rw [generalizedDirichletIntegral, hcomm]
    refine Filter.Tendsto.congr (fun ε ↦ (dampedDirichletIntegral_apply m n ε).symm) ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[>] (0 : ℝ))
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun ε : ℝ ↦ fun x : ℝ ↦
        (((Real.sin x : ℂ) ^ n) / ((x : ℂ) ^ m)) * Complex.exp (-(ε : ℂ) * (x : ℂ)))
      (f := fun x : ℝ ↦ (((Real.sin x) ^ n / x ^ m : ℝ) : ℂ))
      (bound := fun x : ℝ ↦ ‖((Real.sin x : ℂ) ^ n) / ((x : ℂ) ^ m)‖)
      (Filter.Eventually.of_forall fun ε ↦ ?_)
      ?_
      (by
        have hint : Integrable (fun x : ℝ ↦ ‖(Real.sin x) ^ n / x ^ m‖)
            (volume.restrict (Set.Ioi (0 : ℝ))) :=
          (integrableOn_sin_pow_div_pow hm hmn).norm
        refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [norm_div, norm_pow, norm_pow, norm_div, norm_pow, norm_pow,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs])
      ?_
    · have hnum : Continuous fun x : ℝ ↦ (Real.sin x : ℂ) ^ n :=
        (Complex.continuous_ofReal.comp Real.continuous_sin).pow n
      have hden : Continuous fun x : ℝ ↦ (x : ℂ) ^ m := Complex.continuous_ofReal.pow m
      have hexp : Continuous fun x : ℝ ↦ Complex.exp (-(ε : ℂ) * (x : ℂ)) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      exact ((ContinuousOn.div hnum.continuousOn hden.continuousOn
        (fun x hx ↦ pow_ne_zero m (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'))).mul
        hexp.continuousOn).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(ε : ℂ) * (x : ℂ)).re = -ε * x := by simp
      rw [hre]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      have hexp_lim :
          Tendsto (fun ε : ℝ ↦ Complex.exp (-(ε : ℂ) * (x : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hc : Continuous fun ε : ℝ ↦ Complex.exp (-(ε : ℂ) * (x : ℂ)) :=
          Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const)
        simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hcast :
          ((((Real.sin x) ^ n / x ^ m : ℝ) : ℂ)) =
            ((Real.sin x : ℂ) ^ n) / ((x : ℂ) ^ m) := by
        push_cast
        rfl
      rw [hcast]
      simpa using hexp_lim.const_mul (((Real.sin x : ℂ) ^ n) / ((x : ℂ) ^ m))
  have hlim_rhs := tendsto_dampedDirichletExplicitSum_nhdsGT_zero hm hmn
  have hev :
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        dampedDirichletIntegral m n ε = dampedDirichletExplicitSum m n ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact dampedDirichletIntegral_eq_explicit_sum (by omega) hmn hε
  exact tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs

theorem generalizedDirichletIntegral_eq_closedForm_re {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    generalizedDirichletIntegral m n = (dirichletClosedForm m n).re := by
  have h := congrArg Complex.re (generalizedDirichletIntegral_eq_closedForm hm hmn)
  simpa using h

theorem hasImproperDirichletIntegral_of_two_le_closedForm {m n : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) :
    HasImproperDirichletIntegral m n (dirichletClosedForm m n).re := by
  rw [← generalizedDirichletIntegral_eq_closedForm_re hm hmn]
  exact hasImproperDirichletIntegral_of_two_le hm hmn

theorem improperDirichletIntegral_eq_closedForm {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ((improperDirichletIntegral m n : ℝ) : ℂ) = dirichletClosedForm m n := by
  rw [improperDirichletIntegral_eq_generalizedDirichletIntegral hm hmn]
  exact generalizedDirichletIntegral_eq_closedForm hm hmn

/-! ### 3. Main Theorem 2 (`Eq. (4)`): Divergence for Even $n$ and Formula for Odd $n$ -/

private lemma intervalIntegrable_sin_pow_div_self (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ (Real.sin x) ^ n / x) volume a b := by
  have hpow : (fun x : ℝ ↦ (Real.sin x) ^ n / x) =
      fun x : ℝ ↦ (Real.sin x) ^ (n - 1) * (Real.sin x / x) := by
    ext x
    have hn_eq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn_eq, pow_succ]
    ring
  rw [hpow]
  have hsinc : IntervalIntegrable (fun x : ℝ ↦ Real.sin x / x) volume a b := by
    refine (Real.continuous_sinc.intervalIntegrable a b).congr_ae ?_
    have hne : ∀ᵐ x : ℝ ∂(volume.restrict (Set.uIoc a b)), x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne] with x hx
    exact Real.sinc_of_ne_zero hx
  exact hsinc.continuousOn_mul (Real.continuous_sin.pow (n - 1)).continuousOn

private lemma block_integral_sin_even_pow_ge {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (1 / 2 : ℝ) ^ (k + 1) * (1 / ((j + 1 : ℕ) : ℝ)) ≤
      ∫ x in ((j : ℝ) * Real.pi)..(((j + 1 : ℕ) : ℝ) * Real.pi),
        (Real.sin x) ^ (2 * k) / x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set a : ℝ := (j : ℝ) * Real.pi
  set b : ℝ := ((j + 1 : ℕ) : ℝ) * Real.pi
  set c : ℝ := a + Real.pi / 4
  set d : ℝ := a + 3 * Real.pi / 4
  have hab : a ≤ b := by
    dsimp only [a, b]
    push_cast
    nlinarith
  have hac : a ≤ c := by dsimp only [c]; linarith
  have hcd : c ≤ d := by dsimp only [c, d]; linarith
  have hdb : d ≤ b := by
    dsimp only [b, d, a]
    push_cast
    nlinarith
  have hint_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ (Real.sin x) ^ (2 * k) / x := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have ha0 : 0 ≤ a := by dsimp only [a]; positivity
      have hx_pos : 0 < x := lt_of_le_of_ne (ha0.trans hx.1) hx0.symm
      exact div_nonneg (Even.pow_nonneg (even_two_mul k) _) hx_pos.le
  have hsplit1 :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sin_pow_div_self (2 * k) (by omega) a c)
      (intervalIntegrable_sin_pow_div_self (2 * k) (by omega) c b)
  have hsplit2 :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sin_pow_div_self (2 * k) (by omega) c d)
      (intervalIntegrable_sin_pow_div_self (2 * k) (by omega) d b)
  have h1_nn : 0 ≤ ∫ x in a..c, (Real.sin x) ^ (2 * k) / x :=
    intervalIntegral.integral_nonneg hac fun x hx ↦ hint_nonneg x ⟨hx.1, hx.2.trans (hcd.trans hdb)⟩
  have h3_nn : 0 ≤ ∫ x in d..b, (Real.sin x) ^ (2 * k) / x :=
    intervalIntegral.integral_nonneg hdb fun x hx ↦ hint_nonneg x ⟨(hac.trans hcd).trans hx.1, hx.2⟩
  have hmid :
      (1 / 2 : ℝ) ^ (k + 1) * (1 / ((j + 1 : ℕ) : ℝ)) ≤
        ∫ x in c..d, (Real.sin x) ^ (2 * k) / x := by
    have hconst :
        ∫ _ in c..d, ((1 / 2 : ℝ) ^ k / b) =
          (1 / 2 : ℝ) ^ (k + 1) * (1 / ((j + 1 : ℕ) : ℝ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : d - c = Real.pi / 2 := by dsimp only [c, d]; ring
      rw [hlen]
      dsimp only [b]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hj_ne : (((j + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      rw [pow_succ']
      field_simp [hpi_ne, hj_ne]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hcd intervalIntegrable_const
      (intervalIntegrable_sin_pow_div_self (2 * k) (by omega) c d) fun x hx ↦ ?_
    have hx_pos : 0 < x := by
      have ha0 : 0 ≤ a := by dsimp only [a]; positivity
      have hcx : a + Real.pi / 4 ≤ x := hx.1
      linarith
    have hx_le_b : x ≤ b := hx.2.trans hdb
    have hb_pos : 0 < b := by dsimp only [b]; positivity
    set t : ℝ := x - a
    have ht_lo : Real.pi / 4 ≤ t := by dsimp only [t, c] at hx ⊢; linarith [hx.1]
    have ht_hi : t ≤ 3 * Real.pi / 4 := by dsimp only [t, d] at hx ⊢; linarith [hx.2]
    have hsin_sq : 1 / 2 ≤ (Real.sin x) ^ 2 := by
      have hx_eq : x = t + j * Real.pi := by dsimp only [t, a]; ring
      rw [hx_eq, Real.sin_add_nat_mul_pi]
      have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin t := by
        by_cases ht_half : t ≤ Real.pi / 2
        · rw [← Real.sin_pi_div_four]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ht_half ht_lo
        · push Not at ht_half
          have hsym : Real.sin t = Real.sin (Real.pi - t) := (Real.sin_pi_sub t).symm
          rw [hsym, ← Real.sin_pi_div_four]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hsq_pos : 0 ≤ Real.sqrt 2 / 2 := by positivity
      calc
        (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        _ ≤ (Real.sin t) ^ 2 := pow_le_pow_left₀ hsq_pos hsin_ge 2
        _ = ((-1 : ℝ) ^ j * Real.sin t) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
              norm_num
    have hsin_pow : (1 / 2 : ℝ) ^ k ≤ (Real.sin x) ^ (2 * k) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) hsin_sq k
    calc
      (1 / 2 : ℝ) ^ k / b ≤ (Real.sin x) ^ (2 * k) / b :=
        div_le_div_of_nonneg_right hsin_pow hb_pos.le
      _ ≤ (Real.sin x) ^ (2 * k) / x :=
        div_le_div_of_nonneg_left (Even.pow_nonneg (even_two_mul k) _) hx_pos hx_le_b
  linarith

private lemma tendsto_harmonic_sum_atTop :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (1 / ((j + 1 : ℕ) : ℝ))) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * max B 0)
  refine ⟨2 ^ M, fun N hN ↦ ?_⟩
  have hmono :
      (∑ j ∈ Finset.range (2 ^ M), (1 / ((j + 1 : ℕ) : ℝ))) ≤
        ∑ j ∈ Finset.range N, (1 / ((j + 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) (fun _ _ _ ↦ by positivity)
  have hdyadic (m : ℕ) :
      (m : ℝ) / 2 ≤ ∑ j ∈ Finset.range (2 ^ m), (1 / ((j + 1 : ℕ) : ℝ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', two_mul, Finset.sum_range_add]
      have hblock :
          (1 / 2 : ℝ) ≤
            ∑ i ∈ Finset.range (2 ^ m), (1 / (((2 ^ m + i + 1 : ℕ) : ℝ))) := by
        have hterm (i : ℕ) (hi : i ∈ Finset.range (2 ^ m)) :
            (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) ≤ 1 / (((2 ^ m + i + 1 : ℕ) : ℝ)) := by
          have hi_lt : i < 2 ^ m := Finset.mem_range.mp hi
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast (show 2 ^ m + i + 1 ≤ 2 ^ (m + 1) by omega)
        calc
          (1 / 2 : ℝ) = ((2 ^ m : ℕ) : ℝ) * (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
                push_cast
                rw [pow_succ']
                have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
                field_simp [h2m]
          _ = ∑ _ ∈ Finset.range (2 ^ m), (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Finset.range (2 ^ m), (1 / (((2 ^ m + i + 1 : ℕ) : ℝ))) :=
                Finset.sum_le_sum hterm
      push_cast at ih hblock ⊢
      have hhalf : ((m : ℝ) + 1) / 2 = (m : ℝ) / 2 + 1 / 2 := by ring
      linarith [ih, hblock, hhalf]
  have hB : B ≤ (M : ℝ) / 2 := by
    have hmax : B ≤ max B 0 := le_max_left B 0
    linarith
  linarith [hdyadic M]

/-- **Main Theorem 2 (`Eq. (4)`, line 91 — even $n$ case)**:
for every even $n \ge 2$, $\int_0^R \frac{\sin^n x}{x}\,\mathrm{d}x \to +\infty$ as
$R \to \infty$, so $I(1, n)$ diverges. -/
theorem improperDirichletIntegral_one_even_tendsto_atTop {n : ℕ} (hn_pos : 2 ≤ n) (hn : Even n) :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, (Real.sin x) ^ n / x) atTop atTop := by
  obtain ⟨k, rfl⟩ := hn
  have hk : 1 ≤ k := by omega
  simp only [← two_mul]
  rw [tendsto_atTop_atTop]
  intro B
  have hlim := tendsto_harmonic_sum_atTop.const_mul_atTop
    (show (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) by positivity)
  rw [tendsto_atTop_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim B
  refine ⟨((N : ℝ) * Real.pi), fun R hR ↦ ?_⟩
  have hR_nonneg : 0 ≤ R := le_trans (by positivity) hR
  have hN_nonneg : 0 ≤ (N : ℝ) * Real.pi := by positivity
  have hsplit :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sin_pow_div_self (2 * k) (by omega) 0 ((N : ℝ) * Real.pi))
      (intervalIntegrable_sin_pow_div_self (2 * k) (by omega) ((N : ℝ) * Real.pi) R)
  have htail_nn : 0 ≤ ∫ x in ((N : ℝ) * Real.pi)..R, (Real.sin x) ^ (2 * k) / x := by
    refine intervalIntegral.integral_nonneg hR fun x hx ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have hx_pos : 0 < x := lt_of_le_of_ne (hN_nonneg.trans hx.1) hx0.symm
      exact div_nonneg (Even.pow_nonneg (even_two_mul k) _) hx_pos.le
  have hsum_blocks (M : ℕ) :
      (∑ j ∈ Finset.range M,
          ∫ x in ((j : ℝ) * Real.pi)..(((j + 1 : ℕ) : ℝ) * Real.pi),
            (Real.sin x) ^ (2 * k) / x) =
        ∫ x in (0 : ℝ)..((M : ℝ) * Real.pi), (Real.sin x) ^ (2 * k) / x := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih,
        intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_sin_pow_div_self (2 * k) (by omega) 0 ((M : ℝ) * Real.pi))
          (intervalIntegrable_sin_pow_div_self (2 * k) (by omega)
            ((M : ℝ) * Real.pi) (((M + 1 : ℕ) : ℝ) * Real.pi))]
  have hblocks_ge :
      (1 / 2 : ℝ) ^ (k + 1) * ∑ j ∈ Finset.range N, (1 / ((j + 1 : ℕ) : ℝ)) ≤
        ∫ x in (0 : ℝ)..((N : ℝ) * Real.pi), (Real.sin x) ^ (2 * k) / x := by
    rw [← hsum_blocks N, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ block_integral_sin_even_pow_ge hk j
  linarith [hN N le_rfl]

theorem improperDirichletIntegral_one_even_diverges {n : ℕ} (hn_pos : 2 ≤ n) (hn : Even n) :
    ¬ ∃ v : ℝ, HasImproperDirichletIntegral 1 n v := by
  rintro ⟨v, hv⟩
  change Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, (Real.sin x) ^ n / x ^ 1) atTop (𝓝 v) at hv
  simp only [pow_one] at hv
  exact not_tendsto_nhds_of_tendsto_atTop
    (improperDirichletIntegral_one_even_tendsto_atTop hn_pos hn) v hv

private lemma sin_odd_pow_eq_sum_sin {n : ℕ} (hn : Odd n) (x : ℝ) :
    (Real.sin x) ^ n =
      ∑ l ∈ Finset.range (n + 1),
        (((-1 : ℝ) ^ (n / 2 + 1) / (2 : ℝ) ^ n) * (-1 : ℝ) ^ l * (Nat.choose n l : ℝ)) *
          Real.sin ((2 * (l : ℝ) - (n : ℝ)) * x) := by
  have hre := congrArg Complex.re (sin_pow_eq_sum_exp n x)
  have hsin_re : (((Real.sin x : ℂ) ^ n)).re = (Real.sin x) ^ n := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hsin_re] at hre
  rw [hre]
  obtain ⟨k, hk⟩ := hn
  have hdiv : n / 2 = k := by omega
  have hpow2I : (2 * Complex.I) ^ n = (2 : ℂ) ^ n * ((-1 : ℂ) ^ k * Complex.I) := by
    rw [mul_pow, hk, pow_add Complex.I (2 * k) 1, pow_one, pow_mul, Complex.I_sq]
  have hpref :
      (1 / (2 * Complex.I) ^ n) =
        (((-1 : ℝ) ^ (n / 2 + 1) / (2 : ℝ) ^ n : ℝ) : ℂ) * Complex.I := by
    rw [hdiv, hpow2I]
    push_cast
    rw [pow_succ']
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    have hm1 : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp [hI, h2, hm1]
    rw [← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  rw [hpref, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hexp_euler :
      Complex.exp (-Complex.I * (x : ℂ) * (2 * (l : ℂ) - (n : ℂ))) =
        (Real.cos ((2 * (l : ℝ) - (n : ℝ)) * x) : ℂ) -
          (Real.sin ((2 * (l : ℝ) - (n : ℝ)) * x) : ℂ) * Complex.I := by
    have harg :
        -Complex.I * (x : ℂ) * (2 * (l : ℂ) - (n : ℂ)) =
          (((-((2 * (l : ℝ) - (n : ℝ)) * x)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp_euler]
  let a : ℝ := ((-1 : ℝ) ^ (n / 2 + 1) / (2 : ℝ) ^ n) * (-1 : ℝ) ^ l * (Nat.choose n l : ℝ)
  let c : ℝ := Real.cos ((2 * (l : ℝ) - (n : ℝ)) * x)
  let s : ℝ := Real.sin ((2 * (l : ℝ) - (n : ℝ)) * x)
  have hcoeff :
      (((-1 : ℝ) ^ (n / 2 + 1) / (2 : ℝ) ^ n : ℝ) : ℂ) * Complex.I *
          ((Nat.choose n l : ℂ) * (-1 : ℂ) ^ l * ((c : ℂ) - (s : ℂ) * Complex.I)) =
        ((a * s : ℝ) : ℂ) + ((a * c : ℝ) : ℂ) * Complex.I := by
    dsimp only [a]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_natCast]
    calc
      ((((-1 : ℝ) ^ (n / 2 + 1) / (2 : ℝ) ^ n : ℝ) : ℂ) * Complex.I) *
          ((Nat.choose n l : ℂ) * (-1 : ℂ) ^ l * ((c : ℂ) - (s : ℂ) * Complex.I))
        = (((-1 : ℝ) ^ (n / 2 + 1) / (2 : ℝ) ^ n : ℝ) : ℂ) * (-1 : ℂ) ^ l *
            (Nat.choose n l : ℂ) * (s : ℂ) * (-(Complex.I * Complex.I)) +
          ((((-1 : ℝ) ^ (n / 2 + 1) / (2 : ℝ) ^ n : ℝ) : ℂ) * (-1 : ℂ) ^ l *
            (Nat.choose n l : ℂ) * (c : ℂ)) * Complex.I := by ring
      _ = (((-1 : ℝ) ^ (n / 2 + 1) / (2 : ℝ) ^ n : ℝ) : ℂ) * (-1 : ℂ) ^ l *
            (Nat.choose n l : ℂ) * (s : ℂ) +
          ((((-1 : ℝ) ^ (n / 2 + 1) / (2 : ℝ) ^ n : ℝ) : ℂ) * (-1 : ℂ) ^ l *
            (Nat.choose n l : ℂ) * (c : ℂ)) * Complex.I := by
          rw [Complex.I_mul_I]
          ring
  rw [show (Real.cos ((2 * (l : ℝ) - (n : ℝ)) * x) : ℂ) -
        (Real.sin ((2 * (l : ℝ) - (n : ℝ)) * x) : ℂ) * Complex.I = (c : ℂ) - (s : ℂ) * Complex.I
      from rfl, hcoeff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero]
  dsimp only [a, s]
  ring

private lemma intervalIntegral_finset_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs_rec : ∀ t : Finset ι, (∀ j ∈ t, IntervalIntegrable (f j) volume a b) →
        IntervalIntegrable (fun x ↦ ∑ j ∈ t, f j x) volume a b := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | @insert j t' hj' ih' =>
        simp only [Finset.sum_insert hj']
        exact (ht j (Finset.mem_insert_self j t')).add
          (ih' fun k hk ↦ ht k (Finset.mem_insert_of_mem hk))
    have hfs : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b :=
      hfs_rec s (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
    rw [intervalIntegral.integral_add hfi hfs, ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

private lemma tendsto_finset_sum_local {ι α : Type*} (s : Finset ι) (l : Filter α)
    (f : ι → α → ℝ) (v : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (v i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- **Main Theorem 2 (`Eq. (4)`, line 92 — odd $n$ case)**:
for every odd $n$,
$$I(1, n) = \lim_{R \to \infty} \int_0^R \frac{\sin^n x}{x}\,\mathrm{d}x =
  -\frac{1}{(2i)^n} \sum_{l=0}^n (-1)^l \binom{n}{l} \ln[i(2l - n)].$$ -/
theorem hasImproperDirichletIntegral_one_odd {n : ℕ} (hn : Odd n) :
    HasImproperDirichletIntegral 1 n (dirichletClosedForm 1 n).re := by
  have hcf := congrArg Complex.re (dirichletClosedForm_one_eq_ofReal_of_odd hn)
  rw [Complex.ofReal_re] at hcf
  rw [HasImproperDirichletIntegral, hcf]
  have h_int_eq (R : ℝ) :
      (∫ x in (0 : ℝ)..R, (Real.sin x) ^ n / x ^ 1) =
        ∑ l ∈ Finset.range (n + 1),
          (((-1 : ℝ) ^ (n / 2 + 1) / (2 : ℝ) ^ n) * (-1 : ℝ) ^ l * (Nat.choose n l : ℝ)) *
            ∫ x in (0 : ℝ)..R, Real.sin ((2 * (l : ℝ) - (n : ℝ)) * x) / x := by
    have hfun :
        (fun x : ℝ ↦ (Real.sin x) ^ n / x ^ 1) =
          fun x : ℝ ↦
            ∑ l ∈ Finset.range (n + 1),
              (((-1 : ℝ) ^ (n / 2 + 1) / (2 : ℝ) ^ n) * (-1 : ℝ) ^ l * (Nat.choose n l : ℝ)) *
                (Real.sin ((2 * (l : ℝ) - (n : ℝ)) * x) / x) := by
      ext x
      rw [pow_one, sin_odd_pow_eq_sum_sin hn x, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hfun, intervalIntegral_finset_sum_local]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
    · intro l _
      have hsinc :
          IntervalIntegrable
            (fun x : ℝ ↦ Real.sin ((2 * (l : ℝ) - (n : ℝ)) * x) / x) volume 0 R := by
        rcases eq_or_ne (2 * (l : ℝ) - (n : ℝ)) 0 with hk0 | hk0
        · simp [hk0]
        · have hc : Continuous fun x : ℝ ↦ Real.sinc ((2 * (l : ℝ) - (n : ℝ)) * x) :=
            Real.continuous_sinc.comp (continuous_const.mul continuous_id)
          have h1 : IntervalIntegrable (fun x : ℝ ↦ Real.sinc ((2 * (l : ℝ) - (n : ℝ)) * x))
              volume 0 R := hc.intervalIntegrable 0 R
          refine (h1.const_mul (2 * (l : ℝ) - (n : ℝ))).congr_ae ?_
          have hne : ∀ᵐ x : ℝ ∂(volume.restrict (Set.uIoc 0 R)), x ≠ 0 := ae_iff.mpr (by simp)
          filter_upwards [hne] with x hx
          have hkx : (2 * (l : ℝ) - (n : ℝ)) * x ≠ 0 := mul_ne_zero hk0 hx
          rw [Real.sinc_of_ne_zero hkx]
          field_simp [hk0, hx]
      exact hsinc.const_mul _
  simp_rw [h_int_eq]
  have hsum_lim :=
    tendsto_finset_sum_local (Finset.range (n + 1)) atTop
      (fun l R ↦
        (((-1 : ℝ) ^ (n / 2 + 1) / (2 : ℝ) ^ n) * (-1 : ℝ) ^ l * (Nat.choose n l : ℝ)) *
          ∫ x in (0 : ℝ)..R, Real.sin ((2 * (l : ℝ) - (n : ℝ)) * x) / x)
      (fun l ↦
        (((-1 : ℝ) ^ (n / 2 + 1) / (2 : ℝ) ^ n) * (-1 : ℝ) ^ l * (Nat.choose n l : ℝ)) *
          ((Real.pi / 2) * Real.sign (2 * (l : ℝ) - (n : ℝ))))
      fun l _ ↦ (tendsto_integral_sin_mul_div_x (2 * (l : ℝ) - (n : ℝ))).const_mul _
  convert hsum_lim using 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Section 1 non-absolute convergence for $m = 1$** (`arXiv:2110.00638`, line 71):
for every $n \ge 1$, the integral $I(1, n) = \int_0^\infty \frac{\sin^n x}{x}\,\mathrm{d}x$
is not absolutely convergent (`¬ IntegrableOn`). -/
theorem not_integrableOn_sin_pow_div_self {n : ℕ} (hn : 1 ≤ n) :
    ¬ IntegrableOn (fun x : ℝ ↦ (Real.sin x) ^ n / x) (Set.Ioi (0 : ℝ)) volume := by
  intro hint
  have hint_even :
      IntegrableOn (fun x : ℝ ↦ (Real.sin x) ^ (2 * n) / x) (Set.Ioi (0 : ℝ)) volume := by
    refine hint.norm.mono'
      (((Real.continuous_sin.pow (2 * n)).measurable.div
        measurable_id).aemeasurable.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hx,
      Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hx]
    have hpow : |Real.sin x| ^ (2 * n) ≤ |Real.sin x| ^ n :=
      pow_le_pow_of_le_one (abs_nonneg _) (Real.abs_sin_le_one x) (by omega)
    exact div_le_div_of_nonneg_right hpow hx.le
  have hconv :
      HasImproperDirichletIntegral 1 (2 * n)
        (∫ x in Set.Ioi (0 : ℝ), (Real.sin x) ^ (2 * n) / x) := by
    simpa [HasImproperDirichletIntegral] using
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_even tendsto_id
  exact improperDirichletIntegral_one_even_diverges (by omega : 2 ≤ 2 * n) (even_two_mul n)
    ⟨_, hconv⟩

theorem improperDirichletIntegral_one_odd_eq_closedForm {n : ℕ} (hn : Odd n) :
    ((improperDirichletIntegral 1 n : ℝ) : ℂ) = dirichletClosedForm 1 n := by
  rw [(hasImproperDirichletIntegral_one_odd hn).improperDirichletIntegral_eq]
  have him := dirichletClosedForm_im_eq_zero le_rfl (Odd.pos hn)
  exact Complex.ext rfl him.symm

/-- **Remark 2.1 unified summation formula for $m = 1$ and odd $n$** (`arXiv:2110.00638`,
line 279). -/
theorem improperDirichletIntegral_one_odd_eq_unified_sum {n : ℕ} (hn : Odd n) :
    ((improperDirichletIntegral 1 n : ℝ) : ℂ) =
      (Complex.I ^ ((1 : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * ((1 - 1).factorial : ℂ))) *
        ∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (1 - 1) *
            Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ))) := by
  rw [improperDirichletIntegral_one_odd_eq_closedForm hn, dirichletClosedForm_one_eq_unified_sum hn]

/-! ### 4. Remark 2.1 Integral Parity and Unified Formulas -/

/-- **Remark 2.1 even-parity integral formula** (`arXiv:2110.00638`, line 263):
for $n \ge m \ge 2$ with $n - m$ even,
$$I(m, n) = \frac{i^{m-n+2}}{2^n (m-1)!} \frac{\pi}{2} \sideset{}{'}\sum_{l=0}^n
  (-1)^l \binom{n}{l} (n - 2l)^{m-1} \mathrm{sign}(2l - n).$$ -/
theorem generalizedDirichletIntegral_eq_even_parity {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (heven : Even (n - m)) :
    ((generalizedDirichletIntegral m n : ℝ) : ℂ) =
      (Complex.I ^ ((m : ℤ) - (n : ℤ) + 2) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
        ((Real.pi / 2 : ℝ) : ℂ) *
        ∑ l ∈ (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
            (Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ) := by
  rw [generalizedDirichletIntegral_eq_closedForm hm hmn,
    dirichletClosedForm_eq_even_parity hm hmn heven]

theorem generalizedDirichletIntegral_eq_ofReal_even_parity {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (heven : Even (n - m)) :
    generalizedDirichletIntegral m n =
      ((-1 : ℝ) ^ ((n - m) / 2 + 1) / ((2 : ℝ) ^ n * ((m - 1).factorial : ℝ))) *
        (Real.pi / 2) *
        ∑ l ∈ (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n),
          (-1 : ℝ) ^ l * (Nat.choose n l : ℝ) * ((n : ℝ) - 2 * (l : ℝ)) ^ (m - 1) *
            Real.sign (2 * (l : ℝ) - (n : ℝ)) := by
  have h := congrArg Complex.re (generalizedDirichletIntegral_eq_closedForm hm hmn)
  rw [Complex.ofReal_re, dirichletClosedForm_eq_ofReal_even_parity hm hmn heven,
    Complex.ofReal_re] at h
  exact h

/-- **Remark 2.1 odd-parity integral formula** (`arXiv:2110.00638`, line 265):
for $n \ge m \ge 2$ with $n - m$ odd,
$$I(m, n) = \frac{i^{m-n+1}}{2^n (m-1)!} \sideset{}{'}\sum_{l=0}^n
  (-1)^l \binom{n}{l} (n - 2l)^{m-1} \ln|2l - n|.$$ -/
theorem generalizedDirichletIntegral_eq_odd_parity {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (hodd : Odd (n - m)) :
    ((generalizedDirichletIntegral m n : ℝ) : ℂ) =
      (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
        ∑ l ∈ (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
            (Real.log |2 * (l : ℝ) - (n : ℝ)| : ℂ) := by
  rw [generalizedDirichletIntegral_eq_closedForm hm hmn,
    dirichletClosedForm_eq_odd_parity hm hmn hodd]

theorem generalizedDirichletIntegral_eq_ofReal_odd_parity {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (hodd : Odd (n - m)) :
    generalizedDirichletIntegral m n =
      ((-1 : ℝ) ^ ((n - m) / 2) / ((2 : ℝ) ^ n * ((m - 1).factorial : ℝ))) *
        ∑ l ∈ (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n),
          (-1 : ℝ) ^ l * (Nat.choose n l : ℝ) * ((n : ℝ) - 2 * (l : ℝ)) ^ (m - 1) *
            Real.log |2 * (l : ℝ) - (n : ℝ)| := by
  have h := congrArg Complex.re (generalizedDirichletIntegral_eq_closedForm hm hmn)
  rw [Complex.ofReal_re, dirichletClosedForm_eq_ofReal_odd_parity hm hmn hodd,
    Complex.ofReal_re] at h
  exact h

/-- **Remark 2.1 unified summation formula** (`arXiv:2110.00638`, line 279):
for $n \ge m \ge 2$, the unprimed sum over $0 \le l \le n$ equals $I(m, n)$ because
$0^{m-1} = 0$ annihilates any $2l = n$ term. -/
theorem generalizedDirichletIntegral_eq_unified_sum {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ((generalizedDirichletIntegral m n : ℝ) : ℂ) =
      (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
        ∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
            Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ))) := by
  rw [generalizedDirichletIntegral_eq_closedForm hm hmn, dirichletClosedForm_eq_unified_sum hm]

end Papers.arxiv_2110_00638
