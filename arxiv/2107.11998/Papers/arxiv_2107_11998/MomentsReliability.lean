module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Kumar Pathak, Mohd. Arshad, Qazi J.
   Azhad, Mukti Khetan, Arvind Pandey, "A Novel Bivariate Generalized Weibull Distribution with
   Properties and Applications", arXiv:2107.11998 (v1), https://arxiv.org/abs/2107.11998, DOI:
   https://doi.org/10.1080/01966324.2023.2239963. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Papers.arxiv_2107_11998.StochasticModel

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Bivariate Generalized Weibull Distribution: Product Moments, Correlation, and Reliability

Formalizes the product moments, BGE and BGR moment specializations, marginal moments, second-moment
integrability, variance positivity, Pearson linear correlation, minimum order statistic law, and
stress-strength reliability parameter from Section 3 (Theorems 3.3 and 3.4, Remark 3.1) and the
Appendix of Pathak, Arshad, Azhad, Khetan, and Pandey, *"A Novel Bivariate Generalized Weibull
Distribution with Properties and Applications"* (`arXiv:2107.11998v1`) under standard Lean axioms:

* **Product moments and BGE/BGR specializations**:
  summability `summable_bgwProductMoment_series`, joint power integrability
  `integrable_rpow_mul_rpow_bgwMeasure`, closed-form Sibuya--Gamma product moment identity
  `integral_rpow_mul_rpow_bgwMeasure` proved via the Appendix Sibuya--Weibull mixture expansion and
  Tonelli's theorem, BGE factorial series `integral_pow_mul_pow_bgeMeasure` and
  `integral_mul_bgeMeasure`, and BGR product expectation `integral_mul_bgrMeasure`.
* **Marginal moments, variances, and Pearson correlation**:
  marginal moment functional `bgwMarginalMoment` in shifted $\binom{\theta - 1}{j}$ form, marginal
  power expectation identities `integral_fst_rpow_bgwMeasure` and `integral_snd_rpow_bgwMeasure`,
  square-integrability `memLp_fst_bgwMeasure` and `memLp_snd_bgwMeasure`, strict positivity of
  marginal variances `variance_fst_bgwMeasure_pos` and `variance_snd_bgwMeasure_pos`, closed-form
  Pearson correlation `pearsonCorr_fst_snd_bgwMeasure`, and zero correlation at $\theta = 1$
  `pearsonCorr_fst_snd_bgwMeasure_theta_one`.
* **Minimum order statistic and stress-strength reliability** (`\label{orderstat}`, Remark 3.1):
  diagonal survival identity `bgwSurvival_diag_eq_ewSurvival`, series-system law
  `map_min_bgwMeasure_eq_ewMeasure` showing $\min(X, Y) \sim \mathrm{EW}(a, b_1 + b_2, \theta)$,
  repaired stress-strength identity `measureReal_lt_bgwMeasure` proving
  $\mathbb{P}(X < Y) = b_1 / (b_1 + b_2)$ via the Appendix double integral, genuine-carrier
  counterexample `measureReal_lt_bgwMeasure_counterexample` refuting the printed $b_2 / (b_1 + b_2)$
  formula at $(a, b_1, b_2, \theta) = (1, 2, 1, 1)$, and equal-rate specialization
  `measureReal_lt_bgwMeasure_eq_half` ($\mathbb{P}(X < Y) = 1 / 2$ when $b_1 = b_2 = b$).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_11998

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

/-! ### 1. Product moments and BGE/BGR specializations -/

/-- Summability of the Sibuya Dirichlet-type series
$\sum_{j=0}^\infty (-1)^j \binom{\theta}{j + 1} (j + 1)^{-(r + s) / a}$ appearing in the BGW
product moment for $a > 0$, $0 < \theta \le 1$, and $r, s \ge 0$. -/
theorem summable_bgwProductMoment_series {a θ r s : ℝ} (ha : 0 < a) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Summable
      (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose θ (j + 1) / ((j + 1 : ℝ) ^ ((r + s) / a))) := by
  have hq : 0 ≤ (r + s) / a := div_nonneg (add_nonneg hr hs) ha.le
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) (hasSum_sibuyaTerm_one hθ0).summable
  · exact div_nonneg (sibuyaTermNonneg hθ0.le hθ1 j) (by positivity)
  · exact div_le_self (sibuyaTermNonneg hθ0.le hθ1 j) (Real.one_le_rpow (by linarith) hq)

private lemma ewPDFReal_mul_rpow_nonneg (a c r x : ℝ) :
    0 ≤ ewPDFReal a c 1 x * x ^ r := by
  by_cases hx : 0 < x
  · exact mul_nonneg (ewPDFReal_nonneg a c 1 x) (Real.rpow_nonneg hx.le r)
  · rw [ewPDFReal_of_nonpos (not_lt.mp hx), zero_mul]

private lemma integrable_ewPDFReal_theta_one_mul_rpow {a c r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hr : 0 ≤ r) :
    Integrable (fun x : ℝ ↦ ewPDFReal a c 1 x * x ^ r) := by
  have h := integrable_rpow_ewMeasure ha hc one_pos le_rfl hr
  rwa [integrable_ewMeasure_iff] at h

private lemma integral_ewPDFReal_theta_one_mul_rpow {a c r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hr : 0 ≤ r) :
    (∫ x : ℝ, ewPDFReal a c 1 x * x ^ r) = Real.Gamma (1 + r / a) / c ^ (r / a) := by
  have hsupp : ∀ x ∉ Set.Ioi (0 : ℝ), ewPDFReal a c 1 x * x ^ r = 0 := fun x hx ↦ by
    rw [ewPDFReal_of_nonpos (not_lt.mp fun hpos ↦ hx hpos), zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hcongr : Set.EqOn (fun x : ℝ ↦ ewPDFReal a c 1 x * x ^ r)
      (fun x : ℝ ↦ a * c * x ^ (r + a - 1) * Real.exp (-c * x ^ a)) (Set.Ioi 0) := by
    intro x hx
    have hx_pos : 0 < x := hx
    dsimp only
    rw [ewPDFReal_of_pos ha hc one_pos hx_pos, sub_self, Real.rpow_zero, mul_one]
    have hrpow : x ^ (a - 1) * x ^ r = x ^ (r + a - 1) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    calc
      1 * a * c * x ^ (a - 1) * Real.exp (-c * x ^ a) * x ^ r
          = a * c * (x ^ (a - 1) * x ^ r) * Real.exp (-c * x ^ a) := by ring
      _ = a * c * x ^ (r + a - 1) * Real.exp (-c * x ^ a) := by rw [hrpow]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact integral_Ioi_scaled_weibull_rpow ha hc (by linarith)

private lemma lintegral_ewPDFReal_theta_one_mul_rpow {a c r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hr : 0 ≤ r) :
    (∫⁻ x : ℝ, ENNReal.ofReal (ewPDFReal a c 1 x * x ^ r)) =
      ENNReal.ofReal (Real.Gamma (1 + r / a) / c ^ (r / a)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_ewPDFReal_theta_one_mul_rpow ha hc hr)
    (Filter.Eventually.of_forall (ewPDFReal_mul_rpow_nonneg a c r)),
    integral_ewPDFReal_theta_one_mul_rpow ha hc hr]

private lemma integrable_and_integral_bgwProductMoment {a b₁ b₂ θ r s : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ r * p.2 ^ s) (bgwMeasure a b₁ b₂ θ) ∧
      (∫ p, p.1 ^ r * p.2 ^ s ∂bgwMeasure a b₁ b₂ θ) =
        (Real.Gamma (1 + r / a) * Real.Gamma (1 + s / a) /
          (b₁ ^ (r / a) * b₂ ^ (s / a))) *
          ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose θ (j + 1) /
            ((j + 1 : ℝ) ^ ((r + s) / a)) := by
  let C : ℝ :=
    Real.Gamma (1 + r / a) * Real.Gamma (1 + s / a) / (b₁ ^ (r / a) * b₂ ^ (s / a))
  let I : ℕ → ℝ := fun j ↦
    C * ((-1 : ℝ) ^ j * Ring.choose θ (j + 1) / ((j + 1 : ℝ) ^ ((r + s) / a)))
  have hC_nn : 0 ≤ C := by
    dsimp only [C]
    have hGr : 0 < Real.Gamma (1 + r / a) := Real.Gamma_pos_of_pos (by positivity)
    have hGs : 0 < Real.Gamma (1 + s / a) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hI_nn : ∀ j : ℕ, 0 ≤ I j := fun j ↦
    mul_nonneg hC_nn (div_nonneg (sibuyaTermNonneg hθ0.le hθ1 j) (by positivity))
  have hI_sum : Summable I :=
    (summable_bgwProductMoment_series ha hθ0 hθ1 hr hs).mul_left C
  let g : ℕ → ℝ × ℝ → ℝ := fun j p ↦
    ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
      (ewPDFReal a ((j + 1 : ℝ) * b₁) 1 p.1 * p.1 ^ r) *
      (ewPDFReal a ((j + 1 : ℝ) * b₂) 1 p.2 * p.2 ^ s)
  have hg_nn : ∀ j p, 0 ≤ g j p := fun j p ↦
    mul_nonneg (mul_nonneg (sibuyaTermNonneg hθ0.le hθ1 j)
      (ewPDFReal_mul_rpow_nonneg _ _ _ _)) (ewPDFReal_mul_rpow_nonneg _ _ _ _)
  have hg_sum : ∀ p : ℝ × ℝ,
      HasSum (fun j ↦ g j p) (bgwPDFReal a b₁ b₂ θ p.1 p.2 * (p.1 ^ r * p.2 ^ s)) := by
    intro p
    refine ((hasSum_bgwPDFReal_ewPDFReal ha hb₁ hb₂ hθ0 hθ1 p.1 p.2).mul_right
      (p.1 ^ r * p.2 ^ s)).congr_fun fun j ↦ ?_
    dsimp only [g]; ring
  have hlint :
      (∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (bgwPDFReal a b₁ b₂ θ p.1 p.2 * (p.1 ^ r * p.2 ^ s))
        ∂(volume.prod volume)) = ENNReal.ofReal (∑' j : ℕ, I j) := by
    have hpt : ∀ p : ℝ × ℝ,
        ENNReal.ofReal (bgwPDFReal a b₁ b₂ θ p.1 p.2 * (p.1 ^ r * p.2 ^ s)) =
          ∑' j : ℕ, ENNReal.ofReal (g j p) := fun p ↦ by
      rw [← (hg_sum p).tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hg_nn j p) (hg_sum p).summable
    simp_rw [hpt]
    rw [lintegral_tsum fun j ↦
      (by fun_prop : Measurable fun p ↦ ENNReal.ofReal (g j p)).aemeasurable]
    have hterm : ∀ j : ℕ,
        (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g j p) ∂(volume.prod volume)) =
          ENNReal.ofReal (I j) := by
      intro j
      have hjb₁ : 0 < (j + 1 : ℝ) * b₁ := mul_pos (Nat.cast_add_one_pos j) hb₁
      have hjb₂ : 0 < (j + 1 : ℝ) * b₂ := mul_pos (Nat.cast_add_one_pos j) hb₂
      have hsplit : ∀ p : ℝ × ℝ, ENNReal.ofReal (g j p) =
          ENNReal.ofReal ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
            (ENNReal.ofReal (ewPDFReal a ((j + 1 : ℝ) * b₁) 1 p.1 * p.1 ^ r) *
              ENNReal.ofReal (ewPDFReal a ((j + 1 : ℝ) * b₂) 1 p.2 * p.2 ^ s)) := fun p ↦ by
        dsimp only [g]
        rw [mul_assoc, ENNReal.ofReal_mul (sibuyaTermNonneg hθ0.le hθ1 j),
          ENNReal.ofReal_mul (ewPDFReal_mul_rpow_nonneg _ _ _ _)]
      simp_rw [hsplit]
      have hm₁ : Measurable (fun x : ℝ ↦
          ENNReal.ofReal (ewPDFReal a ((j + 1 : ℝ) * b₁) 1 x * x ^ r)) := by fun_prop
      have hm₂ : Measurable (fun y : ℝ ↦
          ENNReal.ofReal (ewPDFReal a ((j + 1 : ℝ) * b₂) 1 y * y ^ s)) := by fun_prop
      rw [lintegral_const_mul _ (by fun_prop : Measurable fun p : ℝ × ℝ ↦
          ENNReal.ofReal (ewPDFReal a ((j + 1 : ℝ) * b₁) 1 p.1 * p.1 ^ r) *
            ENNReal.ofReal (ewPDFReal a ((j + 1 : ℝ) * b₂) 1 p.2 * p.2 ^ s)),
        lintegral_prod_mul hm₁.aemeasurable hm₂.aemeasurable,
        lintegral_ewPDFReal_theta_one_mul_rpow ha hjb₁ hr,
        lintegral_ewPDFReal_theta_one_mul_rpow ha hjb₂ hs]
      have hGr_nn : 0 ≤ Real.Gamma (1 + r / a) / ((j + 1 : ℝ) * b₁) ^ (r / a) := by
        have := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + r / a)
        positivity
      rw [← ENNReal.ofReal_mul hGr_nn, ← ENNReal.ofReal_mul (sibuyaTermNonneg hθ0.le hθ1 j)]
      congr 1
      dsimp only [I, C]
      have hj_pos : (0 : ℝ) < (j + 1 : ℝ) := Nat.cast_add_one_pos j
      rw [Real.mul_rpow hj_pos.le hb₁.le, Real.mul_rpow hj_pos.le hb₂.le]
      have hj_add : (j + 1 : ℝ) ^ (r / a) * (j + 1 : ℝ) ^ (s / a) =
          (j + 1 : ℝ) ^ ((r + s) / a) := by
        rw [← Real.rpow_add hj_pos, add_div]
      have hb₁_ne : b₁ ^ (r / a) ≠ 0 := (Real.rpow_pos_of_pos hb₁ _).ne'
      have hb₂_ne : b₂ ^ (s / a) ≠ 0 := (Real.rpow_pos_of_pos hb₂ _).ne'
      have hjr_ne : (j + 1 : ℝ) ^ (r / a) ≠ 0 := (Real.rpow_pos_of_pos hj_pos _).ne'
      have hjs_ne : (j + 1 : ℝ) ^ (s / a) ≠ 0 := (Real.rpow_pos_of_pos hj_pos _).ne'
      have hjrs_ne : (j + 1 : ℝ) ^ ((r + s) / a) ≠ 0 := (Real.rpow_pos_of_pos hj_pos _).ne'
      field_simp [hb₁_ne, hb₂_ne, hjr_ne, hjs_ne, hjrs_ne]
      rw [← hj_add, mul_assoc]
    simp_rw [hterm]
    exact (ENNReal.ofReal_tsum_of_nonneg hI_nn hI_sum).symm
  have hprod_nn : ∀ p : ℝ × ℝ, 0 ≤ bgwPDFReal a b₁ b₂ θ p.1 p.2 * (p.1 ^ r * p.2 ^ s) := by
    intro p
    by_cases hp : 0 < p.1 ∧ 0 < p.2
    · exact mul_nonneg (bgwPDFReal_nonneg a b₁ b₂ θ p.1 p.2)
        (mul_nonneg (Real.rpow_nonneg hp.1.le r) (Real.rpow_nonneg hp.2.le s))
    · rcases not_and_or.mp hp with hx | hy
      · rw [bgwPDFReal_of_nonpos_left (not_lt.mp hx), zero_mul]
      · rw [bgwPDFReal_of_nonpos_right (not_lt.mp hy), zero_mul]
  have hmeas_prod : Measurable
      (fun p : ℝ × ℝ ↦ bgwPDFReal a b₁ b₂ θ p.1 p.2 * (p.1 ^ r * p.2 ^ s)) := by
    change Measurable (fun p : ℝ × ℝ ↦
      Function.uncurry (bgwPDFReal a b₁ b₂ θ) p * (p.1 ^ r * p.2 ^ s))
    fun_prop
  have hint_prod : Integrable
      (fun p : ℝ × ℝ ↦ bgwPDFReal a b₁ b₂ θ p.1 p.2 * (p.1 ^ r * p.2 ^ s))
      (volume.prod volume) := by
    refine ⟨hmeas_prod.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hprod_nn), hlint]
    exact ENNReal.ofReal_lt_top
  have hint_bgw : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ r * p.2 ^ s) (bgwMeasure a b₁ b₂ θ) := by
    rw [integrable_bgwMeasure_iff]
    simpa only [smul_eq_mul] using hint_prod
  refine ⟨hint_bgw, ?_⟩
  rw [integral_bgwMeasure_eq]
  simp only [smul_eq_mul]
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint_prod
    (Filter.Eventually.of_forall hprod_nn)
  rw [hlint] at hofReal
  have htoReal := congr_arg ENNReal.toReal hofReal
  rw [ENNReal.toReal_ofReal (integral_nonneg hprod_nn),
    ENNReal.toReal_ofReal (tsum_nonneg hI_nn)] at htoReal
  rw [htoReal]
  dsimp only [I]
  exact tsum_mul_left

/-- Joint power integrability of $(x, y) \mapsto x^r y^s$ under `bgwMeasure a b₁ b₂ θ` for
$a, b_1, b_2 > 0$, $0 < \theta \le 1$, and $r, s \ge 0$. -/
theorem integrable_rpow_mul_rpow_bgwMeasure {a b₁ b₂ θ r s : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ r * p.2 ^ s) (bgwMeasure a b₁ b₂ θ) :=
  (integrable_and_integral_bgwProductMoment ha hb₁ hb₂ hθ0 hθ1 hr hs).1

/-- Closed-form product moment $\mathbb{E}[X^r Y^s]$ of $\mathrm{BGW}(a, b_1, b_2, \theta)$ for
$a, b_1, b_2 > 0$, $0 < \theta \le 1$, and $r, s \ge 0$:
$$\mathbb{E}[X^r Y^s] = \frac{\Gamma(1 + r / a)\,\Gamma(1 + s / a)}{b_1^{r / a} b_2^{s / a}}
  \sum_{j=0}^\infty \frac{(-1)^j \binom{\theta}{j + 1}}{(j + 1)^{(r + s) / a}}.$$ -/
theorem integral_rpow_mul_rpow_bgwMeasure {a b₁ b₂ θ r s : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∫ p, p.1 ^ r * p.2 ^ s ∂bgwMeasure a b₁ b₂ θ) =
      (Real.Gamma (1 + r / a) * Real.Gamma (1 + s / a) /
        (b₁ ^ (r / a) * b₂ ^ (s / a))) *
        ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose θ (j + 1) /
          ((j + 1 : ℝ) ^ ((r + s) / a)) :=
  (integrable_and_integral_bgwProductMoment ha hb₁ hb₂ hθ0 hθ1 hr hs).2

/-- Natural-power product integrability of $(x, y) \mapsto x^r y^s$ under `bgeMeasure b₁ b₂ θ`
for $b_1, b_2 > 0$ and $0 < \theta \le 1$. -/
theorem integrable_pow_mul_pow_bgeMeasure {b₁ b₂ θ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (r s : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ r * p.2 ^ s) (bgeMeasure b₁ b₂ θ) := by
  rw [bgeMeasure_def]
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_rpow_bgwMeasure one_pos hb₁ hb₂ hθ0 hθ1
      (Nat.cast_nonneg r) (Nat.cast_nonneg s)

/-- Summability of the BGE product-moment series for $0 < \theta \le 1$ and
$r, s \in \mathbb{N}$. -/
theorem summable_bgeProductMoment_series {θ : ℝ} (b₁ b₂ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (r s : ℕ) :
    Summable (fun j : ℕ ↦ Ring.choose θ (j + 1) *
      ((-1 : ℝ) ^ j / (b₁ ^ r * b₂ ^ s * ((j + 1 : ℝ) ^ (r + s))))) := by
  have hs := (summable_bgwProductMoment_series one_pos hθ0 hθ1
    (Nat.cast_nonneg r) (Nat.cast_nonneg s)).mul_left ((b₁ ^ r * b₂ ^ s)⁻¹)
  refine hs.congr fun j ↦ ?_
  rw [div_one, show (r : ℝ) + (s : ℝ) = ((r + s : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Product moment $\mathbb{E}[X^r Y^s]$ of the bivariate generalized exponential distribution
$\mathrm{BGE}(b_1, b_2, \theta)$ ($a = 1$) for natural exponents $r, s \in \mathbb{N}$:
$$\mathbb{E}[X^r Y^s] = r!\,s! \sum_{j=0}^\infty \binom{\theta}{j + 1}
  \frac{(-1)^j}{b_1^r b_2^s (j + 1)^{r + s}}.$$ -/
theorem integral_pow_mul_pow_bgeMeasure {b₁ b₂ θ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (r s : ℕ) :
    (∫ p, p.1 ^ r * p.2 ^ s ∂bgeMeasure b₁ b₂ θ) =
      (Nat.factorial r : ℝ) * (Nat.factorial s : ℝ) *
        ∑' j : ℕ, Ring.choose θ (j + 1) *
          ((-1 : ℝ) ^ j / (b₁ ^ r * b₂ ^ s * ((j + 1 : ℝ) ^ (r + s)))) := by
  rw [bgeMeasure_def]
  have h := integral_rpow_mul_rpow_bgwMeasure one_pos hb₁ hb₂ hθ0 hθ1
    (Nat.cast_nonneg r) (Nat.cast_nonneg s)
  simp only [Real.rpow_natCast, div_one] at h
  rw [h, show (1 : ℝ) + (r : ℝ) = (r : ℝ) + 1 by ring,
    show (1 : ℝ) + (s : ℝ) = (s : ℝ) + 1 by ring,
    Real.Gamma_nat_eq_factorial r, Real.Gamma_nat_eq_factorial s,
    show (r : ℝ) + (s : ℝ) = ((r + s : ℕ) : ℝ) by push_cast; rfl]
  simp only [Real.rpow_natCast]
  rw [div_eq_mul_inv, mul_assoc ((Nat.factorial r : ℝ) * (Nat.factorial s : ℝ)), ← tsum_mul_left]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Integrability of $(x, y) \mapsto x y$ under `bgeMeasure b₁ b₂ θ` for $b_1, b_2 > 0$ and
$0 < \theta \le 1$. -/
theorem integrable_mul_bgeMeasure {b₁ b₂ θ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (bgeMeasure b₁ b₂ θ) := by
  simpa only [pow_one] using integrable_pow_mul_pow_bgeMeasure hb₁ hb₂ hθ0 hθ1 1 1

/-- Cross-product expectation $\mathbb{E}[X Y]$ of $\mathrm{BGE}(b_1, b_2, \theta)$ ($a = 1$,
$r = s = 1$):
$$\mathbb{E}[X Y] = \sum_{j=0}^\infty \binom{\theta}{j + 1}
  \frac{(-1)^j}{b_1 b_2 (j + 1)^2}.$$ -/
theorem integral_mul_bgeMeasure {b₁ b₂ θ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (∫ p, p.1 * p.2 ∂bgeMeasure b₁ b₂ θ) =
      ∑' j : ℕ, Ring.choose θ (j + 1) *
        ((-1 : ℝ) ^ j / (b₁ * b₂ * ((j + 1 : ℝ) ^ 2))) := by
  have h := integral_pow_mul_pow_bgeMeasure hb₁ hb₂ hθ0 hθ1 1 1
  simpa only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, one_mul] using h

/-- Summability of the BGR cross-product moment series for $0 < \theta \le 1$. -/
theorem summable_bgrProductMoment_series {θ : ℝ} (b₁ b₂ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Summable (fun j : ℕ ↦ Ring.choose θ (j + 1) *
      ((-1 : ℝ) ^ j / (Real.sqrt (b₁ * b₂) * (j + 1 : ℝ)))) := by
  have hs := (summable_bgwProductMoment_series two_pos hθ0 hθ1 zero_le_one zero_le_one).mul_left
    ((Real.sqrt (b₁ * b₂))⁻¹)
  refine hs.congr fun j ↦ ?_
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Integrability of $(x, y) \mapsto x y$ under `bgrMeasure b₁ b₂ θ` for $b_1, b_2 > 0$ and
$0 < \theta \le 1$. -/
theorem integrable_mul_bgrMeasure {b₁ b₂ θ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (bgrMeasure b₁ b₂ θ) := by
  rw [bgrMeasure_def]
  simpa only [Real.rpow_one] using
    integrable_rpow_mul_rpow_bgwMeasure two_pos hb₁ hb₂ hθ0 hθ1 zero_le_one zero_le_one

/-- Cross-product expectation $\mathbb{E}[X Y]$ of the bivariate generalized Rayleigh distribution
$\mathrm{BGR}(b_1, b_2, \theta)$ ($a = 2$, $r = s = 1$):
$$\mathbb{E}[X Y] = \frac{\pi}{4} \sum_{j=0}^\infty \binom{\theta}{j + 1}
  \frac{(-1)^j}{\sqrt{b_1 b_2}\,(j + 1)}.$$ -/
theorem integral_mul_bgrMeasure {b₁ b₂ θ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (∫ p, p.1 * p.2 ∂bgrMeasure b₁ b₂ θ) =
      (Real.pi / 4) * ∑' j : ℕ, Ring.choose θ (j + 1) *
        ((-1 : ℝ) ^ j / (Real.sqrt (b₁ * b₂) * (j + 1 : ℝ))) := by
  rw [bgrMeasure_def]
  have h := integral_rpow_mul_rpow_bgwMeasure two_pos hb₁ hb₂ hθ0 hθ1 zero_le_one zero_le_one
  simp only [Real.rpow_one] at h
  have hGamma : Real.Gamma (1 + 1 / (2 : ℝ)) = Real.sqrt Real.pi / 2 := by
    rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hGamma_sq : Real.Gamma (1 + 1 / (2 : ℝ)) * Real.Gamma (1 + 1 / (2 : ℝ)) =
      Real.pi / 4 := by
    rw [hGamma]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_nonneg
    linarith
  have hsqrt : b₁ ^ (1 / (2 : ℝ)) * b₂ ^ (1 / (2 : ℝ)) = Real.sqrt (b₁ * b₂) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hb₁.le]
  rw [h, hGamma_sq, hsqrt, show ((1 : ℝ) + 1) / 2 = 1 by norm_num]
  simp only [Real.rpow_one]
  rw [div_eq_mul_inv, mul_assoc (Real.pi / 4), ← tsum_mul_left]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-! ### 2. Marginal moments, variances, and Pearson correlation -/

/-- Closed-form $r$-th raw moment functional of an $\mathrm{EW}(a, b, \theta)$ marginal:
$$A(a, b, \theta, r) = \frac{\theta\,\Gamma(1 + r / a)}{b^{r / a}}
  \sum_{j=0}^\infty \binom{\theta - 1}{j} \frac{(-1)^j}{(j + 1)^{1 + r / a}}.$$ -/
def bgwMarginalMoment (a b θ r : ℝ) : ℝ :=
  θ * Real.Gamma (1 + r / a) / b ^ (r / a) *
    ∑' j : ℕ, Ring.choose (θ - 1) j * ((-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ (1 + r / a)))

/-- Unapplied definitional equality for `bgwMarginalMoment`. -/
theorem bgwMarginalMoment_def :
    bgwMarginalMoment = fun a b θ r ↦
      θ * Real.Gamma (1 + r / a) / b ^ (r / a) *
        ∑' j : ℕ, Ring.choose (θ - 1) j * ((-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ (1 + r / a))) := by
  rfl

/-- Pointwise evaluation of `bgwMarginalMoment`. -/
@[simp, grind =]
theorem bgwMarginalMoment_apply (a b θ r : ℝ) :
    bgwMarginalMoment a b θ r =
      θ * Real.Gamma (1 + r / a) / b ^ (r / a) *
        ∑' j : ℕ, Ring.choose (θ - 1) j * ((-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ (1 + r / a))) := by
  rfl

/-- Summability of the shifted binomial series in `bgwMarginalMoment` for $a > 0$,
$0 < \theta \le 1$, and $r \ge 0$. -/
theorem summable_bgwMarginalMoment_series {a θ r : ℝ}
    (ha : 0 < a) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr : 0 ≤ r) :
    Summable (fun j : ℕ ↦
      Ring.choose (θ - 1) j * ((-1 : ℝ) ^ j / ((j + 1 : ℝ) ^ (1 + r / a)))) := by
  have hs := (summable_bgwProductMoment_series ha hθ0 hθ1 hr le_rfl).mul_left θ⁻¹
  refine hs.congr fun j ↦ ?_
  rw [add_zero]
  have hj : (0 : ℝ) < (j + 1 : ℝ) := Nat.cast_add_one_pos j
  have hmc : θ * Ring.choose (θ - 1) j = (j + 1 : ℝ) * Ring.choose θ (j + 1) := by
    have hfac : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
      descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_X,
      Polynomial.smeval_comp, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one,
      npow_one, npow_zero, one_smul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp [hfac, hj.ne']
  have hmc' : Ring.choose (θ - 1) j = (j + 1 : ℝ) * Ring.choose θ (j + 1) / θ := by
    rw [eq_div_iff hθ0.ne', mul_comm, hmc]
  have hrpow : (j + 1 : ℝ) ^ (1 + r / a) = (j + 1 : ℝ) * (j + 1 : ℝ) ^ (r / a) := by
    rw [Real.rpow_add hj, Real.rpow_one]
  have hjr_ne : (j + 1 : ℝ) ^ (r / a) ≠ 0 := (Real.rpow_pos_of_pos hj _).ne'
  rw [hmc', hrpow]
  field_simp [hθ0.ne', hj.ne', hjr_ne]

/-- Identification of the $r$-th moment of `ProbabilityTheory.ewMeasure a b θ` with
`bgwMarginalMoment a b θ r` for $a, b > 0$, $0 < \theta \le 1$, and $r \ge 0$. -/
theorem integral_rpow_ewMeasure_eq_bgwMarginalMoment {a b θ r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr : 0 ≤ r) :
    (∫ x, x ^ r ∂ewMeasure a b θ) = bgwMarginalMoment a b θ r := by
  rw [integral_rpow_ewMeasure_eq_choose_sub_one ha hb hθ0 hθ1 hr, bgwMarginalMoment_apply]
  congr 1
  refine tsum_congr fun j ↦ ?_
  ring

/-- Integrability of $p \mapsto p.1^r$ under `bgwMeasure a b₁ b₂ θ` for $a, b_1, b_2 > 0$,
$0 < \theta \le 1$, and $r \ge 0$. -/
theorem integrable_fst_rpow_bgwMeasure {a b₁ b₂ θ r : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr : 0 ≤ r) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ r) (bgwMeasure a b₁ b₂ θ) := by
  have h := integrable_rpow_ewMeasure ha hb₁ hθ0 hθ1 hr
  rw [← fst_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1, Measure.fst,
    integrable_map_measure (by fun_prop) measurable_fst.aemeasurable] at h
  exact h

/-- Integrability of $p \mapsto p.2^r$ under `bgwMeasure a b₁ b₂ θ` for $a, b_1, b_2 > 0$,
$0 < \theta \le 1$, and $r \ge 0$. -/
theorem integrable_snd_rpow_bgwMeasure {a b₁ b₂ θ r : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr : 0 ≤ r) :
    Integrable (fun p : ℝ × ℝ ↦ p.2 ^ r) (bgwMeasure a b₁ b₂ θ) := by
  have h := integrable_rpow_ewMeasure ha hb₂ hθ0 hθ1 hr
  rw [← snd_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1, Measure.snd,
    integrable_map_measure (by fun_prop) measurable_snd.aemeasurable] at h
  exact h

/-- First marginal raw moment $\mathbb{E}[X^r] = A(a, b_1, \theta, r)$ under
`bgwMeasure a b₁ b₂ θ` for $a, b_1, b_2 > 0$, $0 < \theta \le 1$, and $r \ge 0$. -/
theorem integral_fst_rpow_bgwMeasure {a b₁ b₂ θ r : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr : 0 ≤ r) :
    (∫ p, p.1 ^ r ∂bgwMeasure a b₁ b₂ θ) = bgwMarginalMoment a b₁ θ r := by
  rw [← integral_rpow_ewMeasure_eq_bgwMarginalMoment ha hb₁ hθ0 hθ1 hr,
    ← fst_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1, Measure.fst,
    integral_map measurable_fst.aemeasurable (by fun_prop)]

/-- Second marginal raw moment $\mathbb{E}[Y^s] = A(a, b_2, \theta, s)$ under
`bgwMeasure a b₁ b₂ θ` for $a, b_1, b_2 > 0$, $0 < \theta \le 1$, and $s \ge 0$. -/
theorem integral_snd_rpow_bgwMeasure {a b₁ b₂ θ s : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hs : 0 ≤ s) :
    (∫ p, p.2 ^ s ∂bgwMeasure a b₁ b₂ θ) = bgwMarginalMoment a b₂ θ s := by
  rw [← integral_rpow_ewMeasure_eq_bgwMarginalMoment ha hb₂ hθ0 hθ1 hs,
    ← snd_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1, Measure.snd,
    integral_map measurable_snd.aemeasurable (by fun_prop)]

/-- Square-integrability (`MemLp` of exponent $2$) of `Prod.fst` under `bgwMeasure a b₁ b₂ θ` at
valid parameters. -/
theorem memLp_fst_bgwMeasure {a b₁ b₂ θ : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (bgwMeasure a b₁ b₂ θ) := by
  rw [memLp_two_iff_integrable_sq measurable_fst.aestronglyMeasurable]
  simpa only [Real.rpow_ofNat] using
    integrable_fst_rpow_bgwMeasure ha hb₁ hb₂ hθ0 hθ1 (by norm_num : (0 : ℝ) ≤ 2)

/-- Square-integrability (`MemLp` of exponent $2$) of `Prod.snd` under `bgwMeasure a b₁ b₂ θ` at
valid parameters. -/
theorem memLp_snd_bgwMeasure {a b₁ b₂ θ : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (bgwMeasure a b₁ b₂ θ) := by
  rw [memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable]
  simpa only [Real.rpow_ofNat] using
    integrable_snd_rpow_bgwMeasure ha hb₁ hb₂ hθ0 hθ1 (by norm_num : (0 : ℝ) ≤ 2)

/-- Variance of `Prod.fst` under `bgwMeasure a b₁ b₂ θ` in terms of `bgwMarginalMoment`:
$\mathrm{Var}(X) = A(a, b_1, \theta, 2) - A(a, b_1, \theta, 1)^2$. -/
theorem variance_fst_bgwMeasure {a b₁ b₂ θ : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Var[Prod.fst; bgwMeasure a b₁ b₂ θ] =
      bgwMarginalMoment a b₁ θ 2 - bgwMarginalMoment a b₁ θ 1 ^ 2 := by
  have := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  rw [variance_eq_sub (memLp_fst_bgwMeasure ha hb₁ hb₂ hθ0 hθ1)]
  have h1 : (∫ p : ℝ × ℝ, p.1 ∂bgwMeasure a b₁ b₂ θ) = bgwMarginalMoment a b₁ θ 1 := by
    simpa only [Real.rpow_one] using
      integral_fst_rpow_bgwMeasure ha hb₁ hb₂ hθ0 hθ1 zero_le_one
  have h2 : (∫ p : ℝ × ℝ, (Prod.fst ^ 2) p ∂bgwMeasure a b₁ b₂ θ) =
      bgwMarginalMoment a b₁ θ 2 := by
    simpa only [Pi.pow_apply, Real.rpow_ofNat] using
      integral_fst_rpow_bgwMeasure ha hb₁ hb₂ hθ0 hθ1 (by norm_num : (0 : ℝ) ≤ 2)
  rw [h2, h1]

/-- Variance of `Prod.snd` under `bgwMeasure a b₁ b₂ θ` in terms of `bgwMarginalMoment`:
$\mathrm{Var}(Y) = A(a, b_2, \theta, 2) - A(a, b_2, \theta, 1)^2$. -/
theorem variance_snd_bgwMeasure {a b₁ b₂ θ : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Var[Prod.snd; bgwMeasure a b₁ b₂ θ] =
      bgwMarginalMoment a b₂ θ 2 - bgwMarginalMoment a b₂ θ 1 ^ 2 := by
  have := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  rw [variance_eq_sub (memLp_snd_bgwMeasure ha hb₁ hb₂ hθ0 hθ1)]
  have h1 : (∫ p : ℝ × ℝ, p.2 ∂bgwMeasure a b₁ b₂ θ) = bgwMarginalMoment a b₂ θ 1 := by
    simpa only [Real.rpow_one] using
      integral_snd_rpow_bgwMeasure ha hb₁ hb₂ hθ0 hθ1 zero_le_one
  have h2 : (∫ p : ℝ × ℝ, (Prod.snd ^ 2) p ∂bgwMeasure a b₁ b₂ θ) =
      bgwMarginalMoment a b₂ θ 2 := by
    simpa only [Pi.pow_apply, Real.rpow_ofNat] using
      integral_snd_rpow_bgwMeasure ha hb₁ hb₂ hθ0 hθ1 (by norm_num : (0 : ℝ) ≤ 2)
  rw [h2, h1]

/-- Strict positivity of the first marginal variance $\mathrm{Var}(X) > 0$ under
`bgwMeasure a b₁ b₂ θ` at valid parameters. -/
theorem variance_fst_bgwMeasure_pos {a b₁ b₂ θ : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    0 < Var[Prod.fst; bgwMeasure a b₁ b₂ θ] := by
  let μ := bgwMeasure a b₁ b₂ θ
  have := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  have hX := memLp_fst_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  refine (variance_nonneg Prod.fst μ).lt_of_ne' fun hzero ↦ ?_
  set c : ℝ := ∫ p, p.1 ∂μ
  have h_ae : ∀ᵐ p ∂μ, p.1 = c := ae_eq_integral_of_variance_eq_zero hX hzero
  have hcompl : μ.fst ({c}ᶜ) = 0 := by
    rw [Measure.fst, Measure.map_apply measurable_fst (measurableSet_singleton c).compl]
    exact ae_iff.mp h_ae
  have hsing : μ.fst {c} = 0 := measure_singleton c
  have hprob : IsProbabilityMeasure μ.fst := by
    dsimp only [μ]
    rw [fst_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1]
    exact isProbabilityMeasure_ewMeasure ha hb₁ hθ0
  have huniv : μ.fst Set.univ = 0 := by
    rw [← Set.union_compl_self {c}]
    exact le_antisymm ((measure_union_le {c} ({c}ᶜ)).trans (by simp [hsing, hcompl])) zero_le
  exact one_ne_zero (hprob.measure_univ.symm.trans huniv)

/-- Strict positivity of the second marginal variance $\mathrm{Var}(Y) > 0$ under
`bgwMeasure a b₁ b₂ θ` at valid parameters. -/
theorem variance_snd_bgwMeasure_pos {a b₁ b₂ θ : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    0 < Var[Prod.snd; bgwMeasure a b₁ b₂ θ] := by
  let μ := bgwMeasure a b₁ b₂ θ
  have := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  have hY := memLp_snd_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  refine (variance_nonneg Prod.snd μ).lt_of_ne' fun hzero ↦ ?_
  set c : ℝ := ∫ p, p.2 ∂μ
  have h_ae : ∀ᵐ p ∂μ, p.2 = c := ae_eq_integral_of_variance_eq_zero hY hzero
  have hcompl : μ.snd ({c}ᶜ) = 0 := by
    rw [Measure.snd, Measure.map_apply measurable_snd (measurableSet_singleton c).compl]
    exact ae_iff.mp h_ae
  have hsing : μ.snd {c} = 0 := measure_singleton c
  have hprob : IsProbabilityMeasure μ.snd := by
    dsimp only [μ]
    rw [snd_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1]
    exact isProbabilityMeasure_ewMeasure ha hb₂ hθ0
  have huniv : μ.snd Set.univ = 0 := by
    rw [← Set.union_compl_self {c}]
    exact le_antisymm ((measure_union_le {c} ({c}ᶜ)).trans (by simp [hsing, hcompl])) zero_le
  exact one_ne_zero (hprob.measure_univ.symm.trans huniv)

/-- Closed-form covariance $\mathrm{Cov}(X, Y)$ of `Prod.fst` and `Prod.snd` under
`bgwMeasure a b₁ b₂ θ` at valid parameters. -/
theorem covariance_fst_snd_bgwMeasure {a b₁ b₂ θ : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    cov[Prod.fst, Prod.snd; bgwMeasure a b₁ b₂ θ] =
      (Real.Gamma (1 + 1 / a) * Real.Gamma (1 + 1 / a) / (b₁ ^ (1 / a) * b₂ ^ (1 / a))) *
        (∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose θ (j + 1) / ((j + 1 : ℝ) ^ (2 / a))) -
        bgwMarginalMoment a b₁ θ 1 * bgwMarginalMoment a b₂ θ 1 := by
  have := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  rw [covariance_eq_sub (memLp_fst_bgwMeasure ha hb₁ hb₂ hθ0 hθ1)
    (memLp_snd_bgwMeasure ha hb₁ hb₂ hθ0 hθ1)]
  have hXY :
      (∫ p : ℝ × ℝ,
        ((Prod.fst : ℝ × ℝ → ℝ) * (Prod.snd : ℝ × ℝ → ℝ)) p ∂bgwMeasure a b₁ b₂ θ) =
        (Real.Gamma (1 + 1 / a) * Real.Gamma (1 + 1 / a) / (b₁ ^ (1 / a) * b₂ ^ (1 / a))) *
          ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose θ (j + 1) / ((j + 1 : ℝ) ^ (2 / a)) := by
    have h := integral_rpow_mul_rpow_bgwMeasure ha hb₁ hb₂ hθ0 hθ1 zero_le_one zero_le_one
    simpa only [Pi.mul_apply, Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num] using h
  have hX : (∫ p : ℝ × ℝ, p.1 ∂bgwMeasure a b₁ b₂ θ) = bgwMarginalMoment a b₁ θ 1 := by
    simpa only [Real.rpow_one] using
      integral_fst_rpow_bgwMeasure ha hb₁ hb₂ hθ0 hθ1 zero_le_one
  have hY : (∫ p : ℝ × ℝ, p.2 ∂bgwMeasure a b₁ b₂ θ) = bgwMarginalMoment a b₂ θ 1 := by
    simpa only [Real.rpow_one] using
      integral_snd_rpow_bgwMeasure ha hb₁ hb₂ hθ0 hθ1 zero_le_one
  rw [hXY, hX, hY]

/-- Closed-form Pearson correlation coefficient `ProbabilityTheory.pearsonCorr` of `Prod.fst` and
`Prod.snd` under `bgwMeasure a b₁ b₂ θ` for $a, b_1, b_2 > 0$ and $0 < \theta \le 1$. -/
theorem pearsonCorr_fst_snd_bgwMeasure {a b₁ b₂ θ : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    pearsonCorr Prod.fst Prod.snd (bgwMeasure a b₁ b₂ θ) =
      ((Real.Gamma (1 + 1 / a) * Real.Gamma (1 + 1 / a) / (b₁ ^ (1 / a) * b₂ ^ (1 / a))) *
          (∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose θ (j + 1) / ((j + 1 : ℝ) ^ (2 / a))) -
        bgwMarginalMoment a b₁ θ 1 * bgwMarginalMoment a b₂ θ 1) /
      (Real.sqrt (bgwMarginalMoment a b₁ θ 2 - bgwMarginalMoment a b₁ θ 1 ^ 2) *
        Real.sqrt (bgwMarginalMoment a b₂ θ 2 - bgwMarginalMoment a b₂ θ 1 ^ 2)) := by
  rw [pearsonCorr_def, covariance_fst_snd_bgwMeasure ha hb₁ hb₂ hθ0 hθ1,
    variance_fst_bgwMeasure ha hb₁ hb₂ hθ0 hθ1, variance_snd_bgwMeasure ha hb₁ hb₂ hθ0 hθ1]

/-- At $\theta = 1$ with $a, b_1, b_2 > 0$, the Pearson correlation between `Prod.fst` and
`Prod.snd` under `bgwMeasure a b₁ b₂ 1` vanishes, reflecting independence. -/
theorem pearsonCorr_fst_snd_bgwMeasure_theta_one {a b₁ b₂ : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    pearsonCorr Prod.fst Prod.snd (bgwMeasure a b₁ b₂ 1) = 0 :=
  (indepFun_fst_snd_bgwMeasure_theta_one ha hb₁ hb₂).pearsonCorr_eq_zero
    (memLp_fst_bgwMeasure ha hb₁ hb₂ one_pos le_rfl)
    (memLp_snd_bgwMeasure ha hb₁ hb₂ one_pos le_rfl)

/-! ### 3. Minimum order statistic and stress-strength reliability -/

/-- Diagonal specialization of `bgwSurvival`: $S(s, s) = S_{\mathrm{EW}(a, b_1 + b_2, \theta)}(s)$
across all $s \in \mathbb{R}$. -/
theorem bgwSurvival_diag_eq_ewSurvival (a b₁ b₂ θ s : ℝ) :
    bgwSurvival a b₁ b₂ θ s s = ewSurvival a (b₁ + b₂) θ s := by
  by_cases hs : 0 ≤ s
  · rw [bgwSurvival_of_nonneg hs hs, ewSurvival_of_nonneg hs, bgwZ_apply]
    congr 2; congr 1; congr 1; ring
  · rw [bgwSurvival_of_neg_neg (not_le.mp hs) (not_le.mp hs), ewSurvival_of_neg (not_le.mp hs)]

/-- Survival probability of $\min(X, Y)$ under `bgwMeasure a b₁ b₂ θ` equals both
`bgwSurvival a b₁ b₂ θ s s` and `ewSurvival a (b₁ + b₂) θ s` across all $s \in \mathbb{R}$. -/
theorem measureReal_lt_min_bgwMeasure {a b₁ b₂ θ : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (s : ℝ) :
    (bgwMeasure a b₁ b₂ θ).real {p : ℝ × ℝ | s < min p.1 p.2} =
      ewSurvival a (b₁ + b₂) θ s := by
  have hset : {p : ℝ × ℝ | s < min p.1 p.2} = Set.Ioi s ×ˢ Set.Ioi s := by
    ext ⟨x, y⟩; simp [lt_min_iff]
  rw [hset, ← jointSurvival_def, jointSurvival_bgwMeasure_eq ha hb₁ hb₂ hθ0 hθ1 s s,
    bgwSurvival_diag_eq_ewSurvival]

/-- Pushforward distribution of the minimum order statistic $\min(X, Y)$ under
`bgwMeasure a b₁ b₂ θ` equals `ProbabilityTheory.ewMeasure a (b₁ + b₂) θ` for
$a, b_1, b_2 > 0$ and $0 < \theta \le 1$. -/
theorem map_min_bgwMeasure_eq_ewMeasure {a b₁ b₂ θ : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgwMeasure a b₁ b₂ θ).map (fun p : ℝ × ℝ ↦ min p.1 p.2) =
      ewMeasure a (b₁ + b₂) θ := by
  let f : ℝ × ℝ → ℝ := fun p ↦ min p.1 p.2
  have hf : Measurable f := measurable_fst.min measurable_snd
  have hpB := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  have hpMap : IsProbabilityMeasure ((bgwMeasure a b₁ b₂ θ).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr hpB
  have hpEW : IsProbabilityMeasure (ewMeasure a (b₁ + b₂) θ) :=
    isProbabilityMeasure_ewMeasure ha (add_pos hb₁ hb₂) hθ0
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun s ↦ ?_)
  have h1 := Measure.measureReal_Ioi_eq_one_sub_cdf ((bgwMeasure a b₁ b₂ θ).map f) s
  rw [map_measureReal_apply hf measurableSet_Ioi] at h1
  change (bgwMeasure a b₁ b₂ θ).real {p : ℝ × ℝ | s < min p.1 p.2} = _ at h1
  rw [measureReal_lt_min_bgwMeasure ha hb₁ hb₂ hθ0 hθ1 s, ewSurvival_eq_one_sub_ewCDF,
    ← cdf_ewMeasure_eq ha (add_pos hb₁ hb₂) hθ0 s] at h1
  linarith

private lemma ewMeasure_theta_one_Iio {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (y : ℝ) :
    ewMeasure a c 1 (Set.Iio y) = ENNReal.ofReal (ewCDF a c 1 y) := by
  have := isProbabilityMeasure_ewMeasure ha hc one_pos
  have hsub : Set.Iic y \ Set.Iio y ⊆ {y} := fun t ht ↦
    Set.mem_singleton_iff.mpr (le_antisymm ht.1 (not_lt.mp ht.2))
  have hnull : ewMeasure a c 1 (Set.Iic y \ Set.Iio y) = 0 :=
    measure_mono_null hsub (measure_singleton y)
  have hIio_eq : ewMeasure a c 1 (Set.Iio y) = ewMeasure a c 1 (Set.Iic y) := by
    have hunion : Set.Iio y ∪ (Set.Iic y \ Set.Iio y) = Set.Iic y :=
      Set.union_sdiff_cancel Set.Iio_subset_Iic_self
    have hle := measure_union_le (μ := ewMeasure a c 1) (Set.Iio y) (Set.Iic y \ Set.Iio y)
    rw [hunion, hnull, add_zero] at hle
    exact le_antisymm (measure_mono Set.Iio_subset_Iic_self) hle
  rw [hIio_eq, ← ofReal_measureReal]
  have hcdf : (ewMeasure a c 1).real (Set.Iic y) = ewCDF a c 1 y := by
    have hcompl : (ewMeasure a c 1).real (Set.Ioi y) + (ewMeasure a c 1).real (Set.Iic y) = 1 := by
      rw [← Set.compl_Ioi]
      exact probReal_add_probReal_compl measurableSet_Ioi
    linarith [Measure.measureReal_Ioi_eq_one_sub_cdf (ewMeasure a c 1) y,
      cdf_ewMeasure_eq ha hc one_pos y]
  rw [hcdf]

private lemma lintegral_lt_ewPDF_theta_one {a c₁ c₂ : ℝ}
    (ha : 0 < a) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∫⁻ p in {p : ℝ × ℝ | p.1 < p.2}, ewPDF a c₁ 1 p.1 * ewPDF a c₂ 1 p.2 ∂(volume.prod volume)) =
      ENNReal.ofReal (1 - c₂ / (c₁ + c₂)) := by
  let S : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  have hmF : Measurable (fun p : ℝ × ℝ ↦ ewPDF a c₁ 1 p.1 * ewPDF a c₂ 1 p.2) :=
    ((measurable_ewPDF a c₁ 1).comp measurable_fst).mul
      ((measurable_ewPDF a c₂ 1).comp measurable_snd)
  rw [← lintegral_indicator hS, lintegral_prod_symm _ (hmF.indicator hS).aemeasurable]
  have hinner : ∀ y : ℝ,
      (∫⁻ x : ℝ, S.indicator (fun p : ℝ × ℝ ↦ ewPDF a c₁ 1 p.1 * ewPDF a c₂ 1 p.2) (x, y)) =
        ENNReal.ofReal (ewCDF a c₁ 1 y * ewPDFReal a c₂ 1 y) := by
    intro y
    have hind : (fun x : ℝ ↦
        S.indicator (fun p : ℝ × ℝ ↦ ewPDF a c₁ 1 p.1 * ewPDF a c₂ 1 p.2) (x, y)) =
        (Set.Iio y).indicator (fun x : ℝ ↦ ewPDF a c₁ 1 x * ewPDF a c₂ 1 y) := by
      ext x; by_cases hxy : x < y <;> simp [S, hxy]
    have hc_nn : 0 ≤ ewCDF a c₁ 1 y := by
      rw [← cdf_ewMeasure_eq ha hc₁ one_pos y]
      exact cdf_nonneg _ _
    rw [hind, lintegral_indicator measurableSet_Iio,
      lintegral_mul_const _ (measurable_ewPDF a c₁ 1),
      ← withDensity_apply _ measurableSet_Iio, ← ewMeasure_def,
      ewMeasure_theta_one_Iio ha hc₁ y, ewPDF_eq_ofReal,
      ← ENNReal.ofReal_mul hc_nn]
  simp_rw [hinner]
  have hdecomp : (fun y : ℝ ↦ ewCDF a c₁ 1 y * ewPDFReal a c₂ 1 y) =
      fun y : ℝ ↦ ewPDFReal a c₂ 1 y -
        (c₂ / (c₁ + c₂)) * ewPDFReal a (c₁ + c₂) 1 y := by
    ext y
    by_cases hy : 0 < y
    · rw [ewCDF_of_nonneg hy.le, Real.rpow_one, ewPDFReal_of_pos ha hc₂ one_pos hy,
        ewPDFReal_of_pos ha (add_pos hc₁ hc₂) one_pos hy]
      simp only [sub_self, Real.rpow_zero, mul_one]
      have hexp : Real.exp (-(c₁ + c₂) * y ^ a) =
          Real.exp (-c₁ * y ^ a) * Real.exp (-c₂ * y ^ a) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      have hsum_ne : c₁ + c₂ ≠ 0 := (add_pos hc₁ hc₂).ne'
      field_simp [hsum_ne]
    · rw [ewPDFReal_of_nonpos (not_lt.mp hy), ewPDFReal_of_nonpos (not_lt.mp hy),
        mul_zero, mul_zero, sub_zero]
  have hnn : ∀ y : ℝ, 0 ≤ ewCDF a c₁ 1 y * ewPDFReal a c₂ 1 y := fun y ↦ by
    have hc_nn : 0 ≤ ewCDF a c₁ 1 y := by
      rw [← cdf_ewMeasure_eq ha hc₁ one_pos y]
      exact cdf_nonneg _ _
    exact mul_nonneg hc_nn (ewPDFReal_nonneg a c₂ 1 y)
  have hint : Integrable (fun y : ℝ ↦ ewCDF a c₁ 1 y * ewPDFReal a c₂ 1 y) := by
    rw [hdecomp]
    exact (integrable_ewPDFReal a c₂ 1).sub
      ((integrable_ewPDFReal a (c₁ + c₂) 1).const_mul (c₂ / (c₁ + c₂)))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
    hdecomp, integral_sub (integrable_ewPDFReal a c₂ 1)
      ((integrable_ewPDFReal a (c₁ + c₂) 1).const_mul _),
    integral_const_mul, integral_ewPDFReal ha hc₂ one_pos,
    integral_ewPDFReal ha (add_pos hc₁ hc₂) one_pos, mul_one]

/-- Stress-strength reliability $\mathbb{P}(X < Y) = b_1 / (b_1 + b_2)$ for
$(X, Y) \sim \mathrm{BGW}(a, b_1, b_2, \theta)$ across all $a, b_1, b_2 > 0$ and
$0 < \theta \le 1$. -/
theorem measureReal_lt_bgwMeasure {a b₁ b₂ θ : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgwMeasure a b₁ b₂ θ).real {p : ℝ × ℝ | p.1 < p.2} = b₁ / (b₁ + b₂) := by
  let S : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  suffices hlin : bgwMeasure a b₁ b₂ θ S = ENNReal.ofReal (b₁ / (b₁ + b₂)) by
    rw [measureReal_def, hlin, ENNReal.toReal_ofReal (by positivity)]
  rw [bgwMeasure_def, withDensity_apply _ hS]
  let g : ℕ → ℝ × ℝ → ℝ := fun j p ↦
    ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
      ewPDFReal a ((j + 1 : ℝ) * b₁) 1 p.1 * ewPDFReal a ((j + 1 : ℝ) * b₂) 1 p.2
  have hg_nn : ∀ j p, 0 ≤ g j p := fun j p ↦
    mul_nonneg (mul_nonneg (sibuyaTermNonneg hθ0.le hθ1 j) (ewPDFReal_nonneg _ _ _ _))
      (ewPDFReal_nonneg _ _ _ _)
  have hofReal : ∀ p : ℝ × ℝ, bgwPDF a b₁ b₂ θ p = ∑' j, ENNReal.ofReal (g j p) := fun p ↦ by
    rw [bgwPDF_def, ← (hasSum_bgwPDFReal_ewPDFReal ha hb₁ hb₂ hθ0 hθ1 p.1 p.2).tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hg_nn j p)
      (hasSum_bgwPDFReal_ewPDFReal ha hb₁ hb₂ hθ0 hθ1 p.1 p.2).summable
  simp_rw [hofReal]
  rw [lintegral_tsum fun j ↦
    (by fun_prop : Measurable fun p ↦ ENNReal.ofReal (g j p)).aemeasurable]
  have hterm : ∀ j : ℕ,
      (∫⁻ p in S, ENNReal.ofReal (g j p) ∂(volume.prod volume)) =
        ENNReal.ofReal (((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) * (b₁ / (b₁ + b₂))) := by
    intro j
    have hjb₁ : 0 < (j + 1 : ℝ) * b₁ := mul_pos (Nat.cast_add_one_pos j) hb₁
    have hjb₂ : 0 < (j + 1 : ℝ) * b₂ := mul_pos (Nat.cast_add_one_pos j) hb₂
    have hsplit : ∀ p : ℝ × ℝ, ENNReal.ofReal (g j p) =
        ENNReal.ofReal ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
          (ewPDF a ((j + 1 : ℝ) * b₁) 1 p.1 * ewPDF a ((j + 1 : ℝ) * b₂) 1 p.2) := fun p ↦ by
      dsimp only [g]
      rw [ewPDF_eq_ofReal, ewPDF_eq_ofReal, mul_assoc,
        ENNReal.ofReal_mul (sibuyaTermNonneg hθ0.le hθ1 j),
        ENNReal.ofReal_mul (ewPDFReal_nonneg _ _ _ _)]
    simp_rw [hsplit]
    rw [lintegral_const_mul _ (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        ewPDF a ((j + 1 : ℝ) * b₁) 1 p.1 * ewPDF a ((j + 1 : ℝ) * b₂) 1 p.2),
      lintegral_lt_ewPDF_theta_one ha hjb₁ hjb₂]
    have hratio : 1 - ((j + 1 : ℝ) * b₂) / ((j + 1 : ℝ) * b₁ + (j + 1 : ℝ) * b₂) =
        b₁ / (b₁ + b₂) := by
      have hj_ne : (j + 1 : ℝ) ≠ 0 := (Nat.cast_add_one_pos j).ne'
      have hb_ne : b₁ + b₂ ≠ 0 := (add_pos hb₁ hb₂).ne'
      have hjb_ne : (j + 1 : ℝ) * b₁ + (j + 1 : ℝ) * b₂ ≠ 0 := (add_pos hjb₁ hjb₂).ne'
      field_simp [hj_ne, hb_ne, hjb_ne]; ring
    rw [hratio, ← ENNReal.ofReal_mul (sibuyaTermNonneg hθ0.le hθ1 j)]
  simp_rw [hterm]
  have hsum := (hasSum_sibuyaTerm_one hθ0).mul_right (b₁ / (b₁ + b₂))
  rw [one_mul] at hsum
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ mul_nonneg (sibuyaTermNonneg hθ0.le hθ1 j) (by positivity)) hsum.summable,
    hsum.tsum_eq]

/-- Concrete interior counterexample at $(a, b_1, b_2, \theta) = (1, 2, 1, 1)$ confirming
$\mathbb{P}(X < Y) = 2 / 3 \ne b_2 / (b_1 + b_2) = 1 / 3$. -/
theorem measureReal_lt_bgwMeasure_counterexample :
    (bgwMeasure 1 2 1 1).real {p : ℝ × ℝ | p.1 < p.2} = 2 / 3 ∧
      (bgwMeasure 1 2 1 1).real {p : ℝ × ℝ | p.1 < p.2} ≠ 1 / (2 + 1) := by
  have hval : (bgwMeasure 1 2 1 1).real {p : ℝ × ℝ | p.1 < p.2} = 2 / 3 := by
    rw [measureReal_lt_bgwMeasure one_pos two_pos one_pos one_pos le_rfl]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Equal-rate specialization: when $b_1 = b_2 = b > 0$, $\mathbb{P}(X < Y) = 1 / 2$ for all
$a > 0$ and $0 < \theta \le 1$. -/
theorem measureReal_lt_bgwMeasure_eq_half {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgwMeasure a b b θ).real {p : ℝ × ℝ | p.1 < p.2} = 1 / 2 := by
  rw [measureReal_lt_bgwMeasure ha hb hb hθ0 hθ1]
  have hb_ne : b ≠ 0 := hb.ne'
  field_simp [hb_ne]; ring

/-- Intended-domain witness at $(a, b_1, b_2, \theta) = (2, 1, 3 / 2, 1 / 2)$ simultaneously
verifying square-integrability, strictly positive marginal variances, series-system EW pushforward,
and $\mathbb{P}(X < Y) = 2 / 5$. -/
theorem moments_reliability_bgwMeasure_witness :
    MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (bgwMeasure 2 1 (3 / 2) (1 / 2)) ∧
      MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (bgwMeasure 2 1 (3 / 2) (1 / 2)) ∧
      0 < Var[Prod.fst; bgwMeasure 2 1 (3 / 2) (1 / 2)] ∧
      0 < Var[Prod.snd; bgwMeasure 2 1 (3 / 2) (1 / 2)] ∧
      (bgwMeasure 2 1 (3 / 2) (1 / 2)).map (fun p : ℝ × ℝ ↦ min p.1 p.2) =
        ewMeasure 2 (5 / 2) (1 / 2) ∧
      (bgwMeasure 2 1 (3 / 2) (1 / 2)).real {p : ℝ × ℝ | p.1 < p.2} = 2 / 5 := by
  refine ⟨memLp_fst_bgwMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    memLp_snd_bgwMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    variance_fst_bgwMeasure_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    variance_snd_bgwMeasure_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    ?_, ?_⟩
  · have h := map_min_bgwMeasure_eq_ewMeasure (a := 2) (b₁ := 1) (b₂ := 3 / 2) (θ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  · rw [measureReal_lt_bgwMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    norm_num

end Papers.arxiv_2107_11998

end
