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

public import PaperLib.Probability.Copula.DiagonalTail
public import PaperLib.Statistics.Dependence.Concordance.CaperaaGenest
public import PaperLib.Statistics.Dependence.CopulaFunctionals
public import Papers.arxiv_2107_11998.CopulaConcordance
public import Papers.arxiv_2107_11998.DependenceAgeing

import PaperLib.Probability.Distributions.ExponentiatedWeibull
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Bivariate Generalized Weibull Distribution: Concordance Ordering, Tails, and Regression

Formalizes Theorem 5.1, Section 5.1 (tail dependence coefficients), Theorem 5.2 (Dette--Siburg--
Stoimenov regression dependence measure $r(X, Y)$ and its Appendix proof), and the counterexample
for the conditional-survival derivative in Proposition 4.2 of Pathak, Arshad, Azhad, Khetan, and
Pandey, *"A Novel Bivariate Generalized Weibull Distribution with Properties and Applications"*
(`arXiv:2107.11998v1`) under standard Lean axioms:

* **Proposition 4.2 proof erratum**: `deriv_bgwCondSurvival_left_printed_counterexample` refutes
  the printed exponent $\theta - 2$ on $(1 - e^{-b_1 x^a})$ in the proof of Proposition 4.2 at
  $(a, b_1, b_2, \theta, x, y) = (1, 1, 1, 1 / 2, 1, 1)$.
* **Theorem 5.1 (Capéraà--Genest concordance inequality)**:
  `kendallTau_le_spearmanRho_bgwMeasure` establishes $0 \le \tau \le \rho$ on $0 < \theta \le 1$,
  `kendallTau_lt_spearmanRho_bgwMeasure` proves strict $0 < \tau < \rho$ on $0 < \theta < 1$, and
  `kendallTau_spearmanRho_bgwMeasure_theta_one_counterexample` shows that strict inequality fails
  at independence $\theta = 1$ ($\tau = \rho = 0$).
* **Section 5.1 (Tail dependence coefficients)**:
  `hasLowerTailDep_bgwCopula` proves $\lambda_L(C_\theta) = 2 - 2^\theta \in (0, 1)$ for
  $0 < \theta < 1$, `hasUpperTailDep_bgwCopula` proves $\lambda_U(C_\theta) = 0$, and
  `bgwUpperTail_printed_formula_counterexample` refutes the printed intermediate expression missing
  the square on $(1 - t^{1 / \theta})$.
* **Section 5.2 and Theorem 5.2 (Regression dependence)**:
  exact first partial derivative `hasDerivAt_bgwCopula_cdf_left` and `deriv_bgwCopula_cdf_left`,
  repaired single-series and two-series Beta representations `detteRegDep_bgwCopula_eq_single_tsum`
  and `detteRegDep_bgwCopula` using $\binom{2\theta - 2}{j}$ in place of the printed
  $\binom{\theta - 1}{j}$ in the first term, strict positivity `detteRegDep_bgwCopula_pos` on
  $(0, 1)$, vanishing equivalence `detteRegDep_bgwCopula_eq_zero_iff` at $\theta = 1$, and
  `detteRegDep_bgwCopula_printed_counterexample` at $\theta = 1 / 2$ proving that the printed
  formula evaluates to a negative real number.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_11998

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

/-! ### 1. Proposition 4.2 Derivative Counterexample and Theorem 5.1 -/

/-- Genuine-carrier counterexample at $(a, b_1, b_2, \theta, x, y) = (1, 1, 1, 1 / 2, 1, 1)$
refuting the printed exponent $\theta - 2$ on $(1 - e^{-b_1 x^a})$ in the proof of Proposition 4.2
in favor of the exact exponent $-\theta$ established in `hasDerivAt_bgwCondSurvival_left`. -/
theorem deriv_bgwCondSurvival_left_printed_counterexample :
    let z := bgwZ 1 1 1 1 1
    let printed := ((1 / 2 : ℝ) - 1) * 1 * 1 * (1 : ℝ) ^ ((1 : ℝ) - 1) *
      (Real.exp (-1 * (1 : ℝ) ^ (1 : ℝ)) - 1) *
      (1 - Real.exp (-1 * (1 : ℝ) ^ (1 : ℝ))) ^ ((1 / 2 : ℝ) - 2) *
      Real.exp (-z) * (1 - Real.exp (-z)) ^ ((1 / 2 : ℝ) - 2)
    deriv (fun u ↦ bgwCondSurvival 1 1 1 (1 / 2) u 1) 1 ≠ printed := by
  intro z printed hEq
  rw [deriv_bgwCondSurvival_left one_pos one_pos one_pos zero_le_one 1 (1 / 2)] at hEq
  have hz_pos : 0 < z := bgwZ_pos one_pos one_pos zero_le_one zero_le_one (Or.inl one_pos)
  have he1_lt : Real.exp (-1 * (1 : ℝ) ^ (1 : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num)
  have hu_pos : 0 < 1 - Real.exp (-1 * (1 : ℝ) ^ (1 : ℝ)) := sub_pos.mpr he1_lt
  have hu_lt : 1 - Real.exp (-1 * (1 : ℝ) ^ (1 : ℝ)) < 1 := by
    have := Real.exp_pos (-1 * (1 : ℝ) ^ (1 : ℝ)); linarith
  have hv_pos : 0 < 1 - Real.exp (-z) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz_pos))
  have hc_pos : 0 < ((1 / 2 : ℝ) - 1) * 1 * 1 * (1 : ℝ) ^ ((1 : ℝ) - 1) *
      (Real.exp (-1 * (1 : ℝ) ^ (1 : ℝ)) - 1) *
      Real.exp (-z) * (1 - Real.exp (-z)) ^ ((1 / 2 : ℝ) - 2) := by
    have h1 : 0 < ((1 / 2 : ℝ) - 1) * (Real.exp (-1 * (1 : ℝ) ^ (1 : ℝ)) - 1) :=
      mul_pos_of_neg_of_neg (by norm_num) (sub_neg.mpr he1_lt)
    have h2 : 0 < Real.exp (-z) * (1 - Real.exp (-z)) ^ ((1 / 2 : ℝ) - 2) :=
      mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hv_pos _)
    simpa [Real.one_rpow, mul_assoc] using mul_pos h1 h2
  have hpow_lt : (1 - Real.exp (-1 * (1 : ℝ) ^ (1 : ℝ))) ^ (-(1 / 2 : ℝ)) <
      (1 - Real.exp (-1 * (1 : ℝ) ^ (1 : ℝ))) ^ ((1 / 2 : ℝ) - 2) :=
    Real.rpow_lt_rpow_of_exponent_gt hu_pos hu_lt (by norm_num)
  have hlhs : ((1 / 2 : ℝ) - 1) * 1 * 1 * (1 : ℝ) ^ ((1 : ℝ) - 1) *
      (Real.exp (-1 * (1 : ℝ) ^ (1 : ℝ)) - 1) *
      (1 - Real.exp (-1 * (1 : ℝ) ^ (1 : ℝ))) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-z) * (1 - Real.exp (-z)) ^ ((1 / 2 : ℝ) - 2) =
      (((1 / 2 : ℝ) - 1) * 1 * 1 * (1 : ℝ) ^ ((1 : ℝ) - 1) *
        (Real.exp (-1 * (1 : ℝ) ^ (1 : ℝ)) - 1) * Real.exp (-z) *
        (1 - Real.exp (-z)) ^ ((1 / 2 : ℝ) - 2)) *
        (1 - Real.exp (-1 * (1 : ℝ) ^ (1 : ℝ))) ^ (-(1 / 2 : ℝ)) := by ring
  have hrhs : printed =
      (((1 / 2 : ℝ) - 1) * 1 * 1 * (1 : ℝ) ^ ((1 : ℝ) - 1) *
        (Real.exp (-1 * (1 : ℝ) ^ (1 : ℝ)) - 1) * Real.exp (-z) *
        (1 - Real.exp (-z)) ^ ((1 / 2 : ℝ) - 2)) *
        (1 - Real.exp (-1 * (1 : ℝ) ^ (1 : ℝ))) ^ ((1 / 2 : ℝ) - 2) := by
    dsimp only [printed]; ring
  rw [hlhs, hrhs] at hEq
  exact hpow_lt.ne (mul_left_cancel₀ hc_pos.ne' hEq)

/-- **Theorem 5.1 (Non-strict Capéraà--Genest inequality for BGW, measure/copula form)**: for all
$a, b_1, b_2 > 0$ and $0 < \theta \le 1$, both Kendall's $\tau$ of `bgwMeasure a b₁ b₂ θ` and
Spearman's $\rho$ of its Sklar copula are nonnegative and satisfy $\tau \le \rho$. -/
theorem kendallTau_le_spearmanRho_sklarCopula_bgwMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    let _ := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
    0 ≤ kendallTau (bgwMeasure a b₁ b₂ θ) ∧
      0 ≤ (sklarCopula (bgwMeasure a b₁ b₂ θ)).spearmanRho ∧
      kendallTau (bgwMeasure a b₁ b₂ θ) ≤ (sklarCopula (bgwMeasure a b₁ b₂ θ)).spearmanRho := by
  let _ := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  obtain ⟨h0, hle⟩ := kendallTau_le_spearmanRho_of_isTP2Density
    (bgwMeasure_eq_prod_withDensity a b₁ b₂ θ)
    (integrable_bgwPDFReal a b₁ b₂ θ)
    (isTP2Density_bgwPDFReal ha hb₁ hb₂ hθ0 hθ1)
  exact ⟨h0, h0.trans hle, hle⟩

/-- **Theorem 5.1 (Non-strict Capéraà--Genest inequality for BGW)**: for all $a, b_1, b_2 > 0$
and $0 < \theta \le 1$, $0 \le \tau(\mathrm{BGW}(a, b_1, b_2, \theta)) \le \rho(C_\theta)$ and
$0 \le \rho(C_\theta)$. -/
theorem kendallTau_le_spearmanRho_bgwMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    0 ≤ kendallTau (bgwMeasure a b₁ b₂ θ) ∧
      0 ≤ (bgwCopula θ hθ0 hθ1).spearmanRho ∧
      kendallTau (bgwMeasure a b₁ b₂ θ) ≤ (bgwCopula θ hθ0 hθ1).spearmanRho := by
  have h := kendallTau_le_spearmanRho_sklarCopula_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  dsimp only at h
  rw [sklarCopula_bgwMeasure ha hb₁ hb₂ hθ0 hθ1] at h
  exact h

/-- **Theorem 5.1 (Strict Capéraà--Genest inequality for BGW, Sklar form)**: for all
$a, b_1, b_2 > 0$ and $0 < \theta < 1$,
$0 < \tau(\mathrm{BGW}(a, b_1, b_2, \theta)) < \rho(\mathrm{sklarCopula}(\mathrm{BGW}))$. -/
theorem kendallTau_lt_spearmanRho_sklarCopula_bgwMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let _ := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1.le
    0 < kendallTau (bgwMeasure a b₁ b₂ θ) ∧
      kendallTau (bgwMeasure a b₁ b₂ θ) < (sklarCopula (bgwMeasure a b₁ b₂ θ)).spearmanRho ∧
      0 < (sklarCopula (bgwMeasure a b₁ b₂ θ)).spearmanRho := by
  let _ := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1.le
  have hne : sklarCopula (bgwMeasure a b₁ b₂ θ) ≠ Copula.indep := by
    rw [sklarCopula_bgwMeasure ha hb₁ hb₂ hθ0 hθ1.le]
    exact bgwCopula_ne_indep hθ0 hθ1
  obtain ⟨h0, hlt⟩ := kendallTau_lt_spearmanRho_of_isTP2Density
    (bgwMeasure_eq_prod_withDensity a b₁ b₂ θ)
    (fun x y hx hy ↦ (bgwPDFReal_pos_iff ha hb₁ hb₂ hθ0 hθ1.le).mpr ⟨hx, hy⟩)
    (fun x y hxy ↦ hxy.elim (fun hx ↦ bgwPDFReal_of_nonpos_left hx a b₁ b₂ θ y)
      (fun hy ↦ bgwPDFReal_of_nonpos_right hy a b₁ b₂ θ x))
    (integrable_bgwPDFReal a b₁ b₂ θ)
    (isTP2Density_bgwPDFReal ha hb₁ hb₂ hθ0 hθ1.le)
    hne
  exact ⟨h0, hlt, h0.trans hlt⟩

/-- **Theorem 5.1 (Strict Capéraà--Genest inequality for BGW)**: for all $a, b_1, b_2 > 0$ and
$0 < \theta < 1$, $0 < \tau(\mathrm{BGW}(a, b_1, b_2, \theta)) < \rho(C_\theta)$ and
$0 < \rho(C_\theta)$. -/
theorem kendallTau_lt_spearmanRho_bgwMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < kendallTau (bgwMeasure a b₁ b₂ θ) ∧
      kendallTau (bgwMeasure a b₁ b₂ θ) < (bgwCopula θ hθ0 hθ1.le).spearmanRho ∧
      0 < (bgwCopula θ hθ0 hθ1.le).spearmanRho := by
  have h := kendallTau_lt_spearmanRho_sklarCopula_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  dsimp only at h
  rw [sklarCopula_bgwMeasure ha hb₁ hb₂ hθ0 hθ1.le] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- Genuine-carrier counterexample at $(a, b_1, b_2, \theta) = (1, 1, 1, 1)$ showing that the
unconditional strict inequality $\rho > \tau$ stated in Theorem 5.1 fails at $\theta = 1$, where
both measures vanish. -/
theorem kendallTau_spearmanRho_bgwMeasure_theta_one_counterexample :
    let _ := isProbabilityMeasure_bgwMeasure one_pos one_pos one_pos one_pos le_rfl
    kendallTau (bgwMeasure 1 1 1 1) = 0 ∧
      (sklarCopula (bgwMeasure 1 1 1 1)).spearmanRho = 0 ∧
      ¬ (kendallTau (bgwMeasure 1 1 1 1) < (sklarCopula (bgwMeasure 1 1 1 1)).spearmanRho) := by
  let _ := isProbabilityMeasure_bgwMeasure one_pos one_pos one_pos one_pos le_rfl
  have htau : kendallTau (bgwMeasure 1 1 1 1) = 0 :=
    kendallTau_bgwMeasure_theta_one one_pos one_pos one_pos
  have hrho : (sklarCopula (bgwMeasure 1 1 1 1)).spearmanRho = 0 := by
    rw [sklarCopula_bgwMeasure one_pos one_pos one_pos one_pos le_rfl, spearmanRho_bgwCopula_one]
  exact ⟨htau, hrho, by rw [htau, hrho]; exact lt_irrefl 0⟩

/-! ### 2. Section 5.1: Lower and Upper Tail Dependence Coefficients -/

/-- **Section 5.1 (Lower tail dependence of BGW copula)**: for $0 < \theta \le 1$, `bgwCopula`
has lower tail-dependence coefficient $\lambda_L(C_\theta) = 2 - 2^\theta$. -/
theorem hasLowerTailDep_bgwCopula {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgwCopula θ hθ0 hθ1).HasLowerTailDep (2 - (2 : ℝ) ^ θ) := by
  rw [Copula.hasLowerTailDep_iff]
  have hcont_pow : ContinuousAt (fun t : ℝ ↦ t ^ (1 / θ)) 0 :=
    Real.continuousAt_rpow_const 0 (1 / θ) (Or.inr (one_div_pos.mpr hθ0).le)
  have hval0 : (0 : ℝ) ^ (1 / θ) = 0 := Real.zero_rpow (one_div_pos.mpr hθ0).ne'
  have hcont_sub : ContinuousAt (fun t : ℝ ↦ 2 - t ^ (1 / θ)) 0 := continuousAt_const.sub hcont_pow
  have hcont_rpow : ContinuousAt (fun t : ℝ ↦ 2 - (2 - t ^ (1 / θ)) ^ θ) 0 :=
    continuousAt_const.sub (hcont_sub.rpow_const (Or.inl (by rw [hval0]; norm_num)))
  have hlim : Tendsto (fun t : ℝ ↦ 2 - (2 - t ^ (1 / θ)) ^ θ)
      (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (2 - (2 : ℝ) ^ θ)) := by
    have h0 : 2 - (2 - (0 : ℝ) ^ (1 / θ)) ^ θ = 2 - (2 : ℝ) ^ θ := by rw [hval0, sub_zero]
    rw [← h0]
    exact hcont_rpow.continuousWithinAt.tendsto
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ⟨ht0, ht1⟩
  rw [(bgwCopula θ hθ0 hθ1).lowerTailQuotient_of_mem_Ioo ⟨ht0, ht1⟩, bgwCopula_apply]
  dsimp only
  have htp_lt : t ^ (1 / θ) < 1 := Real.rpow_lt_one ht0.le ht1 (one_div_pos.mpr hθ0)
  have h2sub_pos : 0 < 2 - t ^ (1 / θ) := by linarith
  have hfac : 1 - (1 - t ^ (1 / θ)) * (1 - t ^ (1 / θ)) = t ^ (1 / θ) * (2 - t ^ (1 / θ)) := by
    ring
  have ht_back : (t ^ (1 / θ)) ^ θ = t := by
    rw [← Real.rpow_mul ht0.le, one_div_mul_cancel hθ0.ne', Real.rpow_one]
  rw [hfac, Real.mul_rpow (Real.rpow_nonneg ht0.le _) h2sub_pos.le, ht_back]
  have hne : t ≠ 0 := ht0.ne'
  field_simp [hne]; ring

/-- **Section 5.1 (Lower tail dependence, measure form)**: for $a, b_1, b_2 > 0$ and
$0 < \theta \le 1$, the Sklar copula of `bgwMeasure a b₁ b₂ θ` has lower tail-dependence
coefficient $2 - 2^\theta$. -/
theorem hasLowerTailDep_sklarCopula_bgwMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (@sklarCopula (bgwMeasure a b₁ b₂ θ)
      (isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1) inferInstance
      inferInstance).HasLowerTailDep (2 - (2 : ℝ) ^ θ) := by
  rw [sklarCopula_bgwMeasure ha hb₁ hb₂ hθ0 hθ1]
  exact hasLowerTailDep_bgwCopula hθ0 hθ1

/-- Strict interior inclusion $2 - 2^\theta \in (0, 1)$ whenever $0 < \theta < 1$, proving
strict lower tail dependence for non-independent BGW distributions. -/
theorem bgwLowerTailDep_mem_Ioo {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    2 - (2 : ℝ) ^ θ ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : 1 < (2 : ℝ) ^ θ := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hθ0
  have h2 : (2 : ℝ) ^ θ < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hθ1
  exact ⟨by linarith, by linarith⟩

/-- At $\theta = 1$, the BGW lower tail-dependence coefficient vanishes: $\lambda_L(C_1) = 0$. -/
theorem bgwLowerTailDep_theta_one :
    (bgwCopula 1 one_pos le_rfl).HasLowerTailDep 0 ∧ 2 - (2 : ℝ) ^ (1 : ℝ) = 0 := by
  have h : 2 - (2 : ℝ) ^ (1 : ℝ) = 0 := by norm_num
  have hd := hasLowerTailDep_bgwCopula one_pos le_rfl
  rw [h] at hd
  exact ⟨hd, h⟩

/-- **Section 5.1 (Upper tail independence of BGW copula)**: for $0 < \theta \le 1$, `bgwCopula`
has upper tail-dependence coefficient $\lambda_U(C_\theta) = 0$. -/
theorem hasUpperTailDep_bgwCopula {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgwCopula θ hθ0 hθ1).HasUpperTailDep 0 := by
  rw [Copula.hasUpperTailDep_iff]
  let f : ℝ → ℝ := fun t ↦ 1 - (1 - (1 - t ^ (1 / θ)) * (1 - t ^ (1 / θ))) ^ θ
  have hf1 : f 1 = 0 := by simp [f]
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 / θ)) (1 / θ) 1 := by
    simpa using Real.hasDerivAt_rpow_const (p := 1 / θ) (Or.inl one_ne_zero)
  have hg : HasDerivAt (fun t : ℝ ↦ 1 - t ^ (1 / θ)) (-(1 / θ)) 1 := by
    simpa using hpow.const_sub 1
  have hg1 : (1 : ℝ) - (1 : ℝ) ^ (1 / θ) = 0 := by simp
  have hsq : HasDerivAt (fun t : ℝ ↦ 1 - (1 - t ^ (1 / θ)) * (1 - t ^ (1 / θ))) 0 1 := by
    have hm := (hg.mul hg).const_sub 1
    refine hm.congr_deriv ?_
    rw [hg1]; ring
  have hdf : HasDerivAt f 0 1 := by
    have hr := (hsq.rpow_const (p := θ) (Or.inl (by simp))).const_sub 1
    simpa [f] using hr
  have hsub : 𝓝[Set.Ioo (0 : ℝ) 1] 1 ≤ 𝓝[≠] 1 :=
    nhdsWithin_mono 1 fun _ ht ↦ ht.2.ne
  have hslope : Tendsto (fun t : ℝ ↦ -f t / (t - 1)) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 0) := by
    have h0 := (hdf.tendsto_slope.mono_left hsub).neg
    rw [neg_zero] at h0
    refine h0.congr' (Eventually.of_forall fun t ↦ ?_)
    rw [slope_def_field, hf1, sub_zero]; ring
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [(bgwCopula θ hθ0 hθ1).upperTailQuotient_of_mem_Ioo ht, bgwCopula_apply]
  dsimp only [f]
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  have hne' : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2.ne
  field_simp [hne, hne']; ring

/-- **Section 5.1 (Upper tail independence, measure form)**: for $a, b_1, b_2 > 0$ and
$0 < \theta \le 1$, the Sklar copula of `bgwMeasure a b₁ b₂ θ` has upper tail-dependence
coefficient $0$. -/
theorem hasUpperTailDep_sklarCopula_bgwMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (@sklarCopula (bgwMeasure a b₁ b₂ θ)
      (isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1) inferInstance
      inferInstance).HasUpperTailDep 0 := by
  rw [sklarCopula_bgwMeasure ha hb₁ hb₂ hθ0 hθ1]
  exact hasUpperTailDep_bgwCopula hθ0 hθ1

/-- Counterexample refuting the intermediate display in Section 5.1 (which omits the square on
$1 - t^{1 / \theta}$ inside $\lambda_U$): for every $\theta > 0$ and $t \in (0, 1)$, the printed
quotient equals $1$ identically and hence has limit $1 \ne 0$ as $t \to 1^-$. -/
theorem bgwUpperTail_printed_formula_counterexample :
    (∀ {θ t : ℝ}, 0 < θ → t ∈ Set.Ioo (0 : ℝ) 1 →
      (1 - (1 - (1 - t ^ (1 / θ))) ^ θ) / (1 - t) = 1) ∧
    (∀ {θ : ℝ}, 0 < θ →
      Tendsto (fun t : ℝ ↦ (1 - (1 - (1 - t ^ (1 / θ))) ^ θ) / (1 - t))
        (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1)) ∧
    (1 - (1 - (1 - (1 / 2 : ℝ) ^ (1 / (1 / 2 : ℝ)))) ^ (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) ≠
      (bgwCopula (1 / 2) (by norm_num) (by norm_num)).upperTailQuotient (1 / 2) := by
  have hid : ∀ {θ t : ℝ}, 0 < θ → t ∈ Set.Ioo (0 : ℝ) 1 →
      (1 - (1 - (1 - t ^ (1 / θ))) ^ θ) / (1 - t) = 1 := by
    intro θ t hθ ht
    rw [sub_sub_cancel, ← Real.rpow_mul ht.1.le, one_div_mul_cancel hθ.ne', Real.rpow_one,
      div_self (sub_ne_zero.mpr ht.2.ne')]
  have hlim : ∀ {θ : ℝ}, 0 < θ →
      Tendsto (fun t : ℝ ↦ (1 - (1 - (1 - t ^ (1 / θ))) ^ θ) / (1 - t))
        (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 1) := by
    intro θ hθ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (hid hθ ht).symm
  have hne : (1 - (1 - (1 - (1 / 2 : ℝ) ^ (1 / (1 / 2 : ℝ)))) ^ (1 / 2 : ℝ)) /
      (1 - (1 / 2 : ℝ)) ≠
      (bgwCopula (1 / 2) (by norm_num) (by norm_num)).upperTailQuotient (1 / 2) := by
    rw [hid (by norm_num) ⟨by norm_num, by norm_num⟩,
      (bgwCopula (1 / 2) (by norm_num) (by norm_num)).upperTailQuotient_of_mem_Ioo
        ⟨by norm_num, by norm_num⟩, bgwCopula_apply]
    dsimp only
    have h12 : (1 / 2 : ℝ) ^ (1 / (1 / 2 : ℝ)) = 1 / 4 := by norm_num
    rw [h12]
    intro h
    have h716 : (1 - (1 - (1 / 4 : ℝ)) * (1 - (1 / 4 : ℝ))) = 7 / 16 := by norm_num
    rw [h716] at h
    have hrpow : ((7 / 16 : ℝ) ^ (1 / 2 : ℝ)) = 1 / 2 := by norm_num at h; linarith
    have hsq : ((7 / 16 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [hrpow]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨hid, hlim, hne⟩

/-! ### 3. Section 5.2 and Theorem 5.2: Regression Dependence Measure -/

private def bgwDerivTerm (θ s t : ℝ) : ℝ :=
  if s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1 then
    s ^ (1 / θ - 1) * (1 - t ^ (1 / θ)) *
      (1 - (1 - s ^ (1 / θ)) * (1 - t ^ (1 / θ))) ^ (θ - 1)
  else 0

private lemma bgwDerivTerm_inner_pos {θ s t : ℝ} (hθ0 : 0 < θ) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    s ^ (1 / θ) < 1 - (1 - s ^ (1 / θ)) * (1 - t ^ (1 / θ)) := by
  have hs_lt : s ^ (1 / θ) < 1 := Real.rpow_lt_one hs.1.le hs.2 (one_div_pos.mpr hθ0)
  have ht_pos : 0 < t ^ (1 / θ) := Real.rpow_pos_of_pos ht.1 _
  have hprod : 0 < t ^ (1 / θ) * (1 - s ^ (1 / θ)) := mul_pos ht_pos (sub_pos.mpr hs_lt)
  linarith

/-- Exact first partial derivative `HasDerivAt` of `(bgwCopula θ hθ0 hθ1).cdf · t` on
$(0, 1) \times (0, 1)$:
$\partial_s C_\theta(s, t) = 1 - s^{1/\theta - 1}(1 - t^{1/\theta})
\bigl(1 - (1 - s^{1/\theta})(1 - t^{1/\theta})\bigr)^{\theta - 1}$. -/
theorem hasDerivAt_bgwCopula_cdf_left {θ s t : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ (bgwCopula θ hθ0 hθ1).cdf x t)
      (1 - s ^ (1 / θ - 1) * (1 - t ^ (1 / θ)) *
        (1 - (1 - s ^ (1 / θ)) * (1 - t ^ (1 / θ))) ^ (θ - 1)) s := by
  have hs_pos : 0 < s ^ (1 / θ) := Real.rpow_pos_of_pos hs.1 _
  have hD_pos : 0 < 1 - (1 - s ^ (1 / θ)) * (1 - t ^ (1 / θ)) :=
    hs_pos.trans (bgwDerivTerm_inner_pos hθ0 hs ht)
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (1 / θ)) ((1 / θ) * s ^ (1 / θ - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 - (1 - x ^ (1 / θ)) * (1 - t ^ (1 / θ)))
      ((1 / θ) * s ^ (1 / θ - 1) * (1 - t ^ (1 / θ))) s := by
    have h := ((hpow.const_sub 1).mul_const (1 - t ^ (1 / θ))).const_sub 1
    exact h.congr_deriv (by ring)
  have hrpow := hbase.rpow_const (p := θ) (Or.inl hD_pos.ne')
  have hfull := ((hasDerivAt_id s).add_const t).sub hrpow
  have hev : (fun x : ℝ ↦ (bgwCopula θ hθ0 hθ1).cdf x t) =ᶠ[𝓝 s]
      fun x : ℝ ↦ x + t - (1 - (1 - x ^ (1 / θ)) * (1 - t ^ (1 / θ))) ^ θ := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
    exact bgwCopula_cdf_of_mem_Icc hθ0 hθ1 (Set.Ioo_subset_Icc_self hx)
      (Set.Ioo_subset_Icc_self ht)
  refine (hfull.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hθ0.ne']

/-- Evaluation of $\partial_s C_\theta(s, t)$ via `deriv` on $(0, 1) \times (0, 1)$. -/
theorem deriv_bgwCopula_cdf_left {θ s t : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun x : ℝ ↦ (bgwCopula θ hθ0 hθ1).cdf x t) s =
      1 - s ^ (1 / θ - 1) * (1 - t ^ (1 / θ)) *
        (1 - (1 - s ^ (1 / θ)) * (1 - t ^ (1 / θ))) ^ (θ - 1) :=
  (hasDerivAt_bgwCopula_cdf_left hθ0 hθ1 hs ht).deriv

private lemma bgwDerivTerm_mem_Ioo {θ s t : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    bgwDerivTerm θ s t ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [bgwDerivTerm, hs, ht, and_self, ↓reduceIte]
  have hs_pos : 0 < s ^ (1 / θ) := Real.rpow_pos_of_pos hs.1 _
  have hD_gt := bgwDerivTerm_inner_pos hθ0 hs ht
  have hD_pos : 0 < 1 - (1 - s ^ (1 / θ)) * (1 - t ^ (1 / θ)) := hs_pos.trans hD_gt
  have ht_pos : 0 < t ^ (1 / θ) := Real.rpow_pos_of_pos ht.1 _
  have ht_lt : t ^ (1 / θ) < 1 := Real.rpow_lt_one ht.1.le ht.2 (one_div_pos.mpr hθ0)
  have hD_rpow : (1 - (1 - s ^ (1 / θ)) * (1 - t ^ (1 / θ))) ^ (θ - 1) ≤
      (s ^ (1 / θ)) ^ (θ - 1) :=
    Real.rpow_le_rpow_of_nonpos hs_pos hD_gt.le (sub_nonpos.mpr hθ1)
  have hcancel : s ^ (1 / θ - 1) * (s ^ (1 / θ)) ^ (θ - 1) = 1 := by
    rw [← Real.rpow_mul hs.1.le, ← Real.rpow_add hs.1,
      show (1 / θ - 1) + 1 / θ * (θ - 1) = 0 by field_simp [hθ0.ne']; ring, Real.rpow_zero]
  have hprod_le : s ^ (1 / θ - 1) * (1 - (1 - s ^ (1 / θ)) * (1 - t ^ (1 / θ))) ^ (θ - 1) ≤
      1 :=
    (mul_le_mul_of_nonneg_left hD_rpow (Real.rpow_pos_of_pos hs.1 _).le).trans_eq hcancel
  have hpos : 0 < s ^ (1 / θ - 1) * (1 - t ^ (1 / θ)) *
      (1 - (1 - s ^ (1 / θ)) * (1 - t ^ (1 / θ))) ^ (θ - 1) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hs.1 _) (sub_pos.mpr ht_lt))
      (Real.rpow_pos_of_pos hD_pos _)
  have hlt1 : s ^ (1 / θ - 1) * (1 - t ^ (1 / θ)) *
      (1 - (1 - s ^ (1 / θ)) * (1 - t ^ (1 / θ))) ^ (θ - 1) < 1 := by
    calc
      s ^ (1 / θ - 1) * (1 - t ^ (1 / θ)) *
          (1 - (1 - s ^ (1 / θ)) * (1 - t ^ (1 / θ))) ^ (θ - 1)
          = (s ^ (1 / θ - 1) * (1 - (1 - s ^ (1 / θ)) * (1 - t ^ (1 / θ))) ^ (θ - 1)) *
              (1 - t ^ (1 / θ)) := by ring
      _ ≤ 1 * (1 - t ^ (1 / θ)) := mul_le_mul_of_nonneg_right hprod_le (sub_nonneg.mpr ht_lt.le)
      _ < 1 := by linarith
  exact ⟨hpos, hlt1⟩

private lemma bgwDerivTerm_mem_Icc {θ s t : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    bgwDerivTerm θ s t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hst : s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1
  · exact Set.Ioo_subset_Icc_self (bgwDerivTerm_mem_Ioo hθ0 hθ1 hst.1 hst.2)
  · rw [bgwDerivTerm, ite_eq_right hst]; exact ⟨le_rfl, zero_le_one⟩

private lemma measurable_bgwDerivTerm (θ : ℝ) :
    Measurable (fun p : unitInterval × unitInterval ↦ bgwDerivTerm θ p.1 p.2) := by
  let S : Set (unitInterval × unitInterval) :=
    {p | (p.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (p.2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1}
  have hS : MeasurableSet S :=
    (measurableSet_Ioo.preimage (continuous_subtype_val.comp continuous_fst).measurable).inter
      (measurableSet_Ioo.preimage (continuous_subtype_val.comp continuous_snd).measurable)
  change Measurable (fun p : unitInterval × unitInterval ↦
    if p ∈ S then (p.1 : ℝ) ^ (1 / θ - 1) * (1 - (p.2 : ℝ) ^ (1 / θ)) *
      (1 - (1 - (p.1 : ℝ) ^ (1 / θ)) * (1 - (p.2 : ℝ) ^ (1 / θ))) ^ (θ - 1) else 0)
  exact Measurable.ite hS (by fun_prop) measurable_const

private lemma integrable_unitInterval_of_Icc {f : unitInterval × unitInterval → ℝ}
    (hm : Measurable f) (hb : ∀ p, f p ∈ Set.Icc (0 : ℝ) 1) :
    Integrable f volume :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun p ↦ by
    rw [Real.norm_of_nonneg (hb p).1]; exact (hb p).2)

private lemma ae_mem_Ioo_unitInterval :
    ∀ᵐ u : unitInterval ∂volume, (u : ℝ) ∈ Set.Ioo 0 1 := by
  rw [ae_iff]
  refine measure_mono_null (fun u (hu : u ∈ {u : unitInterval | (u : ℝ) ∉ Set.Ioo 0 1}) ↦ by
    simp only [mem_Ioo, not_and, not_lt] at hu
    rcases eq_or_lt_of_le u.2.1 with h0 | h0
    · exact Or.inl (Subtype.ext h0.symm)
    · exact Or.inr (Subtype.ext (le_antisymm u.2.2 (hu h0))) :
    {u : unitInterval | (u : ℝ) ∉ Set.Ioo 0 1} ⊆ ({0, 1} : Set unitInterval))
    (measure_union_null (measure_singleton (0 : unitInterval))
      (measure_singleton (1 : unitInterval)))

private lemma ae_prod_mem_Ioo_unitInterval :
    ∀ᵐ p : unitInterval × unitInterval ∂volume,
      (p.1 : ℝ) ∈ Set.Ioo 0 1 ∧ (p.2 : ℝ) ∈ Set.Ioo 0 1 := by
  rw [Measure.volume_eq_prod unitInterval unitInterval]
  exact (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst ae_mem_Ioo_unitInterval).and
    (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd ae_mem_Ioo_unitInterval)

private lemma integral_unitInterval_eq_setIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  rw [← unitInterval.measurePreserving_coe.map_eq,
    unitInterval.measurableEmbedding_coe.integral_map]

private lemma integral_unitInterval_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in (0 : ℝ)..1, f x := by
  rw [integral_unitInterval_eq_setIntegral, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

private lemma integral_unitInterval_one_sub_bgwDerivTerm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {t : unitInterval} (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    (∫ s : unitInterval, 1 - bgwDerivTerm θ s t) = (t : ℝ) := by
  let g : ℝ → ℝ := fun s ↦ if s ∈ Set.Ioo (0 : ℝ) 1 then 1 - bgwDerivTerm θ s t else 0
  have hB_meas : Measurable (fun s : ℝ ↦ bgwDerivTerm θ s t) := by
    have hS : MeasurableSet {s : ℝ | s ∈ Set.Ioo (0 : ℝ) 1 ∧ (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1} :=
      measurableSet_Ioo.inter (MeasurableSet.const _)
    exact Measurable.ite hS (by fun_prop) measurable_const
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Ioo (measurable_const.sub hB_meas) measurable_const
  have hintOn : IntegrableOn g (Set.Ioc 0 1) := by
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      hg_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [g]; split_ifs
    · obtain ⟨h0, h1⟩ := bgwDerivTerm_mem_Icc hθ0 hθ1 (s := s) (t := t)
      rw [Real.norm_of_nonneg (by linarith)]; linarith
    · norm_num
  have hint_s : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hintOn
  have hcont : ContinuousOn (fun s : ℝ ↦ (bgwCopula θ hθ0 hθ1).cdf s t) (Set.Icc 0 1) :=
    ((bgwCopula θ hθ0 hθ1).continuous_uncurry_cdf.comp
      (continuous_id.prodMk continuous_const)).continuousOn
  have hd : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (bgwCopula θ hθ0 hθ1).cdf x t) (g s) s := fun s hs ↦ by
    dsimp only [g]
    rw [ite_eq_left hs, bgwDerivTerm, ite_eq_left ⟨hs, ht⟩]
    exact hasDerivAt_bgwCopula_cdf_left hθ0 hθ1 hs ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hd hint_s
  rw [(bgwCopula θ hθ0 hθ1).cdf_of_one_le_left le_rfl t,
    (bgwCopula θ hθ0 hθ1).cdf_of_nonpos_left le_rfl t, sub_zero] at hftc
  have hcongr : (fun s : unitInterval ↦ 1 - bgwDerivTerm θ s t) =ᵐ[volume]
      fun s : unitInterval ↦ g s := by
    filter_upwards [ae_mem_Ioo_unitInterval] with s hs
    dsimp only [g]; rw [ite_eq_left hs]
  rw [integral_congr_ae hcongr, integral_unitInterval_eq_intervalIntegral g]
  simpa [Set.projIcc_of_mem zero_le_one t.2] using hftc

private lemma integral_bgwDerivTerm_eq_half {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (∫ p : unitInterval × unitInterval, bgwDerivTerm θ p.1 p.2) = 1 / 2 := by
  have hintB := integrable_unitInterval_of_Icc (measurable_bgwDerivTerm θ)
    fun _ ↦ bgwDerivTerm_mem_Icc hθ0 hθ1
  have h1B : (∫ p : unitInterval × unitInterval, bgwDerivTerm θ p.1 p.2) =
      ∫ t : unitInterval, ∫ s : unitInterval, bgwDerivTerm θ s t := by
    rw [Measure.volume_eq_prod unitInterval unitInterval]
    exact integral_prod_symm _ (by rwa [← Measure.volume_eq_prod unitInterval unitInterval])
  have hinner : ∀ᵐ t : unitInterval ∂volume,
      (∫ s : unitInterval, bgwDerivTerm θ s t) = 1 - (t : ℝ) := by
    filter_upwards [ae_mem_Ioo_unitInterval] with t ht
    have hBs : Integrable (fun s : unitInterval ↦ bgwDerivTerm θ s t) volume := by
      have hm : Measurable (fun s : unitInterval ↦ bgwDerivTerm θ s t) :=
        (measurable_bgwDerivTerm θ).comp (measurable_id.prodMk measurable_const)
      exact Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun s ↦ by
        have hmem := bgwDerivTerm_mem_Icc hθ0 hθ1 (s := s) (t := t)
        rw [Real.norm_of_nonneg hmem.1]; exact hmem.2)
    have h1 := integral_unitInterval_one_sub_bgwDerivTerm hθ0 hθ1 ht
    rw [integral_sub (integrable_const 1) hBs, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, mul_one] at h1
    linarith
  rw [h1B, integral_congr_ae hinner, integral_unitInterval_eq_intervalIntegral (fun t ↦ 1 - t)]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - t) t :=
    fun t _ ↦ ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2)).congr_deriv
      (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
  norm_num

private lemma neg_one_pow_mul_choose_nonneg_of_nonpos {α : ℝ} (hα : α ≤ 0) (j : ℕ) :
    0 ≤ (-1 : ℝ) ^ j * Ring.choose α j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hrec : Ring.choose α (j + 1) = Ring.choose α j * (α - j) / (j + 1 : ℝ) := by
      have hfac : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
        descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, npow_one, npow_zero, nsmul_one,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp [hfac, hj1]
    rw [pow_succ (-1 : ℝ), hrec]
    have hneg : 0 ≤ -(α - (j : ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hrew : (-1 : ℝ) ^ j * (-1) * (Ring.choose α j * (α - (j : ℝ)) / ((j : ℝ) + 1)) =
        ((-1 : ℝ) ^ j * Ring.choose α j) * (-(α - (j : ℝ))) / ((j : ℝ) + 1) := by ring
    rw [hrew]
    exact div_nonneg (mul_nonneg ih hneg) (by positivity)

private lemma integral_Ioo_rpow_mul_one_sub_rpow {θ p : ℝ} (hθ0 : 0 < θ) (hp : 0 < p) (j : ℕ) :
    (∫ s in Set.Ioo (0 : ℝ) 1, s ^ (p / θ - 1) * (1 - s ^ (1 / θ)) ^ j) =
      θ * ProbabilityTheory.beta p ((j : ℝ) + 1) := by
  let φ : ℝ → ℝ := fun s ↦ s ^ (1 / θ)
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ ((1 / θ) * s ^ (1 / θ - 1)) (Set.Ioo 0 1) s := fun s hs ↦
    (Real.hasDerivAt_rpow_const (p := 1 / θ) (Or.inl hs.1.ne')).hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
    have h := congr_arg (fun x : ℝ ↦ x ^ θ) heq
    dsimp only [φ] at h
    rwa [← Real.rpow_mul hs₁.1.le, ← Real.rpow_mul hs₂.1.le,
      one_div_mul_cancel hθ0.ne', Real.rpow_one, Real.rpow_one] at h
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioo]
    refine ⟨?_, fun ⟨hu0, hu1⟩ ↦ ⟨u ^ θ, ⟨Real.rpow_pos_of_pos hu0 _,
        Real.rpow_lt_one hu0.le hu1 hθ0⟩, by
      dsimp only [φ]; rw [← Real.rpow_mul hu0.le, mul_one_div_cancel hθ0.ne', Real.rpow_one]⟩⟩
    rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    exact ⟨Real.rpow_pos_of_pos hs0 _, Real.rpow_lt_one hs0.le hs1 (one_div_pos.mpr hθ0)⟩
  let g : ℝ → ℝ := fun u ↦ u ^ (p - 1) * (1 - u) ^ (((j : ℝ) + 1) - 1)
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g
  rw [himg] at hsub
  have hlhs : (∫ u in Set.Ioo (0 : ℝ) 1, g u) = ProbabilityTheory.beta p ((j : ℝ) + 1) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow hp (Nat.cast_add_one_pos j)
  have hrhs : (∫ s in Set.Ioo (0 : ℝ) 1, |(1 / θ) * s ^ (1 / θ - 1)| • g (φ s)) =
      (1 / θ) * ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (p / θ - 1) * (1 - s ^ (1 / θ)) ^ j := by
    have hcongr : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        |(1 / θ) * s ^ (1 / θ - 1)| • g (φ s) =
          (1 / θ) * (s ^ (p / θ - 1) * (1 - s ^ (1 / θ)) ^ j) := fun s hs ↦ by
      dsimp only [g, φ, smul_eq_mul]
      rw [abs_of_pos (mul_pos (one_div_pos.mpr hθ0) (Real.rpow_pos_of_pos hs.1 _)),
        ← Real.rpow_mul hs.1.le, add_sub_cancel_right, Real.rpow_natCast]
      have hcomb : s ^ (1 / θ - 1) * s ^ ((1 / θ) * (p - 1)) = s ^ (p / θ - 1) := by
        rw [← Real.rpow_add hs.1]
        congr 1; field_simp [hθ0.ne']; ring
      calc
        (1 / θ) * s ^ (1 / θ - 1) * (s ^ (1 / θ * (p - 1)) * (1 - s ^ (1 / θ)) ^ j)
            = (1 / θ) * ((s ^ (1 / θ - 1) * s ^ (1 / θ * (p - 1))) * (1 - s ^ (1 / θ)) ^ j) := by
              ring
        _ = (1 / θ) * (s ^ (p / θ - 1) * (1 - s ^ (1 / θ)) ^ j) := by rw [hcomb]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]
  rw [hlhs, hrhs] at hsub
  have hmul := congr_arg (fun x : ℝ ↦ θ * x) hsub
  rw [← mul_assoc, mul_one_div_cancel hθ0.ne', one_mul] at hmul
  exact hmul.symm

private lemma integral_Ioo_one_sub_rpow_pow {θ : ℝ} (hθ0 : 0 < θ) (k : ℕ) :
    (∫ t in Set.Ioo (0 : ℝ) 1, (1 - t ^ (1 / θ)) ^ k) =
      θ * ProbabilityTheory.beta θ ((k : ℝ) + 1) := by
  have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (1 - t ^ (1 / θ)) ^ k = (1 - t ^ (1 / θ)) ^ (((k : ℝ) + 1) - 1) := fun t _ ↦ by
    rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_one_sub_rpow_rpow (one_div_pos.mpr hθ0) (Nat.cast_add_one_pos k),
    one_div, inv_inv, div_inv_eq_mul, mul_comm]

private lemma integral_unitInterval_Ioo_eq {f : ℝ → ℝ} :
    (∫ u : unitInterval, if (u : ℝ) ∈ Set.Ioo (0 : ℝ) 1 then f u else 0) =
      ∫ x in Set.Ioo (0 : ℝ) 1, f x := by
  rw [integral_unitInterval_eq_setIntegral (fun x ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then f x else 0),
    ← setIntegral_congr_set Ioo_ae_eq_Icc]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [ite_eq_left hx]

private lemma hasSum_integral_bgwDerivTerm_general {θ α p : ℝ} {koff : ℕ}
    (hθ0 : 0 < θ) (hα : α ≤ 0) (hp : 0 < p)
    (F : unitInterval × unitInterval → ℝ)
    (hF_nn : ∀ q, 0 ≤ F q) (hF_int : Integrable F volume)
    (hF_eq : ∀ q : unitInterval × unitInterval, (q.1 : ℝ) ∈ Set.Ioo 0 1 →
      (q.2 : ℝ) ∈ Set.Ioo 0 1 →
      F q = (q.1 : ℝ) ^ (p / θ - 1) * (1 - (q.2 : ℝ) ^ (1 / θ)) ^ koff *
        (1 - (1 - (q.1 : ℝ) ^ (1 / θ)) * (1 - (q.2 : ℝ) ^ (1 / θ))) ^ α)
    (hF_zero : ∀ q : unitInterval × unitInterval,
      ¬ ((q.1 : ℝ) ∈ Set.Ioo 0 1 ∧ (q.2 : ℝ) ∈ Set.Ioo 0 1) → F q = 0) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose α j * θ ^ 2 *
        ProbabilityTheory.beta p ((j : ℝ) + 1) *
        ProbabilityTheory.beta θ ((j : ℝ) + (koff : ℝ) + 1))
      (∫ q : unitInterval × unitInterval, F q) := by
  let g : ℕ → unitInterval × unitInterval → ℝ := fun j q ↦
    if (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (q.2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 then
      ((-1 : ℝ) ^ j * Ring.choose α j) *
        ((q.1 : ℝ) ^ (p / θ - 1) * (1 - (q.1 : ℝ) ^ (1 / θ)) ^ j) *
        (1 - (q.2 : ℝ) ^ (1 / θ)) ^ (j + koff)
    else 0
  have hg_nn : ∀ j q, 0 ≤ g j q := fun j q ↦ by
    dsimp only [g]; split_ifs with hq
    · have hc := neg_one_pow_mul_choose_nonneg_of_nonpos hα j
      have hs := Real.rpow_pos_of_pos hq.1.1 (p / θ - 1)
      have has := sub_pos.mpr (Real.rpow_lt_one hq.1.1.le hq.1.2 (one_div_pos.mpr hθ0))
      have hat := sub_pos.mpr (Real.rpow_lt_one hq.2.1.le hq.2.2 (one_div_pos.mpr hθ0))
      positivity
    · exact le_rfl
  have hg_meas : ∀ j : ℕ, Measurable (g j) := fun j ↦ by
    let S : Set (unitInterval × unitInterval) :=
      {q | (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (q.2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1}
    have hS : MeasurableSet S :=
      (measurableSet_Ioo.preimage (continuous_subtype_val.comp continuous_fst).measurable).inter
        (measurableSet_Ioo.preimage (continuous_subtype_val.comp continuous_snd).measurable)
    exact Measurable.ite hS (by fun_prop) measurable_const
  have hsum_pt : ∀ q : unitInterval × unitInterval, HasSum (fun j ↦ g j q) (F q) := fun q ↦ by
    by_cases hq : (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (q.2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    · rw [hF_eq q hq.1 hq.2]
      have hs_lt : (q.1 : ℝ) ^ (1 / θ) < 1 :=
        Real.rpow_lt_one hq.1.1.le hq.1.2 (one_div_pos.mpr hθ0)
      have ht_lt : (q.2 : ℝ) ^ (1 / θ) < 1 :=
        Real.rpow_lt_one hq.2.1.le hq.2.2 (one_div_pos.mpr hθ0)
      have has_pos : 0 < 1 - (q.1 : ℝ) ^ (1 / θ) := sub_pos.mpr hs_lt
      have hat_pos : 0 < 1 - (q.2 : ℝ) ^ (1 / θ) := sub_pos.mpr ht_lt
      have has_lt : 1 - (q.1 : ℝ) ^ (1 / θ) < 1 :=
        sub_lt_self 1 (Real.rpow_pos_of_pos hq.1.1 _)
      have hat_lt : 1 - (q.2 : ℝ) ^ (1 / θ) < 1 :=
        sub_lt_self 1 (Real.rpow_pos_of_pos hq.2.1 _)
      have hx_lt : (1 - (q.1 : ℝ) ^ (1 / θ)) * (1 - (q.2 : ℝ) ^ (1 / θ)) < 1 :=
        (mul_lt_of_lt_one_left hat_pos has_lt).trans hat_lt
      have hx_nn : 0 ≤ (1 - (q.1 : ℝ) ^ (1 / θ)) * (1 - (q.2 : ℝ) ^ (1 / θ)) :=
        mul_nonneg has_pos.le hat_pos.le
      have habs : |(1 - (q.1 : ℝ) ^ (1 / θ)) * (1 - (q.2 : ℝ) ^ (1 / θ))| < 1 :=
        abs_lt.mpr ⟨by linarith, hx_lt⟩
      refine ((hasSum_choose_mul_neg_pow α habs).mul_left
        ((q.1 : ℝ) ^ (p / θ - 1) * (1 - (q.2 : ℝ) ^ (1 / θ)) ^ koff)).congr_fun fun j ↦ ?_
      dsimp only [g]
      rw [ite_eq_left hq, mul_pow, pow_add]; ring
    · have hg0 : ∀ j, g j q = 0 := fun j ↦ by dsimp only [g]; exact ite_eq_right hq
      simpa only [hg0, hF_zero q hq] using hasSum_zero
  have hterm_int : ∀ j : ℕ, Integrable (g j) volume ∧
      (∫ q : unitInterval × unitInterval, g j q) =
        (-1 : ℝ) ^ j * Ring.choose α j * θ ^ 2 *
          ProbabilityTheory.beta p ((j : ℝ) + 1) *
          ProbabilityTheory.beta θ ((j : ℝ) + (koff : ℝ) + 1) := by
    intro j
    let f₁ : unitInterval → ℝ := fun s ↦
      if (s : ℝ) ∈ Set.Ioo (0 : ℝ) 1 then
        (s : ℝ) ^ (p / θ - 1) * (1 - (s : ℝ) ^ (1 / θ)) ^ j
      else 0
    let f₂ : unitInterval → ℝ := fun t ↦
      if (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 then (1 - (t : ℝ) ^ (1 / θ)) ^ (j + koff) else 0
    have hf₂_meas : Measurable f₂ := Measurable.ite
      (measurableSet_Ioo.preimage continuous_subtype_val.measurable) (by fun_prop) measurable_const
    have hf₂_nn : ∀ t, 0 ≤ f₂ t := fun t ↦ by
      dsimp only [f₂]; split_ifs with ht
      · exact pow_nonneg (sub_nonneg.mpr (Real.rpow_lt_one ht.1.le ht.2 (one_div_pos.mpr hθ0)).le) _
      · exact le_rfl
    have hf₂_int : Integrable f₂ volume := Integrable.of_bound hf₂_meas.aestronglyMeasurable 1
      (.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (hf₂_nn t)]
        dsimp only [f₂]; split_ifs with ht
        · have ht_nn : 0 ≤ 1 - (t : ℝ) ^ (1 / θ) :=
            sub_nonneg.mpr (Real.rpow_lt_one ht.1.le ht.2 (one_div_pos.mpr hθ0)).le
          have ht_le : 1 - (t : ℝ) ^ (1 / θ) ≤ 1 := sub_le_self 1 (Real.rpow_nonneg ht.1.le _)
          exact pow_le_one₀ ht_nn ht_le
        · exact zero_le_one)
    have hf₁_int : Integrable f₁ volume := by
      have hpos_val : 0 < θ * ProbabilityTheory.beta p ((j : ℝ) + 1) :=
        mul_pos hθ0 (ProbabilityTheory.beta_pos hp (Nat.cast_add_one_pos j))
      have hset : (∫ s in Set.Ioo (0 : ℝ) 1,
          s ^ (p / θ - 1) * (1 - s ^ (1 / θ)) ^ j) ≠ 0 := by
        rw [integral_Ioo_rpow_mul_one_sub_rpow hθ0 hp j]; exact hpos_val.ne'
      have hIntOn : IntegrableOn (fun s : ℝ ↦ s ^ (p / θ - 1) * (1 - s ^ (1 / θ)) ^ j)
          (Set.Ioo 0 1) := by_contra fun hni ↦ hset (integral_undef hni)
      have hint_cc : IntegrableOn
          (fun s : ℝ ↦ if s ∈ Set.Ioo (0 : ℝ) 1 then s ^ (p / θ - 1) * (1 - s ^ (1 / θ)) ^ j
            else 0) (Set.Icc 0 1) :=
        (hIntOn.congr_fun (fun _ hs ↦ by rw [ite_eq_left hs]) measurableSet_Ioo).congr_set_ae
          Ioo_ae_eq_Icc.symm
      exact (unitInterval.measurePreserving_coe.integrable_comp_emb
        unitInterval.measurableEmbedding_coe).mpr hint_cc
    have hg_fac : g j = fun q : unitInterval × unitInterval ↦
        ((-1 : ℝ) ^ j * Ring.choose α j) * (f₁ q.1 * f₂ q.2) := by
      ext q
      dsimp only [g, f₁, f₂]
      by_cases h1 : (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 <;>
        by_cases h2 : (q.2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2]; ring
      · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_right h2, mul_zero, mul_zero]
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1, zero_mul, mul_zero]
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1, zero_mul, mul_zero]
    have hg_int : Integrable (g j) volume := by
      rw [hg_fac, Measure.volume_eq_prod unitInterval unitInterval]
      exact (hf₁_int.mul_prod hf₂_int).const_mul _
    refine ⟨hg_int, ?_⟩
    rw [hg_fac, integral_const_mul, Measure.volume_eq_prod unitInterval unitInterval,
      integral_prod_mul f₁ f₂]
    have hI₁ : (∫ s : unitInterval, f₁ s) = θ * ProbabilityTheory.beta p ((j : ℝ) + 1) := by
      dsimp only [f₁]
      rw [integral_unitInterval_Ioo_eq
          (f := fun s : ℝ ↦ s ^ (p / θ - 1) * (1 - s ^ (1 / θ)) ^ j),
        integral_Ioo_rpow_mul_one_sub_rpow hθ0 hp j]
    have hI₂ : (∫ t : unitInterval, f₂ t) =
        θ * ProbabilityTheory.beta θ ((j : ℝ) + (koff : ℝ) + 1) := by
      dsimp only [f₂]
      rw [integral_unitInterval_Ioo_eq (f := fun t : ℝ ↦ (1 - t ^ (1 / θ)) ^ (j + koff)),
        integral_Ioo_one_sub_rpow_pow hθ0 (j + koff)]
      push_cast; ring_nf
    rw [hI₁, hI₂]; ring
  have hlin : (∫⁻ q, ENNReal.ofReal (F q)) =
      ∑' j : ℕ, ENNReal.ofReal ((-1 : ℝ) ^ j * Ring.choose α j * θ ^ 2 *
        ProbabilityTheory.beta p ((j : ℝ) + 1) *
        ProbabilityTheory.beta θ ((j : ℝ) + (koff : ℝ) + 1)) := by
    have hofReal : ∀ q, ENNReal.ofReal (F q) = ∑' j, ENNReal.ofReal (g j q) := fun q ↦ by
      rw [← (hsum_pt q).tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hg_nn j q) (hsum_pt q).summable
    simp_rw [hofReal]
    rw [lintegral_tsum fun j ↦ (hg_meas j).ennreal_ofReal.aemeasurable]
    refine tsum_congr fun j ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hterm_int j).1
        (Filter.Eventually.of_forall (hg_nn j)),
      (hterm_int j).2]
  have hterm_nn : ∀ j : ℕ, 0 ≤ (-1 : ℝ) ^ j * Ring.choose α j * θ ^ 2 *
      ProbabilityTheory.beta p ((j : ℝ) + 1) *
      ProbabilityTheory.beta θ ((j : ℝ) + (koff : ℝ) + 1) := fun j ↦ by
    have hc := neg_one_pow_mul_choose_nonneg_of_nonpos hα j
    have hb1 := ProbabilityTheory.beta_pos hp (Nat.cast_add_one_pos j)
    have hb2 : 0 < ProbabilityTheory.beta θ ((j : ℝ) + (koff : ℝ) + 1) :=
      ProbabilityTheory.beta_pos hθ0 (by positivity)
    positivity
  have hne_top : (∑' j : ℕ, ENNReal.ofReal ((-1 : ℝ) ^ j * Ring.choose α j * θ ^ 2 *
      ProbabilityTheory.beta p ((j : ℝ) + 1) *
      ProbabilityTheory.beta θ ((j : ℝ) + (koff : ℝ) + 1))) ≠ ⊤ := by
    rw [← hlin]
    exact ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hF_nn)).mp hF_int.2).ne
  have hsumm : Summable (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose α j * θ ^ 2 *
      ProbabilityTheory.beta p ((j : ℝ) + 1) *
      ProbabilityTheory.beta θ ((j : ℝ) + (koff : ℝ) + 1)) :=
    (ENNReal.summable_toReal hne_top).congr fun j ↦ ENNReal.toReal_ofReal (hterm_nn j)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF_nn)
    hF_int.1, hlin, ← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsumm,
    ENNReal.toReal_ofReal (tsum_nonneg hterm_nn)]
  exact hsumm.hasSum

private lemma hasSum_integral_bgwDerivTerm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose (θ - 1) j * θ ^ 2 *
        ProbabilityTheory.beta 1 ((j : ℝ) + 1) *
        ProbabilityTheory.beta θ ((j : ℝ) + 2))
      (∫ q : unitInterval × unitInterval, bgwDerivTerm θ q.1 q.2) := by
  have hint := integrable_unitInterval_of_Icc (measurable_bgwDerivTerm θ)
    fun _ ↦ bgwDerivTerm_mem_Icc hθ0 hθ1
  have hs := hasSum_integral_bgwDerivTerm_general (α := θ - 1) (p := 1) (koff := 1)
    hθ0 (sub_nonpos.mpr hθ1) one_pos (fun q ↦ bgwDerivTerm θ q.1 q.2)
    (fun q ↦ (bgwDerivTerm_mem_Icc hθ0 hθ1).1) hint
    (fun q h1 h2 ↦ by rw [bgwDerivTerm, ite_eq_left ⟨h1, h2⟩]; ring_nf)
    (fun q hq ↦ by rw [bgwDerivTerm, ite_eq_right hq])
  refine hs.congr_fun fun j ↦ ?_
  push_cast; ring_nf

private lemma hasSum_integral_bgwDerivTerm_sq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j * θ ^ 2 *
        ProbabilityTheory.beta (2 - θ) ((j : ℝ) + 1) *
        ProbabilityTheory.beta θ ((j : ℝ) + 3))
      (∫ q : unitInterval × unitInterval, (bgwDerivTerm θ q.1 q.2) ^ 2) := by
  have hint : Integrable (fun q : unitInterval × unitInterval ↦ (bgwDerivTerm θ q.1 q.2) ^ 2)
      volume :=
    integrable_unitInterval_of_Icc ((measurable_bgwDerivTerm θ).pow_const 2) fun q ↦ by
      obtain ⟨h0, h1⟩ := bgwDerivTerm_mem_Icc hθ0 hθ1 (s := q.1) (t := q.2)
      exact ⟨sq_nonneg _, by nlinarith⟩
  have hs := hasSum_integral_bgwDerivTerm_general (α := 2 * θ - 2) (p := 2 - θ) (koff := 2)
    hθ0 (by linarith) (by linarith) (fun q ↦ (bgwDerivTerm θ q.1 q.2) ^ 2)
    (fun q ↦ sq_nonneg _) hint
    (fun q h1 h2 ↦ by
      rw [bgwDerivTerm, ite_eq_left ⟨h1, h2⟩]
      have hs_pos : 0 < (q.1 : ℝ) ^ (1 / θ) := Real.rpow_pos_of_pos h1.1 _
      have hD_pos : 0 < 1 - (1 - (q.1 : ℝ) ^ (1 / θ)) * (1 - (q.2 : ℝ) ^ (1 / θ)) :=
        hs_pos.trans (bgwDerivTerm_inner_pos hθ0 h1 h2)
      have hexp_s : ((q.1 : ℝ) ^ (1 / θ - 1)) ^ 2 = (q.1 : ℝ) ^ ((2 - θ) / θ - 1) := by
        rw [sq, ← Real.rpow_add h1.1]
        congr 1; field_simp [hθ0.ne']; ring
      have hexp_D : ((1 - (1 - (q.1 : ℝ) ^ (1 / θ)) * (1 - (q.2 : ℝ) ^ (1 / θ))) ^ (θ - 1)) ^ 2 =
          (1 - (1 - (q.1 : ℝ) ^ (1 / θ)) * (1 - (q.2 : ℝ) ^ (1 / θ))) ^ (2 * θ - 2) := by
        rw [sq, ← Real.rpow_add hD_pos]
        congr 1; ring
      rw [mul_pow, mul_pow, hexp_s, hexp_D])
    (fun q hq ↦ by rw [bgwDerivTerm, ite_eq_right hq, zero_pow two_ne_zero])
  refine hs.congr_fun fun j ↦ ?_
  push_cast; ring_nf

/-- Summability of the first Beta-product series in `detteRegDep` of `bgwCopula` for
$0 < \theta \le 1$. -/
theorem summable_detteRegDep_bgwCopula_sq_term {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Summable (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j *
      ProbabilityTheory.beta (2 - θ) ((j : ℝ) + 1) *
      ProbabilityTheory.beta θ ((j : ℝ) + 3)) := by
  have hs := (hasSum_integral_bgwDerivTerm_sq hθ0 hθ1).summable.mul_left (1 / θ ^ 2)
  refine hs.congr fun j ↦ ?_
  field_simp [hθ0.ne']

/-- Summability of the second Beta-product series in `detteRegDep` of `bgwCopula` for
$0 < \theta \le 1$. -/
theorem summable_detteRegDep_bgwCopula_linear_term {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Summable (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose (θ - 1) j *
      ProbabilityTheory.beta 1 ((j : ℝ) + 1) *
      ProbabilityTheory.beta θ ((j : ℝ) + 2)) := by
  have hs := (hasSum_integral_bgwDerivTerm hθ0 hθ1).summable.mul_left (1 / θ ^ 2)
  refine hs.congr fun j ↦ ?_
  field_simp [hθ0.ne']

/-- **Theorem 5.2 (Single-series form)**: for $0 < \theta \le 1$, Dette--Siburg--Stoimenov's
regression dependence measure of `bgwCopula θ hθ0 hθ1` equals
$$r(C_\theta) = -2 + 6\theta^2 \sum_{j=0}^\infty (-1)^j \binom{2\theta - 2}{j}
B(2 - \theta, j + 1)\,B(\theta, j + 3).$$ -/
theorem detteRegDep_bgwCopula_eq_single_tsum {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgwCopula θ hθ0 hθ1).detteRegDep =
      -2 + 6 * θ ^ 2 * ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j *
        ProbabilityTheory.beta (2 - θ) ((j : ℝ) + 1) *
        ProbabilityTheory.beta θ ((j : ℝ) + 3) := by
  have hae : (fun p : unitInterval × unitInterval ↦
      (deriv (fun s : ℝ ↦ (bgwCopula θ hθ0 hθ1).cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2) =ᵐ[volume]
      fun p : unitInterval × unitInterval ↦ (1 - bgwDerivTerm θ p.1 p.2) ^ 2 := by
    filter_upwards [ae_prod_mem_Ioo_unitInterval] with ⟨u, v⟩ ⟨hu, hv⟩
    rw [deriv_bgwCopula_cdf_left hθ0 hθ1 hu hv]
    simp [bgwDerivTerm, hu, hv]
  have hintB := integrable_unitInterval_of_Icc (measurable_bgwDerivTerm θ)
    fun _ ↦ bgwDerivTerm_mem_Icc hθ0 hθ1
  have hintB2 : Integrable (fun q : unitInterval × unitInterval ↦ (bgwDerivTerm θ q.1 q.2) ^ 2)
      volume :=
    integrable_unitInterval_of_Icc ((measurable_bgwDerivTerm θ).pow_const 2) fun q ↦ by
      obtain ⟨h0, h1⟩ := bgwDerivTerm_mem_Icc hθ0 hθ1 (s := q.1) (t := q.2)
      exact ⟨sq_nonneg _, by nlinarith⟩
  rw [Copula.detteRegDep_def, integral_congr_ae hae,
    show (fun p : unitInterval × unitInterval ↦ (1 - bgwDerivTerm θ p.1 p.2) ^ 2) =
      fun p ↦ (1 - 2 * bgwDerivTerm θ p.1 p.2) + (bgwDerivTerm θ p.1 p.2) ^ 2 from
      funext fun _ ↦ by ring,
    integral_add (f := fun p : unitInterval × unitInterval ↦ 1 - 2 * bgwDerivTerm θ p.1 p.2)
      (g := fun p : unitInterval × unitInterval ↦ (bgwDerivTerm θ p.1 p.2) ^ 2)
      ((integrable_const 1).sub (hintB.const_mul 2)) hintB2,
    integral_sub (f := fun _ : unitInterval × unitInterval ↦ (1 : ℝ))
      (g := fun p : unitInterval × unitInterval ↦ 2 * bgwDerivTerm θ p.1 p.2)
      (integrable_const 1) (hintB.const_mul 2),
    integral_const_mul, integral_bgwDerivTerm_eq_half hθ0 hθ1, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  rw [← (hasSum_integral_bgwDerivTerm_sq hθ0 hθ1).tsum_eq]
  have hts : (∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j * θ ^ 2 *
      ProbabilityTheory.beta (2 - θ) ((j : ℝ) + 1) * ProbabilityTheory.beta θ ((j : ℝ) + 3)) =
      θ ^ 2 * ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j *
        ProbabilityTheory.beta (2 - θ) ((j : ℝ) + 1) *
        ProbabilityTheory.beta θ ((j : ℝ) + 3) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun j ↦ by ring
  rw [hts]; ring

/-- **Theorem 5.2 (Repaired two-series form)**: for $0 < \theta \le 1$, correcting the first
binomial coefficient in the printed formula (`GBWDist.tex:586`) from $\binom{\theta - 1}{j}$ to
$\binom{2\theta - 2}{j}$ yields
$$r(C_\theta) = 4 + 6\theta^2 \sum_{j=0}^\infty (-1)^j \Bigl[
\binom{2\theta - 2}{j} B(2 - \theta, j + 1) B(\theta, j + 3) -
2\binom{\theta - 1}{j} B(1, j + 1) B(\theta, j + 2)\Bigr].$$ -/
theorem detteRegDep_bgwCopula {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgwCopula θ hθ0 hθ1).detteRegDep =
      4 + 6 * θ ^ 2 * ∑' j : ℕ,
        ((-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j *
          ProbabilityTheory.beta (2 - θ) ((j : ℝ) + 1) *
          ProbabilityTheory.beta θ ((j : ℝ) + 3) -
        2 * ((-1 : ℝ) ^ j * Ring.choose (θ - 1) j *
          ProbabilityTheory.beta 1 ((j : ℝ) + 1) *
          ProbabilityTheory.beta θ ((j : ℝ) + 2))) := by
  have hs1 := summable_detteRegDep_bgwCopula_sq_term hθ0 hθ1
  have hs2 := (summable_detteRegDep_bgwCopula_linear_term hθ0 hθ1).mul_left 2
  have hsum_lin :
      6 * θ ^ 2 * (∑' j : ℕ, 2 * ((-1 : ℝ) ^ j * Ring.choose (θ - 1) j *
        ProbabilityTheory.beta 1 ((j : ℝ) + 1) *
        ProbabilityTheory.beta θ ((j : ℝ) + 2))) = 6 := by
    rw [tsum_mul_left]
    have hI := (hasSum_integral_bgwDerivTerm hθ0 hθ1).tsum_eq
    rw [integral_bgwDerivTerm_eq_half hθ0 hθ1] at hI
    have hrew : (∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose (θ - 1) j * θ ^ 2 *
        ProbabilityTheory.beta 1 ((j : ℝ) + 1) * ProbabilityTheory.beta θ ((j : ℝ) + 2)) =
        θ ^ 2 * ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose (θ - 1) j *
          ProbabilityTheory.beta 1 ((j : ℝ) + 1) * ProbabilityTheory.beta θ ((j : ℝ) + 2) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun j ↦ by ring
    rw [hrew] at hI
    linarith
  rw [hs1.tsum_sub hs2, mul_sub, hsum_lin, detteRegDep_bgwCopula_eq_single_tsum hθ0 hθ1]
  ring

/-- **Theorem 5.2 (Measure / Sklar form)**: for $a, b_1, b_2 > 0$ and $0 < \theta \le 1$,
`detteRegDep` of `sklarCopula (bgwMeasure a b₁ b₂ θ)` satisfies the repaired Theorem 5.2 series
formula. -/
theorem detteRegDep_sklarCopula_bgwMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (@sklarCopula (bgwMeasure a b₁ b₂ θ)
      (isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1) inferInstance
      inferInstance).detteRegDep =
      4 + 6 * θ ^ 2 * ∑' j : ℕ,
        ((-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j *
          ProbabilityTheory.beta (2 - θ) ((j : ℝ) + 1) *
          ProbabilityTheory.beta θ ((j : ℝ) + 3) -
        2 * ((-1 : ℝ) ^ j * Ring.choose (θ - 1) j *
          ProbabilityTheory.beta 1 ((j : ℝ) + 1) *
          ProbabilityTheory.beta θ ((j : ℝ) + 2))) := by
  rw [sklarCopula_bgwMeasure ha hb₁ hb₂ hθ0 hθ1, detteRegDep_bgwCopula hθ0 hθ1]

/-- At $\theta = 1$, Dette--Siburg--Stoimenov's regression dependence of `bgwCopula` vanishes. -/
theorem detteRegDep_bgwCopula_one : (bgwCopula 1 one_pos le_rfl).detteRegDep = 0 := by
  rw [bgwCopula_one, Copula.detteRegDep_indep]

/-- Strict positivity $0 < r(C_\theta)$ of Dette--Siburg--Stoimenov's regression dependence for
every $0 < \theta < 1$. -/
theorem detteRegDep_bgwCopula_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < (bgwCopula θ hθ0 hθ1.le).detteRegDep := by
  let C : Copula := bgwCopula θ hθ0 hθ1.le
  have hintB := integrable_unitInterval_of_Icc (measurable_bgwDerivTerm θ)
    fun _ ↦ bgwDerivTerm_mem_Icc hθ0 hθ1.le
  have hintB2 : Integrable (fun q : unitInterval × unitInterval ↦ (bgwDerivTerm θ q.1 q.2) ^ 2)
      volume :=
    integrable_unitInterval_of_Icc ((measurable_bgwDerivTerm θ).pow_const 2) fun q ↦ by
      obtain ⟨h0, h1⟩ := bgwDerivTerm_mem_Icc hθ0 hθ1.le (s := q.1) (t := q.2)
      exact ⟨sq_nonneg _, by nlinarith⟩
  have hD_int : Integrable (fun p : unitInterval × unitInterval ↦
      deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ)) volume := by
    have hae : (fun p : unitInterval × unitInterval ↦ 1 - bgwDerivTerm θ p.1 p.2) =ᵐ[volume]
        fun p : unitInterval × unitInterval ↦
          deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ) := by
      filter_upwards [ae_prod_mem_Ioo_unitInterval] with ⟨u, v⟩ ⟨hu, hv⟩
      rw [deriv_bgwCopula_cdf_left hθ0 hθ1.le hu hv, bgwDerivTerm, ite_eq_left ⟨hu, hv⟩]
    exact ((integrable_const 1).sub hintB).congr hae
  have hD2_int : Integrable (fun p : unitInterval × unitInterval ↦
      (deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2) volume := by
    have hae : (fun p : unitInterval × unitInterval ↦
          (1 - 2 * bgwDerivTerm θ p.1 p.2) + (bgwDerivTerm θ p.1 p.2) ^ 2) =ᵐ[volume]
        fun p : unitInterval × unitInterval ↦
          (deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2 := by
      filter_upwards [ae_prod_mem_Ioo_unitInterval] with ⟨u, v⟩ ⟨hu, hv⟩
      rw [deriv_bgwCopula_cdf_left hθ0 hθ1.le hu hv, bgwDerivTerm, ite_eq_left ⟨hu, hv⟩]; ring
    exact (((integrable_const 1).sub (hintB.const_mul 2)).add hintB2).congr hae
  let G : unitInterval × unitInterval → ℝ := fun p ↦
    if (p.1 : ℝ) ∈ Set.Ioo 0 1 ∧ (p.2 : ℝ) ∈ Set.Ioo 0 1 then
      (1 - bgwDerivTerm θ p.1 p.2 - (p.2 : ℝ)) ^ 2
    else 0
  have hG_eq : (fun p : unitInterval × unitInterval ↦
      (deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ) - (p.2 : ℝ)) ^ 2) =ᵐ[volume] G := by
    filter_upwards [ae_prod_mem_Ioo_unitInterval] with ⟨u, v⟩ ⟨hu, hv⟩
    dsimp only [G]
    rw [ite_eq_left ⟨hu, hv⟩, deriv_bgwCopula_cdf_left hθ0 hθ1.le hu hv, bgwDerivTerm,
      ite_eq_left ⟨hu, hv⟩]
  have hex_pt : ∃ s t : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 - bgwDerivTerm θ s t - t ≠ 0 := by
    by_contra! hall
    have hind : C = Copula.indep := by
      refine Copula.ext fun u v ↦ ?_
      rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv0
      · have hv' : v = 0 := Subtype.ext hv0.symm; subst hv'; simp
      rcases eq_or_lt_of_le (unitInterval.le_one v) with hv1 | hv1
      · have hv' : v = 1 := Subtype.ext hv1; subst hv'; simp
      let h : ℝ → ℝ := fun s ↦ C.cdf s v - s * (v : ℝ)
      have hcont : ContinuousOn h (Set.Icc 0 1) :=
        (((C.continuous_uncurry_cdf.comp (continuous_id.prodMk continuous_const))).sub
          (continuous_id.mul continuous_const)).continuousOn
      have hderiv : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1),
          HasDerivWithinAt h 0 (interior (Set.Icc (0 : ℝ) 1)) s := fun s hs ↦ by
        rw [interior_Icc] at hs
        have h0 := hall s (v : ℝ) hs ⟨hv0, hv1⟩
        have hdC := hasDerivAt_bgwCopula_cdf_left hθ0 hθ1.le hs ⟨hv0, hv1⟩
        have hdL : HasDerivAt (fun x : ℝ ↦ x * (v : ℝ)) (v : ℝ) s := by
          simpa using (hasDerivAt_id s).mul_const (v : ℝ)
        have hd_sub := hdC.sub hdL
        have heq_d : 1 - s ^ (1 / θ - 1) * (1 - (v : ℝ) ^ (1 / θ)) *
            (1 - (1 - s ^ (1 / θ)) * (1 - (v : ℝ) ^ (1 / θ))) ^ (θ - 1) - (v : ℝ) = 0 := by
          rw [bgwDerivTerm, ite_eq_left ⟨hs, hv0, hv1⟩] at h0; exact h0
        rw [heq_d] at hd_sub
        exact hd_sub.hasDerivWithinAt
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1) hcont hderiv
        (fun _ _ ↦ le_rfl)
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1) hcont hderiv
        (fun _ _ ↦ le_rfl)
      have h0_eq : h 0 = 0 := by dsimp only [h]; rw [C.cdf_of_nonpos_left le_rfl v]; ring
      have hle1 : 0 ≤ h u :=
        h0_eq ▸ hmono (Set.left_mem_Icc.mpr zero_le_one) u.2 (unitInterval.nonneg u)
      have hle2 : h u ≤ 0 :=
        h0_eq ▸ hanti (Set.left_mem_Icc.mpr zero_le_one) u.2 (unitInterval.nonneg u)
      have hu_zero : h u = 0 := le_antisymm hle2 hle1
      dsimp only [h] at hu_zero
      rw [← C.cdf_coe u v, Copula.indep_apply]
      linarith
    exact bgwCopula_ne_indep hθ0 hθ1 hind
  rcases hex_pt with ⟨s₀, t₀, hs₀, ht₀, hne₀⟩
  have hG_int : Integrable G volume := by
    let S : Set (unitInterval × unitInterval) :=
      {p | (p.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (p.2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1}
    have hS : MeasurableSet S :=
      (measurableSet_Ioo.preimage (continuous_subtype_val.comp continuous_fst).measurable).inter
        (measurableSet_Ioo.preimage (continuous_subtype_val.comp continuous_snd).measurable)
    have hGm : Measurable G := Measurable.ite hS
      (((measurable_const.sub (measurable_bgwDerivTerm θ)).sub
        (continuous_subtype_val.comp continuous_snd).measurable).pow_const 2)
      measurable_const
    exact Integrable.of_bound hGm.aestronglyMeasurable 4 (.of_forall fun p ↦ by
      dsimp only [G]; split_ifs
      · obtain ⟨h0, h1⟩ := bgwDerivTerm_mem_Icc hθ0 hθ1.le (s := p.1) (t := p.2)
        have hv0 := unitInterval.nonneg p.2
        have hv1 := unitInterval.le_one p.2
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith
      · norm_num)
  have hG_pos : 0 < ∫ p : unitInterval × unitInterval, G p := by
    rw [integral_pos_iff_support_of_nonneg (fun p ↦ by dsimp [G]; split_ifs <;> positivity) hG_int]
    let V : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
    let W : Set (ℝ × ℝ) := V ∩ {z : ℝ × ℝ | 1 - bgwDerivTerm θ z.1 z.2 - z.2 ≠ 0}
    have hB_cont : ContinuousOn (fun z : ℝ × ℝ ↦ bgwDerivTerm θ z.1 z.2) V := by
      have hfst : ContinuousOn (fun z : ℝ × ℝ ↦ z.1) V := continuousOn_fst
      have hsnd : ContinuousOn (fun z : ℝ × ℝ ↦ z.2) V := continuousOn_snd
      refine ContinuousOn.congr (f := fun z : ℝ × ℝ ↦
          z.1 ^ (1 / θ - 1) * (1 - z.2 ^ (1 / θ)) *
            (1 - (1 - z.1 ^ (1 / θ)) * (1 - z.2 ^ (1 / θ))) ^ (θ - 1)) ?_
        fun z hz ↦ by
          dsimp only [V] at hz
          rw [Set.mem_prod] at hz
          rw [bgwDerivTerm, ite_eq_left hz]
      refine ((hfst.rpow_const fun z hz ↦ Or.inl hz.1.1.ne').mul
        (continuousOn_const.sub
          (hsnd.rpow_const fun z hz ↦ Or.inl hz.2.1.ne'))).mul
        ((continuousOn_const.sub ((continuousOn_const.sub
          (hfst.rpow_const fun z hz ↦ Or.inl hz.1.1.ne')).mul
          (continuousOn_const.sub
            (hsnd.rpow_const fun z hz ↦ Or.inl hz.2.1.ne')))).rpow_const
          fun z hz ↦ Or.inl ?_)
      dsimp only [V] at hz
      rw [Set.mem_prod] at hz
      exact ((Real.rpow_pos_of_pos hz.1.1 _).trans (bgwDerivTerm_inner_pos hθ0 hz.1 hz.2)).ne'
    have hV_open : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
    have hW_open : IsOpen W :=
      ((continuousOn_const.sub hB_cont).sub continuousOn_snd).isOpen_inter_preimage
        hV_open isOpen_compl_singleton
    have hW_ne : W.Nonempty := ⟨(s₀, t₀), ⟨hs₀, ht₀⟩, hne₀⟩
    have hW_pos : 0 < (volume : Measure (ℝ × ℝ)) W := hW_open.measure_pos volume hW_ne
    have hmp : MeasurePreserving (Prod.map ((↑) : unitInterval → ℝ) ((↑) : unitInterval → ℝ))
        (volume : Measure (unitInterval × unitInterval))
        ((volume : Measure (ℝ × ℝ)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
      rw [Measure.volume_eq_prod unitInterval unitInterval, Measure.volume_eq_prod ℝ ℝ,
        ← Measure.prod_restrict]
      exact unitInterval.measurePreserving_coe.prod unitInterval.measurePreserving_coe
    have hpre_pos :
        0 < volume (Prod.map ((↑) : unitInterval → ℝ) ((↑) : unitInterval → ℝ) ⁻¹' W) := by
      rw [hmp.measure_preimage hW_open.measurableSet.nullMeasurableSet,
        Measure.restrict_apply hW_open.measurableSet]
      have hsub : W ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = W :=
        Set.inter_eq_left.mpr (Set.inter_subset_left.trans
          (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
      rwa [hsub]
    refine hpre_pos.trans_le (measure_mono fun p hp ↦ ?_)
    rcases hp with ⟨⟨hp1, hp2⟩, hpne⟩
    rw [Function.mem_support]
    dsimp only [G]
    rw [ite_eq_left ⟨hp1, hp2⟩]
    exact pow_ne_zero 2 hpne
  have hprod_eval : (∫ p : unitInterval × unitInterval,
      deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ) * (p.2 : ℝ)) = 1 / 3 := by
    have hae_m : (fun p : unitInterval × unitInterval ↦
        deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ) * (p.2 : ℝ)) =ᵐ[volume]
        fun p : unitInterval × unitInterval ↦ (1 - bgwDerivTerm θ p.1 p.2) * (p.2 : ℝ) := by
      filter_upwards [ae_prod_mem_Ioo_unitInterval] with ⟨u, v⟩ ⟨hu, hv⟩
      rw [deriv_bgwCopula_cdf_left hθ0 hθ1.le hu hv, bgwDerivTerm, ite_eq_left ⟨hu, hv⟩]
    have hint_p : Integrable (fun p : unitInterval × unitInterval ↦
        (1 - bgwDerivTerm θ p.1 p.2) * (p.2 : ℝ)) volume := by
      refine Integrable.of_bound (((measurable_const.sub (measurable_bgwDerivTerm θ)).mul
        (continuous_subtype_val.comp continuous_snd).measurable).aestronglyMeasurable) 1
        (.of_forall fun p ↦ ?_)
      obtain ⟨_, _⟩ := bgwDerivTerm_mem_Icc hθ0 hθ1.le (s := p.1) (t := p.2)
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (unitInterval.nonneg p.2))]
      exact (mul_le_of_le_one_left (unitInterval.nonneg p.2) (by linarith)).trans
        (unitInterval.le_one p.2)
    rw [integral_congr_ae hae_m, Measure.volume_eq_prod unitInterval unitInterval,
      integral_prod_symm _ (by rwa [← Measure.volume_eq_prod unitInterval unitInterval])]
    have hslice : ∀ᵐ v : unitInterval ∂volume,
        (∫ u : unitInterval, (1 - bgwDerivTerm θ u v) * (v : ℝ)) = (v : ℝ) ^ 2 := by
      filter_upwards [ae_mem_Ioo_unitInterval] with v hv
      rw [integral_mul_const, integral_unitInterval_one_sub_bgwDerivTerm hθ0 hθ1.le hv, sq]
    rw [integral_congr_ae hslice, integral_unitInterval_eq_intervalIntegral (fun t : ℝ ↦ t ^ 2)]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (t ^ 2) t :=
      fun t _ ↦ (((hasDerivAt_id' t).pow 3).div_const 3).congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.pow 2).intervalIntegrable 0 1)]
    norm_num
  have hv2_eval : (∫ p : unitInterval × unitInterval, (p.2 : ℝ) ^ 2) = 1 / 3 := by
    rw [show (fun p : unitInterval × unitInterval ↦ (p.2 : ℝ) ^ 2) =
        fun p : unitInterval × unitInterval ↦ (1 : ℝ) * (p.2 : ℝ) ^ 2 from
        funext fun _ ↦ (one_mul _).symm,
      Measure.volume_eq_prod unitInterval unitInterval,
      integral_prod_mul (fun _ : unitInterval ↦ (1 : ℝ)) (fun v : unitInterval ↦ (v : ℝ) ^ 2),
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one,
      one_mul, integral_unitInterval_eq_intervalIntegral (fun t : ℝ ↦ t ^ 2)]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (t ^ 2) t :=
      fun t _ ↦ (((hasDerivAt_id' t).pow 3).div_const 3).congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.pow 2).intervalIntegrable 0 1)]
    norm_num
  have hD_prod_int : Integrable (fun p : unitInterval × unitInterval ↦
      deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ) * (p.2 : ℝ)) volume := by
    have hae_m : (fun p : unitInterval × unitInterval ↦
          (1 - bgwDerivTerm θ p.1 p.2) * (p.2 : ℝ)) =ᵐ[volume]
        fun p : unitInterval × unitInterval ↦
          deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ) * (p.2 : ℝ) := by
      filter_upwards [ae_prod_mem_Ioo_unitInterval] with ⟨u, v⟩ ⟨hu, hv⟩
      rw [deriv_bgwCopula_cdf_left hθ0 hθ1.le hu hv, bgwDerivTerm, ite_eq_left ⟨hu, hv⟩]
    have hint_p : Integrable (fun p : unitInterval × unitInterval ↦
        (1 - bgwDerivTerm θ p.1 p.2) * (p.2 : ℝ)) volume := by
      refine Integrable.of_bound (((measurable_const.sub (measurable_bgwDerivTerm θ)).mul
        (continuous_subtype_val.comp continuous_snd).measurable).aestronglyMeasurable) 1
        (.of_forall fun p ↦ ?_)
      obtain ⟨_, _⟩ := bgwDerivTerm_mem_Icc hθ0 hθ1.le (s := p.1) (t := p.2)
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (unitInterval.nonneg p.2))]
      exact (mul_le_of_le_one_left (unitInterval.nonneg p.2) (by linarith)).trans
        (unitInterval.le_one p.2)
    exact hint_p.congr hae_m
  have hv2_int : Integrable (fun p : unitInterval × unitInterval ↦ (p.2 : ℝ) ^ 2) volume :=
    Integrable.of_bound
      ((continuous_subtype_val.comp continuous_snd).measurable.pow_const 2).aestronglyMeasurable 1
      (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [unitInterval.nonneg p.2, unitInterval.le_one p.2])
  rw [← integral_congr_ae hG_eq] at hG_pos
  have hexp : (fun p : unitInterval × unitInterval ↦
      (deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ) - (p.2 : ℝ)) ^ 2) =
      fun p ↦ (deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2 -
        2 * (deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ) * (p.2 : ℝ)) + (p.2 : ℝ) ^ 2 :=
    funext fun _ ↦ by ring
  rw [hexp, integral_add (f := fun p : unitInterval × unitInterval ↦
      (deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2 -
      2 * (deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ) * (p.2 : ℝ)))
    (g := fun p : unitInterval × unitInterval ↦ (p.2 : ℝ) ^ 2)
    (hD2_int.sub (hD_prod_int.const_mul 2)) hv2_int,
    integral_sub (f := fun p : unitInterval × unitInterval ↦
      (deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2)
    (g := fun p : unitInterval × unitInterval ↦
      2 * (deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ) * (p.2 : ℝ)))
    hD2_int (hD_prod_int.const_mul 2),
    integral_const_mul, hprod_eval, hv2_eval] at hG_pos
  rw [Copula.detteRegDep_def]
  change 0 < 6 * (∫ p : unitInterval × unitInterval,
    (deriv (fun s : ℝ ↦ C.cdf s (p.2 : ℝ)) (p.1 : ℝ)) ^ 2) - 2
  linarith

/-- Characterization of vanishing regression dependence: for $0 < \theta \le 1$,
$r(C_\theta) = 0$ if and only if $\theta = 1$. -/
theorem detteRegDep_bgwCopula_eq_zero_iff {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgwCopula θ hθ0 hθ1).detteRegDep = 0 ↔ θ = 1 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rcases hθ1.eq_or_lt with rfl | hlt
    · rfl
    · exact absurd h0 (detteRegDep_bgwCopula_pos hθ0 hlt).ne'
  · rintro rfl
    exact detteRegDep_bgwCopula_one

private lemma choose_neg_one_half_rec (j : ℕ) :
    (-1 : ℝ) ^ (j + 1) * Ring.choose (-(1 / 2 : ℝ)) (j + 1) =
      ((-1 : ℝ) ^ j * Ring.choose (-(1 / 2 : ℝ)) j) * (((j : ℝ) + 1 / 2) / ((j : ℝ) + 1)) := by
  have hrec : Ring.choose (-(1 / 2 : ℝ)) (j + 1) =
      Ring.choose (-(1 / 2 : ℝ)) j * (-(1 / 2 : ℝ) - j) / (j + 1 : ℝ) := by
    have hfac : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
    rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
      descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, npow_one, npow_zero, nsmul_one,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp [hfac, hj1]
  rw [pow_succ (-1 : ℝ), hrec]; ring

/-- Genuine-carrier counterexample at $\theta = 1 / 2$ refuting the printed Theorem 5.2 and
Appendix (`GBWDist.tex:586, 1021`) regression-dependence formula (which writes
$\binom{\theta - 1}{j}$ instead of $\binom{2\theta - 2}{j}$ in the first term): at $\theta = 1 / 2$,
the printed series converges to a strictly negative value, whereas
$0 \le r(C_{1 / 2})$. -/
theorem detteRegDep_bgwCopula_printed_counterexample :
    let h0 : (0 : ℝ) < 1 / 2 := by norm_num
    let h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let printedTerm : ℕ → ℝ := fun j ↦
      (-1 : ℝ) ^ j * Ring.choose ((1 / 2 : ℝ) - 1) j *
        (ProbabilityTheory.beta (2 - (1 / 2 : ℝ)) ((j : ℝ) + 1) *
          ProbabilityTheory.beta (1 / 2 : ℝ) ((j : ℝ) + 3) -
        2 * (ProbabilityTheory.beta 1 ((j : ℝ) + 1) *
          ProbabilityTheory.beta (1 / 2 : ℝ) ((j : ℝ) + 2)))
    let printedVal : ℝ := 4 + 6 * (1 / 2 : ℝ) ^ 2 * ∑' j : ℕ, printedTerm j
    Summable printedTerm ∧
      printedVal < 0 ∧
      0 ≤ (bgwCopula (1 / 2) h0 h1).detteRegDep ∧
      (bgwCopula (1 / 2) h0 h1).detteRegDep ≠ printedVal := by
  intro h0 h1 printedTerm printedVal
  let w : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * Ring.choose (-(1 / 2 : ℝ)) j
  let c : ℕ → ℝ := fun j ↦
    ProbabilityTheory.beta (3 / 2 : ℝ) ((j : ℝ) + 1) *
      ProbabilityTheory.beta (1 / 2 : ℝ) ((j : ℝ) + 3)
  let lin : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * Ring.choose ((1 / 2 : ℝ) - 1) j *
      ProbabilityTheory.beta 1 ((j : ℝ) + 1) *
      ProbabilityTheory.beta (1 / 2 : ℝ) ((j : ℝ) + 2)
  have hw0 : w 0 = 1 := by simp [w]
  have hw1 : w 1 = 1 / 2 := by
    have := choose_neg_one_half_rec 0
    simp only [Nat.cast_zero, zero_add] at this
    change w 1 = w 0 * _ at this
    rw [hw0] at this; linarith
  have hw2 : w 2 = 3 / 8 := by
    have := choose_neg_one_half_rec 1
    simp only [Nat.cast_one] at this
    change w 2 = w 1 * _ at this
    rw [hw1] at this; linarith
  have hw_nn : ∀ j : ℕ, 0 ≤ w j :=
    neg_one_pow_mul_choose_nonneg_of_nonpos (by norm_num)
  have hw_anti : Antitone w := antitone_nat_of_succ_le fun j ↦ by
    change w (j + 1) ≤ w j
    have hrec : w (j + 1) = w j * (((j : ℝ) + 1 / 2) / ((j : ℝ) + 1)) :=
      choose_neg_one_half_rec j
    rw [hrec]
    exact mul_le_of_le_one_right (hw_nn j)
      ((div_le_one (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mpr (by linarith))
  have hw_le1 : ∀ j : ℕ, w j ≤ 1 := fun j ↦ (hw_anti j.zero_le).trans_eq hw0
  have hw_tail : ∀ j : ℕ, w (j + 2) ≤ 3 / 8 := fun j ↦ (hw_anti (by omega)).trans_eq hw2
  have hneg1 : ∀ j : ℕ, (-1 : ℝ) ^ j * Ring.choose (2 * (1 / 2 : ℝ) - 2) j = 1 := by
    intro j; rw [show 2 * (1 / 2 : ℝ) - 2 = -1 by ring]
    induction j with
    | zero => simp
    | succ j ih =>
      have hfac : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
      have hrec : Ring.choose (-1 : ℝ) (j + 1) = -Ring.choose (-1 : ℝ) j := by
        rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
          descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
          Polynomial.smeval_X, Polynomial.smeval_natCast, npow_one, npow_zero, nsmul_one,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        field_simp [hfac, hj1]; ring
      rw [pow_succ (-1 : ℝ), hrec]; linarith
  have hc_summ : Summable c := by
    have hs := summable_detteRegDep_bgwCopula_sq_term h0 h1
    refine hs.congr fun j ↦ ?_
    dsimp only [c]
    rw [show 2 - (1 / 2 : ℝ) = 3 / 2 by norm_num, mul_assoc ((-1 : ℝ) ^ j * _), hneg1 j, one_mul]
  have hc_nn : ∀ j : ℕ, 0 ≤ c j := fun j ↦
    (mul_pos (ProbabilityTheory.beta_pos (by norm_num) (Nat.cast_add_one_pos j))
      (ProbabilityTheory.beta_pos (by norm_num) (by positivity))).le
  have hwc_summ : Summable (fun j ↦ w j * c j) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hw_nn j) (hc_nn j))
      (fun j ↦ mul_le_of_le_one_left (hc_nn j) (hw_le1 j)) hc_summ
  have hlin_summ : Summable (fun j ↦ 2 * lin j) :=
    (summable_detteRegDep_bgwCopula_linear_term h0 h1).mul_left 2
  have hprint_eq : printedTerm = fun j ↦ w j * c j - 2 * lin j := by
    ext j
    dsimp only [printedTerm, w, c, lin]
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring, show (2 : ℝ) - 1 / 2 = 3 / 2 by ring]
    ring
  have hprint_summ : Summable printedTerm := by
    rw [hprint_eq]; exact hwc_summ.sub hlin_summ
  have hsum_lin : 6 * (1 / 2 : ℝ) ^ 2 * ∑' j : ℕ, (2 * lin j) = 6 := by
    rw [tsum_mul_left]
    have hI := (hasSum_integral_bgwDerivTerm h0 h1).tsum_eq
    rw [integral_bgwDerivTerm_eq_half h0 h1] at hI
    have hrew : (∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose ((1 / 2 : ℝ) - 1) j *
        (1 / 2 : ℝ) ^ 2 * ProbabilityTheory.beta 1 ((j : ℝ) + 1) *
        ProbabilityTheory.beta (1 / 2) ((j : ℝ) + 2)) =
        (1 / 2 : ℝ) ^ 2 * ∑' j : ℕ, lin j := by
      rw [← tsum_mul_left]
      exact tsum_congr fun j ↦ by dsimp only [lin]; ring
    rw [hrew] at hI
    linarith
  have hc0 : c 0 = 32 / 45 := by
    have hb11 : ProbabilityTheory.beta (1 / 2 : ℝ) 1 = 2 := by
      rw [ProbabilityTheory.beta_one_right (by norm_num)]; norm_num
    have hb12 : ProbabilityTheory.beta (1 / 2 : ℝ) 2 = 4 / 3 := by
      rw [ProbabilityTheory.beta_comm (1 / 2 : ℝ) 2,
        show ProbabilityTheory.beta (2 : ℝ) (1 / 2) = ProbabilityTheory.beta (1 + 1) (1 / 2) by
          norm_num,
        ProbabilityTheory.beta_add_one_left one_ne_zero (by norm_num),
        ProbabilityTheory.beta_comm, hb11]
      norm_num
    have hb13 : ProbabilityTheory.beta (1 / 2 : ℝ) 3 = 16 / 15 := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, ProbabilityTheory.beta_comm (1 / 2),
        ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num),
        ProbabilityTheory.beta_comm, hb12]
      norm_num
    dsimp only [c]; norm_num; rw [hb13]; norm_num
  have hc1 : c 1 = 128 / 525 := by
    have hb31 : ProbabilityTheory.beta (3 / 2 : ℝ) 1 = 2 / 3 := by
      rw [ProbabilityTheory.beta_one_right (by norm_num)]; norm_num
    have hb32 : ProbabilityTheory.beta (3 / 2 : ℝ) 2 = 4 / 15 := by
      rw [ProbabilityTheory.beta_comm (3 / 2 : ℝ) 2,
        show ProbabilityTheory.beta (2 : ℝ) (3 / 2) = ProbabilityTheory.beta (1 + 1) (3 / 2) by
          norm_num,
        ProbabilityTheory.beta_add_one_left one_ne_zero (by norm_num),
        ProbabilityTheory.beta_comm, hb31]
      norm_num
    have hb11 : ProbabilityTheory.beta (1 / 2 : ℝ) 1 = 2 := by
      rw [ProbabilityTheory.beta_one_right (by norm_num)]; norm_num
    have hb12 : ProbabilityTheory.beta (1 / 2 : ℝ) 2 = 4 / 3 := by
      rw [ProbabilityTheory.beta_comm (1 / 2 : ℝ) 2,
        show ProbabilityTheory.beta (2 : ℝ) (1 / 2) = ProbabilityTheory.beta (1 + 1) (1 / 2) by
          norm_num,
        ProbabilityTheory.beta_add_one_left one_ne_zero (by norm_num),
        ProbabilityTheory.beta_comm, hb11]
      norm_num
    have hb13 : ProbabilityTheory.beta (1 / 2 : ℝ) 3 = 16 / 15 := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, ProbabilityTheory.beta_comm (1 / 2),
        ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num),
        ProbabilityTheory.beta_comm, hb12]
      norm_num
    have hb14 : ProbabilityTheory.beta (1 / 2 : ℝ) 4 = 32 / 35 := by
      rw [show (4 : ℝ) = 3 + 1 by norm_num, ProbabilityTheory.beta_comm (1 / 2),
        ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num),
        ProbabilityTheory.beta_comm, hb13]
      norm_num
    dsimp only [c]; norm_num; rw [hb32, hb14]; norm_num
  have htrue_le : ∑' j : ℕ, c j ≤ 2 := by
    have hd := detteRegDep_bgwCopula_eq_single_tsum h0 h1
    have hts : (∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose (2 * (1 / 2 : ℝ) - 2) j *
        ProbabilityTheory.beta (2 - (1 / 2 : ℝ)) ((j : ℝ) + 1) *
        ProbabilityTheory.beta (1 / 2) ((j : ℝ) + 3)) = ∑' j : ℕ, c j := by
      refine tsum_congr fun j ↦ ?_
      dsimp only [c]
      rw [show 2 - (1 / 2 : ℝ) = 3 / 2 by norm_num, mul_assoc ((-1 : ℝ) ^ j * _), hneg1 j, one_mul]
    rw [hts] at hd
    have hle1 := (bgwCopula (1 / 2) h0 h1).detteRegDep_le_one
    linarith
  have hsplit_c : c 0 + c 1 + ∑' j : ℕ, c (j + 2) = ∑' j : ℕ, c j := by
    rw [hc_summ.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hc_summ).tsum_eq_zero_add]
    simp only [Nat.zero_add, Nat.add_assoc]
    ring
  have htail_c : ∑' j : ℕ, c (j + 2) ≤ 1646 / 1575 := by linarith
  have hsplit_wc : w 0 * c 0 + w 1 * c 1 + ∑' j : ℕ, w (j + 2) * c (j + 2) =
      ∑' j : ℕ, w j * c j := by
    rw [hwc_summ.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hwc_summ).tsum_eq_zero_add]
    simp only [Nat.zero_add, Nat.add_assoc]
    ring
  have htail_wc : ∑' j : ℕ, w (j + 2) * c (j + 2) ≤ (3 / 8) * ∑' j : ℕ, c (j + 2) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_right (hw_tail j) (hc_nn (j + 2)))
      ((summable_nat_add_iff 2).mpr hwc_summ) (((summable_nat_add_iff 2).mpr hc_summ).mul_left _)
  have hwc_le : ∑' j : ℕ, w j * c j ≤ 7717 / 6300 := by
    rw [hw0, hw1, hc0, hc1] at hsplit_wc
    linarith
  have hval_lt : printedVal < 0 := by
    dsimp only [printedVal]
    rw [hprint_eq, hwc_summ.tsum_sub hlin_summ, mul_sub, hsum_lin]
    linarith
  have htrue_nn : 0 ≤ (bgwCopula (1 / 2) h0 h1).detteRegDep := Copula.detteRegDep_nonneg _
  exact ⟨hprint_summ, hval_lt, htrue_nn, by linarith⟩

/-- Intended-domain witness at $(a, b_1, b_2, \theta) = (2, 1, 3 / 2, 1 / 2)$ simultaneously
verifying strict concordance ordering $0 < \tau < \rho$, nontrivial lower tail dependence
$\lambda_L = 2 - \sqrt{2} \in (0, 1)$, upper tail independence $\lambda_U = 0$, and strictly
positive bounded regression dependence $0 < r(C_{1 / 2}) \le 1$. -/
theorem tailRegression_bgw_witness :
    let _ := isProbabilityMeasure_bgwMeasure two_pos one_pos (by norm_num : (0 : ℝ) < 3 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    let C := bgwCopula (1 / 2) (by norm_num) (by norm_num)
    0 < kendallTau (bgwMeasure 2 1 (3 / 2) (1 / 2)) ∧
      kendallTau (bgwMeasure 2 1 (3 / 2) (1 / 2)) < C.spearmanRho ∧
      C.HasLowerTailDep (2 - (2 : ℝ) ^ (1 / 2 : ℝ)) ∧
      2 - (2 : ℝ) ^ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      C.HasUpperTailDep 0 ∧
      0 < C.detteRegDep ∧ C.detteRegDep ≤ 1 :=
  ⟨(kendallTau_lt_spearmanRho_bgwMeasure two_pos one_pos (by norm_num)
      (by norm_num) (by norm_num)).1,
    (kendallTau_lt_spearmanRho_bgwMeasure two_pos one_pos (by norm_num)
      (by norm_num) (by norm_num)).2.1,
    hasLowerTailDep_bgwCopula (by norm_num) (by norm_num),
    bgwLowerTailDep_mem_Ioo (by norm_num) (by norm_num),
    hasUpperTailDep_bgwCopula (by norm_num) (by norm_num),
    detteRegDep_bgwCopula_pos (by norm_num) (by norm_num),
    (bgwCopula (1 / 2) (by norm_num) (by norm_num)).detteRegDep_le_one⟩

end Papers.arxiv_2107_11998

end
