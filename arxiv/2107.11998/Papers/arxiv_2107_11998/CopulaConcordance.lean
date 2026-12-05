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

public import PaperLib.Statistics.Dependence.Concordance.Kendall
public import PaperLib.Statistics.Dependence.Concordance.Spearman
public import PaperLib.Statistics.Dependence.CopulaFunctionals
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2107_11998.StochasticModel
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Statistics.Dependence.Concordance.ArchimedeanKendall
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Bivariate Generalized Weibull Distribution: Copula and Concordance Measures

Formalizes the associated bivariate copula, Sklar representation, and closed-form concordance
measures from Section 5 (up to Proposition 5.1) of Pathak, Arshad, Azhad, Khetan, and Pandey,
*"A Novel Bivariate Generalized Weibull Distribution with Properties and Applications"*
(`arXiv:2107.11998v1`) under standard Lean axioms:

* **BGW copula and Sklar identification**:
  explicit copula `bgwCopula` on `unitInterval`, closed-form quantile `ewQuantile` with inverse
  identities `ewCDF_ewQuantile` and `bgwCopula_eq_bgwCDF_ewQuantile`, scale- and shape-free Sklar
  copula identification `sklarCopula_bgwMeasure` (with `bgeMeasure` and `bgrMeasure`
  specializations), independence at $\theta = 1$ (`bgwCopula_one`) and strict non-independence on
  $(0, 1)$ (`bgwCopula_ne_indep`), plus the repaired factored identity
  `bgwCopula_eq_factored_of_pos` and a counterexample refuting the sign typo in equation (5.2).
* **Proposition 5.1 concordance measures**:
  convergent Beta-series formulas for Spearman's $\rho$ (`spearmanRho_bgwCopula`), Spearman's
  footrule $\phi$ (`spearmanFootrule_bgwCopula`), and Blest's measure $B$
  (`blestMeasure_bgwCopula`), together with repaired series, digamma, and Beta--digamma formulas
  for Kendall's $\tau$ (`kendallTau_bgwMeasure_eq_tsum`, `kendallTau_bgwMeasure_eq_digamma`,
  `kendallTau_bgwMeasure_eq_beta_digamma`) and a genuine-carrier counterexample at $\theta = 1$
  refuting the printed prefactor and Beta shift.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_11998

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

/-! ### 1. BGW Copula, Sklar Identification, Independence, and Factored Form -/

private def bgwLaplaceGen (θ s : ℝ) : ℝ :=
  1 - (1 - Real.exp (-s)) ^ θ

private lemma isStrictLaplaceGenerator_bgwLaplaceGen {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    IsStrictLaplaceGenerator (bgwLaplaceGen θ) := by
  rw [isStrictLaplaceGenerator_iff]
  refine ⟨?_, ?_, ?_, ?_, ⟨convex_Ici 0, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩⟩
  · simp [bgwLaplaceGen, Real.zero_rpow hθ0.ne']
  · have hexp : Tendsto (fun s : ℝ ↦ 1 - Real.exp (-s)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_atTop_nhds_zero
    have hrpow : Tendsto (fun s : ℝ ↦ (1 - Real.exp (-s)) ^ θ) atTop (𝓝 1) := by
      simpa using hexp.rpow_const (Or.inl one_ne_zero)
    change Tendsto (fun s : ℝ ↦ 1 - (1 - Real.exp (-s)) ^ θ) atTop (𝓝 0)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hrpow
  · refine continuousOn_const.sub (ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr hθ0.le)
    exact continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn
  · intro s₁ hs₁ s₂ _ hlt
    have he21 : Real.exp (-s₂) < Real.exp (-s₁) := Real.exp_lt_exp.mpr (neg_lt_neg hlt)
    have he1_le : Real.exp (-s₁) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs₁)
    have hrpow : (1 - Real.exp (-s₁)) ^ θ < (1 - Real.exp (-s₂)) ^ θ :=
      Real.rpow_lt_rpow (sub_nonneg.mpr he1_le) (by linarith) hθ0
    dsimp only [bgwLaplaceGen]
    linarith
  · simp only [bgwLaplaceGen, smul_eq_mul]
    have hg1 : 0 ≤ 1 - Real.exp (-s₁) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs₁))
    have hg2 : 0 ≤ 1 - Real.exp (-s₂) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs₂))
    have hexp_conv : Real.exp (-(a * s₁ + b * s₂)) ≤
        a * Real.exp (-s₁) + b * Real.exp (-s₂) := by
      rw [show -(a * s₁ + b * s₂) = a * (-s₁) + b * (-s₂) by ring]
      simpa [smul_eq_mul] using convexOn_exp.2 (mem_univ (-s₁)) (mem_univ (-s₂)) ha hb hab
    have hg_conc : a * (1 - Real.exp (-s₁)) + b * (1 - Real.exp (-s₂)) ≤
        1 - Real.exp (-(a * s₁ + b * s₂)) := by
      have hlin : a * (1 - Real.exp (-s₁)) + b * (1 - Real.exp (-s₂)) =
          (a + b) - (a * Real.exp (-s₁) + b * Real.exp (-s₂)) := by ring
      rw [hlin, hab]; linarith
    have hrpow_conc :
        a * (1 - Real.exp (-s₁)) ^ θ + b * (1 - Real.exp (-s₂)) ^ θ ≤
          (a * (1 - Real.exp (-s₁)) + b * (1 - Real.exp (-s₂))) ^ θ := by
      simpa [smul_eq_mul] using (Real.concaveOn_rpow hθ0.le hθ1).2 hg1 hg2 ha hb hab
    have hrpow_mono :
        (a * (1 - Real.exp (-s₁)) + b * (1 - Real.exp (-s₂))) ^ θ ≤
          (1 - Real.exp (-(a * s₁ + b * s₂))) ^ θ :=
      Real.rpow_le_rpow (add_nonneg (mul_nonneg ha hg1) (mul_nonneg hb hg2)) hg_conc hθ0.le
    have hcomb := hrpow_conc.trans hrpow_mono
    have hlin : a * (1 - (1 - Real.exp (-s₁)) ^ θ) + b * (1 - (1 - Real.exp (-s₂)) ^ θ) =
        (a + b) - (a * (1 - Real.exp (-s₁)) ^ θ + b * (1 - Real.exp (-s₂)) ^ θ) := by ring
    rw [hlin, hab]; linarith

private lemma strictLaplaceInv_bgwLaplaceGen {θ u : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    strictLaplaceInv (bgwLaplaceGen θ) u = -Real.log (1 - (1 - u) ^ (1 / θ)) := by
  have h1u_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have h1u_lt : 1 - u < 1 := by linarith [hu.1]
  have hrpow_lt : (1 - u) ^ (1 / θ) < 1 := by
    rcases h1u_nn.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (one_div_pos.mpr hθ0).ne']; exact zero_lt_one
    · exact Real.rpow_lt_one hpos.le h1u_lt (one_div_pos.mpr hθ0)
  have harg_pos : 0 < 1 - (1 - u) ^ (1 / θ) := sub_pos.mpr hrpow_lt
  have harg_le : 1 - (1 - u) ^ (1 / θ) ≤ 1 := sub_le_self 1 (Real.rpow_nonneg h1u_nn _)
  have hs_nn : 0 ≤ -Real.log (1 - (1 - u) ^ (1 / θ)) :=
    neg_nonneg.mpr (Real.log_nonpos harg_pos.le harg_le)
  have heval : bgwLaplaceGen θ (-Real.log (1 - (1 - u) ^ (1 / θ))) = u := by
    rw [bgwLaplaceGen, neg_neg, Real.exp_log harg_pos, sub_sub_cancel,
      ← Real.rpow_mul h1u_nn, one_div_mul_cancel hθ0.ne', Real.rpow_one, sub_sub_cancel]
  conv_lhs => rw [← heval]
  exact strictLaplaceInv_apply_self (isStrictLaplaceGenerator_bgwLaplaceGen hθ0 hθ1) hs_nn

private lemma survival_ofStrictLaplace_bgwLaplaceGen_apply {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (s t : unitInterval) :
    (Copula.ofStrictLaplace (bgwLaplaceGen θ)
      (isStrictLaplaceGenerator_bgwLaplaceGen hθ0 hθ1)).survival s t =
      (s : ℝ) + (t : ℝ) -
        (1 - (1 - (s : ℝ) ^ (1 / θ)) * (1 - (t : ℝ) ^ (1 / θ))) ^ θ := by
  let hψ := isStrictLaplaceGenerator_bgwLaplaceGen hθ0 hθ1
  rcases eq_or_lt_of_le (unitInterval.le_one s) with hs1 | hs_lt
  · have hs_eq : s = 1 := Subtype.ext hs1
    subst hs_eq; simp
  rcases eq_or_lt_of_le (unitInterval.le_one t) with ht1 | ht_lt
  · have ht_eq : t = 1 := Subtype.ext ht1
    subst ht_eq; simp
  have hu_pos : 0 < (unitInterval.symm s : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  have hv_pos : 0 < (unitInterval.symm t : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  have hs_rpow_lt : (s : ℝ) ^ (1 / θ) < 1 := by
    rcases (unitInterval.nonneg s).eq_or_lt with hs0 | hs_pos
    · rw [← hs0, Real.zero_rpow (one_div_pos.mpr hθ0).ne']; exact zero_lt_one
    · exact Real.rpow_lt_one hs_pos.le hs_lt (one_div_pos.mpr hθ0)
  have ht_rpow_lt : (t : ℝ) ^ (1 / θ) < 1 := by
    rcases (unitInterval.nonneg t).eq_or_lt with ht0 | ht_pos
    · rw [← ht0, Real.zero_rpow (one_div_pos.mpr hθ0).ne']; exact zero_lt_one
    · exact Real.rpow_lt_one ht_pos.le ht_lt (one_div_pos.mpr hθ0)
  rw [Copula.survival_apply, Copula.ofStrictLaplace_apply_of_pos hψ hu_pos hv_pos,
    strictLaplaceInv_bgwLaplaceGen hθ0 hθ1 ⟨hu_pos, (unitInterval.symm s).2.2⟩,
    strictLaplaceInv_bgwLaplaceGen hθ0 hθ1 ⟨hv_pos, (unitInterval.symm t).2.2⟩,
    unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, sub_sub_cancel, sub_sub_cancel,
    bgwLaplaceGen]
  have hexp :
      Real.exp (-(-Real.log (1 - (s : ℝ) ^ (1 / θ)) + -Real.log (1 - (t : ℝ) ^ (1 / θ)))) =
        (1 - (s : ℝ) ^ (1 / θ)) * (1 - (t : ℝ) ^ (1 / θ)) := by
    rw [neg_add_rev, neg_neg, neg_neg, Real.exp_add,
      Real.exp_log (sub_pos.mpr ht_rpow_lt), Real.exp_log (sub_pos.mpr hs_rpow_lt), mul_comm]
  rw [hexp]; ring

/-- For $0 < \theta \le 1$, the two-variable function
$(s, t) \mapsto s + t - \bigl(1 - (1 - s^{1/\theta})(1 - t^{1/\theta})\bigr)^\theta$ on
`unitInterval` satisfies `ProbabilityTheory.IsCopula`. -/
theorem isCopula_bgwCopulaFun {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    IsCopula (fun s t : unitInterval ↦
      (s : ℝ) + (t : ℝ) -
        (1 - (1 - (s : ℝ) ^ (1 / θ)) * (1 - (t : ℝ) ^ (1 / θ))) ^ θ) := by
  have heq :
      (fun s t : unitInterval ↦
        (s : ℝ) + (t : ℝ) -
          (1 - (1 - (s : ℝ) ^ (1 / θ)) * (1 - (t : ℝ) ^ (1 / θ))) ^ θ) =
      ⇑(Copula.ofStrictLaplace (bgwLaplaceGen θ)
        (isStrictLaplaceGenerator_bgwLaplaceGen hθ0 hθ1)).survival := by
    ext s t; exact (survival_ofStrictLaplace_bgwLaplaceGen_apply hθ0 hθ1 s t).symm
  rw [heq]
  exact ((Copula.ofStrictLaplace (bgwLaplaceGen θ)
    (isStrictLaplaceGenerator_bgwLaplaceGen hθ0 hθ1)).survival).isCopula

/-- Associated bivariate copula of the $\mathrm{BGW}(a, b_1, b_2, \theta)$ family for
$0 < \theta \le 1$:
$C_\theta(s, t) = s + t - \bigl(1 - (1 - s^{1 / \theta})(1 - t^{1 / \theta})\bigr)^\theta$. -/
def bgwCopula (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : Copula :=
  Copula.ofIsCopula
    (fun s t : unitInterval ↦
      (s : ℝ) + (t : ℝ) -
        (1 - (1 - (s : ℝ) ^ (1 / θ)) * (1 - (t : ℝ) ^ (1 / θ))) ^ θ)
    (isCopula_bgwCopulaFun hθ0 hθ1)

/-- Definitional expansion of `bgwCopula`. -/
theorem bgwCopula_def (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    bgwCopula θ hθ0 hθ1 =
      Copula.ofIsCopula
        (fun s t : unitInterval ↦
          (s : ℝ) + (t : ℝ) -
            (1 - (1 - (s : ℝ) ^ (1 / θ)) * (1 - (t : ℝ) ^ (1 / θ))) ^ θ)
        (isCopula_bgwCopulaFun hθ0 hθ1) := by
  rfl

/-- Pointwise evaluation of `bgwCopula` on `unitInterval`. -/
@[simp, grind =]
theorem bgwCopula_apply (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (s t : unitInterval) :
    bgwCopula θ hθ0 hθ1 s t =
      (s : ℝ) + (t : ℝ) -
        (1 - (1 - (s : ℝ) ^ (1 / θ)) * (1 - (t : ℝ) ^ (1 / θ))) ^ θ := by
  rw [bgwCopula_def, Copula.ofIsCopula_apply]

/-- Evaluation of the clamped $\mathbb{R}^2$ extension `(bgwCopula θ hθ0 hθ1).cdf` on
$[0, 1]^2$. -/
theorem bgwCopula_cdf_of_mem_Icc {θ s t : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (bgwCopula θ hθ0 hθ1).cdf s t =
      s + t - (1 - (1 - s ^ (1 / θ)) * (1 - t ^ (1 / θ))) ^ θ := by
  rw [(bgwCopula θ hθ0 hθ1).cdf_of_mem_Icc hs ht, bgwCopula_apply]

/-- Coordinate symmetry of `bgwCopula`. -/
@[simp]
theorem bgwCopula_swap (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgwCopula θ hθ0 hθ1).swap = bgwCopula θ hθ0 hθ1 := by
  ext s t
  simp only [Copula.swap_apply, bgwCopula_apply]
  rw [mul_comm (1 - (t : ℝ) ^ (1 / θ)), add_comm (t : ℝ)]

private lemma survival_bgwCopula_eq_ofStrictLaplace {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgwCopula θ hθ0 hθ1).survival =
      Copula.ofStrictLaplace (bgwLaplaceGen θ)
        (isStrictLaplaceGenerator_bgwLaplaceGen hθ0 hθ1) := by
  have heq : bgwCopula θ hθ0 hθ1 =
      (Copula.ofStrictLaplace (bgwLaplaceGen θ)
        (isStrictLaplaceGenerator_bgwLaplaceGen hθ0 hθ1)).survival := by
    ext s t
    rw [bgwCopula_apply, survival_ofStrictLaplace_bgwLaplaceGen_apply hθ0 hθ1]
  rw [heq, Copula.survival_survival]

/-- Sklar representation of `bgwCDF`: for $a, b_1, b_2 > 0$ and
$0 < \theta \le 1$, $F(x, y) = C_\theta(F_X(x), F_Y(y))$ across all $(x, y) \in \mathbb{R}^2$. -/
theorem bgwCDF_eq_bgwCopula_ewCDF {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (x y : ℝ) :
    bgwCDF a b₁ b₂ θ x y =
      (bgwCopula θ hθ0 hθ1).cdf (ewCDF a b₁ θ x) (ewCDF a b₂ θ y) := by
  have := isProbabilityMeasure_ewMeasure ha hb₁ hθ0
  have := isProbabilityMeasure_ewMeasure ha hb₂ hθ0
  have hs_mem : ewCDF a b₁ θ x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← cdf_ewMeasure_eq ha hb₁ hθ0 x]
    exact ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  have ht_mem : ewCDF a b₂ θ y ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← cdf_ewMeasure_eq ha hb₂ hθ0 y]
    exact ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  rw [bgwCopula_cdf_of_mem_Icc hθ0 hθ1 hs_mem ht_mem]
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · rw [bgwCDF_of_nonneg hx hy, ewCDF_of_nonneg hx, ewCDF_of_nonneg hy]
      have h1x : 0 ≤ 1 - Real.exp (-b₁ * x ^ a) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg hx a]))
      have h1y : 0 ≤ 1 - Real.exp (-b₂ * y ^ a) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg hy a]))
      rw [← Real.rpow_mul h1x, ← Real.rpow_mul h1y, mul_one_div_cancel hθ0.ne',
        Real.rpow_one, Real.rpow_one, sub_sub_cancel, sub_sub_cancel, ← Real.exp_add, bgwZ_apply]
      ring_nf
    · rw [bgwCDF_of_neg_right (not_le.mp hy), ewCDF_of_neg (not_le.mp hy),
        Real.zero_rpow (one_div_pos.mpr hθ0).ne', sub_zero, mul_one,
        sub_sub_cancel, ← Real.rpow_mul hs_mem.1, one_div_mul_cancel hθ0.ne', Real.rpow_one]
      ring
  · rw [bgwCDF_of_neg_left (not_le.mp hx), ewCDF_of_neg (not_le.mp hx),
      Real.zero_rpow (one_div_pos.mpr hθ0).ne', sub_zero, one_mul,
      sub_sub_cancel, ← Real.rpow_mul ht_mem.1, one_div_mul_cancel hθ0.ne', Real.rpow_one]
    ring

/-- Closed-form quantile $F^{-1}(s) = (-\ln(1 - s^{1 / \theta}) / b)^{1 / a}$ on $[0, 1)$, and $0$
outside $[0, 1)$. -/
def ewQuantile (a b θ s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s < 1 then (-Real.log (1 - s ^ (1 / θ)) / b) ^ (1 / a) else 0

/-- Definitional expansion of `ewQuantile`. -/
theorem ewQuantile_def (a b θ s : ℝ) : ewQuantile a b θ s =
    if 0 ≤ s ∧ s < 1 then (-Real.log (1 - s ^ (1 / θ)) / b) ^ (1 / a) else 0 := by rfl

/-- Evaluation of `ewQuantile` on $[0, 1)$. -/
@[simp, grind =]
theorem ewQuantile_of_mem_Ico {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (a b θ : ℝ) :
    ewQuantile a b θ s = (-Real.log (1 - s ^ (1 / θ)) / b) ^ (1 / a) := by
  simp [ewQuantile_def, hs.1, hs.2]

/-- Right-inverse identity $F(F^{-1}(s)) = s$ for `ewCDF` and `ewQuantile` on $[0, 1)$. -/
theorem ewCDF_ewQuantile {a b θ s : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ)
    (hs : s ∈ Set.Ico (0 : ℝ) 1) : ewCDF a b θ (ewQuantile a b θ s) = s := by
  have h1s : 0 < 1 - s ^ (1 / θ) := sub_pos.mpr (by
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [Real.zero_rpow (one_div_pos.mpr hθ).ne']; exact zero_lt_one
    · exact Real.rpow_lt_one hs0.le hs.2 (one_div_pos.mpr hθ))
  have harg : 0 ≤ -Real.log (1 - s ^ (1 / θ)) / b := div_nonneg
    (neg_nonneg.mpr (Real.log_nonpos h1s.le (sub_le_self 1 (Real.rpow_nonneg hs.1 _)))) hb.le
  rw [ewQuantile_of_mem_Ico hs, ewCDF_of_nonneg (Real.rpow_nonneg harg _), ← Real.rpow_mul harg,
    one_div_mul_cancel ha.ne', Real.rpow_one,
    show -b * (-Real.log (1 - s ^ (1 / θ)) / b) = Real.log (1 - s ^ (1 / θ)) by field_simp [hb.ne'],
    Real.exp_log h1s, sub_sub_cancel, ← Real.rpow_mul hs.1, one_div_mul_cancel hθ.ne',
    Real.rpow_one]

/-- Inverse-CDF copula formula $C_\theta(s, t) = F(F_X^{-1}(s), F_Y^{-1}(t))$ on $[0, 1)^2$. -/
theorem bgwCopula_eq_bgwCDF_ewQuantile {a b₁ b₂ θ s t : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs1 : s < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht1 : t < 1) :
    bgwCopula θ hθ0 hθ1 ⟨s, hs⟩ ⟨t, ht⟩ =
      bgwCDF a b₁ b₂ θ (ewQuantile a b₁ θ s) (ewQuantile a b₂ θ t) := by
  rw [bgwCDF_eq_bgwCopula_ewCDF ha hb₁ hb₂ hθ0 hθ1, ewCDF_ewQuantile ha hb₁ hθ0 ⟨hs.1, hs1⟩,
    ewCDF_ewQuantile ha hb₂ hθ0 ⟨ht.1, ht1⟩, (bgwCopula θ hθ0 hθ1).cdf_of_mem_Icc hs ht]

/-- The unique Sklar copula of `bgwMeasure a b₁ b₂ θ` for $a, b_1, b_2 > 0$ and
$0 < \theta \le 1$ is `bgwCopula θ hθ0 hθ1` (independent of $a, b_1, b_2$). -/
theorem sklarCopula_bgwMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    @sklarCopula (bgwMeasure a b₁ b₂ θ)
      (isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1) inferInstance inferInstance =
      bgwCopula θ hθ0 hθ1 := by
  let _ : IsProbabilityMeasure (bgwMeasure a b₁ b₂ θ) :=
    isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  symm
  refine eq_sklarCopula_of_jointCdf_eq (bgwMeasure a b₁ b₂ θ) fun x y ↦ ?_
  rw [jointCdf_bgwMeasure_eq ha hb₁ hb₂ hθ0 hθ1 x y,
    bgwCDF_eq_bgwCopula_ewCDF ha hb₁ hb₂ hθ0 hθ1 x y,
    ← cdf_ewMeasure_eq ha hb₁ hθ0 x, ← cdf_ewMeasure_eq ha hb₂ hθ0 y,
    ← fst_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1,
    ← snd_bgwMeasure_eq_ewMeasure ha hb₁ hb₂ hθ0 hθ1,
    ← coe_cdfUnit, ← coe_cdfUnit, Copula.cdf_coe]

/-- Atomless first marginal `NullSingletonClass` instance for `bgeMeasure`. -/
instance instNullSingletonClassFstBgeMeasure (b₁ b₂ θ : ℝ) :
    NullSingletonClass (bgeMeasure b₁ b₂ θ).fst := by
  rw [bgeMeasure_def]; infer_instance

/-- Atomless second marginal `NullSingletonClass` instance for `bgeMeasure`. -/
instance instNullSingletonClassSndBgeMeasure (b₁ b₂ θ : ℝ) :
    NullSingletonClass (bgeMeasure b₁ b₂ θ).snd := by
  rw [bgeMeasure_def]; infer_instance

/-- Atomless first marginal `NullSingletonClass` instance for `bgrMeasure`. -/
instance instNullSingletonClassFstBgrMeasure (b₁ b₂ θ : ℝ) :
    NullSingletonClass (bgrMeasure b₁ b₂ θ).fst := by
  rw [bgrMeasure_def]; infer_instance

/-- Atomless second marginal `NullSingletonClass` instance for `bgrMeasure`. -/
instance instNullSingletonClassSndBgrMeasure (b₁ b₂ θ : ℝ) :
    NullSingletonClass (bgrMeasure b₁ b₂ θ).snd := by
  rw [bgrMeasure_def]; infer_instance

/-- Sklar copula of the bivariate generalized exponential submodel `bgeMeasure` ($a = 1$). -/
theorem sklarCopula_bgeMeasure {b₁ b₂ θ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    @sklarCopula (bgeMeasure b₁ b₂ θ)
      (isProbabilityMeasure_bgeMeasure hb₁ hb₂ hθ0 hθ1) inferInstance inferInstance =
      bgwCopula θ hθ0 hθ1 := by
  let _ : IsProbabilityMeasure (bgeMeasure b₁ b₂ θ) :=
    isProbabilityMeasure_bgeMeasure hb₁ hb₂ hθ0 hθ1
  symm
  refine eq_sklarCopula_of_jointCdf_eq (bgeMeasure b₁ b₂ θ) fun x y ↦ ?_
  rw [jointCdf_bgeMeasure_eq hb₁ hb₂ hθ0 hθ1 x y, bgeCDF_def,
    bgwCDF_eq_bgwCopula_ewCDF one_pos hb₁ hb₂ hθ0 hθ1 x y,
    ← cdf_ewMeasure_eq one_pos hb₁ hθ0 x, ← cdf_ewMeasure_eq one_pos hb₂ hθ0 y,
    ← fst_bgwMeasure_eq_ewMeasure one_pos hb₁ hb₂ hθ0 hθ1,
    ← snd_bgwMeasure_eq_ewMeasure one_pos hb₁ hb₂ hθ0 hθ1,
    ← bgeMeasure_def, ← coe_cdfUnit, ← coe_cdfUnit, Copula.cdf_coe]

/-- Sklar copula of the bivariate generalized Rayleigh submodel `bgrMeasure` ($a = 2$). -/
theorem sklarCopula_bgrMeasure {b₁ b₂ θ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    @sklarCopula (bgrMeasure b₁ b₂ θ)
      (isProbabilityMeasure_bgrMeasure hb₁ hb₂ hθ0 hθ1) inferInstance inferInstance =
      bgwCopula θ hθ0 hθ1 := by
  let _ : IsProbabilityMeasure (bgrMeasure b₁ b₂ θ) :=
    isProbabilityMeasure_bgrMeasure hb₁ hb₂ hθ0 hθ1
  symm
  refine eq_sklarCopula_of_jointCdf_eq (bgrMeasure b₁ b₂ θ) fun x y ↦ ?_
  rw [jointCdf_bgrMeasure_eq hb₁ hb₂ hθ0 hθ1 x y, bgrCDF_def,
    bgwCDF_eq_bgwCopula_ewCDF two_pos hb₁ hb₂ hθ0 hθ1 x y,
    ← cdf_ewMeasure_eq two_pos hb₁ hθ0 x, ← cdf_ewMeasure_eq two_pos hb₂ hθ0 y,
    ← fst_bgwMeasure_eq_ewMeasure two_pos hb₁ hb₂ hθ0 hθ1,
    ← snd_bgwMeasure_eq_ewMeasure two_pos hb₁ hb₂ hθ0 hθ1,
    ← bgrMeasure_def, ← coe_cdfUnit, ← coe_cdfUnit, Copula.cdf_coe]

/-- At $\theta = 1$, `bgwCopula` coincides with the independence copula `Copula.indep`. -/
@[simp]
theorem bgwCopula_one : bgwCopula 1 one_pos le_rfl = Copula.indep := by
  ext s t
  rw [bgwCopula_apply, Copula.indep_apply, div_one, Real.rpow_one, Real.rpow_one, Real.rpow_one]
  ring

/-- For $0 < \theta < 1$, `bgwCopula θ hθ0 hθ1.le` is strictly distinct from `Copula.indep`. -/
theorem bgwCopula_ne_indep {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    bgwCopula θ hθ0 hθ1.le ≠ Copula.indep := by
  intro hEq
  let u : unitInterval := ⟨(1 / 2 : ℝ) ^ θ,
    Real.rpow_nonneg (by norm_num) θ,
    (Real.rpow_lt_one (by norm_num) (by norm_num) hθ0).le⟩
  have hu_inv : (u : ℝ) ^ (1 / θ) = 1 / 2 := by
    change ((1 / 2 : ℝ) ^ θ) ^ (1 / θ) = 1 / 2
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hθ0.ne', Real.rpow_one]
  have heval := congr_arg (fun C : Copula ↦ C u u) hEq
  rw [bgwCopula_apply, Copula.indep_apply, hu_inv] at heval
  have h1 : (1 - (1 - (1 / 2 : ℝ)) * (1 - 1 / 2)) = 3 / 4 := by norm_num
  have h2 : (u : ℝ) * u = (1 / 4 : ℝ) ^ θ := by
    change (1 / 2 : ℝ) ^ θ * (1 / 2 : ℝ) ^ θ = (1 / 4 : ℝ) ^ θ
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  rw [h1, h2] at heval
  have hsum : (1 / 4 : ℝ) ^ θ + (3 / 4 : ℝ) ^ θ = 2 * (1 / 2 : ℝ) ^ θ := by
    change (1 / 4 : ℝ) ^ θ + (3 / 4 : ℝ) ^ θ = 2 * (u : ℝ); linarith
  have hconc := @(Real.strictConcaveOn_rpow hθ0 hθ1).2 (1 / 4 : ℝ)
    (by norm_num) (3 / 4 : ℝ) (by norm_num) (by norm_num)
    (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hmid : (1 / 2 : ℝ) * (1 / 4) + 1 / 2 * (3 / 4) = 1 / 2 := by norm_num
  rw [hmid] at hconc
  linarith

/-- Repaired factored form of equation (5.2) on $(0, 1]^2$:
$C_\theta(s, t) = s + t - s t \bigl(s^{-1 / \theta} + t^{-1 / \theta} - 1\bigr)^\theta$. -/
theorem bgwCopula_eq_factored_of_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {s t : unitInterval} (hs : 0 < (s : ℝ)) (ht : 0 < (t : ℝ)) :
    bgwCopula θ hθ0 hθ1 s t =
      (s : ℝ) + (t : ℝ) -
        (s : ℝ) * (t : ℝ) * ((s : ℝ) ^ (-1 / θ) + (t : ℝ) ^ (-1 / θ) - 1) ^ θ := by
  rw [bgwCopula_apply]
  have hs_inv : (s : ℝ) ^ (1 / θ) * (s : ℝ) ^ (-1 / θ) = 1 := by
    rw [← Real.rpow_add hs, show 1 / θ + -1 / θ = 0 by ring, Real.rpow_zero]
  have ht_inv : (t : ℝ) ^ (1 / θ) * (t : ℝ) ^ (-1 / θ) = 1 := by
    rw [← Real.rpow_add ht, show 1 / θ + -1 / θ = 0 by ring, Real.rpow_zero]
  have hs_ge : 1 ≤ (s : ℝ) ^ (-1 / θ) := by
    have h := Real.rpow_le_rpow_of_nonpos hs (unitInterval.le_one s)
      (show -1 / θ ≤ 0 by rw [neg_div]; exact neg_nonpos.mpr (one_div_pos.mpr hθ0).le)
    rwa [Real.one_rpow] at h
  have ht_ge : 1 ≤ (t : ℝ) ^ (-1 / θ) := by
    have h := Real.rpow_le_rpow_of_nonpos ht (unitInterval.le_one t)
      (show -1 / θ ≤ 0 by rw [neg_div]; exact neg_nonpos.mpr (one_div_pos.mpr hθ0).le)
    rwa [Real.one_rpow] at h
  have hinner_nn : 0 ≤ (s : ℝ) ^ (-1 / θ) + (t : ℝ) ^ (-1 / θ) - 1 := by linarith
  have hst_pow : (s : ℝ) * (t : ℝ) = ((s : ℝ) ^ (1 / θ) * (t : ℝ) ^ (1 / θ)) ^ θ := by
    rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul hs.le, ← Real.rpow_mul ht.le,
      one_div_mul_cancel hθ0.ne', Real.rpow_one, Real.rpow_one]
  have hprod_nn : 0 ≤ (s : ℝ) ^ (1 / θ) * (t : ℝ) ^ (1 / θ) :=
    mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg ht.le _)
  have hmul :
      ((s : ℝ) ^ (1 / θ) * (t : ℝ) ^ (1 / θ)) *
          ((s : ℝ) ^ (-1 / θ) + (t : ℝ) ^ (-1 / θ) - 1) =
        1 - (1 - (s : ℝ) ^ (1 / θ)) * (1 - (t : ℝ) ^ (1 / θ)) := by
    calc
      ((s : ℝ) ^ (1 / θ) * (t : ℝ) ^ (1 / θ)) *
            ((s : ℝ) ^ (-1 / θ) + (t : ℝ) ^ (-1 / θ) - 1) =
          ((s : ℝ) ^ (1 / θ) * (s : ℝ) ^ (-1 / θ)) * (t : ℝ) ^ (1 / θ) +
            (s : ℝ) ^ (1 / θ) * ((t : ℝ) ^ (1 / θ) * (t : ℝ) ^ (-1 / θ)) -
            (s : ℝ) ^ (1 / θ) * (t : ℝ) ^ (1 / θ) := by ring
      _ = 1 - (1 - (s : ℝ) ^ (1 / θ)) * (1 - (t : ℝ) ^ (1 / θ)) := by
          rw [hs_inv, ht_inv]; ring
  rw [hst_pow, ← Real.mul_rpow hprod_nn hinner_nn, hmul]

/-- Counterexample refuting the printed sign $s^{-1/\theta} - t^{-1/\theta} - 1$ in equation (5.2)
at $\theta = 1$, $s = 1 / 2$, $t = 1 / 2$: `bgwCopula` evaluates to $1 / 4$, whereas the printed
formula evaluates to $5 / 4$. -/
theorem bgwCopula_printed_factored_counterexample :
    let s : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    bgwCopula 1 one_pos le_rfl s s = 1 / 4 ∧
      (s : ℝ) + (s : ℝ) -
          (s : ℝ) * (s : ℝ) *
            ((s : ℝ) ^ (-(1 : ℝ) / 1) - (s : ℝ) ^ (-(1 : ℝ) / 1) - 1) ^ (1 : ℝ) = 5 / 4 ∧
      bgwCopula 1 one_pos le_rfl s s ≠
        (s : ℝ) + (s : ℝ) -
          (s : ℝ) * (s : ℝ) *
            ((s : ℝ) ^ (-(1 : ℝ) / 1) - (s : ℝ) ^ (-(1 : ℝ) / 1) - 1) ^ (1 : ℝ) := by
  dsimp only
  have h1 : bgwCopula 1 one_pos le_rfl ⟨1 / 2, by norm_num, by norm_num⟩
      ⟨1 / 2, by norm_num, by norm_num⟩ = 1 / 4 := by
    rw [bgwCopula_one, Copula.indep_apply]; norm_num
  have h2 : (1 / 2 : ℝ) + (1 / 2 : ℝ) -
      (1 / 2 : ℝ) * (1 / 2 : ℝ) *
        ((1 / 2 : ℝ) ^ (-(1 : ℝ) / 1) - (1 / 2 : ℝ) ^ (-(1 : ℝ) / 1) - 1) ^ (1 : ℝ) = 5 / 4 := by
    rw [sub_self, zero_sub, Real.rpow_one]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-! ### 2. Unit-Interval Binomial Series and Beta Integral Helpers -/

private lemma integrable_of_continuous_compact {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasureOnCompacts μ] {f : α → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_unitInterval_eq_setIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  rw [← unitInterval.measurePreserving_coe.map_eq,
    unitInterval.measurableEmbedding_coe.integral_map]

private lemma integral_unitInterval_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ x in (0 : ℝ)..1, f x := by
  rw [integral_unitInterval_eq_setIntegral, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

private lemma integral_unitInterval_quad {f : unitInterval → ℝ} (a b c : ℝ)
    (hf : ∀ u : unitInterval, f u = a + b * (u : ℝ) + c * (u : ℝ) ^ 2) :
    (∫ u : unitInterval, f u) = a + b / 2 + c / 3 := by
  rw [show f = fun u : unitInterval ↦ a + b * (u : ℝ) + c * (u : ℝ) ^ 2 from funext hf,
    integral_unitInterval_eq_intervalIntegral (fun x : ℝ ↦ a + b * x + c * x ^ 2)]
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ a * t + b / 2 * t ^ 2 + c / 3 * t ^ 3)
        (a + b * x + c * x ^ 2) x := fun x _ ↦ by
    refine ((((hasDerivAt_id x).const_mul a).add
      (((hasDerivAt_id x).pow 2).const_mul (b / 2))).add
      (((hasDerivAt_id x).pow 3).const_mul (c / 3))).congr_deriv ?_
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]; ring

private lemma integral_prod_unitInterval_sep {F : unitInterval × unitInterval → ℝ}
    (f g : unitInterval → ℝ) (hF : ∀ p : unitInterval × unitInterval, F p = f p.1 * g p.2) :
    (∫ p : unitInterval × unitInterval, F p) =
      (∫ u : unitInterval, f u) * (∫ v : unitInterval, g v) := by
  rw [show F = fun p : unitInterval × unitInterval ↦ f p.1 * g p.2 from funext hF,
    Measure.volume_eq_prod unitInterval unitInterval, integral_prod_mul f g]

private lemma hasSum_one_sub_rpow_sibuya {θ u : ℝ} (hθ0 : 0 < θ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose θ (j + 1) * u ^ (j + 1))
      (1 - (1 - u) ^ θ) := by
  rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
  · rw [sub_self, Real.zero_rpow hθ0.ne', sub_zero]
    simpa using hasSum_sibuyaTerm_one hθ0
  · have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith [hu.1], hu_lt⟩
    have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_choose_mul_neg_pow θ hu_abs)
    simp only [Finset.range_one, Finset.sum_singleton, Ring.choose_zero_right, pow_zero,
      mul_one] at hshift
    have htarget : 1 - (1 - u) ^ θ = -((1 - u) ^ θ - 1) := by ring
    rw [htarget]
    refine hshift.neg.congr_fun fun j ↦ ?_
    rw [pow_succ (-1 : ℝ)]; ring

private lemma one_sub_rpow_nonneg_of_mem_Icc {θ u : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ 1 - (1 - u) ^ θ := by
  rw [← (hasSum_one_sub_rpow_sibuya hθ0 hu).tsum_eq]
  exact tsum_nonneg fun j ↦ mul_nonneg (sibuyaTermNonneg hθ0.le hθ1 j) (pow_nonneg hu.1 _)

private def bgwPowerComplement (θ : ℝ) (s : unitInterval) : ℝ :=
  1 - (s : ℝ) ^ (1 / θ)

private lemma bgwPowerComplement_mem_Icc {θ : ℝ} (hθ0 : 0 < θ) (s : unitInterval) :
    bgwPowerComplement θ s ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [bgwPowerComplement]
  rcases (unitInterval.nonneg s).eq_or_lt with hs0 | hs_pos
  · rw [← hs0, Real.zero_rpow (one_div_pos.mpr hθ0).ne']; simp
  · exact ⟨sub_nonneg.mpr ((Real.rpow_le_rpow hs_pos.le (unitInterval.le_one s)
        (one_div_pos.mpr hθ0).le).trans_eq (Real.one_rpow _)),
      sub_le_self 1 (Real.rpow_nonneg hs_pos.le _)⟩

private lemma continuous_bgwPowerComplement {θ : ℝ} (hθ0 : 0 < θ) :
    Continuous (bgwPowerComplement θ) :=
  continuous_const.sub (continuous_subtype_val.rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hθ0).le)

private lemma integral_bgwPowerComplement_pow {θ : ℝ} (hθ0 : 0 < θ) (k : ℕ) :
    (∫ s : unitInterval, bgwPowerComplement θ s ^ k) =
      θ * ProbabilityTheory.beta θ (k + 1) := by
  dsimp only [bgwPowerComplement]
  rw [integral_unitInterval_eq_intervalIntegral (fun x : ℝ ↦ (1 - x ^ (1 / θ)) ^ k)]
  have hcongr : Set.EqOn (fun x : ℝ ↦ (1 - x ^ (1 / θ)) ^ k)
      (fun x : ℝ ↦ (1 - x ^ (1 / θ)) ^ (((k : ℝ) + 1) - 1)) (Set.uIcc 0 1) := fun _ _ ↦ by
    dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [intervalIntegral.integral_congr hcongr,
    TauCeti.integral_one_sub_rpow_rpow (one_div_pos.mpr hθ0) (Nat.cast_add_one_pos k),
    one_div, inv_inv, div_inv_eq_mul, mul_comm]

private lemma integral_mul_bgwPowerComplement_pow {θ : ℝ} (hθ0 : 0 < θ) (k : ℕ) :
    (∫ s : unitInterval, (s : ℝ) * bgwPowerComplement θ s ^ k) =
      θ * ProbabilityTheory.beta (2 * θ) (k + 1) := by
  dsimp only [bgwPowerComplement]
  rw [integral_unitInterval_eq_intervalIntegral (fun x : ℝ ↦ x * (1 - x ^ (1 / θ)) ^ k)]
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * x) (Set.Ioo 0 1) x := fun x _ ↦
    (((hasDerivAt_id x).pow 2).congr_deriv (by simp)).hasDerivWithinAt
  have hinj : Set.InjOn (fun t : ℝ ↦ t ^ 2) (Set.Ioo (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    nlinarith [hx.1, hy.1]
  have himg : (fun t : ℝ ↦ t ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioo]
    refine ⟨?_, fun ⟨hu0, hu1⟩ ↦ ⟨√u, ⟨Real.sqrt_pos.mpr hu0,
      by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu0.le hu1⟩, Real.sq_sqrt hu0.le⟩⟩
    rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨sq_pos_of_pos hx0, by nlinarith⟩
  let g : ℝ → ℝ := fun u ↦ (1 - u ^ (1 / (2 * θ))) ^ (((k : ℝ) + 1) - 1)
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g
  rw [himg] at hsub
  have hlhs : (∫ u in Set.Ioo (0 : ℝ) 1, g u) =
      2 * θ * ProbabilityTheory.beta (2 * θ) (k + 1) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_one_sub_rpow_rpow (one_div_pos.mpr (mul_pos two_pos hθ0))
        (Nat.cast_add_one_pos k),
      one_div, inv_inv, div_inv_eq_mul, mul_comm (ProbabilityTheory.beta _ _), mul_assoc]
  have hrhs : (∫ x in Set.Ioo (0 : ℝ) 1, |2 * x| • g (x ^ 2)) =
      2 * ∫ x in (0 : ℝ)..1, x * (1 - x ^ (1 / θ)) ^ k := by
    have hcongr : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        |2 * x| • g (x ^ 2) = 2 * (x * (1 - x ^ (1 / θ)) ^ k) := fun x hx ↦ by
      dsimp only [g, smul_eq_mul]
      rw [abs_of_pos (by linarith [hx.1]), add_sub_cancel_right, Real.rpow_natCast,
        show x ^ 2 = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hx.1.le,
        show (2 : ℝ) * (1 / (2 * θ)) = 1 / θ by field_simp [hθ0.ne']]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  linarith

private lemma hasSum_integral_of_nonneg_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {g : ℕ → α → ℝ} {S : α → ℝ} (hg_cont : ∀ j, Continuous (g j))
    (hg_nn : ∀ j x, 0 ≤ g j x) (hS_cont : Continuous S) (hS_nn : ∀ x, 0 ≤ S x)
    (hS_sum : ∀ x, HasSum (fun j ↦ g j x) (S x)) :
    HasSum (fun j ↦ ∫ x, g j x ∂μ) (∫ x, S x ∂μ) := by
  have hlin : (∫⁻ x, ENNReal.ofReal (S x) ∂μ) =
      ∑' j : ℕ, ENNReal.ofReal (∫ x, g j x ∂μ) := by
    have hofReal : ∀ x, ENNReal.ofReal (S x) = ∑' j, ENNReal.ofReal (g j x) := fun x ↦ by
      rw [← (hS_sum x).tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hg_nn j x) (hS_sum x).summable
    simp_rw [hofReal]
    rw [lintegral_tsum fun j ↦ (hg_cont j).measurable.ennreal_ofReal.aemeasurable]
    refine tsum_congr fun j ↦ ?_
    exact (ofReal_integral_eq_lintegral_ofReal
      (integrable_of_continuous_compact (μ := μ) (hg_cont j))
      (Filter.Eventually.of_forall (hg_nn j))).symm
  have hterm_nn : ∀ j : ℕ, 0 ≤ ∫ x, g j x ∂μ := fun j ↦ integral_nonneg (hg_nn j)
  have hne_top : (∑' j : ℕ, ENNReal.ofReal (∫ x, g j x ∂μ)) ≠ ⊤ := by
    rw [← hlin]
    exact ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hS_nn)).mp
      (integrable_of_continuous_compact (μ := μ) hS_cont).2).ne
  have hsumm : Summable (fun j : ℕ ↦ ∫ x, g j x ∂μ) :=
    (ENNReal.summable_toReal hne_top).congr fun j ↦ ENNReal.toReal_ofReal (hterm_nn j)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hS_nn)
    hS_cont.aestronglyMeasurable, hlin, ← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsumm,
    ENNReal.toReal_ofReal (tsum_nonneg hterm_nn)]
  exact hsumm.hasSum

/-! ### 3. Proposition 5.1: Spearman's Rho, Spearman's Footrule, and Blest's Measure -/

private lemma integral_prod_bgwCopula_eq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    HasSum
        (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose θ (j + 1) *
          (θ * ProbabilityTheory.beta θ ((j : ℝ) + 2)) ^ 2)
        (∫ p : unitInterval × unitInterval, bgwCopula θ hθ0 hθ1 p.1 p.2) := by
  let S : unitInterval × unitInterval → ℝ := fun p ↦
    1 - (1 - (bgwPowerComplement θ p.1 * bgwPowerComplement θ p.2)) ^ θ
  have hA_cont := continuous_bgwPowerComplement hθ0
  have hS_cont : Continuous S := by
    refine continuous_const.sub (Continuous.rpow_const ?_ fun _ ↦ Or.inr hθ0.le)
    exact continuous_const.sub ((hA_cont.comp continuous_fst).mul (hA_cont.comp continuous_snd))
  have hprod_mem : ∀ p : unitInterval × unitInterval,
      bgwPowerComplement θ p.1 * bgwPowerComplement θ p.2 ∈ Set.Icc (0 : ℝ) 1 := fun p ↦
    ⟨mul_nonneg (bgwPowerComplement_mem_Icc hθ0 p.1).1 (bgwPowerComplement_mem_Icc hθ0 p.2).1,
      (mul_le_of_le_one_right (bgwPowerComplement_mem_Icc hθ0 p.1).1
        (bgwPowerComplement_mem_Icc hθ0 p.2).2).trans (bgwPowerComplement_mem_Icc hθ0 p.1).2⟩
  have hlin_zero :
      (∫ p : unitInterval × unitInterval, ((p.1 : ℝ) + (p.2 : ℝ) - 1)) = 0 := by
    have hsplit : (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) + (p.2 : ℝ) - 1) =
        fun p ↦ ((p.1 : ℝ) - 1 / 2) * 1 + 1 * ((p.2 : ℝ) - 1 / 2) := by ext p; ring
    rw [hsplit, integral_add (integrable_of_continuous_compact (by fun_prop))
      (integrable_of_continuous_compact (by fun_prop)),
      integral_prod_unitInterval_sep (fun u ↦ (u : ℝ) - 1 / 2) (fun _ ↦ 1) (fun _ ↦ rfl),
      integral_prod_unitInterval_sep (fun _ ↦ 1) (fun v ↦ (v : ℝ) - 1 / 2) (fun _ ↦ rfl),
      integral_unitInterval_quad (-1 / 2) 1 0 (fun _ ↦ by ring),
      integral_unitInterval_quad 1 0 0 (fun _ ↦ by ring)]; norm_num
  have hcop_eq : (∫ p : unitInterval × unitInterval, bgwCopula θ hθ0 hθ1 p.1 p.2) =
      ∫ p : unitInterval × unitInterval, S p := by
    have hpt : (fun p : unitInterval × unitInterval ↦ bgwCopula θ hθ0 hθ1 p.1 p.2) =
        fun p ↦ ((p.1 : ℝ) + (p.2 : ℝ) - 1) + S p := by
      ext p; simp only [bgwCopula_apply, S, bgwPowerComplement]; ring
    rw [hpt, integral_add (integrable_of_continuous_compact (by fun_prop))
      (integrable_of_continuous_compact hS_cont), hlin_zero, zero_add]
  rw [hcop_eq]
  let g : ℕ → unitInterval × unitInterval → ℝ := fun j p ↦
    ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
      (bgwPowerComplement θ p.1 ^ (j + 1) * bgwPowerComplement θ p.2 ^ (j + 1))
  have hg_cont : ∀ j : ℕ, Continuous (g j) := fun j ↦
    continuous_const.mul (((hA_cont.comp continuous_fst).pow (j + 1)).mul
      ((hA_cont.comp continuous_snd).pow (j + 1)))
  have hs := hasSum_integral_of_nonneg_compact (μ := volume) hg_cont
    (fun j p ↦ mul_nonneg (sibuyaTermNonneg hθ0.le hθ1 j)
      (mul_nonneg (pow_nonneg (bgwPowerComplement_mem_Icc hθ0 p.1).1 _)
        (pow_nonneg (bgwPowerComplement_mem_Icc hθ0 p.2).1 _)))
    hS_cont
    (fun p ↦ one_sub_rpow_nonneg_of_mem_Icc hθ0 hθ1 (hprod_mem p))
    (fun p ↦ (hasSum_one_sub_rpow_sibuya hθ0 (hprod_mem p)).congr_fun fun j ↦ by
      dsimp only [g]; rw [mul_pow, mul_assoc])
  refine hs.congr_fun fun j ↦ ?_
  change _ = ∫ p : unitInterval × unitInterval, g j p
  dsimp only [g]
  rw [integral_const_mul,
    integral_prod_unitInterval_sep (fun s ↦ bgwPowerComplement θ s ^ (j + 1))
      (fun t ↦ bgwPowerComplement θ t ^ (j + 1)) (fun _ ↦ rfl),
    integral_bgwPowerComplement_pow hθ0 (j + 1),
    show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring]
  ring

/-- Summability of the Beta-squared series in Spearman's $\rho$ for $0 < \theta \le 1$. -/
theorem summable_spearmanRho_bgwCopula_term {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Summable (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose θ j *
      (ProbabilityTheory.beta θ (j + 1)) ^ 2) := by
  rw [← summable_nat_add_iff 1]
  have hs := (integral_prod_bgwCopula_eq hθ0 hθ1).summable.mul_left (-(1 / θ ^ 2))
  refine hs.congr fun j ↦ ?_
  rw [pow_succ (-1 : ℝ), show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring]
  field_simp [hθ0.ne']

/-- **Proposition 5.1 (Spearman's $\rho$, copula form)**: for $0 < \theta \le 1$,
$\rho(C_\theta) = 9 - 12 \theta^2 \sum_{j=0}^\infty (-1)^j \binom{\theta}{j} B(\theta, j + 1)^2$. -/
theorem spearmanRho_bgwCopula {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgwCopula θ hθ0 hθ1).spearmanRho =
      9 - 12 * θ ^ 2 * ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose θ j *
        (ProbabilityTheory.beta θ (j + 1)) ^ 2 := by
  have hsumm := summable_spearmanRho_bgwCopula_term hθ0 hθ1
  rw [(bgwCopula θ hθ0 hθ1).spearmanRho_def, hsumm.tsum_eq_zero_add]
  simp only [pow_zero, Ring.choose_zero_right, one_mul, Nat.cast_zero, zero_add,
    ProbabilityTheory.beta_one_right hθ0]
  have htail :
      (∑' j : ℕ, (-1 : ℝ) ^ (j + 1) * Ring.choose θ (j + 1) *
          (ProbabilityTheory.beta θ ((j + 1 : ℕ) + 1)) ^ 2) =
        -(1 / θ ^ 2) * ∫ p : unitInterval × unitInterval, bgwCopula θ hθ0 hθ1 p.1 p.2 := by
    rw [← (integral_prod_bgwCopula_eq hθ0 hθ1).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [pow_succ (-1 : ℝ), show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring]
    field_simp [hθ0.ne']
  rw [htail]
  field_simp [hθ0.ne']; ring

/-- **Proposition 5.1 (Spearman's $\rho$, measure form)**: for $a, b_1, b_2 > 0$ and
$0 < \theta \le 1$, Spearman's $\rho$ of `sklarCopula (bgwMeasure a b₁ b₂ θ)` equals
$9 - 12 \theta^2 \sum_{j=0}^\infty (-1)^j \binom{\theta}{j} B(\theta, j + 1)^2$. -/
theorem spearmanRho_sklarCopula_bgwMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (@sklarCopula (bgwMeasure a b₁ b₂ θ)
      (isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1) inferInstance
      inferInstance).spearmanRho =
      9 - 12 * θ ^ 2 * ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose θ j *
        (ProbabilityTheory.beta θ (j + 1)) ^ 2 := by
  rw [sklarCopula_bgwMeasure ha hb₁ hb₂ hθ0 hθ1, spearmanRho_bgwCopula hθ0 hθ1]

/-- At $\theta = 1$, Spearman's $\rho$ of `bgwCopula` vanishes. -/
theorem spearmanRho_bgwCopula_one : (bgwCopula 1 one_pos le_rfl).spearmanRho = 0 := by
  rw [bgwCopula_one, Copula.spearmanRho_indep]

private lemma integral_diag_bgwCopula_eq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    HasSum
        (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose θ (j + 1) *
          (θ * ProbabilityTheory.beta θ (2 * (j : ℝ) + 3)))
        (∫ s : unitInterval, bgwCopula θ hθ0 hθ1 s s) := by
  let S : unitInterval → ℝ := fun s ↦ 1 - (1 - bgwPowerComplement θ s ^ 2) ^ θ
  have hA_cont := continuous_bgwPowerComplement hθ0
  have hS_cont : Continuous S :=
    continuous_const.sub ((continuous_const.sub (hA_cont.pow 2)).rpow_const fun _ ↦ Or.inr hθ0.le)
  have hsq_mem : ∀ s : unitInterval, bgwPowerComplement θ s ^ 2 ∈ Set.Icc (0 : ℝ) 1 := fun s ↦ by
    have hm := bgwPowerComplement_mem_Icc hθ0 s
    exact ⟨sq_nonneg _, by rw [sq]; exact (mul_le_of_le_one_right hm.1 hm.2).trans hm.2⟩
  have hcop_eq : (∫ s : unitInterval, bgwCopula θ hθ0 hθ1 s s) = ∫ s : unitInterval, S s := by
    have hpt : (fun s : unitInterval ↦ bgwCopula θ hθ0 hθ1 s s) =
        fun s : unitInterval ↦ (2 * (s : ℝ) - 1) + S s := by
      ext s; simp only [bgwCopula_apply, S, bgwPowerComplement, pow_two]; ring
    rw [hpt, integral_add (integrable_of_continuous_compact (by fun_prop))
      (integrable_of_continuous_compact hS_cont),
      integral_unitInterval_quad (f := fun s : unitInterval ↦ 2 * (s : ℝ) - 1)
        (-1) 2 0 (fun _ ↦ by ring)]; simp
  rw [hcop_eq]
  let g : ℕ → unitInterval → ℝ := fun j s ↦
    ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) * bgwPowerComplement θ s ^ (2 * j + 2)
  have hg_cont : ∀ j : ℕ, Continuous (g j) := fun j ↦
    continuous_const.mul (hA_cont.pow (2 * j + 2))
  have hs := hasSum_integral_of_nonneg_compact (μ := volume) hg_cont
    (fun j s ↦ mul_nonneg (sibuyaTermNonneg hθ0.le hθ1 j)
      (pow_nonneg (bgwPowerComplement_mem_Icc hθ0 s).1 _))
    hS_cont
    (fun s ↦ one_sub_rpow_nonneg_of_mem_Icc hθ0 hθ1 (hsq_mem s))
    (fun s ↦ (hasSum_one_sub_rpow_sibuya hθ0 (hsq_mem s)).congr_fun fun j ↦ by
      dsimp only [g]; rw [← pow_mul, show 2 * j + 2 = 2 * (j + 1) by omega])
  refine hs.congr_fun fun j ↦ ?_
  change _ = ∫ s : unitInterval, g j s
  dsimp only [g]
  rw [integral_const_mul, integral_bgwPowerComplement_pow hθ0 (2 * j + 2),
    show ((2 * j + 2 : ℕ) : ℝ) + 1 = 2 * (j : ℝ) + 3 by push_cast; ring]

/-- Summability of the Beta series in Spearman's footrule $\phi$ for $0 < \theta \le 1$. -/
theorem summable_spearmanFootrule_bgwCopula_term {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Summable (fun j : ℕ ↦ Ring.choose θ j * (-1 : ℝ) ^ j *
      ProbabilityTheory.beta θ (2 * j + 1)) := by
  rw [← summable_nat_add_iff 1]
  have hs := (integral_diag_bgwCopula_eq hθ0 hθ1).summable.mul_left (-(1 / θ))
  refine hs.congr fun j ↦ ?_
  rw [pow_succ (-1 : ℝ), show 2 * ((j + 1 : ℕ) : ℝ) + 1 = 2 * (j : ℝ) + 3 by push_cast; ring]
  field_simp [hθ0.ne']

/-- **Proposition 5.1 (Spearman's footrule $\phi$, copula form)**: for $0 < \theta \le 1$,
$\phi(C_\theta) = 4 - 6 \theta \sum_{j=0}^\infty \binom{\theta}{j} (-1)^j B(\theta, 2 j + 1)$. -/
theorem spearmanFootrule_bgwCopula {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgwCopula θ hθ0 hθ1).spearmanFootrule =
      4 - 6 * θ * ∑' j : ℕ, Ring.choose θ j * (-1 : ℝ) ^ j *
        ProbabilityTheory.beta θ (2 * j + 1) := by
  have hsumm := summable_spearmanFootrule_bgwCopula_term hθ0 hθ1
  rw [(bgwCopula θ hθ0 hθ1).spearmanFootrule_def, hsumm.tsum_eq_zero_add]
  simp only [Ring.choose_zero_right, pow_zero, mul_one, one_mul, Nat.cast_zero, mul_zero, zero_add,
    ProbabilityTheory.beta_one_right hθ0]
  have htail :
      (∑' j : ℕ, Ring.choose θ (j + 1) * (-1 : ℝ) ^ (j + 1) *
          ProbabilityTheory.beta θ (2 * ((j + 1 : ℕ) : ℝ) + 1)) =
        -(1 / θ) * ∫ s : unitInterval, bgwCopula θ hθ0 hθ1 s s := by
    rw [← (integral_diag_bgwCopula_eq hθ0 hθ1).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [pow_succ (-1 : ℝ), show 2 * ((j + 1 : ℕ) : ℝ) + 1 = 2 * (j : ℝ) + 3 by push_cast; ring]
    field_simp [hθ0.ne']
  rw [htail]
  field_simp [hθ0.ne']; ring

/-- **Proposition 5.1 (Spearman's footrule $\phi$, measure form)**: for $a, b_1, b_2 > 0$ and
$0 < \theta \le 1$, Spearman's footrule of `sklarCopula (bgwMeasure a b₁ b₂ θ)` equals
$4 - 6 \theta \sum_{j=0}^\infty \binom{\theta}{j} (-1)^j B(\theta, 2 j + 1)$. -/
theorem spearmanFootrule_sklarCopula_bgwMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (@sklarCopula (bgwMeasure a b₁ b₂ θ)
      (isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1) inferInstance
      inferInstance).spearmanFootrule =
      4 - 6 * θ * ∑' j : ℕ, Ring.choose θ j * (-1 : ℝ) ^ j *
        ProbabilityTheory.beta θ (2 * j + 1) := by
  rw [sklarCopula_bgwMeasure ha hb₁ hb₂ hθ0 hθ1, spearmanFootrule_bgwCopula hθ0 hθ1]

private lemma integral_blest_bgwCopula_eq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    HasSum
        (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose θ (j + 1) * θ ^ 2 *
          ProbabilityTheory.beta θ ((j : ℝ) + 2) *
          (ProbabilityTheory.beta θ ((j : ℝ) + 2) -
            ProbabilityTheory.beta (2 * θ) ((j : ℝ) + 2)))
        ((∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ)) * bgwCopula θ hθ0 hθ1 p.1 p.2) +
          1 / 12) := by
  let S : unitInterval × unitInterval → ℝ := fun p ↦
    (1 - (p.1 : ℝ)) * (1 - (1 - (bgwPowerComplement θ p.1 * bgwPowerComplement θ p.2)) ^ θ)
  have hA_cont := continuous_bgwPowerComplement hθ0
  have hS_cont : Continuous S := by
    refine (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul ?_
    refine continuous_const.sub (Continuous.rpow_const ?_ fun _ ↦ Or.inr hθ0.le)
    exact continuous_const.sub ((hA_cont.comp continuous_fst).mul (hA_cont.comp continuous_snd))
  have hprod_mem : ∀ p : unitInterval × unitInterval,
      bgwPowerComplement θ p.1 * bgwPowerComplement θ p.2 ∈ Set.Icc (0 : ℝ) 1 := fun p ↦
    ⟨mul_nonneg (bgwPowerComplement_mem_Icc hθ0 p.1).1 (bgwPowerComplement_mem_Icc hθ0 p.2).1,
      (mul_le_of_le_one_right (bgwPowerComplement_mem_Icc hθ0 p.1).1
        (bgwPowerComplement_mem_Icc hθ0 p.2).2).trans (bgwPowerComplement_mem_Icc hθ0 p.1).2⟩
  have hlin_val :
      (∫ p : unitInterval × unitInterval,
        (1 - (p.1 : ℝ)) * ((p.1 : ℝ) + (p.2 : ℝ) - 1)) = -1 / 12 := by
    have hsplit : (fun p : unitInterval × unitInterval ↦
        (1 - (p.1 : ℝ)) * ((p.1 : ℝ) + (p.2 : ℝ) - 1)) =
        fun p ↦ (-1 + 2 * (p.1 : ℝ) - (p.1 : ℝ) ^ 2) * 1 + (1 - (p.1 : ℝ)) * (p.2 : ℝ) := by
      ext p; ring
    rw [hsplit, integral_add (integrable_of_continuous_compact (by fun_prop))
      (integrable_of_continuous_compact (by fun_prop)),
      integral_prod_unitInterval_sep (fun u ↦ -1 + 2 * (u : ℝ) - (u : ℝ) ^ 2)
        (fun _ ↦ 1) (fun _ ↦ rfl),
      integral_prod_unitInterval_sep (fun u ↦ 1 - (u : ℝ)) (fun v ↦ (v : ℝ)) (fun _ ↦ rfl),
      integral_unitInterval_quad (-1) 2 (-1) (fun _ ↦ by ring),
      integral_unitInterval_quad 1 0 0 (fun _ ↦ by ring),
      integral_unitInterval_quad 1 (-1) 0 (fun _ ↦ by ring),
      integral_unitInterval_quad 0 1 0 (fun _ ↦ by ring)]; norm_num
  have hcop_eq :
      (∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ)) * bgwCopula θ hθ0 hθ1 p.1 p.2) +
          1 / 12 =
        ∫ p : unitInterval × unitInterval, S p := by
    have hpt : (fun p : unitInterval × unitInterval ↦
        (1 - (p.1 : ℝ)) * bgwCopula θ hθ0 hθ1 p.1 p.2) =
        fun p ↦ (1 - (p.1 : ℝ)) * ((p.1 : ℝ) + (p.2 : ℝ) - 1) + S p := by
      ext p; simp only [bgwCopula_apply, S, bgwPowerComplement]; ring
    rw [hpt, integral_add (integrable_of_continuous_compact (by fun_prop))
      (integrable_of_continuous_compact hS_cont), hlin_val]; ring
  rw [hcop_eq]
  let g : ℕ → unitInterval × unitInterval → ℝ := fun j p ↦
    ((-1 : ℝ) ^ j * Ring.choose θ (j + 1)) *
      (((1 - (p.1 : ℝ)) * bgwPowerComplement θ p.1 ^ (j + 1)) *
        bgwPowerComplement θ p.2 ^ (j + 1))
  have hg_cont : ∀ j : ℕ, Continuous (g j) := fun j ↦
    continuous_const.mul
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((hA_cont.comp continuous_fst).pow (j + 1))).mul
        ((hA_cont.comp continuous_snd).pow (j + 1)))
  have hs := hasSum_integral_of_nonneg_compact (μ := volume) hg_cont
    (fun j p ↦ mul_nonneg (sibuyaTermNonneg hθ0.le hθ1 j)
      (mul_nonneg (mul_nonneg (unitInterval.one_sub_nonneg p.1)
        (pow_nonneg (bgwPowerComplement_mem_Icc hθ0 p.1).1 _))
        (pow_nonneg (bgwPowerComplement_mem_Icc hθ0 p.2).1 _)))
    hS_cont
    (fun p ↦ mul_nonneg (unitInterval.one_sub_nonneg p.1)
      (one_sub_rpow_nonneg_of_mem_Icc hθ0 hθ1 (hprod_mem p)))
    (fun p ↦ ((hasSum_one_sub_rpow_sibuya hθ0 (hprod_mem p)).mul_left
      (1 - (p.1 : ℝ))).congr_fun fun j ↦ by
        dsimp only [g]; rw [mul_pow]; ring)
  refine hs.congr_fun fun j ↦ ?_
  have hslice1 :
      (∫ s : unitInterval, (1 - (s : ℝ)) * bgwPowerComplement θ s ^ (j + 1)) =
        θ * (ProbabilityTheory.beta θ ((j : ℝ) + 2) -
          ProbabilityTheory.beta (2 * θ) ((j : ℝ) + 2)) := by
    have hpt : (fun s : unitInterval ↦ (1 - (s : ℝ)) * bgwPowerComplement θ s ^ (j + 1)) =
        fun s ↦ bgwPowerComplement θ s ^ (j + 1) - (s : ℝ) * bgwPowerComplement θ s ^ (j + 1) := by
      ext s; ring
    rw [hpt, integral_sub
      (f := fun s : unitInterval ↦ bgwPowerComplement θ s ^ (j + 1))
      (g := fun s : unitInterval ↦ (s : ℝ) * bgwPowerComplement θ s ^ (j + 1))
      (integrable_of_continuous_compact (hA_cont.pow (j + 1)))
      (integrable_of_continuous_compact (continuous_subtype_val.mul (hA_cont.pow (j + 1)))),
      integral_bgwPowerComplement_pow hθ0 (j + 1),
      integral_mul_bgwPowerComplement_pow hθ0 (j + 1),
      show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring]; ring
  change _ = ∫ p : unitInterval × unitInterval, g j p
  dsimp only [g]
  rw [integral_const_mul,
    integral_prod_unitInterval_sep
      (fun s ↦ (1 - (s : ℝ)) * bgwPowerComplement θ s ^ (j + 1))
      (fun t ↦ bgwPowerComplement θ t ^ (j + 1)) (fun _ ↦ rfl),
    hslice1, integral_bgwPowerComplement_pow hθ0 (j + 1),
    show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring]
  ring

/-- Summability of the Beta-difference series in Blest's measure $B$ for $0 < \theta \le 1$. -/
theorem summable_blestMeasure_bgwCopula_term {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Summable (fun j : ℕ ↦ Ring.choose θ j * (-1 : ℝ) ^ j *
      ProbabilityTheory.beta θ (j + 1) *
      (ProbabilityTheory.beta θ (j + 1) - ProbabilityTheory.beta (2 * θ) (j + 1))) := by
  rw [← summable_nat_add_iff 1]
  have hs := (integral_blest_bgwCopula_eq hθ0 hθ1).summable.mul_left (-(1 / θ ^ 2))
  refine hs.congr fun j ↦ ?_
  rw [pow_succ (-1 : ℝ), show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring]
  field_simp [hθ0.ne']

/-- **Proposition 5.1 (Blest's measure $B$, copula form)**: for $0 < \theta \le 1$,
$B(C_\theta) = 8 - 24 \theta^2 \sum_{j=0}^\infty \binom{\theta}{j} (-1)^j B(\theta, j + 1)
\bigl(B(\theta, j + 1) - B(2\theta, j + 1)\bigr)$. -/
theorem blestMeasure_bgwCopula {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgwCopula θ hθ0 hθ1).blestMeasure =
      8 - 24 * θ ^ 2 * ∑' j : ℕ, Ring.choose θ j * (-1 : ℝ) ^ j *
        ProbabilityTheory.beta θ (j + 1) *
        (ProbabilityTheory.beta θ (j + 1) - ProbabilityTheory.beta (2 * θ) (j + 1)) := by
  have hsumm := summable_blestMeasure_bgwCopula_term hθ0 hθ1
  rw [(bgwCopula θ hθ0 hθ1).blestMeasure_eq_integral, hsumm.tsum_eq_zero_add]
  simp only [Ring.choose_zero_right, pow_zero, mul_one, one_mul, Nat.cast_zero, zero_add,
    ProbabilityTheory.beta_one_right hθ0, ProbabilityTheory.beta_one_right (mul_pos two_pos hθ0)]
  have htail :
      (∑' j : ℕ, Ring.choose θ (j + 1) * (-1 : ℝ) ^ (j + 1) *
          ProbabilityTheory.beta θ ((j + 1 : ℕ) + 1) *
          (ProbabilityTheory.beta θ ((j + 1 : ℕ) + 1) -
            ProbabilityTheory.beta (2 * θ) ((j + 1 : ℕ) + 1))) =
        -(1 / θ ^ 2) *
          ((∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ)) * bgwCopula θ hθ0 hθ1 p.1 p.2) +
            1 / 12) := by
    rw [← (integral_blest_bgwCopula_eq hθ0 hθ1).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [pow_succ (-1 : ℝ), show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring]
    field_simp [hθ0.ne']
  rw [htail]
  field_simp [hθ0.ne']; ring

/-- **Proposition 5.1 (Blest's measure $B$, measure form)**: for $a, b_1, b_2 > 0$ and
$0 < \theta \le 1$, Blest's measure of `sklarCopula (bgwMeasure a b₁ b₂ θ)` equals
$8 - 24 \theta^2 \sum_{j=0}^\infty \binom{\theta}{j} (-1)^j B(\theta, j + 1)
\bigl(B(\theta, j + 1) - B(2\theta, j + 1)\bigr)$. -/
theorem blestMeasure_sklarCopula_bgwMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (@sklarCopula (bgwMeasure a b₁ b₂ θ)
      (isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1) inferInstance
      inferInstance).blestMeasure =
      8 - 24 * θ ^ 2 * ∑' j : ℕ, Ring.choose θ j * (-1 : ℝ) ^ j *
        ProbabilityTheory.beta θ (j + 1) *
        (ProbabilityTheory.beta θ (j + 1) - ProbabilityTheory.beta (2 * θ) (j + 1)) := by
  rw [sklarCopula_bgwMeasure ha hb₁ hb₂ hθ0 hθ1, blestMeasure_bgwCopula hθ0 hθ1]

/-! ### 4. Proposition 5.1: Kendall's Tau (Series, Digamma, Beta--Digamma, and Counterexample) -/

private lemma hasDerivAt_bgwLaplaceGen {θ s : ℝ} (hs : 0 < s) :
    HasDerivAt (bgwLaplaceGen θ) (-θ * Real.exp (-s) * (1 - Real.exp (-s)) ^ (θ - 1)) s := by
  have hd_inner : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-s)) s := by
    simpa using (((hasDerivAt_id s).fun_neg.exp).const_sub 1)
  have hpos : 0 < 1 - Real.exp (-s) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  exact ((hd_inner.rpow_const (p := θ) (Or.inl hpos.ne')).const_sub 1).congr_deriv (by ring)

private lemma hasDerivAt_bgwLaplaceGen_deriv {θ s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ -θ * Real.exp (-t) * (1 - Real.exp (-t)) ^ (θ - 1))
      (θ * Real.exp (-s) * (1 - Real.exp (-s)) ^ (θ - 2) * (1 - θ * Real.exp (-s))) s := by
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_id s).fun_neg.exp
  have hd_inner : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-s)) s := by
    simpa using hd_exp.const_sub 1
  have hpos : 0 < 1 - Real.exp (-s) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  have hd_rpow := hd_inner.rpow_const (p := θ - 1) (Or.inl hpos.ne')
  have hd_prod := (hd_exp.fun_mul hd_rpow).const_mul (-θ)
  refine (hd_prod.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by ring)).congr_deriv ?_
  rw [show θ - 1 - 1 = θ - 2 by ring]
  have hrpow : (1 - Real.exp (-s)) ^ (θ - 1) =
      (1 - Real.exp (-s)) ^ (θ - 2) * (1 - Real.exp (-s)) := by
    rw [show θ - 1 = (θ - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
  rw [hrpow]; ring

private lemma kendallTau_bgwMeasure_eq_integral_Ioi {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    kendallTau (bgwMeasure a b₁ b₂ θ) =
      1 - 4 * θ ^ 2 *
        ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-2 * s) * (1 - Real.exp (-s)) ^ (2 * θ - 2) := by
  let _ : IsProbabilityMeasure (bgwMeasure a b₁ b₂ θ) :=
    isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  have hcop : (sklarCopula (bgwMeasure a b₁ b₂ θ)).survival =
      Copula.ofStrictLaplace (bgwLaplaceGen θ)
        (isStrictLaplaceGenerator_bgwLaplaceGen hθ0 hθ1) := by
    rw [sklarCopula_bgwMeasure ha hb₁ hb₂ hθ0 hθ1, survival_bgwCopula_eq_ofStrictLaplace hθ0 hθ1]
  have hcont'' : ContinuousOn
      (fun s : ℝ ↦ θ * Real.exp (-s) * (1 - Real.exp (-s)) ^ (θ - 2) * (1 - θ * Real.exp (-s)))
      (Set.Ioi 0) := by
    refine (((continuousOn_const.mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).mul ?_).mul ?_)
    · refine ContinuousOn.rpow_const
        (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn)
        fun s (hs : 0 < s) ↦ Or.inl ?_
      exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))).ne'
    · exact continuousOn_const.sub
        (continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn)
  rw [kendallTau_of_sklarCopula_survival_ofStrictLaplace
    (isStrictLaplaceGenerator_bgwLaplaceGen hθ0 hθ1)
    (fun _ hs ↦ hasDerivAt_bgwLaplaceGen hs)
    (fun _ hs ↦ hasDerivAt_bgwLaplaceGen_deriv hs) hcont'' hcop]
  have hcongr : ∀ s ∈ Set.Ioi (0 : ℝ),
      s * (-θ * Real.exp (-s) * (1 - Real.exp (-s)) ^ (θ - 1)) ^ 2 =
        θ ^ 2 * (s * Real.exp (-2 * s) * (1 - Real.exp (-s)) ^ (2 * θ - 2)) := by
    intro s (hs : 0 < s)
    have hpos : 0 < 1 - Real.exp (-s) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
    have hexp2 : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hrpow2 : ((1 - Real.exp (-s)) ^ (θ - 1)) ^ 2 = (1 - Real.exp (-s)) ^ (2 * θ - 2) := by
      rw [sq, ← Real.rpow_add hpos]; congr 1; ring
    calc
      s * (-θ * Real.exp (-s) * (1 - Real.exp (-s)) ^ (θ - 1)) ^ 2
          = θ ^ 2 * s * (Real.exp (-s) ^ 2) * (((1 - Real.exp (-s)) ^ (θ - 1)) ^ 2) := by ring
      _ = θ ^ 2 * (s * Real.exp (-2 * s) * (1 - Real.exp (-s)) ^ (2 * θ - 2)) := by
          rw [hexp2, hrpow2]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, mul_assoc]

private lemma integral_Ioi_exp_neg_two_mul_one_sub_exp_rpow {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-2 * s) * (1 - Real.exp (-s)) ^ (p - 1)) (Set.Ioi 0) ∧
      (∫ s in Set.Ioi (0 : ℝ), Real.exp (-2 * s) * (1 - Real.exp (-s)) ^ (p - 1)) =
        1 / (p * (p + 1)) := by
  let G : ℝ → ℝ := fun s ↦
    (1 - Real.exp (-s)) ^ p / p - (1 - Real.exp (-s)) ^ (p + 1) / (p + 1)
  have hG0 : G 0 = 0 := by
    simp [G, Real.zero_rpow hp.ne', Real.zero_rpow (by positivity : p + 1 ≠ 0)]
  have hG_cont : Continuous G := by
    have hin : Continuous (fun s : ℝ ↦ 1 - Real.exp (-s)) :=
      continuous_const.sub (Real.continuous_exp.comp continuous_neg)
    exact ((hin.rpow_const fun _ ↦ Or.inr hp.le).div_const p).sub
      ((hin.rpow_const fun _ ↦ Or.inr (by positivity)).div_const (p + 1))
  have hG_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt G (Real.exp (-2 * s) * (1 - Real.exp (-s)) ^ (p - 1)) s := by
    intro s (hs : 0 < s)
    have hd_in : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-s)) s := by
      simpa using ((hasDerivAt_id s).fun_neg.exp).const_sub 1
    have hpos : 0 < 1 - Real.exp (-s) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
    have hd1 := (hd_in.rpow_const (p := p) (Or.inl hpos.ne')).div_const p
    have hd2 := (hd_in.rpow_const (p := p + 1) (Or.inl hpos.ne')).div_const (p + 1)
    refine (hd1.fun_sub hd2).congr_deriv ?_
    have hp1 : p + 1 ≠ 0 := by positivity
    have hrpow : (1 - Real.exp (-s)) ^ p =
        (1 - Real.exp (-s)) ^ (p - 1) * (1 - Real.exp (-s)) := by
      have hp_eq : p = (p - 1) + 1 := by ring
      conv_lhs => rw [hp_eq, Real.rpow_add hpos, Real.rpow_one]
    have hexp2 : Real.exp (-s) * Real.exp (-s) = Real.exp (-2 * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [add_sub_cancel_right]
    have hsimp :
        Real.exp (-s) * p * (1 - Real.exp (-s)) ^ (p - 1) / p -
            Real.exp (-s) * (p + 1) * (1 - Real.exp (-s)) ^ p / (p + 1) =
          Real.exp (-s) * (1 - Real.exp (-s)) ^ (p - 1) -
            Real.exp (-s) * (1 - Real.exp (-s)) ^ p := by
      field_simp [hp.ne', hp1]
    rw [hsimp, hrpow, ← hexp2]
    ring
  have hg_nn : ∀ s ∈ Set.Ioi (0 : ℝ),
      0 ≤ Real.exp (-2 * s) * (1 - Real.exp (-s)) ^ (p - 1) := fun s hs ↦
    mul_nonneg (Real.exp_nonneg _)
      (Real.rpow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le))) _)
  have hG_top : Tendsto G atTop (𝓝 (1 / p - 1 / (p + 1))) := by
    have hin : Tendsto (fun s : ℝ ↦ 1 - Real.exp (-s)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_atTop_nhds_zero
    have h1 : Tendsto (fun s : ℝ ↦ (1 - Real.exp (-s)) ^ p / p) atTop (𝓝 (1 / p)) := by
      simpa using (hin.rpow_const (Or.inl one_ne_zero)).div_const p
    have h2 : Tendsto (fun s : ℝ ↦ (1 - Real.exp (-s)) ^ (p + 1) / (p + 1))
        atTop (𝓝 (1 / (p + 1))) := by
      simpa using (hin.rpow_const (Or.inl one_ne_zero)).div_const (p + 1)
    exact h1.sub h2
  have hfrac : 1 / p - 1 / (p + 1) = 1 / (p * (p + 1)) := by
    have hp1 : p + 1 ≠ 0 := by positivity
    field_simp [hp.ne', hp1]; ring
  rw [hfrac] at hG_top
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hG_cont.continuousWithinAt hG_deriv hg_nn hG_top, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hG_cont.continuousWithinAt hG_deriv hg_nn hG_top,
    hG0, sub_zero]

private lemma hasSum_kendall_kernel_gauss {θ : ℝ} (hθ0 : 0 < θ) :
    IntegrableOn
      (fun s : ℝ ↦ s * Real.exp (-2 * s) * (1 - Real.exp (-s)) ^ (2 * θ - 2)) (Set.Ioi 0) ∧
    HasSum
      (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * (2 * θ + k) * (2 * θ + k + 1)))
      (∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-2 * s) * (1 - Real.exp (-s)) ^ (2 * θ - 2)) := by
  let f : ℝ → ℝ := fun s ↦ s * Real.exp (-2 * s) * (1 - Real.exp (-s)) ^ (2 * θ - 2)
  let g : ℕ → ℝ → ℝ := fun k s ↦
    (1 / ((k : ℝ) + 1)) * (Real.exp (-2 * s) * (1 - Real.exp (-s)) ^ (2 * θ + (k : ℝ) - 1))
  have hg_nn : ∀ k : ℕ, ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ g k s := fun k s hs ↦
    mul_nonneg (by positivity)
      (mul_nonneg (Real.exp_nonneg _)
        (Real.rpow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le))) _))
  have hf_sum : ∀ s ∈ Set.Ioi (0 : ℝ), HasSum (fun k ↦ g k s) (f s) := by
    intro s (hs : 0 < s)
    have hpos : 0 < 1 - Real.exp (-s) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
    have habs : |1 - Real.exp (-s)| < 1 :=
      abs_lt.mpr ⟨by linarith, sub_lt_self 1 (Real.exp_pos (-s))⟩
    have hlog := Real.hasSum_pow_div_log_of_abs_lt_one habs
    rw [sub_sub_cancel, Real.log_exp, neg_neg] at hlog
    have htarget : f s = (Real.exp (-2 * s) * (1 - Real.exp (-s)) ^ (2 * θ - 2)) * s := by
      dsimp only [f]; ring
    rw [htarget]
    refine (hlog.mul_left
      (Real.exp (-2 * s) * (1 - Real.exp (-s)) ^ (2 * θ - 2))).congr_fun fun k ↦ ?_
    dsimp only [g]
    have hrpow : (1 - Real.exp (-s)) ^ (2 * θ - 2) * (1 - Real.exp (-s)) ^ (k + 1) =
        (1 - Real.exp (-s)) ^ (2 * θ + (k : ℝ) - 1) := by
      rw [← Real.rpow_natCast _ (k + 1), ← Real.rpow_add hpos]; congr 1; push_cast; ring
    rw [← hrpow]; ring
  have hlin : (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (f s)) =
      ∑' k : ℕ, ENNReal.ofReal (1 / (((k : ℝ) + 1) * (2 * θ + k) * (2 * θ + k + 1))) := by
    have hcongr : ∀ s ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (f s) = ∑' k : ℕ, ENNReal.ofReal (g k s) := fun s hs ↦ by
      rw [← (hf_sum s hs).tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nn k s hs) (hf_sum s hs).summable
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_tsum fun k ↦ ?_]
    · refine tsum_congr fun k ↦ ?_
      have hk_int := integral_Ioi_exp_neg_two_mul_one_sub_exp_rpow
        (show 0 < 2 * θ + (k : ℝ) by positivity)
      have hg_int : IntegrableOn (g k) (Set.Ioi 0) := hk_int.1.const_mul _
      have hg_ae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g k := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using hg_nn k s hs
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_ae_nn]
      congr 1
      dsimp only [g]
      rw [integral_const_mul, hk_int.2]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hkα : 2 * θ + (k : ℝ) ≠ 0 := by positivity
      have hkα1 : 2 * θ + (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1, hkα, hkα1]
    · refine ((ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi).aemeasurable).ennreal_ofReal
      refine continuousOn_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn.mul ?_)
      refine ContinuousOn.rpow_const
        (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn)
        fun s (hs : 0 < s) ↦ Or.inl ?_
      exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))).ne'
  have hsumm : Summable (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * (2 * θ + k) * (2 * θ + k + 1))) := by
    have hzeta : Summable (fun k : ℕ ↦ (1 / (2 * θ)) * (1 / ((k : ℝ) + 1) ^ 2)) := by
      have hs2 := ((summable_nat_add_iff 1).mpr hasSum_zeta_two.summable).mul_left (1 / (2 * θ))
      exact hs2.congr fun k ↦ by push_cast; rfl
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hzeta
    have hden : (2 * θ) * ((k : ℝ) + 1) ^ 2 ≤
        ((k : ℝ) + 1) * (2 * θ + k) * (2 * θ + k + 1) := by
      have hdiff : 0 ≤ ((k : ℝ) + 1) *
          ((k : ℝ) ^ 2 + (2 * θ + 1) * (k : ℝ) + 4 * θ ^ 2) := by positivity
      linarith [show ((k : ℝ) + 1) * (2 * θ + k) * (2 * θ + k + 1) -
        (2 * θ) * ((k : ℝ) + 1) ^ 2 =
        ((k : ℝ) + 1) * ((k : ℝ) ^ 2 + (2 * θ + 1) * (k : ℝ) + 4 * θ ^ 2) by ring]
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) hden
  have hterm_nn : ∀ k : ℕ, 0 ≤ 1 / (((k : ℝ) + 1) * (2 * θ + k) * (2 * θ + k + 1)) :=
    fun _ ↦ by positivity
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (continuousOn_id.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn).mul ?_
    refine ContinuousOn.rpow_const
      (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn)
      fun s (hs : 0 < s) ↦ Or.inl ?_
    exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))).ne'
  have hf_ae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact mul_nonneg (mul_nonneg hs.le (Real.exp_nonneg _))
      (Real.rpow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le))) _)
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    refine ⟨hf_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hf_ae_nn, hlin,
      ← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsumm]
    exact ENNReal.ofReal_lt_top
  refine ⟨hf_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hf_ae_nn hf_meas, hlin,
    ← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsumm, ENNReal.toReal_ofReal (tsum_nonneg hterm_nn)]
  exact hsumm.hasSum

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

private lemma hasSum_kendall_kernel_choose {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    HasSum
      (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j / ((j + 2 : ℝ) ^ 2))
      (∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-2 * s) * (1 - Real.exp (-s)) ^ (2 * θ - 2)) := by
  let f : ℝ → ℝ := fun s ↦ s * Real.exp (-2 * s) * (1 - Real.exp (-s)) ^ (2 * θ - 2)
  let g : ℕ → ℝ → ℝ := fun j s ↦
    ((-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j) * (s * Real.exp (-(((j : ℝ) + 2) * s)))
  have hc_nn : ∀ j : ℕ, 0 ≤ (-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j :=
    neg_one_pow_mul_choose_nonneg_of_nonpos (by linarith)
  have hg_nn : ∀ j : ℕ, ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ g j s := fun j s hs ↦
    mul_nonneg (hc_nn j) (mul_nonneg hs.le (Real.exp_nonneg _))
  have hf_sum : ∀ s ∈ Set.Ioi (0 : ℝ), HasSum (fun j ↦ g j s) (f s) := by
    intro s (hs : 0 < s)
    have hu_abs : |Real.exp (-s)| < 1 :=
      abs_lt.mpr ⟨by linarith [Real.exp_pos (-s)],
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩
    refine ((hasSum_choose_mul_neg_pow (2 * θ - 2) hu_abs).mul_left
      (s * Real.exp (-2 * s))).congr_fun fun j ↦ ?_
    dsimp only [g]
    rw [← Real.exp_nat_mul]
    have hexp : Real.exp (-2 * s) * Real.exp ((j : ℝ) * (-s)) =
        Real.exp (-(((j : ℝ) + 2) * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      ((-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j) * (s * Real.exp (-(((j : ℝ) + 2) * s)))
          = ((-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j) *
              (s * (Real.exp (-2 * s) * Real.exp ((j : ℝ) * (-s)))) := by rw [hexp]
      _ = (s * Real.exp (-2 * s)) * (Ring.choose (2 * θ - 2) j * (-1 : ℝ) ^ j *
            Real.exp ((j : ℝ) * (-s))) := by ring
  have hterm_int : ∀ j : ℕ,
      IntegrableOn (fun s : ℝ ↦ s * Real.exp (-(((j : ℝ) + 2) * s))) (Set.Ioi 0) ∧
        (∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(((j : ℝ) + 2) * s))) =
          1 / ((j + 2 : ℝ) ^ 2) := by
    intro j
    have hr : 0 < (j : ℝ) + 2 := by positivity
    have heq : Set.EqOn (fun s : ℝ ↦ s * Real.exp (-(((j : ℝ) + 2) * s)))
        (fun s : ℝ ↦ s ^ ((2 : ℝ) - 1) * Real.exp (-(((j : ℝ) + 2) * s))) (Set.Ioi 0) := by
      intro s _
      dsimp only
      rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
    have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos hr
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [hG2, mul_one, Real.rpow_two, one_div_pow] at hval
    have hint_pos : 0 < ∫ s in Set.Ioi (0 : ℝ),
        s ^ ((2 : ℝ) - 1) * Real.exp (-(((j : ℝ) + 2) * s)) := by
      rw [hval]; positivity
    have hint : IntegrableOn
        (fun s : ℝ ↦ s ^ ((2 : ℝ) - 1) * Real.exp (-(((j : ℝ) + 2) * s))) (Set.Ioi 0) :=
      by_contra fun hni ↦ hint_pos.ne' (integral_undef hni)
    exact ⟨hint.congr_fun heq.symm measurableSet_Ioi,
      (setIntegral_congr_fun measurableSet_Ioi heq).trans hval⟩
  have hlin : (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (f s)) =
      ∑' j : ℕ, ENNReal.ofReal ((-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j / ((j + 2 : ℝ) ^ 2)) := by
    have hcongr : ∀ s ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (f s) = ∑' j : ℕ, ENNReal.ofReal (g j s) := fun s hs ↦ by
      rw [← (hf_sum s hs).tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hg_nn j s hs) (hf_sum s hs).summable
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_tsum fun j ↦
        ((Continuous.measurable (by dsimp only [g]; fun_prop)).ennreal_ofReal).aemeasurable]
    refine tsum_congr fun j ↦ ?_
    have hg_int : IntegrableOn (g j) (Set.Ioi 0) := (hterm_int j).1.const_mul _
    have hg_ae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g j := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using hg_nn j s hs
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_ae_nn]
    congr 1
    dsimp only [g]
    rw [integral_const_mul, (hterm_int j).2]; ring
  have hf_int := (hasSum_kendall_kernel_gauss hθ0).1
  have hf_ae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact mul_nonneg (mul_nonneg hs.le (Real.exp_nonneg _))
      (Real.rpow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le))) _)
  have hterm_nn : ∀ j : ℕ, 0 ≤ (-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j / ((j + 2 : ℝ) ^ 2) :=
    fun j ↦ div_nonneg (hc_nn j) (sq_nonneg _)
  have hne_top : (∑' j : ℕ, ENNReal.ofReal
      ((-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j / ((j + 2 : ℝ) ^ 2))) ≠ ⊤ := by
    rw [← hlin]
    exact ((hasFiniteIntegral_iff_ofReal hf_ae_nn).mp hf_int.2).ne
  have hsumm : Summable
      (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j / ((j + 2 : ℝ) ^ 2)) :=
    (ENNReal.summable_toReal hne_top).congr fun j ↦ ENNReal.toReal_ofReal (hterm_nn j)
  rw [integral_eq_lintegral_of_nonneg_ae hf_ae_nn hf_int.1, hlin,
    ← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsumm, ENNReal.toReal_ofReal (tsum_nonneg hterm_nn)]
  exact hsumm.hasSum

/-- Summability of the generalized binomial series in Kendall's $\tau$ for $0 < \theta \le 1$. -/
theorem summable_kendallTau_bgwMeasure_term {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Summable (fun j : ℕ ↦ (-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j / ((j + 2 : ℝ) ^ 2)) :=
  (hasSum_kendall_kernel_choose hθ0 hθ1).summable

/-- **Proposition 5.1 (Kendall's $\tau$, uniform series form)**: for $a, b_1, b_2 > 0$ and all
$0 < \theta \le 1$,
$\tau(\mathrm{BGW}(a, b_1, b_2, \theta)) =
1 - 4 \theta^2 \sum_{j=0}^\infty (-1)^j \binom{2\theta - 2}{j} / (j + 2)^2$. -/
theorem kendallTau_bgwMeasure_eq_tsum {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    kendallTau (bgwMeasure a b₁ b₂ θ) =
      1 - 4 * θ ^ 2 *
        ∑' j : ℕ, (-1 : ℝ) ^ j * Ring.choose (2 * θ - 2) j / ((j + 2 : ℝ) ^ 2) := by
  rw [kendallTau_bgwMeasure_eq_integral_Ioi ha hb₁ hb₂ hθ0 hθ1,
    ← (hasSum_kendall_kernel_choose hθ0 hθ1).tsum_eq]

private lemma hasSum_real_gaussSeries {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / (x + n))
      (Real.digamma x + Real.eulerMascheroniConstant) := by
  have hx_ne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
    intro m hm
    have hm_r : x = -(m : ℝ) := by exact_mod_cast hm
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs := Complex.reCLM.hasSum (Complex.summable_gaussSeries (x : ℂ)).hasSum
  have heq_val : Complex.reCLM (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n))) =
      Real.digamma x + Real.eulerMascheroniConstant := by
    have hdig := Complex.digamma_eq_gaussSeries hx_ne
    rw [Complex.digamma_ofReal] at hdig
    have hre := congr_arg Complex.re hdig
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hre
    change (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n))).re = _
    linarith
  rw [heq_val] at hs
  refine hs.congr_fun fun n ↦ ?_
  have hc : (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n)) =
      ((1 / ((n : ℝ) + 1) - 1 / (x + n) : ℝ) : ℂ) := by push_cast; rfl
  change _ = Complex.reCLM _
  rw [hc]; exact (Complex.ofReal_re _).symm

private lemma real_digamma_two : Real.digamma 2 = 1 - Real.eulerMascheroniConstant := by
  have h1 : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.digamma_apply_add_one h1, Real.digamma_one]; ring

/-- **Proposition 5.1 (Kendall's $\tau$, closed-form digamma representation)**: for
$a, b_1, b_2 > 0$ and $0 < \theta \le 1$ with $\theta \ne 1 / 2$,
$\tau(\mathrm{BGW}(a, b_1, b_2, \theta)) =
1 + \frac{2\theta}{2\theta - 1} \bigl(\psi(2) - \psi(2\theta + 1)\bigr)$. -/
theorem kendallTau_bgwMeasure_eq_digamma {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθ_half : θ ≠ 1 / 2) :
    kendallTau (bgwMeasure a b₁ b₂ θ) =
      1 + (2 * θ / (2 * θ - 1)) * (Real.digamma 2 - Real.digamma (2 * θ + 1)) := by
  rw [kendallTau_bgwMeasure_eq_integral_Ioi ha hb₁ hb₂ hθ0 hθ1]
  have hα_pos : 0 < 2 * θ := mul_pos two_pos hθ0
  have hα1_pos : 0 < 2 * θ + 1 := by linarith
  have hα_ne_one : 2 * θ - 1 ≠ 0 := fun h ↦ hθ_half (by linarith)
  have hs1 := (hasSum_real_gaussSeries hα_pos).mul_left (1 / (2 * θ - 1))
  have hs2 := (hasSum_real_gaussSeries hα1_pos).mul_left (1 / (2 * θ))
  have hcomb : HasSum
      (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * (2 * θ + k) * (2 * θ + k + 1)))
      ((1 / (2 * θ - 1)) * (Real.digamma (2 * θ) + Real.eulerMascheroniConstant) -
        (1 / (2 * θ)) * (Real.digamma (2 * θ + 1) + Real.eulerMascheroniConstant)) := by
    refine (hs1.sub hs2).congr_fun fun k ↦ ?_
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkα : 2 * θ + (k : ℝ) ≠ 0 := by positivity
    have hkα1 : 2 * θ + 1 + (k : ℝ) ≠ 0 := by positivity
    have hkα1' : 2 * θ + (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hα_pos.ne', hα_ne_one, hk1, hkα, hkα1, hkα1']
    ring
  have hI := (hasSum_kendall_kernel_gauss hθ0).2.unique hcomb
  have hrec : Real.digamma (2 * θ + 1) = Real.digamma (2 * θ) + 1 / (2 * θ) :=
    Real.digamma_apply_add_one fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdig2 := real_digamma_two
  let d := Real.digamma 2 - Real.digamma (2 * θ + 1)
  have hd1 : Real.digamma (2 * θ + 1) + Real.eulerMascheroniConstant = 1 - d := by
    dsimp only [d]; linarith
  have hd0 : Real.digamma (2 * θ) + Real.eulerMascheroniConstant = 1 - d - 1 / (2 * θ) := by
    dsimp only [d]; linarith
  rw [hI, hd0, hd1]
  change 1 - 4 * θ ^ 2 * (1 / (2 * θ - 1) * (1 - d - 1 / (2 * θ)) - 1 / (2 * θ) * (1 - d)) =
    1 + 2 * θ / (2 * θ - 1) * d
  generalize hq : 2 * θ - 1 = q at hα_ne_one ⊢
  field_simp [hθ0.ne', hα_ne_one]
  subst hq; ring

/-- **Proposition 5.1 (Kendall's $\tau$, Beta--digamma form on $(1 / 2, 1]$)**: for
$a, b_1, b_2 > 0$ and $1 / 2 < \theta \le 1$,
$\tau(\mathrm{BGW}(a, b_1, b_2, \theta)) =
1 + 4 \theta^2 B(2, 2\theta - 1) \bigl(\psi(2) - \psi(2\theta + 1)\bigr)$. -/
theorem kendallTau_bgwMeasure_eq_beta_digamma {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ_half : 1 / 2 < θ) (hθ1 : θ ≤ 1) :
    kendallTau (bgwMeasure a b₁ b₂ θ) =
      1 + 4 * θ ^ 2 * ProbabilityTheory.beta 2 (2 * θ - 1) *
        (Real.digamma 2 - Real.digamma (2 * θ + 1)) := by
  have hθ0 : 0 < θ := by linarith
  have h2θ1 : 0 < 2 * θ - 1 := by linarith
  rw [kendallTau_bgwMeasure_eq_digamma ha hb₁ hb₂ hθ0 hθ1 (by linarith)]
  have hbeta : ProbabilityTheory.beta 2 (2 * θ - 1) = 1 / (2 * θ * (2 * θ - 1)) := by
    have hb := ProbabilityTheory.beta_add_one_left (a := 1) (b := 2 * θ - 1)
      one_ne_zero (by linarith)
    rw [show (1 : ℝ) + 1 = 2 by norm_num, ProbabilityTheory.beta_one_left h2θ1] at hb
    rw [hb]
    field_simp [hθ0.ne', h2θ1.ne']; ring
  rw [hbeta]
  field_simp [hθ0.ne', h2θ1.ne']; ring

/-- At $\theta = 1 / 2$, Kendall's $\tau$ of `bgwMeasure a b₁ b₂ (1 / 2)` equals
$2 - \pi^2 / 6$. -/
theorem kendallTau_bgwMeasure_one_half {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    kendallTau (bgwMeasure a b₁ b₂ (1 / 2)) = 2 - Real.pi ^ 2 / 6 := by
  rw [kendallTau_bgwMeasure_eq_tsum ha hb₁ hb₂ (by norm_num) (by norm_num)]
  have hchoose : ∀ j : ℕ, (-1 : ℝ) ^ j * Ring.choose (2 * (1 / 2 : ℝ) - 2) j = 1 := by
    intro j
    rw [show 2 * (1 / 2 : ℝ) - 2 = -1 by ring]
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
  simp_rw [hchoose]
  have hs := hasSum_zeta_two
  have hs1 := (hasSum_nat_add_iff' 2).mpr hs
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, zero_add, Nat.cast_one,
    one_pow, div_one] at hs1
  have htsum : (∑' j : ℕ, 1 / ((j + 2 : ℝ) ^ 2)) = Real.pi ^ 2 / 6 - 1 := by
    refine (hs1.congr_fun fun j ↦ ?_).tsum_eq
    push_cast; rfl
  rw [htsum]; ring

/-- At $\theta = 1$, Kendall's $\tau$ of `bgwMeasure a b₁ b₂ 1` vanishes. -/
theorem kendallTau_bgwMeasure_theta_one {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    kendallTau (bgwMeasure a b₁ b₂ 1) = 0 := by
  have := isProbabilityMeasure_ewMeasure ha hb₁ one_pos
  have := isProbabilityMeasure_ewMeasure ha hb₂ one_pos
  rw [bgwMeasure_theta_one_eq_prod ha hb₁ hb₂, kendallTau_prod]

/-- Genuine-carrier counterexample to the printed Kendall's $\tau$ formula in Proposition 5.1 at
$a = 1$, $b_1 = 1$, $b_2 = 1$, $\theta = 1$: `kendallTau (bgwMeasure 1 1 1 1) = 0`, whereas the
printed expression $1 + 4\theta B(2, 2\theta + 1)(\psi(2) - \psi(2\theta + 1))$ evaluates to
$5 / 6 \ne 0$. -/
theorem kendallTau_bgwMeasure_printed_counterexample :
    kendallTau (bgwMeasure 1 1 1 1) = 0 ∧
      1 + 4 * (1 : ℝ) * ProbabilityTheory.beta 2 (2 * (1 : ℝ) + 1) *
          (Real.digamma 2 - Real.digamma (2 * (1 : ℝ) + 1)) = 5 / 6 ∧
      kendallTau (bgwMeasure 1 1 1 1) ≠
        1 + 4 * (1 : ℝ) * ProbabilityTheory.beta 2 (2 * (1 : ℝ) + 1) *
          (Real.digamma 2 - Real.digamma (2 * (1 : ℝ) + 1)) := by
  have htau : kendallTau (bgwMeasure 1 1 1 1) = 0 :=
    kendallTau_bgwMeasure_theta_one one_pos one_pos one_pos
  have hbeta : ProbabilityTheory.beta 2 3 = 1 / 12 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num,
      ProbabilityTheory.beta_add_one_left one_ne_zero (by norm_num),
      ProbabilityTheory.beta_one_left (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hdig : Real.digamma 2 - Real.digamma 3 = -1 / 2 := by
    have h2 : ∀ m : ℕ, (2 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.digamma_apply_add_one h2]; ring
  have hprint :
      1 + 4 * (1 : ℝ) * ProbabilityTheory.beta 2 (2 * (1 : ℝ) + 1) *
          (Real.digamma 2 - Real.digamma (2 * (1 : ℝ) + 1)) = 5 / 6 := by
    rw [show 2 * (1 : ℝ) + 1 = 3 by norm_num, hbeta, hdig]; norm_num
  exact ⟨htau, hprint, by rw [htau, hprint]; norm_num⟩

end Papers.arxiv_2107_11998

end
