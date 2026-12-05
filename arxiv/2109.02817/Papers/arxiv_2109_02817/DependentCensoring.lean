module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ross Maller, Sidney Resnick, Soudabeh Shemehsavar, "Exact and Asymptotic Tests for Sufficient
Followup in Censored Survival Data", arXiv:2109.02817, https://arxiv.org/abs/2109.02817. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Probability.Copula.Archimedean.StrictLaplace
public import PaperLib.Probability.Copula.Measure
public import Papers.arxiv_2109_02817.Setup

import Mathlib.Analysis.Convex.Deriv
import TauCeti.MeasureTheory.Measure.Real

/-!
# Dependent Censoring, Frank and AMH Copulas, and Sklar Quantile Simulation

This module formalizes the dependent censoring framework from `\label{dep}` of Ross Maller,
Sidney Resnick, and Soudabeh Shemehsavar, *Exact and Asymptotic Tests for Sufficient Followup in
Censored Survival Data* (`arXiv:2109.02817`), covering the Frank and Ali–Mikhail–Haq (AMH)
Archimedean copula families, Sklar quantile simulation with improper susceptible distributions
$F^* = pF$, recovery of the independent cure-model observation law, and the paper's benchmark
simulation scenarios.

## Main declarations

- **Frank copula (`\theta \in \mathbb{R} \setminus \{0\}`)**:
  `Papers.arxiv_2109_02817.frankGenerator`,
  `Papers.arxiv_2109_02817.frankLaplaceGen`,
  `Papers.arxiv_2109_02817.isStrictLaplaceGenerator_frankLaplaceGen`,
  `Papers.arxiv_2109_02817.strictLaplaceInv_frankLaplaceGen`,
  `Papers.arxiv_2109_02817.frankCopula`,
  `Papers.arxiv_2109_02817.frankCopula_apply_of_pos`,
  `Papers.arxiv_2109_02817.frankGenerator_frankCopula_of_pos`,
  `Papers.arxiv_2109_02817.swap_frankCopula`.
- **Ali–Mikhail–Haq (AMH) copula (`\theta \in [-1, 1]`)**:
  `Papers.arxiv_2109_02817.amhGenerator`,
  `Papers.arxiv_2109_02817.amhLaplaceGen`,
  `Papers.arxiv_2109_02817.isStrictLaplaceGenerator_amhLaplaceGen`,
  `Papers.arxiv_2109_02817.strictLaplaceInv_amhLaplaceGen`,
  `Papers.arxiv_2109_02817.amhCopula`,
  `Papers.arxiv_2109_02817.amhCopula_apply`,
  `Papers.arxiv_2109_02817.amhCopula_eq_ofStrictLaplace`,
  `Papers.arxiv_2109_02817.amhCopula_zero`,
  `Papers.arxiv_2109_02817.swap_amhCopula`,
  `Papers.arxiv_2109_02817.amhCopula_strictMono`,
  `Papers.arxiv_2109_02817.amhGenerator_one_eq_zero`,
  `Papers.arxiv_2109_02817.not_isStrictLaplaceGenerator_amhLaplaceGen_one`.
- **Sklar quantile simulation**:
  `Papers.arxiv_2109_02817.improperQuantile`,
  `Papers.arxiv_2109_02817.improperQuantile_le_coe_iff`,
  `Papers.arxiv_2109_02817.simObsPair`,
  `Papers.arxiv_2109_02817.depObsPairMeasure`,
  `Papers.arxiv_2109_02817.sklar_quantile_simulation_cdf`,
  `Papers.arxiv_2109_02817.sklar_improperQuantile_simulation_cdf`,
  `Papers.arxiv_2109_02817.sklar_obsTime_survival_eq`,
  `Papers.arxiv_2109_02817.map_prod_uniformMeasure_simObsPair`.
- **Benchmark simulation scenarios**:
  `Papers.arxiv_2109_02817.quantile_expMeasure_one`,
  `Papers.arxiv_2109_02817.quantile_uniformMeasure_zero_six`,
  `Papers.arxiv_2109_02817.benchmark_depObsPairMeasure_indep`.

## Source correspondence

- Section 7 (lines 2473–2610 of `Exact_and_Asymptotic_Tests_for_Sufficient_Followup.tex`):
  dependent censoring model (for $(T_i^*, U_i)$ with marginals $F^*, G$), Frank copula
  (lines 2509–2517, with independence reference $\theta \to 0$ and $e^{-\theta w_2}$),
  Ali–Mikhail–Haq copula (lines 2518–2526), Sklar quantile simulation (lines 2529–2541), and
  simulation study scenarios with $F = \mathrm{Exp}(1)$, $G = U[0, 6]$, $p = 0.8$ (lines 2543–2608).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal
open TauCeti.Probability

namespace Papers.arxiv_2109_02817

/-! ### 1. The Frank Copula Family (`θ ∈ ℝ \ {0}`) -/

section FrankCopula

/-- Frank Archimedean generator $\Phi_\theta(t) = -\log\frac{e^{-\theta t} - 1}{e^{-\theta} - 1}$
for $\theta \in \mathbb{R} \setminus \{0\}$ and $t \in (0, 1]$. -/
def frankGenerator (θ t : ℝ) : ℝ :=
  -Real.log ((Real.exp (-θ * t) - 1) / (Real.exp (-θ) - 1))

/-- Definitional unfolding of `frankGenerator`. -/
theorem frankGenerator_def (θ t : ℝ) :
    frankGenerator θ t = -Real.log ((Real.exp (-θ * t) - 1) / (Real.exp (-θ) - 1)) := rfl

/-- Pointwise evaluation of `frankGenerator`. -/
@[simp, grind =]
theorem frankGenerator_apply (θ t : ℝ) :
    frankGenerator θ t = -Real.log ((Real.exp (-θ * t) - 1) / (Real.exp (-θ) - 1)) := rfl

/-- Inverse Laplace-type generator for the Frank copula family:
$\psi_\theta(s) = -\theta^{-1} \log(1 + (e^{-\theta} - 1) e^{-s})$ for $s \ge 0$ and
$\theta \in \mathbb{R} \setminus \{0\}$. -/
def frankLaplaceGen (θ s : ℝ) : ℝ :=
  -θ⁻¹ * Real.log (1 + (Real.exp (-θ) - 1) * Real.exp (-s))

/-- Definitional unfolding of `frankLaplaceGen`. -/
theorem frankLaplaceGen_def (θ s : ℝ) :
    frankLaplaceGen θ s = -θ⁻¹ * Real.log (1 + (Real.exp (-θ) - 1) * Real.exp (-s)) := rfl

/-- Pointwise evaluation of `frankLaplaceGen`. -/
@[simp, grind =]
theorem frankLaplaceGen_apply (θ s : ℝ) :
    frankLaplaceGen θ s = -θ⁻¹ * Real.log (1 + (Real.exp (-θ) - 1) * Real.exp (-s)) := rfl

private lemma exp_neg_sub_one_ne_zero {θ : ℝ} (hθ : θ ≠ 0) :
    Real.exp (-θ) - 1 ≠ 0 := by
  intro h
  have h1 : Real.exp (-θ) = 1 := sub_eq_zero.mp h
  rw [Real.exp_eq_one_iff, neg_eq_zero] at h1
  exact hθ h1

private lemma exp_neg_sub_one_div_neg {θ : ℝ} (hθ : θ ≠ 0) :
    (Real.exp (-θ) - 1) / θ < 0 := by
  rcases hθ.lt_or_gt with hlt | hgt
  · exact div_neg_of_pos_of_neg (sub_pos.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr hlt))) hlt
  · exact div_neg_of_neg_of_pos (sub_neg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hgt))) hgt

private lemma frankArg_pos (θ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 < 1 + (Real.exp (-θ) - 1) * Real.exp (-s) := by
  have hid : 1 + (Real.exp (-θ) - 1) * Real.exp (-s) =
      (1 - Real.exp (-s)) + Real.exp (-θ) * Real.exp (-s) := by ring
  rw [hid]
  have h1 : 0 ≤ 1 - Real.exp (-s) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  have h2 : 0 < Real.exp (-θ) * Real.exp (-s) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  linarith

private lemma frankExpSum_pos (θ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 < Real.exp s + (Real.exp (-θ) - 1) := by
  have hid : Real.exp s + (Real.exp (-θ) - 1) =
      Real.exp s * (1 + (Real.exp (-θ) - 1) * Real.exp (-s)) := by
    rw [mul_add, mul_one, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hid]
  exact mul_pos (Real.exp_pos s) (frankArg_pos θ hs)

private lemma frankRatio_mem_Ioc {θ : ℝ} (hθ : θ ≠ 0) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    (Real.exp (-θ * u) - 1) / (Real.exp (-θ) - 1) ∈ Set.Ioc (0 : ℝ) 1 := by
  rcases hθ.lt_or_gt with hlt | hgt
  · have h1 : 0 < Real.exp (-θ * u) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (neg_pos.mpr hlt) hu.1))
    have h2 : Real.exp (-θ * u) - 1 ≤ Real.exp (-θ) - 1 :=
      sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith [hu.2])) 1
    have hden : 0 < Real.exp (-θ) - 1 := h1.trans_le h2
    exact ⟨div_pos h1 hden, (div_le_one hden).mpr h2⟩
  · have h1 : Real.exp (-θ * u) - 1 < 0 :=
      sub_neg.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hu.1]))
    have h2 : Real.exp (-θ) - 1 ≤ Real.exp (-θ * u) - 1 :=
      sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith [hu.2])) 1
    have hden : Real.exp (-θ) - 1 < 0 := h2.trans_lt h1
    rw [← neg_div_neg_eq]
    exact ⟨div_pos (neg_pos.mpr h1) (neg_pos.mpr hden),
      (div_le_one (neg_pos.mpr hden)).mpr (neg_le_neg h2)⟩

private lemma hasDerivAt_frankLaplaceGen {θ s : ℝ} (hθ : θ ≠ 0) (hs : 0 ≤ s) :
    HasDerivAt (frankLaplaceGen θ)
      (((Real.exp (-θ) - 1) / θ) / (Real.exp s + (Real.exp (-θ) - 1))) s := by
  have harg : HasDerivAt (fun t : ℝ ↦ 1 + (Real.exp (-θ) - 1) * Real.exp (-t))
      (-((Real.exp (-θ) - 1) * Real.exp (-s))) s := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-s) * -1) s :=
      (hasDerivAt_neg s).exp
    have hmul := hexp.const_mul (Real.exp (-θ) - 1)
    exact (hmul.const_add (1 : ℝ)).congr_deriv (by ring)
  have hlog := (harg.log (frankArg_pos θ hs).ne').const_mul (-θ⁻¹)
  rw [show (fun t : ℝ ↦ -θ⁻¹ * Real.log (1 + (Real.exp (-θ) - 1) * Real.exp (-t))) =
      frankLaplaceGen θ from funext (frankLaplaceGen_def θ)] at hlog
  refine hlog.congr_deriv ?_
  have hden1 : (1 + (Real.exp (-θ) - 1) * Real.exp (-s)) ≠ 0 := (frankArg_pos θ hs).ne'
  have hden2 : Real.exp s + (Real.exp (-θ) - 1) ≠ 0 := (frankExpSum_pos θ hs).ne'
  rw [Real.exp_neg s] at hden1 ⊢
  field_simp [hθ, hden1, hden2]

/-- For every nonzero parameter `θ : ℝ` (both `θ > 0` and `θ < 0`), `frankLaplaceGen θ` is a
strict Laplace-type generator on `[0, ∞)`. -/
theorem isStrictLaplaceGenerator_frankLaplaceGen {θ : ℝ} (hθ : θ ≠ 0) :
    IsStrictLaplaceGenerator (frankLaplaceGen θ) := by
  rw [isStrictLaplaceGenerator_iff]
  have hcont : ContinuousOn (frankLaplaceGen θ) (Set.Ici 0) :=
    ContinuousOn.mul continuousOn_const (ContinuousOn.log
      (continuousOn_const.add (continuousOn_const.mul
        (Real.continuous_exp.comp continuous_neg).continuousOn))
      fun s hs ↦ (frankArg_pos θ (Set.mem_Ici.mp hs)).ne')
  refine ⟨?_, ?_, hcont, ?_, ?_⟩
  · rw [frankLaplaceGen_apply, neg_zero, Real.exp_zero, mul_one, add_sub_cancel, Real.log_exp]
    field_simp [hθ]
  · have harg_lim : Tendsto (fun s : ℝ ↦ 1 + (Real.exp (-θ) - 1) * Real.exp (-s)) atTop (𝓝 1) := by
      have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
    have hlog_lim : Tendsto (fun s : ℝ ↦ Real.log (1 + (Real.exp (-θ) - 1) * Real.exp (-s)))
        atTop (𝓝 0) := by
      rw [← Real.log_one]
      exact (Real.continuousAt_log one_ne_zero).tendsto.comp harg_lim
    rw [show frankLaplaceGen θ =
        fun s ↦ -θ⁻¹ * Real.log (1 + (Real.exp (-θ) - 1) * Real.exp (-s)) from
      funext (frankLaplaceGen_def θ)]
    simpa [neg_mul] using (tendsto_const_nhds (x := -θ⁻¹)).mul hlog_lim
  · intro s₁ hs₁ s₂ hs₂ hlt
    have he12 : Real.exp (-s₂) < Real.exp (-s₁) := Real.exp_lt_exp.mpr (neg_lt_neg hlt)
    have hp1 : 0 < 1 + (Real.exp (-θ) - 1) * Real.exp (-s₁) := frankArg_pos θ hs₁
    have hp2 : 0 < 1 + (Real.exp (-θ) - 1) * Real.exp (-s₂) := frankArg_pos θ hs₂
    rcases hθ.lt_or_gt with hneg | hpos
    · have hc : 0 < Real.exp (-θ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr hneg))
      have harg : 1 + (Real.exp (-θ) - 1) * Real.exp (-s₂) <
          1 + (Real.exp (-θ) - 1) * Real.exp (-s₁) := by nlinarith
      simpa [frankLaplaceGen_apply] using
        mul_lt_mul_of_pos_left (Real.log_lt_log hp2 harg) (neg_pos.mpr (inv_lt_zero.mpr hneg))
    · have hc : Real.exp (-θ) - 1 < 0 :=
        sub_neg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos))
      have harg : 1 + (Real.exp (-θ) - 1) * Real.exp (-s₁) <
          1 + (Real.exp (-θ) - 1) * Real.exp (-s₂) := by nlinarith
      simpa [frankLaplaceGen_apply] using
        mul_lt_mul_of_neg_left (Real.log_lt_log hp1 harg) (neg_lt_zero.mpr (inv_pos.mpr hpos))
  · let f' : ℝ → ℝ := fun s ↦ ((Real.exp (-θ) - 1) / θ) / (Real.exp s + (Real.exp (-θ) - 1))
    have hd_on_Ioi : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt (frankLaplaceGen θ) (f' s) s :=
      fun s hs ↦ hasDerivAt_frankLaplaceGen hθ (Set.mem_Ioi.mp hs).le
    have hdiff1 : DifferentiableOn ℝ (frankLaplaceGen θ) (interior (Set.Ici 0)) := by
      rw [interior_Ici]
      exact fun s hs ↦ (hd_on_Ioi s hs).differentiableAt.differentiableWithinAt
    have hd2 : ∀ s ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (deriv (frankLaplaceGen θ))
          (-((Real.exp (-θ) - 1) / θ) * Real.exp s /
            (Real.exp s + (Real.exp (-θ) - 1)) ^ 2) s := by
      intro s hs
      have hden : Real.exp s + (Real.exp (-θ) - 1) ≠ 0 :=
        (frankExpSum_pos θ (Set.mem_Ioi.mp hs).le).ne'
      have hden_deriv : HasDerivAt (fun t : ℝ ↦ Real.exp t + (Real.exp (-θ) - 1)) (Real.exp s) s :=
        (Real.hasDerivAt_exp s).add_const (Real.exp (-θ) - 1)
      have hinv : HasDerivAt f'
          ((Real.exp (-θ) - 1) / θ * (-Real.exp s / (Real.exp s + (Real.exp (-θ) - 1)) ^ 2)) s := by
        have hbase := (hden_deriv.inv hden).const_mul ((Real.exp (-θ) - 1) / θ)
        refine hbase.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
        change (Real.exp (-θ) - 1) / θ * (Real.exp t + (Real.exp (-θ) - 1))⁻¹ =
          ((Real.exp (-θ) - 1) / θ) / (Real.exp t + (Real.exp (-θ) - 1))
        rw [← div_eq_mul_inv]
      have hf'_deriv : HasDerivAt f'
          (-((Real.exp (-θ) - 1) / θ) * Real.exp s /
            (Real.exp s + (Real.exp (-θ) - 1)) ^ 2) s :=
        hinv.congr_deriv (by ring)
      refine hf'_deriv.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact (hd_on_Ioi t ht).deriv
    have hdiff2 : DifferentiableOn ℝ (deriv (frankLaplaceGen θ)) (interior (Set.Ici 0)) := by
      rw [interior_Ici]
      exact fun s hs ↦ (hd2 s hs).differentiableAt.differentiableWithinAt
    refine convexOn_of_deriv2_nonneg (convex_Ici 0) hcont hdiff1 hdiff2 ?_
    intro s hs
    rw [interior_Ici] at hs
    change 0 ≤ deriv (deriv (frankLaplaceGen θ)) s
    rw [(hd2 s hs).deriv]
    exact div_nonneg
      (mul_nonneg (neg_pos.mpr (exp_neg_sub_one_div_neg hθ)).le (Real.exp_pos s).le)
      (sq_nonneg _)

/-- Closed-form inverse of `frankLaplaceGen θ` on `(0, 1]` equals `frankGenerator θ`. -/
@[simp, grind =]
theorem strictLaplaceInv_frankLaplaceGen {θ : ℝ} (hθ : θ ≠ 0) {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    strictLaplaceInv (frankLaplaceGen θ) u = frankGenerator θ u := by
  have hmem := frankRatio_mem_Ioc hθ hu
  have hs_nn : 0 ≤ frankGenerator θ u := by
    rw [frankGenerator_apply, neg_nonneg]
    exact Real.log_nonpos hmem.1.le hmem.2
  have heval : frankLaplaceGen θ (frankGenerator θ u) = u := by
    rw [frankLaplaceGen_apply, frankGenerator_apply, neg_neg, Real.exp_log hmem.1,
      mul_div_cancel₀ _ (exp_neg_sub_one_ne_zero hθ), add_sub_cancel, Real.log_exp]
    field_simp [hθ]
  conv_lhs => rw [← heval]
  exact strictLaplaceInv_apply_self (isStrictLaplaceGenerator_frankLaplaceGen hθ) hs_nn

/-- Left-inverse property `frankGenerator θ (frankLaplaceGen θ s) = s` for all `s ≥ 0` and
`θ ≠ 0`. -/
theorem frankGenerator_frankLaplaceGen {θ : ℝ} (hθ : θ ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    frankGenerator θ (frankLaplaceGen θ s) = s := by
  have harg : 0 < 1 + (Real.exp (-θ) - 1) * Real.exp (-s) := frankArg_pos θ hs
  rw [frankGenerator_apply, frankLaplaceGen_apply]
  have hmul : -θ * (-θ⁻¹ * Real.log (1 + (Real.exp (-θ) - 1) * Real.exp (-s))) =
      Real.log (1 + (Real.exp (-θ) - 1) * Real.exp (-s)) := by field_simp [hθ]
  rw [hmul, Real.exp_log harg, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (exp_neg_sub_one_ne_zero hθ), Real.log_exp, neg_neg]

/-- The **Frank copula** $J_{\mathrm{Frank},\theta}$ for $\theta \in \mathbb{R} \setminus \{0\}$. -/
def frankCopula (θ : ℝ) (hθ : θ ≠ 0) : ProbabilityTheory.Copula :=
  Copula.ofStrictLaplace (frankLaplaceGen θ) (isStrictLaplaceGenerator_frankLaplaceGen hθ)

/-- Definitional unfolding of `frankCopula`. -/
theorem frankCopula_def (θ : ℝ) (hθ : θ ≠ 0) :
    frankCopula θ hθ =
      Copula.ofStrictLaplace (frankLaplaceGen θ) (isStrictLaplaceGenerator_frankLaplaceGen hθ) :=
  rfl

/-- Explicit closed-form evaluation of `frankCopula θ hθ` on $(0, 1] \times (0, 1]$:
$$J_{\mathrm{Frank}}(u, v) =
  -\frac{1}{\theta} \log\left(1 +
    \frac{(e^{-\theta u} - 1)(e^{-\theta v} - 1)}{e^{-\theta} - 1}\right).$$ -/
@[simp, grind =]
theorem frankCopula_apply_of_pos {θ : ℝ} (hθ : θ ≠ 0) {u v : unitInterval}
    (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ)) :
    frankCopula θ hθ u v =
      -θ⁻¹ * Real.log (1 + (Real.exp (-θ * u) - 1) * (Real.exp (-θ * v) - 1) /
        (Real.exp (-θ) - 1)) := by
  have hgen := isStrictLaplaceGenerator_frankLaplaceGen hθ
  have hmu := frankRatio_mem_Ioc hθ ⟨hu, u.2.2⟩
  have hmv := frankRatio_mem_Ioc hθ ⟨hv, v.2.2⟩
  rw [frankCopula_def, Copula.ofStrictLaplace_apply_of_pos hgen hu hv,
    strictLaplaceInv_frankLaplaceGen hθ ⟨hu, u.2.2⟩,
    strictLaplaceInv_frankLaplaceGen hθ ⟨hv, v.2.2⟩,
    frankLaplaceGen_apply, neg_add, Real.exp_add, frankGenerator_apply, frankGenerator_apply,
    neg_neg, neg_neg, Real.exp_log hmu.1, Real.exp_log hmv.1]
  congr 2
  have hne : Real.exp (-θ) - 1 ≠ 0 := exp_neg_sub_one_ne_zero hθ
  field_simp [hne]

/-- Archimedean generator additivity of `frankCopula` on $(0, 1] \times (0, 1]$:
`frankGenerator θ (frankCopula θ hθ u v) = frankGenerator θ u + frankGenerator θ v`. -/
theorem frankGenerator_frankCopula_of_pos {θ : ℝ} (hθ : θ ≠ 0) {u v : unitInterval}
    (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ)) :
    frankGenerator θ (frankCopula θ hθ u v) = frankGenerator θ u + frankGenerator θ v := by
  have hgen := isStrictLaplaceGenerator_frankLaplaceGen hθ
  rw [frankCopula_def, Copula.ofStrictLaplace_apply_of_pos hgen hu hv,
    strictLaplaceInv_frankLaplaceGen hθ ⟨hu, u.2.2⟩,
    strictLaplaceInv_frankLaplaceGen hθ ⟨hv, v.2.2⟩]
  have hsu : 0 ≤ frankGenerator θ u := by
    rw [← strictLaplaceInv_frankLaplaceGen hθ ⟨hu, u.2.2⟩]
    exact strictLaplaceInv_nonneg hgen hu
  have hsv : 0 ≤ frankGenerator θ v := by
    rw [← strictLaplaceInv_frankLaplaceGen hθ ⟨hv, v.2.2⟩]
    exact strictLaplaceInv_nonneg hgen hv
  exact frankGenerator_frankLaplaceGen hθ (add_nonneg hsu hsv)

/-- Every Frank copula is symmetric under coordinate transposition. -/
@[simp]
theorem swap_frankCopula {θ : ℝ} (hθ : θ ≠ 0) :
    (frankCopula θ hθ).swap = frankCopula θ hθ :=
  Copula.swap_ofStrictLaplace _ _

/-- Strict interior positivity of `frankCopula θ hθ` on $(0, 1] \times (0, 1]$. -/
theorem frankCopula_pos {θ : ℝ} (hθ : θ ≠ 0) {u v : unitInterval}
    (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ)) :
    0 < frankCopula θ hθ u v :=
  Copula.ofStrictLaplace_pos (isStrictLaplaceGenerator_frankLaplaceGen hθ) hu hv

end FrankCopula

/-! ### 2. The Ali–Mikhail–Haq (AMH) Copula Family (`θ ∈ [-1, 1]`) -/

section AmhCopula

/-- Ali–Mikhail–Haq (AMH) Archimedean generator
$\Phi_\theta(t) = \log\left(\frac{1 - \theta(1 - t)}{t}\right)$ for $\theta \in [-1, 1]$ and
$t \in (0, 1]$. At the boundary $\theta = 1$, $\Phi_1(t) = 0$ identically on $(0, 1]$. -/
def amhGenerator (θ t : ℝ) : ℝ :=
  Real.log ((1 - θ * (1 - t)) / t)

/-- Definitional unfolding of `amhGenerator`. -/
theorem amhGenerator_def (θ t : ℝ) :
    amhGenerator θ t = Real.log ((1 - θ * (1 - t)) / t) := rfl

/-- Pointwise evaluation of `amhGenerator`. -/
@[simp, grind =]
theorem amhGenerator_apply (θ t : ℝ) :
    amhGenerator θ t = Real.log ((1 - θ * (1 - t)) / t) := rfl

/-- Inverse Laplace-type generator for the AMH copula family:
$\psi_\theta(s) = \frac{1 - \theta}{e^s - \theta}$ for $s \ge 0$ and $\theta \in [-1, 1)$. -/
def amhLaplaceGen (θ s : ℝ) : ℝ :=
  (1 - θ) / (Real.exp s - θ)

/-- Definitional unfolding of `amhLaplaceGen`. -/
theorem amhLaplaceGen_def (θ s : ℝ) :
    amhLaplaceGen θ s = (1 - θ) / (Real.exp s - θ) := rfl

/-- Pointwise evaluation of `amhLaplaceGen`. -/
@[simp, grind =]
theorem amhLaplaceGen_apply (θ s : ℝ) :
    amhLaplaceGen θ s = (1 - θ) / (Real.exp s - θ) := rfl

private lemma amhExpSub_pos {θ s : ℝ} (hθ1 : θ < 1) (hs : 0 ≤ s) :
    0 < Real.exp s - θ := by
  linarith [Real.one_le_exp hs]

private lemma hasDerivAt_amhLaplaceGen {θ s : ℝ} (hθ1 : θ < 1) (hs : 0 ≤ s) :
    HasDerivAt (amhLaplaceGen θ)
      (-(1 - θ) * Real.exp s / (Real.exp s - θ) ^ 2) s := by
  have hden : Real.exp s - θ ≠ 0 := (amhExpSub_pos hθ1 hs).ne'
  have hinv := (((Real.hasDerivAt_exp s).sub_const θ).inv hden).const_mul (1 - θ)
  refine (hinv.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp [amhLaplaceGen_apply, div_eq_mul_inv])).congr_deriv ?_
  ring

/-- For every $\theta \in [-1, 1)$, `amhLaplaceGen θ` is a strict Laplace-type generator on
`[0, ∞)`. -/
theorem isStrictLaplaceGenerator_amhLaplaceGen {θ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ < 1) :
    IsStrictLaplaceGenerator (amhLaplaceGen θ) := by
  rw [isStrictLaplaceGenerator_iff]
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hcont : ContinuousOn (amhLaplaceGen θ) (Set.Ici 0) :=
    continuousOn_const.div (Real.continuous_exp.sub continuous_const).continuousOn
      fun s hs ↦ (amhExpSub_pos hθ1 (Set.mem_Ici.mp hs)).ne'
  refine ⟨?_, ?_, hcont, ?_, ?_⟩
  · rw [amhLaplaceGen_apply, Real.exp_zero, div_self h1θ.ne']
  · have hden_lim : Tendsto (fun s : ℝ ↦ Real.exp s - θ) atTop atTop :=
      tendsto_atTop_add_const_right _ (-θ) Real.tendsto_exp_atTop
    rw [show amhLaplaceGen θ = fun s ↦ (1 - θ) / (Real.exp s - θ) from
      funext (amhLaplaceGen_def θ)]
    exact tendsto_const_nhds.div_atTop hden_lim
  · intro s₁ hs₁ s₂ hs₂ hlt
    have hd1 : 0 < Real.exp s₁ - θ := amhExpSub_pos hθ1 hs₁
    have hd12 : Real.exp s₁ - θ < Real.exp s₂ - θ := sub_lt_sub_right (Real.exp_lt_exp.mpr hlt) θ
    simpa [amhLaplaceGen_apply] using div_lt_div_of_pos_left h1θ hd1 hd12
  · let f' : ℝ → ℝ := fun s ↦ -(1 - θ) * Real.exp s / (Real.exp s - θ) ^ 2
    have hd_on_Ioi : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt (amhLaplaceGen θ) (f' s) s :=
      fun s hs ↦ hasDerivAt_amhLaplaceGen hθ1 (Set.mem_Ioi.mp hs).le
    have hdiff1 : DifferentiableOn ℝ (amhLaplaceGen θ) (interior (Set.Ici 0)) := by
      rw [interior_Ici]
      exact fun s hs ↦ (hd_on_Ioi s hs).differentiableAt.differentiableWithinAt
    have hd2 : ∀ s ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (deriv (amhLaplaceGen θ))
          ((1 - θ) * Real.exp s * (Real.exp s + θ) / (Real.exp s - θ) ^ 3) s := by
      intro s hs
      have hden : Real.exp s - θ ≠ 0 := (amhExpSub_pos hθ1 (Set.mem_Ioi.mp hs).le).ne'
      have hnum_d : HasDerivAt (fun t : ℝ ↦ -(1 - θ) * Real.exp t) (-(1 - θ) * Real.exp s) s :=
        (Real.hasDerivAt_exp s).const_mul (-(1 - θ))
      have hden_d : HasDerivAt (fun t : ℝ ↦ (Real.exp t - θ) ^ 2)
          (2 * (Real.exp s - θ) * Real.exp s) s := by
        convert ((Real.hasDerivAt_exp s).sub_const θ).fun_pow 2 using 1
        ring
      have hf'_deriv : HasDerivAt f'
          ((1 - θ) * Real.exp s * (Real.exp s + θ) / (Real.exp s - θ) ^ 3) s := by
        convert hnum_d.div hden_d (pow_ne_zero 2 hden) using 1
        field_simp [hden]
        ring
      refine hf'_deriv.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact (hd_on_Ioi t ht).deriv
    have hdiff2 : DifferentiableOn ℝ (deriv (amhLaplaceGen θ)) (interior (Set.Ici 0)) := by
      rw [interior_Ici]
      exact fun s hs ↦ (hd2 s hs).differentiableAt.differentiableWithinAt
    refine convexOn_of_deriv2_nonneg (convex_Ici 0) hcont hdiff1 hdiff2 ?_
    intro s hs
    rw [interior_Ici] at hs
    change 0 ≤ deriv (deriv (amhLaplaceGen θ)) s
    rw [(hd2 s hs).deriv]
    have hden_pos : 0 < Real.exp s - θ := amhExpSub_pos hθ1 (Set.mem_Ioi.mp hs).le
    have hsum_nn : 0 ≤ Real.exp s + θ := by linarith [Real.one_le_exp (Set.mem_Ioi.mp hs).le]
    exact div_nonneg (mul_nonneg (mul_nonneg h1θ.le (Real.exp_pos s).le) hsum_nn)
      (pow_nonneg hden_pos.le 3)

/-- Closed-form inverse of `amhLaplaceGen θ` on `(0, 1]` equals `amhGenerator θ` for
`θ ∈ [-1, 1)`. -/
@[simp, grind =]
theorem strictLaplaceInv_amhLaplaceGen {θ : ℝ} (hθ0 : -1 ≤ θ) (hθ1 : θ < 1) {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    strictLaplaceInv (amhLaplaceGen θ) u = amhGenerator θ u := by
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hnum_ge : u ≤ 1 - θ * (1 - u) := by
    have hθu : θ * (1 - u) ≤ 1 - u := mul_le_of_le_one_left h1u hθ1.le
    linarith
  have hratio_ge : 1 ≤ (1 - θ * (1 - u)) / u := (one_le_div hu.1).mpr hnum_ge
  have hs_nn : 0 ≤ amhGenerator θ u := Real.log_nonneg hratio_ge
  have hratio_pos : 0 < (1 - θ * (1 - u)) / u := lt_of_lt_of_le zero_lt_one hratio_ge
  have heval : amhLaplaceGen θ (amhGenerator θ u) = u := by
    rw [amhLaplaceGen_apply, amhGenerator_apply, Real.exp_log hratio_pos]
    have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ1.ne'
    have hu0 : u ≠ 0 := hu.1.ne'
    have hsub : (1 - θ * (1 - u)) / u - θ = (1 - θ) / u := by field_simp [hu0]; ring
    rw [hsub]
    field_simp [hu0, h1θ]
  conv_lhs => rw [← heval]
  exact strictLaplaceInv_apply_self (isStrictLaplaceGenerator_amhLaplaceGen hθ0 hθ1) hs_nn

/-- Nonnegativity of the AMH copula denominator $1 - \theta(1 - u)(1 - v)$ on
$[0, 1]^2$ for all $\theta \in [-1, 1]$. -/
theorem amhDenom_nonneg {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (u v : unitInterval) :
    0 ≤ 1 - θ * (1 - (u : ℝ)) * (1 - v) := by
  have hid : 1 - θ * (1 - (u : ℝ)) * (1 - v) =
      (1 - θ) * (1 - (u : ℝ)) * (1 - v) + (u : ℝ) * (1 - v) + v := by ring
  rw [hid]
  exact add_nonneg
    (add_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) (unitInterval.one_sub_nonneg u))
        (unitInterval.one_sub_nonneg v))
      (mul_nonneg (unitInterval.nonneg u) (unitInterval.one_sub_nonneg v)))
    (unitInterval.nonneg v)

/-- Strict positivity of the AMH copula denominator $1 - \theta(1 - u)(1 - v)$ whenever
$\theta \in [-1, 1]$ and at least one coordinate is positive (`0 < u ∨ 0 < v`). -/
theorem amhDenom_pos_of_pos {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) {u v : unitInterval}
    (huv : 0 < (u : ℝ) ∨ 0 < (v : ℝ)) :
    0 < 1 - θ * (1 - (u : ℝ)) * (1 - v) := by
  have h1 : 0 ≤ (1 - θ) * (1 - (u : ℝ)) * (1 - v) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) (unitInterval.one_sub_nonneg u))
      (unitInterval.one_sub_nonneg v)
  rcases huv with hu | hv
  · have hid : 1 - θ * (1 - (u : ℝ)) * (1 - v) =
        (1 - θ) * (1 - (u : ℝ)) * (1 - v) + (v : ℝ) * (1 - u) + u := by ring
    have h2 : 0 ≤ (v : ℝ) * (1 - u) :=
      mul_nonneg (unitInterval.nonneg v) (unitInterval.one_sub_nonneg u)
    linarith
  · have hid : 1 - θ * (1 - (u : ℝ)) * (1 - v) =
        (1 - θ) * (1 - (u : ℝ)) * (1 - v) + (u : ℝ) * (1 - v) + v := by ring
    have h2 : 0 ≤ (u : ℝ) * (1 - v) :=
      mul_nonneg (unitInterval.nonneg u) (unitInterval.one_sub_nonneg v)
    linarith

private lemma mul_le_one_of_le_one {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  calc a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha1 hb0
    _ = b := one_mul b
    _ ≤ 1 := hb1

private lemma amh_rectVol_of_poly {u₁ u₂ v₁ v₂ d11 d12 d21 d22 q : ℝ}
    (hd11 : 0 < d11) (hd12 : 0 < d12) (hd21 : 0 < d21) (hd22 : 0 < d22)
    (hdu : 0 ≤ u₂ - u₁) (hdv : 0 ≤ v₂ - v₁) (hq : 0 ≤ q)
    (hid : u₂ * v₂ * d11 * d12 * d21 - u₂ * v₁ * d11 * d12 * d22 -
      u₁ * v₂ * d11 * d21 * d22 + u₁ * v₁ * d12 * d21 * d22 = (u₂ - u₁) * (v₂ - v₁) * q) :
    0 ≤ u₂ * v₂ / d22 - u₂ * v₁ / d21 - u₁ * v₂ / d12 + u₁ * v₁ / d11 := by
  have hden : 0 < d11 * d12 * d21 * d22 := mul_pos (mul_pos (mul_pos hd11 hd12) hd21) hd22
  rw [← mul_nonneg_iff_of_pos_right hden]
  have h1 : (u₂ * v₂ / d22) * (d11 * d12 * d21 * d22) = u₂ * v₂ * d11 * d12 * d21 := by
    calc (u₂ * v₂ / d22) * (d11 * d12 * d21 * d22)
        = (u₂ * v₂ / d22) * d22 * (d11 * d12 * d21) := by ring
      _ = u₂ * v₂ * d11 * d12 * d21 := by rw [div_mul_cancel₀ _ hd22.ne']; ring
  have h2 : (u₂ * v₁ / d21) * (d11 * d12 * d21 * d22) = u₂ * v₁ * d11 * d12 * d22 := by
    calc (u₂ * v₁ / d21) * (d11 * d12 * d21 * d22)
        = (u₂ * v₁ / d21) * d21 * (d11 * d12 * d22) := by ring
      _ = u₂ * v₁ * d11 * d12 * d22 := by rw [div_mul_cancel₀ _ hd21.ne']; ring
  have h3 : (u₁ * v₂ / d12) * (d11 * d12 * d21 * d22) = u₁ * v₂ * d11 * d21 * d22 := by
    calc (u₁ * v₂ / d12) * (d11 * d12 * d21 * d22)
        = (u₁ * v₂ / d12) * d12 * (d11 * d21 * d22) := by ring
      _ = u₁ * v₂ * d11 * d21 * d22 := by rw [div_mul_cancel₀ _ hd12.ne']; ring
  have h4 : (u₁ * v₁ / d11) * (d11 * d12 * d21 * d22) = u₁ * v₁ * d12 * d21 * d22 := by
    calc (u₁ * v₁ / d11) * (d11 * d12 * d21 * d22)
        = (u₁ * v₁ / d11) * d11 * (d12 * d21 * d22) := by ring
      _ = u₁ * v₁ * d12 * d21 * d22 := by rw [div_mul_cancel₀ _ hd11.ne']; ring
  rw [add_mul, sub_mul, sub_mul, h1, h2, h3, h4, hid]
  exact mul_nonneg (mul_nonneg hdu hdv) hq

private lemma amh_rectVol_factor_nonneg {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    {u₁ u₂ v₁ v₂ : unitInterval} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (huv1 : 0 < (u₁ : ℝ) ∨ 0 < (v₁ : ℝ)) :
    0 ≤ (u₂ : ℝ) * v₂ / (1 - θ * (1 - u₂) * (1 - v₂)) -
      (u₂ : ℝ) * v₁ / (1 - θ * (1 - u₂) * (1 - v₁)) -
      (u₁ : ℝ) * v₂ / (1 - θ * (1 - u₁) * (1 - v₂)) +
      (u₁ : ℝ) * v₁ / (1 - θ * (1 - u₁) * (1 - v₁)) := by
  have hd11 : 0 < 1 - θ * (1 - (u₁ : ℝ)) * (1 - v₁) := amhDenom_pos_of_pos hθ huv1
  have hd12 : 0 < 1 - θ * (1 - (u₁ : ℝ)) * (1 - v₂) :=
    amhDenom_pos_of_pos hθ (huv1.elim Or.inl fun h ↦ Or.inr (h.trans_le hv))
  have hd21 : 0 < 1 - θ * (1 - (u₂ : ℝ)) * (1 - v₁) :=
    amhDenom_pos_of_pos hθ (huv1.elim (fun h ↦ Or.inl (h.trans_le hu)) Or.inr)
  have hd22 : 0 < 1 - θ * (1 - (u₂ : ℝ)) * (1 - v₂) :=
    amhDenom_pos_of_pos hθ
      (huv1.elim (fun h ↦ Or.inl (h.trans_le hu)) fun h ↦ Or.inr (h.trans_le hv))
  have hdu : 0 ≤ (u₂ : ℝ) - u₁ := sub_nonneg.mpr hu
  have hdv : 0 ≤ (v₂ : ℝ) - v₁ := sub_nonneg.mpr hv
  rcases le_or_gt 0 θ with hθ_nn | hθ_neg
  · let q : ℝ := (1 - θ) ^ 3 + (1 - θ) ^ 2 * θ * ((u₁ : ℝ) + u₂ + v₁ + v₂) +
      (1 - θ) * θ ^ 2 * ((u₁ : ℝ) * u₂ + v₁ * v₂ + u₁ * v₂ + u₂ * v₁ + u₂ * v₂ +
        u₁ * v₁ * (1 - u₂ * v₂)) +
      θ ^ 3 * ((u₁ : ℝ) * u₂ * v₁ * (1 - v₂) + u₁ * u₂ * v₂ * (1 - v₁) +
        u₁ * v₁ * v₂ + u₂ * v₁ * v₂)
    have hq_nn : 0 ≤ q := by
      have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
      have h1uv22 : 0 ≤ 1 - (u₂ : ℝ) * v₂ :=
        sub_nonneg.mpr (mul_le_one_of_le_one (unitInterval.le_one u₂)
          (unitInterval.nonneg v₂) (unitInterval.le_one v₂))
      have hu₁ := unitInterval.nonneg u₁; have hu₂ := unitInterval.nonneg u₂
      have hv₁ := unitInterval.nonneg v₁; have hv₂ := unitInterval.nonneg v₂
      have hb₁ := unitInterval.one_sub_nonneg v₁; have hb₂ := unitInterval.one_sub_nonneg v₂
      dsimp [q]; positivity
    exact amh_rectVol_of_poly hd11 hd12 hd21 hd22 hdu hdv hq_nn (by dsimp [q]; ring)
  · let η : ℝ := -θ
    let q : ℝ :=
      (1 - η) * (1 - η ^ 2 * (1 - (u₁ : ℝ)) * (1 - u₂) * (1 - v₁) * (1 - v₂)) +
      η * ((1 - (u₁ : ℝ)) + (1 - u₂) + (1 - v₁) + (1 - v₂)) +
      η ^ 2 * (1 - (u₁ : ℝ)) * (1 - u₂) * ((1 - v₁) + (1 - v₂)) +
      η ^ 2 * (1 - (v₁ : ℝ)) * (1 - v₂) * ((1 - u₁) + (1 - u₂))
    have hq_nn : 0 ≤ q := by
      have hη0 : 0 ≤ η := by dsimp [η]; linarith
      have hη1 : η ≤ 1 := by dsimp [η]; linarith [hθ.1]
      have ha₁ := unitInterval.one_sub_nonneg u₁; have ha₂ := unitInterval.one_sub_nonneg u₂
      have hb₁ := unitInterval.one_sub_nonneg v₁; have hb₂ := unitInterval.one_sub_nonneg v₂
      have hp4 : η ^ 2 * (1 - (u₁ : ℝ)) * (1 - u₂) * (1 - v₁) * (1 - v₂) ≤ 1 := by
        refine mul_le_one_of_le_one (mul_le_one_of_le_one (mul_le_one_of_le_one
          (mul_le_one_of_le_one (by nlinarith) ha₁ (by linarith [unitInterval.nonneg u₁]))
          ha₂ (by linarith [unitInterval.nonneg u₂]))
          hb₁ (by linarith [unitInterval.nonneg v₁]))
          hb₂ (by linarith [unitInterval.nonneg v₂])
      have h1p4 : 0 ≤ 1 - η ^ 2 * (1 - (u₁ : ℝ)) * (1 - u₂) * (1 - v₁) * (1 - v₂) :=
        sub_nonneg.mpr hp4
      have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
      dsimp [q]; positivity
    exact amh_rectVol_of_poly hd11 hd12 hd21 hd22 hdu hdv hq_nn (by dsimp [q, η]; ring)

/-- The **Ali–Mikhail–Haq (AMH) copula**
$$C_{\mathrm{AMH}}(u, v) = \frac{u v}{1 - \theta(1 - u)(1 - v)}$$
for all $\theta \in [-1, 1]$, directly verified as a `ProbabilityTheory.Copula` including the
boundary $\theta = 1$. -/
def amhCopula (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) : ProbabilityTheory.Copula :=
  Copula.ofIsCopula
    (fun u v ↦ if (u : ℝ) = 0 ∨ (v : ℝ) = 0 then 0 else (u : ℝ) * v / (1 - θ * (1 - u) * (1 - v)))
    (isCopula_iff.mpr ⟨fun u ↦ by simp, fun v ↦ by simp,
      fun u ↦ by by_cases hu : (u : ℝ) = 0 <;> simp [hu],
      fun v ↦ by by_cases hv : (v : ℝ) = 0 <;> simp [hv],
      fun u₁ u₂ v₁ v₂ hu hv ↦ by
        have hfun (a b : unitInterval) :
            (if (a : ℝ) = 0 ∨ (b : ℝ) = 0 then (0 : ℝ)
              else (a : ℝ) * b / (1 - θ * (1 - a) * (1 - b))) =
              (a : ℝ) * b / (1 - θ * (1 - a) * (1 - b)) := by
          split_ifs with h0
          · rcases h0 with h | h <;> simp [h]
          · rfl
        simp_rw [hfun]
        rcases eq_or_lt_of_le (unitInterval.nonneg u₁) with hu₁0 | hu₁_pos
        · rcases eq_or_lt_of_le (unitInterval.nonneg v₁) with hv₁0 | hv₁_pos
          · rw [← hu₁0, ← hv₁0]
            simp only [zero_mul, zero_div, mul_zero, sub_zero, add_zero]
            exact div_nonneg (mul_nonneg (unitInterval.nonneg u₂) (unitInterval.nonneg v₂))
              (amhDenom_nonneg hθ u₂ v₂)
          · exact amh_rectVol_factor_nonneg hθ hu hv (Or.inr hv₁_pos)
        · exact amh_rectVol_factor_nonneg hθ hu hv (Or.inl hu₁_pos)⟩)

/-- Unconditional pointwise evaluation of `amhCopula`:
`amhCopula θ hθ u v = (u : ℝ) * v / (1 - θ * (1 - u) * (1 - v))`. -/
@[simp, grind =]
theorem amhCopula_apply (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (u v : unitInterval) :
    amhCopula θ hθ u v = (u : ℝ) * v / (1 - θ * (1 - u) * (1 - v)) := by
  rw [amhCopula, Copula.ofIsCopula_apply]
  split_ifs with h0
  · rcases h0 with h | h <;> simp [h]
  · rfl

/-- On $\theta \in [-1, 1)$, `amhCopula` coincides with the strict Archimedean copula generated by
`amhLaplaceGen θ`. -/
theorem amhCopula_eq_ofStrictLaplace {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hθ1 : θ < 1) :
    amhCopula θ hθ =
      Copula.ofStrictLaplace (amhLaplaceGen θ)
        (isStrictLaplaceGenerator_amhLaplaceGen hθ.1 hθ1) := by
  ext u v
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · rw [show u = 0 from Subtype.ext hu0.symm]; simp
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
  · rw [show v = 0 from Subtype.ext hv0.symm]; simp
  have hgen := isStrictLaplaceGenerator_amhLaplaceGen hθ.1 hθ1
  have ha_pos : 0 < (1 - θ * (1 - (u : ℝ))) / u :=
    div_pos (hu.trans_le (by nlinarith [unitInterval.one_sub_nonneg u, hθ1])) hu
  have hb_pos : 0 < (1 - θ * (1 - (v : ℝ))) / v :=
    div_pos (hv.trans_le (by nlinarith [unitInterval.one_sub_nonneg v, hθ1])) hv
  rw [amhCopula_apply, Copula.ofStrictLaplace_apply_of_pos hgen hu hv,
    strictLaplaceInv_amhLaplaceGen hθ.1 hθ1 ⟨hu, u.2.2⟩,
    strictLaplaceInv_amhLaplaceGen hθ.1 hθ1 ⟨hv, v.2.2⟩,
    amhLaplaceGen_apply, amhGenerator_apply, amhGenerator_apply,
    Real.exp_add, Real.exp_log ha_pos, Real.exp_log hb_pos]
  have hden : 1 - θ * (1 - (u : ℝ)) * (1 - v) ≠ 0 := (amhDenom_pos_of_pos hθ (Or.inl hu)).ne'
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ1.ne'
  have hu0 : (u : ℝ) ≠ 0 := hu.ne'
  have hv0 : (v : ℝ) ≠ 0 := hv.ne'
  have hden2 :
      ((1 - θ * (1 - (u : ℝ))) / u * ((1 - θ * (1 - v)) / v) - θ) =
        (1 - θ) * (1 - θ * (1 - (u : ℝ)) * (1 - v)) / ((u : ℝ) * v) := by
    field_simp [hu0, hv0]; ring
  rw [hden2]
  field_simp [h1θ, hden, hu0, hv0]

/-- At $\theta = 0$, the AMH copula reduces to the independence copula `Copula.indep`. -/
@[simp]
theorem amhCopula_zero (h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) :
    amhCopula 0 h0 = Copula.indep := by
  ext u v; simp [amhCopula_apply]

/-- Every AMH copula is symmetric under coordinate transposition. -/
@[simp]
theorem swap_amhCopula (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (amhCopula θ hθ).swap = amhCopula θ hθ := by
  ext u v
  simp only [Copula.swap_apply, amhCopula_apply]
  ring

/-- Strict concordance parameter monotonicity of the AMH copula family on $[-1, 1]$:
if $-1 \le \theta_1 < \theta_2 \le 1$, then `amhCopula θ₁ < amhCopula θ₂`. -/
theorem amhCopula_strictMono {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Set.Icc (-1 : ℝ) 1)
    (hθ₂ : θ₂ ∈ Set.Icc (-1 : ℝ) 1) (hlt : θ₁ < θ₂) :
    amhCopula θ₁ hθ₁ < amhCopula θ₂ hθ₂ := by
  refine lt_of_le_of_ne (Copula.le_def.mpr fun u v ↦ ?_) fun heq ↦ ?_
  · rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
    · rw [show u = 0 from Subtype.ext hu0.symm]; simp
    rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
    · rw [show v = 0 from Subtype.ext hv0.symm]; simp
    rw [amhCopula_apply, amhCopula_apply]
    have hd2 : 0 < 1 - θ₂ * (1 - (u : ℝ)) * (1 - v) := amhDenom_pos_of_pos hθ₂ (Or.inl hu)
    have h1uv : 0 ≤ (1 - (u : ℝ)) * (1 - v) :=
      mul_nonneg (unitInterval.one_sub_nonneg u) (unitInterval.one_sub_nonneg v)
    exact div_le_div_of_nonneg_left (mul_nonneg hu.le hv.le) hd2 (by nlinarith)
  · let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hval := congrArg (fun C : Copula ↦ C half half) heq
    rw [amhCopula_apply, amhCopula_apply] at hval
    have hhalf : (half : ℝ) = 1 / 2 := rfl
    have h4 : ∀ t : ℝ, 1 - t * (1 - (1 / 2 : ℝ)) * (1 - 1 / 2) = 1 - t / 4 := fun t ↦ by ring
    rw [hhalf, h4, h4] at hval
    have hd2 : 0 < 1 - θ₂ / 4 := by linarith [hθ₂.2]
    have hlt_val : (1 / 2 * (1 / 2) : ℝ) / (1 - θ₁ / 4) < (1 / 2 * (1 / 2)) / (1 - θ₂ / 4) := by
      gcongr
    exact hlt_val.ne hval

/-- Generator degeneracy at $\theta = 1$: `amhGenerator 1 t = 0` identically on `(0, 1]`. -/
theorem amhGenerator_one_eq_zero : ∀ t ∈ Set.Ioc (0 : ℝ) 1, amhGenerator 1 t = 0 := by
  intro t ht
  rw [amhGenerator_apply, show 1 - (1 : ℝ) * (1 - t) = t by ring, div_self ht.1.ne', Real.log_one]

/-- Inverse Laplace generator degeneracy at $\theta = 1$: `amhLaplaceGen 1 s = 0` for all `s`. -/
theorem amhLaplaceGen_one_eq_zero (s : ℝ) : amhLaplaceGen 1 s = 0 := by
  simp [amhLaplaceGen_apply]

/-- Boundary witness: `amhLaplaceGen 1` is not a strict Laplace-type generator (since
`amhLaplaceGen 1 0 = 0 ≠ 1`). -/
theorem not_isStrictLaplaceGenerator_amhLaplaceGen_one :
    ¬ IsStrictLaplaceGenerator (amhLaplaceGen 1) := fun h ↦ by
  have h0 := h.map_zero
  rw [amhLaplaceGen_one_eq_zero] at h0
  exact zero_ne_one h0

/-- Pointwise convergence of the AMH copula to its $\theta = 1$ boundary member as
$\theta \to 1^-$. -/
theorem tendsto_amhCopula_nhdsLT_one (h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) (u v : unitInterval) :
    Tendsto (fun θ : Set.Icc (-1 : ℝ) 1 ↦ amhCopula θ.1 θ.2 u v)
      (Filter.comap Subtype.val (𝓝[<] 1)) (𝓝 (amhCopula 1 h1 u v)) := by
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · rw [show u = 0 from Subtype.ext hu0.symm]
    simpa [amhCopula_apply] using tendsto_const_nhds
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
  · rw [show v = 0 from Subtype.ext hv0.symm]
    simpa [amhCopula_apply] using tendsto_const_nhds
  have hden : 1 - (1 : ℝ) * (1 - u) * (1 - v) ≠ 0 :=
    (amhDenom_pos_of_pos h1 (Or.inl hu)).ne'
  have hcont : ContinuousAt (fun t : ℝ ↦ (u : ℝ) * v / (1 - t * (1 - u) * (1 - v))) 1 :=
    continuousAt_const.div
      (continuousAt_const.sub ((continuousAt_id.mul continuousAt_const).mul continuousAt_const))
      hden
  have htend : Tendsto (fun t : ℝ ↦ (u : ℝ) * v / (1 - t * (1 - u) * (1 - v)))
      (𝓝[<] 1) (𝓝 (amhCopula 1 h1 u v)) := by
    rw [amhCopula_apply]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine (htend.comp tendsto_comap).congr fun θ ↦ ?_
  exact (amhCopula_apply θ.1 θ.2 u v).symm

end AmhCopula

/-! ### 3. Sklar Quantile Simulation for Dependent Censoring -/

section SklarSimulation

/-- Generalized inverse $F^{*,\leftarrow}(w)$ of the improper susceptible distribution $F^* = p F$
taking values in `WithTop ℝ` (`⊤` when $w \ge p$, representing an immune/cured individual). -/
def improperQuantile (μF : Measure ℝ) (p w : ℝ) : WithTop ℝ :=
  if w < p then (μF.quantile (w / p) : WithTop ℝ) else ⊤

/-- Definitional unfolding of `improperQuantile`. -/
theorem improperQuantile_def (μF : Measure ℝ) (p w : ℝ) :
    improperQuantile μF p w = if w < p then (μF.quantile (w / p) : WithTop ℝ) else ⊤ := rfl

/-- Evaluation of `improperQuantile` when `w < p`. -/
@[simp]
theorem improperQuantile_of_lt (μF : Measure ℝ) {p w : ℝ} (hw : w < p) :
    improperQuantile μF p w = (μF.quantile (w / p) : WithTop ℝ) := by
  rw [improperQuantile_def, ite_eq_left hw]

/-- Evaluation of `improperQuantile` when `p ≤ w` (immune/cured branch). -/
@[simp]
theorem improperQuantile_of_le (μF : Measure ℝ) {p w : ℝ} (hw : p ≤ w) :
    improperQuantile μF p w = ⊤ := by
  rw [improperQuantile_def, ite_eq_right (not_lt.mpr hw)]

/-- Measurability of `improperQuantile μF p`. -/
@[fun_prop]
theorem measurable_improperQuantile (μF : Measure ℝ) (p : ℝ) :
    Measurable (improperQuantile μF p) := by
  have heq : improperQuantile μF p =
      fun w ↦ if w ∈ Set.Iio p then (μF.quantile (w / p) : WithTop ℝ) else ⊤ := rfl
  rw [heq]
  exact Measurable.ite measurableSet_Iio
    ((μF.measurable_quantile.comp (measurable_id.div_const p)).withTop_coe) measurable_const

/-- Galois equivalence for `improperQuantile`: for $0 < p \le 1$, $0 < w < 1$ with $w \ne p$, and
$x \in \mathbb{R}$, $F^{*,\leftarrow}(w) \le x \iff w \le F^*(x)$. -/
theorem improperQuantile_le_coe_iff (μF : Measure ℝ) {p w : ℝ}
    (hp0 : 0 < p) (_hp1 : p ≤ 1) (hw0 : 0 < w) (_hw1 : w < 1) (hwp : w ≠ p) (x : ℝ) :
    improperQuantile μF p w ≤ (x : WithTop ℝ) ↔ w ≤ improperCdf μF p x := by
  rcases lt_or_gt_of_ne hwp with hlt | hgt
  · rw [improperQuantile_of_lt μF hlt, WithTop.coe_le_coe,
      μF.quantile_le_iff (div_pos hw0 hp0) ((div_lt_one hp0).mpr hlt),
      div_le_iff₀ hp0, improperCdf_def, mul_comm]
  · rw [improperQuantile_of_le μF hgt.le, top_le_iff]
    refine iff_of_false WithTop.coe_ne_top (not_le.mpr ?_)
    rw [improperCdf_def]
    exact (mul_le_of_le_one_right hp0.le (cdf_le_one μF x)).trans_lt hgt

/-- Simulated observed `(T_i, C_i)` pair generated from a copula-uniform vector
`w = (w₁, w₂) ∈ [0, 1]²` via `(F^{*,\leftarrow}(w₁), G^\leftarrow(w₂))`. -/
def simObsPair (μF μG : Measure ℝ) (p : ℝ) (w : ℝ × ℝ) : ℝ × Bool :=
  (obsTime (improperQuantile μF p w.1) (μG.quantile w.2),
    obsUncensored (improperQuantile μF p w.1) (μG.quantile w.2))

/-- Definitional unfolding of `simObsPair`. -/
theorem simObsPair_def (μF μG : Measure ℝ) (p : ℝ) (w : ℝ × ℝ) :
    simObsPair μF μG p w =
      (obsTime (improperQuantile μF p w.1) (μG.quantile w.2),
        obsUncensored (improperQuantile μF p w.1) (μG.quantile w.2)) := rfl

private theorem measurable_obsTime_pair :
    Measurable fun z : WithTop ℝ × ℝ ↦ obsTime z.1 z.2 := by
  have heq : (fun z : WithTop ℝ × ℝ ↦ obsTime z.1 z.2) =
      fun z ↦ if z.1 = ⊤ then z.2 else min (z.1.untopD 0) z.2 := by
    ext ⟨t, u⟩
    cases t with
    | top => simp [obsTime_top]
    | coe s => simp [obsTime_coe]
  rw [heq]
  exact Measurable.ite (measurable_fst (measurableSet_singleton ⊤))
    measurable_snd ((measurable_fst.untopD 0).min measurable_snd)

private theorem measurable_obsUncensored_pair :
    Measurable fun z : WithTop ℝ × ℝ ↦ obsUncensored z.1 z.2 := by
  refine measurable_to_countable' fun b ↦ ?_
  cases b
  · have hpre : (fun z : WithTop ℝ × ℝ ↦ obsUncensored z.1 z.2) ⁻¹' {false} =
        {z : WithTop ℝ × ℝ | z.1 = ⊤} ∪
          ({z : WithTop ℝ × ℝ | z.1 ≠ ⊤} ∩ {z : WithTop ℝ × ℝ | z.2 < z.1.untopD 0}) := by
      ext ⟨t, u⟩
      cases t with
      | top => simp [obsUncensored_top]
      | coe s => simp [obsUncensored_coe, not_le]
    rw [hpre]
    exact (measurable_fst (measurableSet_singleton ⊤)).union
      ((measurable_fst (measurableSet_singleton ⊤).compl).inter
        (measurableSet_lt measurable_snd (measurable_fst.untopD 0)))
  · have hpre : (fun z : WithTop ℝ × ℝ ↦ obsUncensored z.1 z.2) ⁻¹' {true} =
        {z : WithTop ℝ × ℝ | z.1 ≠ ⊤} ∩ {z : WithTop ℝ × ℝ | z.1.untopD 0 ≤ z.2} := by
      ext ⟨t, u⟩
      cases t with
      | top => simp [obsUncensored_top]
      | coe s => simp [obsUncensored_coe]
    rw [hpre]
    exact (measurable_fst (measurableSet_singleton ⊤).compl).inter
      (measurableSet_le (measurable_fst.untopD 0) measurable_snd)

/-- Measurability of `simObsPair μF μG p`. -/
@[fun_prop]
theorem measurable_simObsPair (μF μG : Measure ℝ) (p : ℝ) :
    Measurable (simObsPair μF μG p) := by
  have hpair : Measurable fun w : ℝ × ℝ ↦ (improperQuantile μF p w.1, μG.quantile w.2) :=
    ((measurable_improperQuantile μF p).comp measurable_fst).prodMk
      (μG.measurable_quantile.comp measurable_snd)
  exact (measurable_obsTime_pair.prodMk measurable_obsUncensored_pair).comp hpair

/-- Dependent-censoring observed pair law on `ℝ × Bool` induced by pushing a copula-realizing
measure `πW` on `[0, 1]²` forward along `simObsPair μF μG p`. -/
def depObsPairMeasure (μF μG : Measure ℝ) (p : ℝ) (πW : Measure (ℝ × ℝ)) :
    Measure (ℝ × Bool) :=
  πW.map (simObsPair μF μG p)

/-- Definitional unfolding of `depObsPairMeasure`. -/
theorem depObsPairMeasure_def (μF μG : Measure ℝ) (p : ℝ) (πW : Measure (ℝ × ℝ)) :
    depObsPairMeasure μF μG p πW = πW.map (simObsPair μF μG p) := rfl

private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    uniformMeasure (0 : ℝ) 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm

private lemma ae_mem_Ioo_of_hasLaw_uniform {πW : Measure (ℝ × ℝ)}
    (hW1 : HasLaw Prod.fst (uniformMeasure 0 1) πW)
    (hW2 : HasLaw Prod.snd (uniformMeasure 0 1) πW) :
    ∀ᵐ w ∂πW, w.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ w.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ w ∂πW, w.1 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine (hW1.ae_iff measurableSet_Ioo.mem).mpr ?_
    rw [uniformMeasure_zero_one_eq_restrict_Ioo]
    exact ae_restrict_mem measurableSet_Ioo
  have h2 : ∀ᵐ w ∂πW, w.2 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine (hW2.ae_iff measurableSet_Ioo.mem).mpr ?_
    rw [uniformMeasure_zero_one_eq_restrict_Ioo]
    exact ae_restrict_mem measurableSet_Ioo
  exact h1.and h2

private lemma ae_fst_ne_of_hasLaw_uniform {πW : Measure (ℝ × ℝ)}
    (hW1 : HasLaw Prod.fst (uniformMeasure 0 1) πW) (p : ℝ) :
    ∀ᵐ w ∂πW, w.1 ≠ p := by
  have hnull : (uniformMeasure (0 : ℝ) 1) {p} = 0 := by
    rw [uniformMeasure_zero_one_eq_restrict_Ioo, Measure.restrict_apply (measurableSet_singleton p)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have hpre : πW (Prod.fst ⁻¹' {p}) = 0 := by
    rw [← Measure.map_apply measurable_fst (measurableSet_singleton p), hW1.map_eq, hnull]
  exact ae_iff.mpr (by simpa [Set.preimage, Set.mem_singleton_iff] using hpre)

/-- **Sklar quantile simulation theorem**: for any bivariate copula `C` realized on `[0, 1]²` by
a probability measure `πW` with `U[0, 1]` marginals and joint CDF `C.cdf`, pushing `πW` forward
along `(μF.quantile, μG.quantile)` produces a probability coupling of `μF` and `μG` whose joint
CDF is `C (cdfUnit μF x) (cdfUnit μG y)`. -/
theorem sklar_quantile_simulation_cdf (C : Copula) (πW : Measure (ℝ × ℝ))
    [IsProbabilityMeasure πW]
    (hW1 : HasLaw Prod.fst (uniformMeasure 0 1) πW)
    (hW2 : HasLaw Prod.snd (uniformMeasure 0 1) πW)
    (hC : ∀ w₁ w₂ : ℝ, jointCdf πW w₁ w₂ = C.cdf w₁ w₂)
    (μF μG : Measure ℝ) [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] :
    let π := πW.map (Prod.map μF.quantile μG.quantile)
    IsProbabilityMeasure π ∧ π.fst = μF ∧ π.snd = μG ∧
      ∀ x y : ℝ, jointCdf π x y = C (cdfUnit μF x) (cdfUnit μG y) := by
  intro π
  have hmap_meas : Measurable (Prod.map μF.quantile μG.quantile) :=
    μF.measurable_quantile.prodMap μG.measurable_quantile
  have hprob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hmap_meas.aemeasurable).mpr inferInstance
  have hfst : π.fst = μF := by
    rw [Measure.fst, Measure.map_map measurable_fst hmap_meas]
    change πW.map (μF.quantile ∘ Prod.fst) = μF
    rw [← Measure.map_map μF.measurable_quantile measurable_fst, hW1.map_eq,
      uniformMeasure_zero_one_eq_restrict_Ioo, μF.map_quantile_volume_Ioo]
  have hsnd : π.snd = μG := by
    rw [Measure.snd, Measure.map_map measurable_snd hmap_meas]
    change πW.map (μG.quantile ∘ Prod.snd) = μG
    rw [← Measure.map_map μG.measurable_quantile measurable_snd, hW2.map_eq,
      uniformMeasure_zero_one_eq_restrict_Ioo, μG.map_quantile_volume_Ioo]
  refine ⟨hprob, hfst, hsnd, fun x y ↦ ?_⟩
  rw [jointCdf_def, map_measureReal_apply hmap_meas (measurableSet_Iic.prod measurableSet_Iic)]
  have hae : (Prod.map μF.quantile μG.quantile ⁻¹' (Set.Iic x ×ˢ Set.Iic y) : Set (ℝ × ℝ)) =ᵐ[πW]
      Set.Iic (cdf μF x) ×ˢ Set.Iic (cdf μG y) := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hW1 hW2] with w ⟨hw1, hw2⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Prod.map_fst, Prod.map_snd]
    rw [μF.quantile_le_iff hw1.1 hw1.2, μG.quantile_le_iff hw2.1 hw2.2]
  rw [measureReal_congr hae, ← jointCdf_def, hC, Copula.cdf_def, projIcc_cdf, projIcc_cdf]

/-- Joint CDF of the improper-susceptible quantile simulation
`(improperQuantile μF p w.1, μG.quantile w.2)` under any copula-realizing measure `πW`:
`P(T^* ≤ x, U ≤ y) = C(p F(x), G(y))` for all $x, y \in \mathbb{R}$ and $p \in (0, 1]$. -/
theorem sklar_improperQuantile_simulation_cdf (C : Copula) (πW : Measure (ℝ × ℝ))
    (hW1 : HasLaw Prod.fst (uniformMeasure 0 1) πW)
    (hW2 : HasLaw Prod.snd (uniformMeasure 0 1) πW)
    (hC : ∀ w₁ w₂ : ℝ, jointCdf πW w₁ w₂ = C.cdf w₁ w₂)
    (μF μG : Measure ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (x y : ℝ) :
    πW.real {w : ℝ × ℝ | improperQuantile μF p w.1 ≤ (x : WithTop ℝ) ∧ μG.quantile w.2 ≤ y} =
      C ⟨improperCdf μF p x, improperCdf_nonneg hp0.le x, improperCdf_le hp1 x⟩ (cdfUnit μG y) := by
  have hae : ({w : ℝ × ℝ | improperQuantile μF p w.1 ≤ (x : WithTop ℝ) ∧ μG.quantile w.2 ≤ y})
      =ᵐ[πW] Set.Iic (improperCdf μF p x) ×ˢ Set.Iic (cdf μG y) := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hW1 hW2,
      ae_fst_ne_of_hasLaw_uniform hW1 p] with w ⟨hw1, hw2⟩ hwp
    simp only [Set.mem_prod, Set.mem_Iic]
    rw [improperQuantile_le_coe_iff μF hp0 hp1 hw1.1 hw1.2 hwp x,
      μG.quantile_le_iff hw2.1 hw2.2]
  rw [measureReal_congr hae, ← jointCdf_def, hC, Copula.cdf_def, projIcc_cdf,
    Set.projIcc_of_mem zero_le_one ⟨improperCdf_nonneg hp0.le x, improperCdf_le hp1 x⟩]

/-- Observed-time survival function under dependent censoring with copula `C`:
`P(T_i > t) = C.survival (1 - F^*(t), 1 - G(t))`. -/
theorem sklar_obsTime_survival_eq (C : Copula) (πW : Measure (ℝ × ℝ))
    [IsProbabilityMeasure πW]
    (hW1 : HasLaw Prod.fst (uniformMeasure 0 1) πW)
    (hW2 : HasLaw Prod.snd (uniformMeasure 0 1) πW)
    (hC : ∀ w₁ w₂ : ℝ, jointCdf πW w₁ w₂ = C.cdf w₁ w₂)
    (μF μG : Measure ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (t : ℝ) :
    (depObsPairMeasure μF μG p πW).real {z : ℝ × Bool | t < z.1} =
      C.survival ⟨improperSurvival μF p t, improperSurvival_nonneg hp1 t,
          improperSurvival_le_one hp0.le t⟩
        ⟨survivalFun μG t, survivalFun_nonneg μG t, survivalFun_le_one μG t⟩ := by
  have hset_meas : MeasurableSet {z : ℝ × Bool | t < z.1} :=
    measurableSet_lt measurable_const measurable_fst
  rw [depObsPairMeasure_def, map_measureReal_apply (measurable_simObsPair μF μG p) hset_meas]
  have hae : (simObsPair μF μG p ⁻¹' {z : ℝ × Bool | t < z.1} : Set (ℝ × ℝ)) =ᵐ[πW]
      Set.Ioi (improperCdf μF p t) ×ˢ Set.Ioi (cdf μG t) := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hW1 hW2,
      ae_fst_ne_of_hasLaw_uniform hW1 p] with w ⟨hw1, hw2⟩ hwp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioi, simObsPair_def]
    have hlt1 : ¬ improperQuantile μF p w.1 ≤ (t : WithTop ℝ) ↔ improperCdf μF p t < w.1 := by
      rw [improperQuantile_le_coe_iff μF hp0 hp1 hw1.1 hw1.2 hwp t, not_le]
    have hlt2 : t < μG.quantile w.2 ↔ cdf μG t < w.2 := μG.lt_quantile_iff hw2.1 hw2.2
    rcases lt_or_gt_of_ne hwp with hwp_lt | hwp_gt
    · rw [improperQuantile_of_lt μF hwp_lt, WithTop.coe_le_coe] at hlt1
      rw [improperQuantile_of_lt μF hwp_lt, obsTime_coe, lt_min_iff, ← hlt1, ← hlt2, not_le]
    · rw [improperQuantile_of_le μF hwp_gt.le] at hlt1
      rw [improperQuantile_of_le μF hwp_gt.le, obsTime_top, ← hlt2]
      have htop : ¬ (⊤ : WithTop ℝ) ≤ (t : WithTop ℝ) := by simp
      exact ⟨fun ht2 ↦ ⟨hlt1.mp htop, ht2⟩, fun ⟨_, ht2⟩ ↦ ht2⟩
  rw [measureReal_congr hae, ← jointSurvival_def, jointSurvival_eq πW,
    Measure.fst, Measure.snd, hW1.map_eq, hW2.map_eq, hC, Copula.cdf_def,
    Set.projIcc_of_mem zero_le_one ⟨improperCdf_nonneg hp0.le t, improperCdf_le hp1 t⟩,
    projIcc_cdf, Copula.survival_apply]
  have hs1 : unitInterval.symm
      ⟨improperSurvival μF p t, improperSurvival_nonneg hp1 t, improperSurvival_le_one hp0.le t⟩ =
      ⟨improperCdf μF p t, improperCdf_nonneg hp0.le t, improperCdf_le hp1 t⟩ := by
    ext; simp [unitInterval.coe_symm_eq, improperSurvival_def]
  have hs2 : unitInterval.symm
      ⟨survivalFun μG t, survivalFun_nonneg μG t, survivalFun_le_one μG t⟩ = cdfUnit μG t := by
    ext; simp [unitInterval.coe_symm_eq, survivalFun_def]
  rw [hs1, hs2]
  have hcdf_F : cdf (uniformMeasure 0 1) (improperCdf μF p t) = improperCdf μF p t := by
    rw [cdf_uniformMeasure zero_lt_one]
    have h0 := improperCdf_nonneg (μF := μF) hp0.le t
    have h1 := improperCdf_le (μF := μF) hp1 t
    split_ifs <;> linarith
  have hcdf_G : cdf (uniformMeasure 0 1) (cdf μG t) = cdf μG t := by
    rw [cdf_uniformMeasure zero_lt_one]
    have h0 := cdf_nonneg μG t
    have h1 := cdf_le_one μG t
    split_ifs <;> linarith
  rw [hcdf_F, hcdf_G]
  simp only [improperSurvival_def, survivalFun_def]
  ring

private lemma map_div_restrict_Ioo {p : ℝ} (hp0 : 0 < p) :
    (volume.restrict (Set.Ioo (0 : ℝ) p)).map (fun w : ℝ ↦ w / p) =
      ENNReal.ofReal p • volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  have hmeas : Measurable (fun w : ℝ ↦ w / p) := measurable_id.div_const p
  have hvol : volume.map (fun w : ℝ ↦ w / p) = ENNReal.ofReal p • volume := by
    have hfun : (fun w : ℝ ↦ w / p) = fun w ↦ p⁻¹ * w + 0 := funext fun w ↦ by ring
    rw [hfun, TauCeti.map_volume_mul_add (inv_ne_zero hp0.ne') 0, inv_inv, abs_of_pos hp0]
  have hpre : ∀ s : Set ℝ,
      (fun w : ℝ ↦ w / p) ⁻¹' s ∩ Set.Ioo (0 : ℝ) p =
        (fun w : ℝ ↦ w / p) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) 1) := by
    intro s; ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, and_congr_right_iff]
    intro _; rw [div_pos_iff_of_pos_right hp0, div_lt_one hp0]
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hs.preimage hmeas), hpre s,
    ← Measure.map_apply hmeas (hs.inter measurableSet_Ioo), hvol, _root_.smul_apply, smul_eq_mul,
    _root_.smul_apply, smul_eq_mul, Measure.restrict_apply hs]

/-- Under `uniformMeasure 0 1`, `improperQuantile μF p` has the exact latent lifetime distribution
`((μF.prod (bernoulliBool p)).map (fun sb ↦ latentLifetime sb.1 sb.2))` on `WithTop ℝ`. -/
theorem map_uniformMeasure_improperQuantile (μF : Measure ℝ) [IsProbabilityMeasure μF]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (uniformMeasure 0 1).map (improperQuantile μF p) =
      (μF.prod (bernoulliBool p)).map (fun sb : ℝ × Bool ↦ latentLifetime sb.1 sb.2) := by
  have hlat_meas : Measurable (fun sb : ℝ × Bool ↦ latentLifetime sb.1 sb.2) := by
    have heq : (fun sb : ℝ × Bool ↦ latentLifetime sb.1 sb.2) =
        fun sb ↦ if sb.2 = true then (sb.1 : WithTop ℝ) else ⊤ := by
      ext ⟨s, b⟩; rw [latentLifetime_def]
    rw [heq]
    exact Measurable.ite (measurable_snd (measurableSet_singleton true))
      measurable_fst.withTop_coe measurable_const
  have hrhs : (μF.prod (bernoulliBool p)).map (fun sb : ℝ × Bool ↦ latentLifetime sb.1 sb.2) =
      ENNReal.ofReal p • μF.map (fun s : ℝ ↦ (s : WithTop ℝ)) +
        ENNReal.ofReal (1 - p) • Measure.dirac (⊤ : WithTop ℝ) := by
    let _ := isProbabilityMeasure_bernoulliBool hp0 hp1
    ext A hA
    rw [Measure.map_apply hlat_meas hA, Measure.prod_apply_symm (hA.preimage hlat_meas)]
    have hsec_true :
        μF ((fun s : ℝ ↦ (s, true)) ⁻¹'
          ((fun sb : ℝ × Bool ↦ latentLifetime sb.1 sb.2) ⁻¹' A)) =
          (μF.map (fun s : ℝ ↦ (s : WithTop ℝ))) A := by
      rw [Measure.map_apply WithTop.measurable_coe hA]
      rfl
    have hsec_false :
        μF ((fun s : ℝ ↦ (s, false)) ⁻¹'
          ((fun sb : ℝ × Bool ↦ latentLifetime sb.1 sb.2) ⁻¹' A)) =
          (Measure.dirac (⊤ : WithTop ℝ)) A := by
      by_cases htop : (⊤ : WithTop ℝ) ∈ A
      · have huniv : (fun s : ℝ ↦ (s, false)) ⁻¹'
            ((fun sb : ℝ × Bool ↦ latentLifetime sb.1 sb.2) ⁻¹' A) = Set.univ := by
          ext s; simp [latentLifetime_def, htop]
        rw [huniv, measure_univ, Measure.dirac_apply' _ hA, Set.indicator_of_mem htop, Pi.one_apply]
      · have hemp : (fun s : ℝ ↦ (s, false)) ⁻¹'
            ((fun sb : ℝ × Bool ↦ latentLifetime sb.1 sb.2) ⁻¹' A) = ∅ := by
          ext s; simp [latentLifetime_def, htop]
        rw [hemp, measure_empty, Measure.dirac_apply' _ hA, Set.indicator_of_notMem htop]
    rw [lintegral_fintype, Fintype.sum_bool, hsec_true, hsec_false,
      mul_comm _ (bernoulliBool p {true}), mul_comm _ (bernoulliBool p {false}),
      bernoulliBool_singleton_true p, bernoulliBool_singleton_false p]
    rfl
  rw [hrhs, uniformMeasure_zero_one_eq_restrict_Ioo]
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · have hae : improperQuantile μF 0 =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ ⊤ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      exact improperQuantile_of_le μF hw.1.le
    rw [Measure.map_congr hae, Measure.map_const, Measure.restrict_apply_univ,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_zero, zero_smul, zero_add,
      ENNReal.ofReal_one, one_smul]
  · ext A hA
    have hm := measurable_improperQuantile μF p
    rw [Measure.map_apply hm hA,
      ← Measure.restrict_add_restrict_compl (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
        (measurableSet_Iio (a := p))]
    have hsplit1 : (volume.restrict (Set.Ioo (0 : ℝ) 1)).restrict (Set.Iio p) =
        volume.restrict (Set.Ioo (0 : ℝ) p) := by
      rw [Measure.restrict_restrict measurableSet_Iio]
      congr 1; ext w
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_le hp1⟩⟩
    have hsplit2 : (volume.restrict (Set.Ioo (0 : ℝ) 1)).restrict (Set.Iio p)ᶜ =
        volume.restrict (Set.Ico p 1) := by
      rw [Measure.restrict_restrict measurableSet_Iio.compl]
      congr 1; ext w
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Iio, not_lt, Set.mem_Ioo,
        Set.mem_Ico]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hp_pos.trans_le h1, h2⟩⟩
    rw [_root_.add_apply, hsplit1, hsplit2]
    have hpart1 : (volume.restrict (Set.Ioo (0 : ℝ) p)) (improperQuantile μF p ⁻¹' A) =
        ENNReal.ofReal p * (μF.map (fun s : ℝ ↦ (s : WithTop ℝ))) A := by
      have hm_div : Measurable (fun w : ℝ ↦ w / p) := measurable_id.div_const p
      have hm1 : Measurable (fun w : ℝ ↦ (μF.quantile (w / p) : WithTop ℝ)) :=
        (μF.measurable_quantile.comp hm_div).withTop_coe
      have hae1 : (volume.restrict (Set.Ioo (0 : ℝ) p)) (improperQuantile μF p ⁻¹' A) =
          ((volume.restrict (Set.Ioo (0 : ℝ) p)).map
            (fun w : ℝ ↦ (μF.quantile (w / p) : WithTop ℝ))) A := by
        rw [Measure.map_apply hm1 hA]
        refine measure_congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        change (improperQuantile μF p w ∈ A) ↔ ((μF.quantile (w / p) : WithTop ℝ) ∈ A)
        rw [improperQuantile_of_lt μF hw.2]
      rw [hae1,
        show (fun w : ℝ ↦ (μF.quantile (w / p) : WithTop ℝ)) =
            (fun s : ℝ ↦ (s : WithTop ℝ)) ∘ μF.quantile ∘ (fun w : ℝ ↦ w / p) from rfl,
        ← Measure.map_map WithTop.measurable_coe (μF.measurable_quantile.comp hm_div),
        ← Measure.map_map μF.measurable_quantile hm_div,
        map_div_restrict_Ioo hp_pos,
        Measure.map_smul _ μF.measurable_quantile.aemeasurable,
        Measure.map_smul _ WithTop.measurable_coe.aemeasurable,
        μF.map_quantile_volume_Ioo]
      rfl
    have hpart2 : (volume.restrict (Set.Ico p 1)) (improperQuantile μF p ⁻¹' A) =
        ENNReal.ofReal (1 - p) * (Measure.dirac (⊤ : WithTop ℝ)) A := by
      rw [Measure.restrict_apply (hA.preimage hm)]
      by_cases htop : (⊤ : WithTop ℝ) ∈ A
      · have hinter : improperQuantile μF p ⁻¹' A ∩ Set.Ico p 1 = Set.Ico p 1 := by
          ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico,
            and_iff_right_iff_imp]
          intro hw; rw [improperQuantile_of_le μF hw.1]; exact htop
        rw [hinter, Real.volume_Ico, Measure.dirac_apply' _ hA, Set.indicator_of_mem htop,
          Pi.one_apply, mul_one]
      · have hinter : improperQuantile μF p ⁻¹' A ∩ Set.Ico p 1 = ∅ := by
          ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hwA hw1 _; rw [improperQuantile_of_le μF hw1] at hwA; exact htop hwA
        rw [hinter, measure_empty, Measure.dirac_apply' _ hA, Set.indicator_of_notMem htop,
          mul_zero]
    rw [hpart1, hpart2]
    rfl

/-- Under independent copula uniforms `((uniformMeasure 0 1).prod (uniformMeasure 0 1))`, pushing
forward along `simObsPair μF μG p` recovers `obsPairMeasure μF μG p` exactly. -/
theorem map_prod_uniformMeasure_simObsPair (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).map (simObsPair μF μG p) =
      obsPairMeasure μF μG p := by
  let _ := isProbabilityMeasure_bernoulliBool hp0 hp1
  let _ := isProbabilityMeasure_indivMeasure μF μG hp0 hp1
  let hToObs : WithTop ℝ × ℝ → ℝ × Bool := fun z ↦ (obsTime z.1 z.2, obsUncensored z.1 z.2)
  have hmToObs : Measurable hToObs := measurable_obsTime_pair.prodMk measurable_obsUncensored_pair
  have hlat_meas : Measurable (fun sb : ℝ × Bool ↦ latentLifetime sb.1 sb.2) := by
    have heq : (fun sb : ℝ × Bool ↦ latentLifetime sb.1 sb.2) =
        fun sb ↦ if sb.2 = true then (sb.1 : WithTop ℝ) else ⊤ := by
      ext ⟨s, b⟩; rw [latentLifetime_def]
    rw [heq]
    exact Measurable.ite (measurable_snd (measurableSet_singleton true))
      measurable_fst.withTop_coe measurable_const
  have hcomp_sim : simObsPair μF μG p =
      hToObs ∘ Prod.map (improperQuantile μF p) μG.quantile := by
    ext w <;> simp [simObsPair_def, hToObs]
  have hcomp_obs : obsPair =
      hToObs ∘ Prod.map (fun sb : ℝ × Bool ↦ latentLifetime sb.1 sb.2) id := by
    ext ⟨⟨s, b⟩, u⟩ <;> simp [obsPair_def, hToObs]
  rw [hcomp_sim, ← Measure.map_map hmToObs ((measurable_improperQuantile μF p).prodMap
      μG.measurable_quantile),
    ← Measure.map_prod_map (uniformMeasure 0 1) (uniformMeasure 0 1)
      (measurable_improperQuantile μF p) μG.measurable_quantile,
    map_uniformMeasure_improperQuantile μF hp0 hp1, uniformMeasure_zero_one_eq_restrict_Ioo,
    μG.map_quantile_volume_Ioo]
  conv_lhs => rw [← Measure.map_id (μ := μG)]
  rw [Measure.map_prod_map (μF.prod (bernoulliBool p)) μG hlat_meas measurable_id,
    Measure.map_map hmToObs (hlat_meas.prodMap measurable_id),
    ← hcomp_obs, ← indivMeasure_def, ← obsPairMeasure_def]

/-- Equivalent form via `depObsPairMeasure`: independent copula uniforms recover
`obsPairMeasure μF μG p`. -/
@[simp]
theorem depObsPairMeasure_prod_uniformMeasure (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    depObsPairMeasure μF μG p ((uniformMeasure 0 1).prod (uniformMeasure 0 1)) =
      obsPairMeasure μF μG p :=
  map_prod_uniformMeasure_simObsPair μF μG hp0 hp1

/-- Non-vacuity witness: `(uniformMeasure 0 1).prod (uniformMeasure 0 1)` realizes
`Copula.indep` on `[0, 1]²`. -/
theorem prod_uniformMeasure_realizes_indep :
    let πW := (uniformMeasure 0 1).prod (uniformMeasure 0 1)
    IsProbabilityMeasure πW ∧
      HasLaw Prod.fst (uniformMeasure 0 1) πW ∧
      HasLaw Prod.snd (uniformMeasure 0 1) πW ∧
      ∀ w₁ w₂ : ℝ, jointCdf πW w₁ w₂ = Copula.indep.cdf w₁ w₂ := by
  intro πW
  have hcdf (w : ℝ) : cdf (uniformMeasure 0 1) w = (Set.projIcc 0 1 zero_le_one w : ℝ) := by
    rw [cdf_uniformMeasure zero_lt_one]
    split_ifs with h0 h1
    · rw [Set.projIcc_of_le_left zero_le_one h0]
    · rw [Set.projIcc_of_right_le zero_le_one h1]
    · rw [Set.projIcc_of_mem zero_le_one ⟨(not_le.mp h0).le, (not_le.mp h1).le⟩]; ring
  refine ⟨inferInstance, ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩,
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩, fun w₁ w₂ ↦ ?_⟩
  rw [jointCdf_prod, Copula.cdf_def, Copula.indep_apply, hcdf w₁, hcdf w₂]

private lemma unitUniformMeasure_eq_uniformMeasure :
    unitUniformMeasure = uniformMeasure (0 : ℝ) 1 :=
  unitUniformMeasure_eq_Ioo.trans uniformMeasure_zero_one_eq_restrict_Ioo.symm

private lemma hasLaw_fst_copulaMeasure (C : Copula) :
    HasLaw Prod.fst (uniformMeasure (0 : ℝ) 1) C.measure :=
  ⟨measurable_fst.aemeasurable, C.fst_measure.trans unitUniformMeasure_eq_uniformMeasure⟩

private lemma hasLaw_snd_copulaMeasure (C : Copula) :
    HasLaw Prod.snd (uniformMeasure (0 : ℝ) 1) C.measure :=
  ⟨measurable_snd.aemeasurable, C.snd_measure.trans unitUniformMeasure_eq_uniformMeasure⟩

/-- Canonical `Copula.measure` realization of Sklar quantile simulation for any copula `C`. -/
theorem sklar_quantile_simulation_copulaMeasure (C : Copula) (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] :
    let π := C.measure.map (Prod.map μF.quantile μG.quantile)
    IsProbabilityMeasure π ∧ π.fst = μF ∧ π.snd = μG ∧
      ∀ x y : ℝ, jointCdf π x y = C (cdfUnit μF x) (cdfUnit μG y) :=
  sklar_quantile_simulation_cdf C C.measure (hasLaw_fst_copulaMeasure C)
    (hasLaw_snd_copulaMeasure C) C.jointCdf_measure μF μG

/-- Canonical `Copula.measure` realization of improper-susceptible quantile simulation for any
copula `C`. -/
theorem sklar_improperQuantile_simulation_copulaMeasure (C : Copula) (μF μG : Measure ℝ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (x y : ℝ) :
    C.measure.real {w : ℝ × ℝ | improperQuantile μF p w.1 ≤ (x : WithTop ℝ) ∧
        μG.quantile w.2 ≤ y} =
      C ⟨improperCdf μF p x, improperCdf_nonneg hp0.le x, improperCdf_le hp1 x⟩ (cdfUnit μG y) :=
  sklar_improperQuantile_simulation_cdf C C.measure (hasLaw_fst_copulaMeasure C)
    (hasLaw_snd_copulaMeasure C) C.jointCdf_measure μF μG hp0 hp1 x y

/-- Observed-time survival function under dependent censoring realized by `C.measure`. -/
theorem sklar_obsTime_survival_copulaMeasure (C : Copula) (μF μG : Measure ℝ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (t : ℝ) :
    (depObsPairMeasure μF μG p C.measure).real {z : ℝ × Bool | t < z.1} =
      C.survival ⟨improperSurvival μF p t, improperSurvival_nonneg hp1 t,
          improperSurvival_le_one hp0.le t⟩
        ⟨survivalFun μG t, survivalFun_nonneg μG t, survivalFun_le_one μG t⟩ :=
  sklar_obsTime_survival_eq C C.measure (hasLaw_fst_copulaMeasure C)
    (hasLaw_snd_copulaMeasure C) C.jointCdf_measure μF μG hp0 hp1 t

/-- Observed-time survival function under the Frank copula `frankCopula θ hθ` (`θ ≠ 0`). -/
theorem sklar_obsTime_survival_frankCopula {θ : ℝ} (hθ : θ ≠ 0) (μF μG : Measure ℝ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (t : ℝ) :
    (depObsPairMeasure μF μG p (frankCopula θ hθ).measure).real {z : ℝ × Bool | t < z.1} =
      (frankCopula θ hθ).survival
        ⟨improperSurvival μF p t, improperSurvival_nonneg hp1 t,
          improperSurvival_le_one hp0.le t⟩
        ⟨survivalFun μG t, survivalFun_nonneg μG t, survivalFun_le_one μG t⟩ :=
  sklar_obsTime_survival_copulaMeasure (frankCopula θ hθ) μF μG hp0 hp1 t

/-- Observed-time survival function under the AMH copula `amhCopula θ hθ` (`θ ∈ [-1, 1]`). -/
theorem sklar_obsTime_survival_amhCopula {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (μF μG : Measure ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (t : ℝ) :
    (depObsPairMeasure μF μG p (amhCopula θ hθ).measure).real {z : ℝ × Bool | t < z.1} =
      (amhCopula θ hθ).survival
        ⟨improperSurvival μF p t, improperSurvival_nonneg hp1 t,
          improperSurvival_le_one hp0.le t⟩
        ⟨survivalFun μG t, survivalFun_nonneg μG t, survivalFun_le_one μG t⟩ :=
  sklar_obsTime_survival_copulaMeasure (amhCopula θ hθ) μF μG hp0 hp1 t

end SklarSimulation

/-! ### 4. Benchmark Simulation Scenarios -/

section BenchmarkScenarios

/-- Closed-form quantile of the unit-rate exponential distribution $\mathrm{Exp}(1)$ on $(0, 1)$:
$F^{-1}(u) = -\log(1 - u)$. -/
theorem quantile_expMeasure_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (expMeasure 1).quantile u = -Real.log (1 - u) := by
  let x₀ : ℝ := -Real.log (1 - u)
  have hx₀_pos : 0 < x₀ := neg_pos.mpr (Real.log_neg (sub_pos.mpr hu1) (by linarith))
  have hexp_x₀ : Real.exp (-x₀) = 1 - u := by
    dsimp [x₀]; rw [neg_neg, Real.exp_log (sub_pos.mpr hu1)]
  have hcdf_x₀ : cdf (expMeasure 1) x₀ = u := by
    rw [cdf_expMeasure_eq one_pos, ite_eq_left hx₀_pos.le, one_mul, hexp_x₀]; ring
  refine le_antisymm (((expMeasure 1).quantile_le_iff hu0 hu1).mpr hcdf_x₀.symm.le) ?_
  refine le_of_not_gt fun hlt ↦ ?_
  have hle := ((expMeasure 1).quantile_le_iff hu0 hu1).mp (le_refl ((expMeasure 1).quantile u))
  rw [cdf_expMeasure_eq one_pos] at hle
  split_ifs at hle with hnn
  · have hexp_lt : Real.exp (-x₀) < Real.exp (-(1 * (expMeasure 1).quantile u)) := by
      rw [one_mul]; exact Real.exp_lt_exp.mpr (neg_lt_neg hlt)
    linarith
  · linarith

/-- Closed-form quantile of $U[0, 6]$ on $(0, 1)$: $G^{-1}(u) = 6u$. -/
theorem quantile_uniformMeasure_zero_six {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (uniformMeasure 0 6).quantile u = 6 * u := by
  have hcdf_eq : cdf (uniformMeasure 0 6) (6 * u) = u := by
    rw [cdf_uniformMeasure (by norm_num : (0 : ℝ) < 6),
      ite_eq_right (not_le.mpr (by linarith)), ite_eq_right (not_le.mpr (by linarith))]
    ring
  refine le_antisymm (((uniformMeasure 0 6).quantile_le_iff hu0 hu1).mpr hcdf_eq.symm.le) ?_
  refine le_of_not_gt fun hlt ↦ ?_
  have hle :=
    ((uniformMeasure 0 6).quantile_le_iff hu0 hu1).mp (le_refl ((uniformMeasure 0 6).quantile u))
  rw [cdf_uniformMeasure (by norm_num : (0 : ℝ) < 6)] at hle
  split_ifs at hle <;> linarith

/-- Closed-form improper quantile for the benchmark susceptible law
$F^* = \frac{4}{5} \mathrm{Exp}(1)$ on $(0, 1)$. -/
theorem improperQuantile_expMeasure_one {w : ℝ} (hw0 : 0 < w) (_hw1 : w < 1) :
    improperQuantile (expMeasure 1) (4 / 5) w =
      if w < 4 / 5 then ((-Real.log (1 - 5 * w / 4) : ℝ) : WithTop ℝ) else ⊤ := by
  by_cases hwp : w < 4 / 5
  · rw [ite_eq_left hwp, improperQuantile_of_lt _ hwp,
      quantile_expMeasure_one (div_pos hw0 (by norm_num))
        ((div_lt_one (by norm_num : (0 : ℝ) < 4 / 5)).mpr hwp),
      show (1 - w / (4 / 5) : ℝ) = 1 - 5 * w / 4 by ring]
  · rw [ite_eq_right hwp, improperQuantile_of_le _ (not_lt.mp hwp)]

/-- Benchmark susceptible law $\mathrm{Exp}(1)$ satisfies `IsNonnegContinuousProb`. -/
theorem isNonnegContinuousProb_benchmark_exp :
    IsNonnegContinuousProb (expMeasure 1) :=
  isNonnegContinuousProb_expMeasure one_pos

/-- Benchmark censoring law $U[0, 6]$ satisfies `IsNonnegContinuousProb`. -/
theorem isNonnegContinuousProb_benchmark_uniform :
    IsNonnegContinuousProb (uniformMeasure 0 6) :=
  isNonnegContinuousProb_uniformMeasure le_rfl (by norm_num)

/-- Benchmark Frank copula evaluation at $\theta = 6$ and $(1/2, 1/2)$:
$J_{\mathrm{Frank}, 6}(1/2, 1/2) = \frac{1}{6} \log\frac{e^3 + 1}{2}$. -/
theorem frankCopula_six_half :
    frankCopula 6 (by norm_num) ⟨1 / 2, by norm_num, by norm_num⟩
        ⟨1 / 2, by norm_num, by norm_num⟩ =
      (1 / 6 : ℝ) * Real.log ((Real.exp 3 + 1) / 2) := by
  rw [frankCopula_apply_of_pos (by norm_num) (by norm_num) (by norm_num)]
  have hexp6 : Real.exp (-6) - 1 = (Real.exp (-3) - 1) * (Real.exp (-3) + 1) := by
    have hsq : Real.exp (-6) = Real.exp (-3) * Real.exp (-3) := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]; ring
  have harg : 1 + (Real.exp (-6 * (1 / 2 : ℝ)) - 1) * (Real.exp (-6 * (1 / 2 : ℝ)) - 1) /
      (Real.exp (-6) - 1) = 2 / (Real.exp 3 + 1) := by
    norm_num; rw [hexp6]
    have hne : Real.exp (-3) - 1 ≠ 0 := by
      intro h; have := sub_eq_zero.mp h; rw [Real.exp_eq_one_iff] at this; norm_num at this
    rw [mul_div_mul_left _ _ hne, Real.exp_neg 3]
    have hp3 : Real.exp 3 + 1 ≠ 0 := (add_pos (Real.exp_pos 3) one_pos).ne'
    have he3 : Real.exp 3 ≠ 0 := (Real.exp_pos 3).ne'
    field_simp [he3, hp3]; ring
  rw [harg, Real.log_div two_ne_zero (add_pos (Real.exp_pos 3) one_pos).ne',
    Real.log_div (add_pos (Real.exp_pos 3) one_pos).ne' two_ne_zero]
  ring

/-- Benchmark positive dependence of the Frank copula at $\theta = 6$:
$J_{\mathrm{Frank}, 6}(1/2, 1/2) > 1/4 = \Pi(1/2, 1/2)$. -/
theorem indep_half_lt_frankCopula_six :
    Copula.indep ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩ <
      frankCopula 6 (by norm_num) ⟨1 / 2, by norm_num, by norm_num⟩
        ⟨1 / 2, by norm_num, by norm_num⟩ := by
  rw [frankCopula_six_half, Copula.indep_apply]
  have hexp3 : (4 : ℝ) < Real.exp 3 := by
    have h1 := Real.add_one_le_exp (1 : ℝ)
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [h3]; nlinarith
  have hexp_half : Real.exp (3 / 2 : ℝ) < (Real.exp 3 + 1) / 2 := by
    have hsq : Real.exp (3 / 2 : ℝ) * Real.exp (3 / 2 : ℝ) = Real.exp 3 := by
      rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp (3 / 2 : ℝ) := Real.exp_pos _
    nlinarith [sq_nonneg (Real.exp (3 / 2 : ℝ) - 1)]
  have hlog : (3 / 2 : ℝ) < Real.log ((Real.exp 3 + 1) / 2) := by
    have h := Real.log_lt_log (Real.exp_pos (3 / 2 : ℝ)) hexp_half
    rwa [Real.log_exp] at h
  norm_num; linarith

/-- Benchmark AMH copula evaluation at $\theta = 1$ and $(1/2, 1/2)$:
$C_{\mathrm{AMH}, 1}(1/2, 1/2) = 1/3$. -/
theorem amhCopula_one_half :
    amhCopula 1 (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
      ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩ = 1 / 3 := by
  rw [amhCopula_apply]; norm_num

/-- Benchmark AMH copula evaluation at $\theta = -1$ and $(1/2, 1/2)$:
$C_{\mathrm{AMH}, -1}(1/2, 1/2) = 1/5$. -/
theorem amhCopula_neg_one_half :
    amhCopula (-1) (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
      ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩ = 1 / 5 := by
  rw [amhCopula_apply]; norm_num

/-- Benchmark AMH concordance ordering:
`amhCopula (-1) < Copula.indep < amhCopula 1`. -/
theorem amhCopula_neg_one_lt_indep_lt_one :
    amhCopula (-1) (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) < Copula.indep ∧
      Copula.indep < amhCopula 1 (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  rw [← amhCopula_zero h0]
  exact ⟨amhCopula_strictMono (by norm_num) h0 (by norm_num),
    amhCopula_strictMono h0 (by norm_num) (by norm_num)⟩

/-- Benchmark independent-simulation recovery for $F = \mathrm{Exp}(1)$, $G = U[0, 6]$, $p = 0.8$:
pushing `((uniformMeasure 0 1).prod (uniformMeasure 0 1))` forward along `simObsPair` recovers
`obsPairMeasure (expMeasure 1) (uniformMeasure 0 6) (4 / 5)`. -/
theorem benchmark_depObsPairMeasure_indep :
    depObsPairMeasure (expMeasure 1) (uniformMeasure 0 6) (4 / 5)
        ((uniformMeasure 0 1).prod (uniformMeasure 0 1)) =
      obsPairMeasure (expMeasure 1) (uniformMeasure 0 6) (4 / 5) :=
  let _ := isProbabilityMeasure_expMeasure one_pos
  let _ := isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 6)
  depObsPairMeasure_prod_uniformMeasure (expMeasure 1) (uniformMeasure 0 6)
    (by norm_num) (by norm_num)

end BenchmarkScenarios

end Papers.arxiv_2109_02817
