module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Niyazi Çankaya, "On the estimating
   equations and objective functions for parameters of exponential power distribution:
   Application for disorder", arXiv:2102.03262 (v1), https://arxiv.org/abs/2102.03262. Original
   paper copyright (c) 2021 Mehmet Niyazi Çankaya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03262.DistortedLikelihood
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Basic.Real.Sign

/-!
# Score Functions and Tail Robustness of Exponential Power M-Estimators

This module formalizes the score vectors and tail-limit robustness analysis for $(\mu, \sigma,
\alpha)$ of the exponential power distribution in Mehmet Niyazi Çankaya, *On the estimating
equations and objective functions for parameters of exponential power distribution: Application for
disorder* (`arXiv:2102.03262v1`, Section 4.5 `\label{robustscore}`, Equations
`\eqref{logqM}`–`\eqref{logDA}`, Table 1 `\label{qvaluetable}`, and Table 2 `\label{Dvaluetable}`):
1. **Scores & derivatives**: $\log_q f$ and $\log(\beta + f)$ scores, `HasDerivAt` /
   `mScoreVec` bridges, $q = 1$ & $\beta = 0$ reductions, and reflection symmetry.
2. **Table 1 & Table 2 limits**: exact tail limits across $q < 1$, $q = 1$, $q > 1$,
   $\beta > 0$, and $\beta = 0$ for $\alpha = 1$, $0 < \alpha < 1$, and $\alpha > 1$.
3. **Sharp `iff` criteria**: finite tail limits hold iff $q < 1$ (for $\Psi_{\log_q}$)
   and iff $\beta > 0$ (for $\Psi_{\log}^D$, $\beta \ge 0$), both with limit $0$.

## Main declarations
* `Papers.«arxiv-2102.03262».epLogQScoreMu`, `Papers.«arxiv-2102.03262».paperDisplayedLogQScoreMu`,
  `Papers.«arxiv-2102.03262».epLogQScoreSigma`, `Papers.«arxiv-2102.03262».epLogQScoreAlpha`,
  `Papers.«arxiv-2102.03262».epLogQScoreVec`, `Papers.«arxiv-2102.03262».epDistortedScoreVec`,
  `Papers.«arxiv-2102.03262».epDistortedScoreMu`,
  `Papers.«arxiv-2102.03262».paperDisplayedDistortedScoreMu`,
  `Papers.«arxiv-2102.03262».epDistortedScoreSigma`,
  `Papers.«arxiv-2102.03262».epDistortedScoreAlpha`.
* `Papers.«arxiv-2102.03262».hasDerivAt_realQLog_generalizedNormalPDFReal_mu`,
  `Papers.«arxiv-2102.03262».hasDerivAt_realQLog_generalizedNormalPDFReal_sigma`,
  `Papers.«arxiv-2102.03262».hasDerivAt_realQLog_generalizedNormalPDFReal_alpha`,
  `Papers.«arxiv-2102.03262».hasDerivAt_log_add_generalizedNormalPDFReal_mu`,
  `Papers.«arxiv-2102.03262».hasDerivAt_log_add_generalizedNormalPDFReal_sigma`,
  `Papers.«arxiv-2102.03262».hasDerivAt_log_add_generalizedNormalPDFReal_alpha`.
* `Papers.«arxiv-2102.03262».tendsto_epLogQScoreVec_atTop_nhds_zero_of_lt_one`,
  `Papers.«arxiv-2102.03262».exists_tendsto_epLogQScoreVec_atTop_iff_lt_one`,
  `Papers.«arxiv-2102.03262».tendsto_epDistortedScoreVec_atTop_nhds_zero_of_pos`,
  `Papers.«arxiv-2102.03262».exists_tendsto_epDistortedScoreVec_atTop_iff_pos`.

## Source correspondence
References are to `{EEq,table1,table2}.tex` (`arXiv:2102.03262v1`,
Section 4.5 `\label{robustscore}`):
* Equations `\eqref{logqM}`–`\eqref{logDA}`: `epLogQScore*`, `paperDisplayedLogQScoreMu*`,
  `epDistortedScore*`, `paperDisplayedDistortedScoreMu*`, `hasDerivAt_*`, `mScoreVec_*`.
* Symmetry & standardized variable (lines 235, 264): `*_reflect`, `tendsto_standardized_atTop_iff`,
  `exists_tendsto_epLogQScoreVec_atBot_iff_atTop`.
* Table 1 (`\label{qvaluetable}`), Table 2 (`\label{Dvaluetable}`), and line 264 `iff`:
  `tendsto_epLogQScore*`, `tendsto_paperDisplayedLogQScoreMu*`, `tendsto_epDistortedScore*`,
  `tendsto_paperDisplayedDistortedScoreMu_atTop_of_pos`, `exists_tendsto_ep*ScoreVec_atTop_iff_*`.

## Formalization notes
* **Section 4.5, `\eqref{logqM}`, `\eqref{logDM}`, Tables 1–2 (`arXiv:2102.03262v1`, pp. 6–7)**:
  For $x > \mu$ and $y = (x - \mu)/\sigma > 0$, $\partial_\mu (-y^\alpha)$ includes $\partial_\mu y
  = -1/\sigma$, giving $+f^{1 - q} (\alpha / \sigma) y^{\alpha - 1}$ (`epLogQScoreMu`) rather than
  $-f^{1 - q} \alpha y^{\alpha - 1}$ (`paperDisplayedLogQScoreMu`), and similarly for
  `epDistortedScoreMu`. Thus at $q = 1, \alpha = 1$ (and $\beta = 0, \alpha = 1$), `epLogQScoreMu`
  $\to 1/\sigma$ while `paperDisplayedLogQScoreMu` $\to -1 = -\alpha$; at $q = 1, \alpha > 1$ (and
  $\beta = 0, \alpha > 1$) and all $q > 1, \alpha > 0$, `epLogQScoreMu` $\to +\infty$ while
  `paperDisplayedLogQScoreMu` $\to -\infty$ (including $0 < \alpha < 1, q > 1$ in Table 1).
* **Section 4.5, `\eqref{logDM}`–`\eqref{logDA}` (`arXiv:2102.03262v1`, p. 7)**: Line 251 and the
  RHS match $\partial_{\theta_j} \log(\beta + f)$ (weight $f / (\beta + f)$), whereas the LHS
  writes $\partial_{\theta_j} \log(f / (\beta + f))$ (weight $\beta / (\beta + f)$).
-/

public section

open scoped BigOperators ENNReal Topology
open Filter Finset ProbabilityTheory Set TauCeti.Probability

namespace Papers.arxiv_2102_03262

/-! ### 1. Exponential power $\log_q$ and distorted $\log$ score components -/

section ScoreDefinitions

/-- Exact location partial-derivative score $\partial_\mu \log_q f(x; \mu, \sigma, \alpha)$. -/
noncomputable def epLogQScoreMu (q μ σ α x : ℝ) : ℝ :=
  (generalizedNormalPDFReal μ σ α x) ^ (1 - q) *
    ((α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ))
theorem epLogQScoreMu_def : epLogQScoreMu = fun q μ σ α x ↦
    (generalizedNormalPDFReal μ σ α x) ^ (1 - q) *
      ((α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)) := by rfl
@[simp] theorem epLogQScoreMu_apply (q μ σ α x : ℝ) : epLogQScoreMu q μ σ α x =
    (generalizedNormalPDFReal μ σ α x) ^ (1 - q) *
      ((α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)) := by rfl
/-- Positive-ray formula $-f^{1 - q} \alpha ((x - \mu)/\sigma)^{\alpha - 1}$ in `\eqref{logqM}`. -/
noncomputable def paperDisplayedLogQScoreMu (q μ σ α x : ℝ) : ℝ :=
  -(generalizedNormalPDFReal μ σ α x) ^ (1 - q) * α * ((x - μ) / σ) ^ (α - 1)
theorem paperDisplayedLogQScoreMu_def : paperDisplayedLogQScoreMu = fun q μ σ α x ↦
    -(generalizedNormalPDFReal μ σ α x) ^ (1 - q) * α * ((x - μ) / σ) ^ (α - 1) := by rfl
@[simp] theorem paperDisplayedLogQScoreMu_apply (q μ σ α x : ℝ) :
    paperDisplayedLogQScoreMu q μ σ α x =
      -(generalizedNormalPDFReal μ σ α x) ^ (1 - q) * α * ((x - μ) / σ) ^ (α - 1) := by rfl
/-- Scale score $\partial_\sigma \log_q f(x; \mu, \sigma, \alpha)$ (`\eqref{logqS}`). -/
noncomputable def epLogQScoreSigma (q μ σ α x : ℝ) : ℝ :=
  (generalizedNormalPDFReal μ σ α x) ^ (1 - q) * (-1 / σ + (α / σ) * (|x - μ| / σ) ^ α)
theorem epLogQScoreSigma_def : epLogQScoreSigma = fun q μ σ α x ↦
    (generalizedNormalPDFReal μ σ α x) ^ (1 - q) * (-1 / σ + (α / σ) * (|x - μ| / σ) ^ α) := by rfl
@[simp] theorem epLogQScoreSigma_apply (q μ σ α x : ℝ) : epLogQScoreSigma q μ σ α x =
    (generalizedNormalPDFReal μ σ α x) ^ (1 - q) * (-1 / σ + (α / σ) * (|x - μ| / σ) ^ α) := by rfl
/-- Shape score $\partial_\alpha \log_q f(x; \mu, \sigma, \alpha)$ (`\eqref{logqA}`). -/
noncomputable def epLogQScoreAlpha (q μ σ α x : ℝ) : ℝ :=
  (generalizedNormalPDFReal μ σ α x) ^ (1 - q) *
    (1 / α + Real.digamma α⁻¹ / α ^ 2 - (|x - μ| / σ) ^ α * Real.log (|x - μ| / σ))
theorem epLogQScoreAlpha_def : epLogQScoreAlpha = fun q μ σ α x ↦
    (generalizedNormalPDFReal μ σ α x) ^ (1 - q) *
      (1 / α + Real.digamma α⁻¹ / α ^ 2 - (|x - μ| / σ) ^ α * Real.log (|x - μ| / σ)) := by rfl
@[simp] theorem epLogQScoreAlpha_apply (q μ σ α x : ℝ) : epLogQScoreAlpha q μ σ α x =
    (generalizedNormalPDFReal μ σ α x) ^ (1 - q) *
      (1 / α + Real.digamma α⁻¹ / α ^ 2 - (|x - μ| / σ) ^ α * Real.log (|x - μ| / σ)) := by rfl
/-- Three-component $\log_q$ score vector $\Psi_{\log_q}(x; \mu, \sigma, \alpha)$. -/
noncomputable def epLogQScoreVec (q μ σ α x : ℝ) : Fin 3 → ℝ :=
  ![epLogQScoreMu q μ σ α x, epLogQScoreSigma q μ σ α x, epLogQScoreAlpha q μ σ α x]
theorem epLogQScoreVec_def (q μ σ α x : ℝ) : epLogQScoreVec q μ σ α x =
    ![epLogQScoreMu q μ σ α x, epLogQScoreSigma q μ σ α x, epLogQScoreAlpha q μ σ α x] := by rfl
@[simp] theorem epLogQScoreVec_zero (q μ σ α x : ℝ) :
    epLogQScoreVec q μ σ α x 0 = epLogQScoreMu q μ σ α x := by rfl
@[simp] theorem epLogQScoreVec_one (q μ σ α x : ℝ) :
    epLogQScoreVec q μ σ α x 1 = epLogQScoreSigma q μ σ α x := by rfl
@[simp] theorem epLogQScoreVec_two (q μ σ α x : ℝ) :
    epLogQScoreVec q μ σ α x 2 = epLogQScoreAlpha q μ σ α x := by rfl
/-- Exact location score $\partial_\mu \log(\beta + f(x; \mu, \sigma, \alpha))$. -/
noncomputable def epDistortedScoreMu (β μ σ α x : ℝ) : ℝ :=
  (generalizedNormalPDFReal μ σ α x / (β + generalizedNormalPDFReal μ σ α x)) *
    ((α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ))
theorem epDistortedScoreMu_def : epDistortedScoreMu = fun β μ σ α x ↦
    (generalizedNormalPDFReal μ σ α x / (β + generalizedNormalPDFReal μ σ α x)) *
      ((α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)) := by rfl
@[simp] theorem epDistortedScoreMu_apply (β μ σ α x : ℝ) : epDistortedScoreMu β μ σ α x =
    (generalizedNormalPDFReal μ σ α x / (β + generalizedNormalPDFReal μ σ α x)) *
      ((α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ)) := by rfl
/-- Positive-ray formula $-\frac{f}{\beta + f} \alpha y^{\alpha - 1}$ in `\eqref{logDM}`. -/
noncomputable def paperDisplayedDistortedScoreMu (β μ σ α x : ℝ) : ℝ :=
  -(generalizedNormalPDFReal μ σ α x / (β + generalizedNormalPDFReal μ σ α x)) * α *
    ((x - μ) / σ) ^ (α - 1)
theorem paperDisplayedDistortedScoreMu_def : paperDisplayedDistortedScoreMu = fun β μ σ α x ↦
    -(generalizedNormalPDFReal μ σ α x / (β + generalizedNormalPDFReal μ σ α x)) * α *
      ((x - μ) / σ) ^ (α - 1) := by rfl
@[simp] theorem paperDisplayedDistortedScoreMu_apply (β μ σ α x : ℝ) :
    paperDisplayedDistortedScoreMu β μ σ α x =
      -(generalizedNormalPDFReal μ σ α x / (β + generalizedNormalPDFReal μ σ α x)) * α *
        ((x - μ) / σ) ^ (α - 1) := by rfl
/-- Scale score $\partial_\sigma \log(\beta + f(x; \mu, \sigma, \alpha))$ (`\eqref{logDS}`). -/
noncomputable def epDistortedScoreSigma (β μ σ α x : ℝ) : ℝ :=
  (generalizedNormalPDFReal μ σ α x / (β + generalizedNormalPDFReal μ σ α x)) *
    (-1 / σ + (α / σ) * (|x - μ| / σ) ^ α)
theorem epDistortedScoreSigma_def : epDistortedScoreSigma = fun β μ σ α x ↦
    (generalizedNormalPDFReal μ σ α x / (β + generalizedNormalPDFReal μ σ α x)) *
      (-1 / σ + (α / σ) * (|x - μ| / σ) ^ α) := by rfl
@[simp] theorem epDistortedScoreSigma_apply (β μ σ α x : ℝ) : epDistortedScoreSigma β μ σ α x =
    (generalizedNormalPDFReal μ σ α x / (β + generalizedNormalPDFReal μ σ α x)) *
      (-1 / σ + (α / σ) * (|x - μ| / σ) ^ α) := by rfl
/-- Shape score $\partial_\alpha \log(\beta + f(x; \mu, \sigma, \alpha))$ (`\eqref{logDA}`). -/
noncomputable def epDistortedScoreAlpha (β μ σ α x : ℝ) : ℝ :=
  (generalizedNormalPDFReal μ σ α x / (β + generalizedNormalPDFReal μ σ α x)) *
    (1 / α + Real.digamma α⁻¹ / α ^ 2 - (|x - μ| / σ) ^ α * Real.log (|x - μ| / σ))
theorem epDistortedScoreAlpha_def : epDistortedScoreAlpha = fun β μ σ α x ↦
    (generalizedNormalPDFReal μ σ α x / (β + generalizedNormalPDFReal μ σ α x)) *
      (1 / α + Real.digamma α⁻¹ / α ^ 2 - (|x - μ| / σ) ^ α * Real.log (|x - μ| / σ)) := by rfl
@[simp] theorem epDistortedScoreAlpha_apply (β μ σ α x : ℝ) : epDistortedScoreAlpha β μ σ α x =
    (generalizedNormalPDFReal μ σ α x / (β + generalizedNormalPDFReal μ σ α x)) *
      (1 / α + Real.digamma α⁻¹ / α ^ 2 - (|x - μ| / σ) ^ α * Real.log (|x - μ| / σ)) := by rfl
/-- Three-component distorted score vector $\Psi_{\log}^D(x; \mu, \sigma, \alpha)$. -/
noncomputable def epDistortedScoreVec (β μ σ α x : ℝ) : Fin 3 → ℝ :=
  ![epDistortedScoreMu β μ σ α x, epDistortedScoreSigma β μ σ α x, epDistortedScoreAlpha β μ σ α x]
theorem epDistortedScoreVec_def (β μ σ α x : ℝ) : epDistortedScoreVec β μ σ α x =
    ![epDistortedScoreMu β μ σ α x, epDistortedScoreSigma β μ σ α x,
      epDistortedScoreAlpha β μ σ α x] := by rfl
@[simp] theorem epDistortedScoreVec_zero (β μ σ α x : ℝ) :
    epDistortedScoreVec β μ σ α x 0 = epDistortedScoreMu β μ σ α x := by rfl
@[simp] theorem epDistortedScoreVec_one (β μ σ α x : ℝ) :
    epDistortedScoreVec β μ σ α x 1 = epDistortedScoreSigma β μ σ α x := by rfl
@[simp] theorem epDistortedScoreVec_two (β μ σ α x : ℝ) :
    epDistortedScoreVec β μ σ α x 2 = epDistortedScoreAlpha β μ σ α x := by rfl

/-- On $x > \mu$ with $\sigma > 0$, `paperDisplayedLogQScoreMu = -σ * epLogQScoreMu`. -/
theorem paperDisplayedLogQScoreMu_eq_neg_sigma_mul (q : ℝ) {μ σ : ℝ} (hσ : 0 < σ) (α : ℝ)
    {x : ℝ} (hx : μ < x) : paperDisplayedLogQScoreMu q μ σ α x = -σ * epLogQScoreMu q μ σ α x := by
  have hsub : 0 < x - μ := sub_pos.mpr hx
  rw [paperDisplayedLogQScoreMu_apply, epLogQScoreMu_apply, abs_of_pos hsub, Real.sign_of_pos hsub]
  field_simp [hσ.ne']
/-- On $x > \mu$ with $\sigma > 0$, `paperDisplayedDistortedScoreMu = -σ * epDistortedScoreMu`. -/
theorem paperDisplayedDistortedScoreMu_eq_neg_sigma_mul (β : ℝ) {μ σ : ℝ} (hσ : 0 < σ) (α : ℝ)
    {x : ℝ} (hx : μ < x) :
    paperDisplayedDistortedScoreMu β μ σ α x = -σ * epDistortedScoreMu β μ σ α x := by
  have hsub : 0 < x - μ := sub_pos.mpr hx
  rw [paperDisplayedDistortedScoreMu_apply, epDistortedScoreMu_apply, abs_of_pos hsub,
    Real.sign_of_pos hsub]; field_simp [hσ.ne']
/-- At $\beta = 0$ ($\sigma > 0, \alpha > 0$), `epDistortedScoreMu 0 = epLogQScoreMu 1`. -/
theorem epDistortedScoreMu_zero {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (μ x : ℝ) :
    epDistortedScoreMu 0 μ σ α x = epLogQScoreMu 1 μ σ α x := by
  simp [epDistortedScoreMu_apply, div_self (generalizedNormalPDFReal_pos hσ hα μ x).ne']
/-- At $\beta = 0$, `paperDisplayedDistortedScoreMu 0 = paperDisplayedLogQScoreMu 1`. -/
theorem paperDisplayedDistortedScoreMu_zero {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (μ x : ℝ) :
    paperDisplayedDistortedScoreMu 0 μ σ α x = paperDisplayedLogQScoreMu 1 μ σ α x := by
  simp [paperDisplayedDistortedScoreMu_apply, div_self (generalizedNormalPDFReal_pos hσ hα μ x).ne']
/-- At $\beta = 0$ ($\sigma > 0, \alpha > 0$), `epDistortedScoreSigma 0 = epLogQScoreSigma 1`. -/
theorem epDistortedScoreSigma_zero {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (μ x : ℝ) :
    epDistortedScoreSigma 0 μ σ α x = epLogQScoreSigma 1 μ σ α x := by
  simp [epDistortedScoreSigma_apply, div_self (generalizedNormalPDFReal_pos hσ hα μ x).ne']
/-- At $\beta = 0$ ($\sigma > 0, \alpha > 0$), `epDistortedScoreAlpha 0 = epLogQScoreAlpha 1`. -/
theorem epDistortedScoreAlpha_zero {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (μ x : ℝ) :
    epDistortedScoreAlpha 0 μ σ α x = epLogQScoreAlpha 1 μ σ α x := by
  simp [epDistortedScoreAlpha_apply, div_self (generalizedNormalPDFReal_pos hσ hα μ x).ne']
/-- At $\beta = 0$ ($\sigma > 0, \alpha > 0$), `epDistortedScoreVec 0 = epLogQScoreVec 1`. -/
theorem epDistortedScoreVec_zero_beta {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (μ x : ℝ) :
    epDistortedScoreVec 0 μ σ α x = epLogQScoreVec 1 μ σ α x := by
  ext i; fin_cases i
  exacts [epDistortedScoreMu_zero hσ hα μ x, epDistortedScoreSigma_zero hσ hα μ x,
    epDistortedScoreAlpha_zero hσ hα μ x]

end ScoreDefinitions

/-! ### 2. Exact partial derivatives (`HasDerivAt`) and reflection symmetry -/

section DerivativesAndSymmetry

private lemma hasDerivAt_generalizedNormalPDFReal_mu {μ σ α x : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hx : x ≠ μ) : HasDerivAt (fun μ' ↦ generalizedNormalPDFReal μ' σ α x)
      (generalizedNormalPDFReal μ σ α x *
        ((α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ))) μ := by
  have habs_inner : HasDerivAt (fun μ' ↦ |(x - μ') / σ| ^ α)
      (-((α / σ) * (|x - μ| / σ) ^ (α - 1) * Real.sign (x - μ))) μ := by
    rcases lt_or_gt_of_ne hx with hxμ | hμx
    · have hpos : 0 < (μ - x) / σ := div_pos (sub_pos.mpr hxμ) hσ
      have hlin : HasDerivAt (fun μ' ↦ (μ' - x) / σ) (1 / σ) μ := by
        simpa using ((hasDerivAt_id μ).sub_const x).div_const σ
      refine (((Real.hasDerivAt_rpow_const (p := α) (Or.inl hpos.ne')).comp μ hlin).congr_deriv
        (by rw [abs_of_neg (sub_neg.mpr hxμ), neg_sub, Real.sign_of_neg (sub_neg.mpr hxμ)]; ring)
        ).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hxμ] with μ' hμ'
      rw [abs_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr hμ') hσ)]; congr 1; ring
    · have hpos : 0 < (x - μ) / σ := div_pos (sub_pos.mpr hμx) hσ
      have hlin : HasDerivAt (fun μ' ↦ (x - μ') / σ) (-1 / σ) μ :=
        (((hasDerivAt_const μ x).sub (hasDerivAt_id μ)).div_const σ).congr_deriv (by ring)
      refine (((Real.hasDerivAt_rpow_const (p := α) (Or.inl hpos.ne')).comp μ hlin).congr_deriv
        (by rw [abs_of_pos (sub_pos.mpr hμx), Real.sign_of_pos (sub_pos.mpr hμx)]; ring)
        ).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hμx] with μ' hμ'
      dsimp only [Function.comp_apply]; rw [abs_of_pos (div_pos (sub_pos.mpr hμ') hσ)]
  refine ((habs_inner.neg.exp.const_mul (α / (2 * σ * Real.Gamma α⁻¹))).congr_of_eventuallyEq
    (Eventually.of_forall fun μ' ↦ generalizedNormalPDFReal_of_pos hσ hα μ' x)).congr_deriv ?_
  dsimp only [Pi.neg_apply]; rw [generalizedNormalPDFReal_of_pos hσ hα μ x]; ring
private lemma hasDerivAt_generalizedNormalPDFReal_sigma {μ σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (x : ℝ) : HasDerivAt (fun σ' ↦ generalizedNormalPDFReal μ σ' α x)
      (generalizedNormalPDFReal μ σ α x * (-1 / σ + (α / σ) * (|x - μ| / σ) ^ α)) σ := by
  have hterm : HasDerivAt (fun σ' ↦ (|x - μ| / σ') ^ α) (-(α / σ) * (|x - μ| / σ) ^ α) σ := by
    by_cases hx : x = μ
    · subst hx; simp only [sub_self, abs_zero, zero_div, Real.zero_rpow hα.ne', mul_zero]
      exact hasDerivAt_const σ 0
    · have hpos : 0 < |x - μ| / σ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hx)) hσ
      have hquot : HasDerivAt (fun σ' ↦ |x - μ| / σ') (-|x - μ| / σ ^ 2) σ := by
        simpa [div_eq_mul_inv, neg_div, mul_neg] using (hasDerivAt_inv hσ.ne').const_mul |x - μ|
      refine ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hpos.ne')).comp σ hquot).congr_deriv ?_
      have hpow : (|x - μ| / σ) ^ (α - 1) * (|x - μ| / σ) = (|x - μ| / σ) ^ α := by
        rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
      calc α * (|x - μ| / σ) ^ (α - 1) * (-|x - μ| / σ ^ 2)
          = -(α / σ) * ((|x - μ| / σ) ^ (α - 1) * (|x - μ| / σ)) := by ring
        _ = -(α / σ) * (|x - μ| / σ) ^ α := by rw [hpow]
  have hsum := ((Real.hasDerivAt_log hσ.ne').neg.sub hterm).congr_deriv
    (show -σ⁻¹ - -(α / σ) * (|x - μ| / σ) ^ α = -1 / σ + (α / σ) * (|x - μ| / σ) ^ α by ring)
  have hval : ∀ {σ' : ℝ}, 0 < σ' → α / (2 * Real.Gamma α⁻¹) *
      Real.exp (-Real.log σ' - (|x - μ| / σ') ^ α) = generalizedNormalPDFReal μ σ' α x := by
    intro σ' hσ'; have hG : 0 < Real.Gamma α⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hα)
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hσ',
      generalizedNormalPDFReal_of_pos hσ' hα μ x, abs_div, abs_of_pos hσ']
    field_simp [hσ'.ne', hG.ne']
  refine ((hsum.exp.const_mul (α / (2 * Real.Gamma α⁻¹))).congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp only [Pi.sub_apply, Pi.neg_apply]; rw [← mul_assoc, hval hσ]
  · filter_upwards [Ioi_mem_nhds hσ] with σ' hσ' using (hval hσ').symm
private lemma hasDerivAt_generalizedNormalPDFReal_alpha {μ σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (x : ℝ) : HasDerivAt (fun α' ↦ generalizedNormalPDFReal μ σ α' x)
      (generalizedNormalPDFReal μ σ α x *
        (1 / α + Real.digamma α⁻¹ / α ^ 2 - (|x - μ| / σ) ^ α * Real.log (|x - μ| / σ))) α := by
  have hnotneg : ∀ m : ℕ, α⁻¹ ≠ -(m : ℝ) := fun m _ ↦ by
    linarith [inv_pos.mpr hα, Nat.cast_nonneg (α := ℝ) m]
  have hlogG : HasDerivAt (fun α' ↦ Real.log (Real.Gamma α'⁻¹))
      (-(Real.digamma α⁻¹ / α ^ 2)) α :=
    ((Real.hasDerivAt_log_Gamma hnotneg).comp α (hasDerivAt_inv hα.ne')).congr_deriv (by ring)
  have hrp : HasDerivAt (fun α' ↦ (|x - μ| / σ) ^ α')
      ((|x - μ| / σ) ^ α * Real.log (|x - μ| / σ)) α := by
    by_cases hx : x = μ
    · subst hx; simp only [sub_self, abs_zero, zero_div, Real.log_zero, mul_zero]
      refine (hasDerivAt_const α (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hα] with α' hα' using Real.zero_rpow hα'.ne'
    · exact (Real.hasStrictDerivAt_const_rpow
        (div_pos (abs_pos.mpr (sub_ne_zero.mpr hx)) hσ) α).hasDerivAt
  have hsum : HasDerivAt
      (fun α' ↦ Real.log α' - Real.log (2 * σ) - Real.log (Real.Gamma α'⁻¹) - (|x - μ| / σ) ^ α')
      (1 / α + Real.digamma α⁻¹ / α ^ 2 - (|x - μ| / σ) ^ α * Real.log (|x - μ| / σ)) α :=
    ((((Real.hasDerivAt_log hα.ne').sub_const (Real.log (2 * σ))).sub hlogG).sub
      hrp).congr_deriv (by ring)
  have hval : ∀ {α' : ℝ}, 0 < α' →
      Real.exp (Real.log α' - Real.log (2 * σ) - Real.log (Real.Gamma α'⁻¹) -
        (|x - μ| / σ) ^ α') = generalizedNormalPDFReal μ σ α' x := by
    intro α' hα'; have hG : 0 < Real.Gamma α'⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hα')
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log hα', Real.exp_neg, Real.exp_log (by positivity), Real.exp_neg,
      Real.exp_log hG, generalizedNormalPDFReal_of_pos hσ hα' μ x, abs_div, abs_of_pos hσ]
    field_simp [hσ.ne', hG.ne']
  have hexp := hsum.exp; rw [hval hα] at hexp
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hα] with α' hα' using (hval hα').symm
private lemma hasDerivAt_realQLog_comp_mul (q : ℝ) {g : ℝ → ℝ} {θ L : ℝ}
    (hg_pos : 0 < g θ) (hg : HasDerivAt g (g θ * L) θ) :
    HasDerivAt (fun t ↦ realQLog q (g t)) ((g θ) ^ (1 - q) * L) θ := by
  refine ((hasDerivAt_realQLog q hg_pos).comp θ hg).congr_deriv ?_
  have hpow : (g θ) ^ (-q) * g θ = (g θ) ^ (1 - q) := by
    conv_lhs => rhs; rw [← Real.rpow_one (g θ)]
    rw [← Real.rpow_add hg_pos, show -q + 1 = 1 - q by ring]
  rw [← mul_assoc, hpow]
private lemma hasDerivAt_log_add_comp_mul {β : ℝ} (hβ : 0 ≤ β) {g : ℝ → ℝ} {θ L : ℝ}
    (hg_pos : 0 < g θ) (hg : HasDerivAt g (g θ * L) θ) :
    HasDerivAt (fun t ↦ Real.log (β + g t)) ((g θ / (β + g θ)) * L) θ := by
  have hβg : 0 < β + g θ := add_pos_of_nonneg_of_pos hβ hg_pos
  refine ((Real.hasDerivAt_log hβg.ne').comp θ (hg.const_add β)).congr_deriv ?_
  field_simp [hβg.ne']

/-- `epLogQScoreMu` is the $\mu$-derivative of $\log_q f(x; \mu, \sigma, \alpha)$ ($x \ne \mu$). -/
theorem hasDerivAt_realQLog_generalizedNormalPDFReal_mu (q : ℝ) {μ σ α x : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hx : x ≠ μ) : HasDerivAt
      (fun μ' ↦ realQLog q (generalizedNormalPDFReal μ' σ α x)) (epLogQScoreMu q μ σ α x) μ :=
  hasDerivAt_realQLog_comp_mul q (generalizedNormalPDFReal_pos hσ hα μ x)
    (hasDerivAt_generalizedNormalPDFReal_mu hσ hα hx)
/-- `epLogQScoreSigma` is the $\sigma$-derivative of $\log_q f(x; \mu, \sigma, \alpha)$. -/
theorem hasDerivAt_realQLog_generalizedNormalPDFReal_sigma (q : ℝ) {μ σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (x : ℝ) : HasDerivAt
      (fun σ' ↦ realQLog q (generalizedNormalPDFReal μ σ' α x)) (epLogQScoreSigma q μ σ α x) σ :=
  hasDerivAt_realQLog_comp_mul q (generalizedNormalPDFReal_pos hσ hα μ x)
    (hasDerivAt_generalizedNormalPDFReal_sigma hσ hα x)
/-- `epLogQScoreAlpha` is the $\alpha$-derivative of $\log_q f(x; \mu, \sigma, \alpha)$. -/
theorem hasDerivAt_realQLog_generalizedNormalPDFReal_alpha (q : ℝ) {μ σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (x : ℝ) : HasDerivAt
      (fun α' ↦ realQLog q (generalizedNormalPDFReal μ σ α' x)) (epLogQScoreAlpha q μ σ α x) α :=
  hasDerivAt_realQLog_comp_mul q (generalizedNormalPDFReal_pos hσ hα μ x)
    (hasDerivAt_generalizedNormalPDFReal_alpha hσ hα x)
/-- `epDistortedScoreMu` is the $\mu$-derivative of $\log(\beta + f)$ ($x \ne \mu$). -/
theorem hasDerivAt_log_add_generalizedNormalPDFReal_mu {β μ σ α x : ℝ}
    (hβ : 0 ≤ β) (hσ : 0 < σ) (hα : 0 < α) (hx : x ≠ μ) : HasDerivAt
      (fun μ' ↦ Real.log (β + generalizedNormalPDFReal μ' σ α x))
      (epDistortedScoreMu β μ σ α x) μ :=
  hasDerivAt_log_add_comp_mul hβ (generalizedNormalPDFReal_pos hσ hα μ x)
    (hasDerivAt_generalizedNormalPDFReal_mu hσ hα hx)
/-- `epDistortedScoreSigma` is the $\sigma$-derivative of $\log(\beta + f)$. -/
theorem hasDerivAt_log_add_generalizedNormalPDFReal_sigma {β μ σ α : ℝ}
    (hβ : 0 ≤ β) (hσ : 0 < σ) (hα : 0 < α) (x : ℝ) : HasDerivAt
      (fun σ' ↦ Real.log (β + generalizedNormalPDFReal μ σ' α x))
      (epDistortedScoreSigma β μ σ α x) σ :=
  hasDerivAt_log_add_comp_mul hβ (generalizedNormalPDFReal_pos hσ hα μ x)
    (hasDerivAt_generalizedNormalPDFReal_sigma hσ hα x)
/-- `epDistortedScoreAlpha` is the $\alpha$-derivative of $\log(\beta + f)$. -/
theorem hasDerivAt_log_add_generalizedNormalPDFReal_alpha {β μ σ α : ℝ}
    (hβ : 0 ≤ β) (hσ : 0 < σ) (hα : 0 < α) (x : ℝ) : HasDerivAt
      (fun α' ↦ Real.log (β + generalizedNormalPDFReal μ σ α' x))
      (epDistortedScoreAlpha β μ σ α x) α :=
  hasDerivAt_log_add_comp_mul hβ (generalizedNormalPDFReal_pos hσ hα μ x)
    (hasDerivAt_generalizedNormalPDFReal_alpha hσ hα x)
/-- Bridge to `mScoreVec` for $\log_q$ exponential power objectives on $x \ne \mu$. -/
theorem mScoreVec_realQLog_generalizedNormalPDFReal (q : ℝ) {μ σ α x : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hx : x ≠ μ) :
    mScoreVec (mObjective (realQLog q) fun z (θ : Fin 3 → ℝ) ↦
        generalizedNormalPDFReal (θ 0) (θ 1) (θ 2) z) x ![μ, σ, α] =
      epLogQScoreVec q μ σ α x := by
  ext j; fin_cases j
  · simpa [mScoreVec_apply] using (hasDerivAt_realQLog_generalizedNormalPDFReal_mu q hσ hα hx).deriv
  · simpa [mScoreVec_apply] using
      (hasDerivAt_realQLog_generalizedNormalPDFReal_sigma q hσ hα x).deriv
  · simpa [mScoreVec_apply] using
      (hasDerivAt_realQLog_generalizedNormalPDFReal_alpha q hσ hα x).deriv
/-- Bridge to `mScoreVec` for distorted $\log(\beta + \cdot)$ objectives on $x \ne \mu$. -/
theorem mScoreVec_log_add_generalizedNormalPDFReal {β μ σ α x : ℝ}
    (hβ : 0 ≤ β) (hσ : 0 < σ) (hα : 0 < α) (hx : x ≠ μ) :
    mScoreVec (mObjective (fun u ↦ Real.log (β + u)) fun z (θ : Fin 3 → ℝ) ↦
        generalizedNormalPDFReal (θ 0) (θ 1) (θ 2) z) x ![μ, σ, α] =
      epDistortedScoreVec β μ σ α x := by
  ext j; fin_cases j
  · simpa [mScoreVec_apply] using
      (hasDerivAt_log_add_generalizedNormalPDFReal_mu hβ hσ hα hx).deriv
  · simpa [mScoreVec_apply] using
      (hasDerivAt_log_add_generalizedNormalPDFReal_sigma hβ hσ hα x).deriv
  · simpa [mScoreVec_apply] using
      (hasDerivAt_log_add_generalizedNormalPDFReal_alpha hβ hσ hα x).deriv

private lemma generalizedNormalPDFReal_reflect (μ σ α x : ℝ) :
    generalizedNormalPDFReal μ σ α (2 * μ - x) = generalizedNormalPDFReal μ σ α x := by
  by_cases h : 0 < σ ∧ 0 < α
  · rw [generalizedNormalPDFReal_of_pos h.1 h.2, generalizedNormalPDFReal_of_pos h.1 h.2,
      show (2 * μ - x) - μ = -(x - μ) by ring, neg_div, abs_neg]
  · rw [generalizedNormalPDFReal_of_not_pos h, generalizedNormalPDFReal_of_not_pos h]
/-- Odd reflection symmetry of `epLogQScoreMu` around $x = \mu$. -/
theorem epLogQScoreMu_reflect (q μ σ α x : ℝ) :
    epLogQScoreMu q μ σ α (2 * μ - x) = -epLogQScoreMu q μ σ α x := by
  rw [epLogQScoreMu_apply, epLogQScoreMu_apply, generalizedNormalPDFReal_reflect,
    show (2 * μ - x) - μ = -(x - μ) by ring, abs_neg, Real.sign_neg]; ring
/-- Even reflection symmetry of `epLogQScoreSigma` around $x = \mu$. -/
theorem epLogQScoreSigma_reflect (q μ σ α x : ℝ) :
    epLogQScoreSigma q μ σ α (2 * μ - x) = epLogQScoreSigma q μ σ α x := by
  rw [epLogQScoreSigma_apply, epLogQScoreSigma_apply, generalizedNormalPDFReal_reflect,
    show (2 * μ - x) - μ = -(x - μ) by ring, abs_neg]
/-- Even reflection symmetry of `epLogQScoreAlpha` around $x = \mu$. -/
theorem epLogQScoreAlpha_reflect (q μ σ α x : ℝ) :
    epLogQScoreAlpha q μ σ α (2 * μ - x) = epLogQScoreAlpha q μ σ α x := by
  rw [epLogQScoreAlpha_apply, epLogQScoreAlpha_apply, generalizedNormalPDFReal_reflect,
    show (2 * μ - x) - μ = -(x - μ) by ring, abs_neg]
/-- Odd reflection symmetry of `epDistortedScoreMu` around $x = \mu$. -/
theorem epDistortedScoreMu_reflect (β μ σ α x : ℝ) :
    epDistortedScoreMu β μ σ α (2 * μ - x) = -epDistortedScoreMu β μ σ α x := by
  rw [epDistortedScoreMu_apply, epDistortedScoreMu_apply, generalizedNormalPDFReal_reflect,
    show (2 * μ - x) - μ = -(x - μ) by ring, abs_neg, Real.sign_neg]; ring
/-- Even reflection symmetry of `epDistortedScoreSigma` around $x = \mu$. -/
theorem epDistortedScoreSigma_reflect (β μ σ α x : ℝ) :
    epDistortedScoreSigma β μ σ α (2 * μ - x) = epDistortedScoreSigma β μ σ α x := by
  rw [epDistortedScoreSigma_apply, epDistortedScoreSigma_apply, generalizedNormalPDFReal_reflect,
    show (2 * μ - x) - μ = -(x - μ) by ring, abs_neg]
/-- Even reflection symmetry of `epDistortedScoreAlpha` around $x = \mu$. -/
theorem epDistortedScoreAlpha_reflect (β μ σ α x : ℝ) :
    epDistortedScoreAlpha β μ σ α (2 * μ - x) = epDistortedScoreAlpha β μ σ α x := by
  rw [epDistortedScoreAlpha_apply, epDistortedScoreAlpha_apply, generalizedNormalPDFReal_reflect,
    show (2 * μ - x) - μ = -(x - μ) by ring, abs_neg]
/-- Standardized-variable filter equivalence ($x \to +\infty \iff y = (x - \mu)/\sigma \to +\infty$,
Section 4.5, line 264). -/
theorem tendsto_standardized_atTop_iff {E : Type*} (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (g : ℝ → E)
    (l : Filter E) : Tendsto g atTop l ↔ Tendsto (fun y : ℝ ↦ g (μ + σ * y)) atTop l := by
  refine ⟨fun hg ↦ hg.comp (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hσ)),
    fun hy ↦ (hy.comp ((tendsto_atTop_add_const_right atTop (-μ)
      tendsto_id).atTop_div_const hσ)).congr fun x ↦ ?_⟩
  dsimp only [Function.comp_apply, id_eq]; congr 1; field_simp [hσ.ne']; ring

end DerivativesAndSymmetry

/-! ### 3. Table 1 (`\label{qvaluetable}`) and Table 2 (`\label{Dvaluetable}`) asymptotic limits -/

section TailLimits

private lemma tendsto_rpow_mul_exp_neg_atTop (p : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun u : ℝ ↦ u ^ p * Real.exp (-b * u)) atTop (𝓝 0) :=
  (isLittleO_rpow_exp_pos_mul_atTop p hb).tendsto_div_nhds_zero.congr fun u ↦ by
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
private lemma tendsto_rpow_mul_exp_pos_atTop (p : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun u : ℝ ↦ u ^ p * Real.exp (b * u)) atTop atTop := by
  have hgt : Tendsto (fun u : ℝ ↦ u ^ (-p) * Real.exp (-b * u)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_rpow_mul_exp_neg_atTop (-p) hb, by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu using
        mul_pos (Real.rpow_pos_of_pos hu (-p)) (Real.exp_pos _)⟩
  refine (tendsto_inv_nhdsGT_zero.comp hgt).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu; dsimp only [Function.comp_apply]
  rw [mul_inv, ← Real.rpow_neg hu.le, neg_neg, ← Real.exp_neg, neg_mul, neg_neg]
private lemma tendsto_mul_log_mul_exp_neg_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun u : ℝ ↦ u * Real.log u * Real.exp (-b * u)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_rpow_mul_exp_neg_atTop 2 hb)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hlog_le : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hu0.le (Real.log_nonneg hu)) (Real.exp_pos _).le),
    Real.rpow_two, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hu0.le) (Real.exp_pos _).le
private lemma tendsto_comp_standardized_rpow {E : Type*} (μ : ℝ) {σ α : ℝ} (hσ : 0 < σ)
    (hα : 0 < α) {g F : ℝ → E} {l : Filter E} (hF : Tendsto F atTop l)
    (heq : ∀ y : ℝ, 0 < y → g (μ + σ * y) = F (y ^ α)) : Tendsto g atTop l := by
  rw [tendsto_standardized_atTop_iff μ hσ]; refine (hF.comp (tendsto_rpow_atTop hα)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy using (heq y hy).symm
private lemma ep_pdf_const_pos {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    0 < α / (2 * σ * Real.Gamma α⁻¹) :=
  div_pos hα (mul_pos (by positivity) (Real.Gamma_pos_of_pos (inv_pos.mpr hα)))
private lemma ep_standardized_simpl (μ : ℝ) {σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    |(μ + σ * y) - μ| / σ = y ∧ Real.sign ((μ + σ * y) - μ) = 1 := by
  have hsub : (μ + σ * y) - μ = σ * y := by ring
  rw [hsub, abs_of_pos (mul_pos hσ hy), mul_div_cancel_left₀ y hσ.ne',
    Real.sign_of_pos (mul_pos hσ hy)]; exact ⟨rfl, rfl⟩
private lemma ep_pdf_rpow_at_standardized (q μ : ℝ) {σ α y : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hy : 0 < y) : (generalizedNormalPDFReal μ σ α (μ + σ * y)) ^ (1 - q) =
      (α / (2 * σ * Real.Gamma α⁻¹)) ^ (1 - q) * Real.exp (-(1 - q) * y ^ α) := by
  rw [generalizedNormalPDFReal_of_pos hσ hα,
    show (μ + σ * y - μ) / σ = y by field_simp [hσ.ne']; ring, abs_of_pos hy,
    Real.mul_rpow (ep_pdf_const_pos hσ hα).le (Real.exp_pos _).le, ← Real.exp_mul,
    show -(y ^ α) * (1 - q) = -(1 - q) * y ^ α by ring]
private lemma epLogQScoreMu_at_standardized (q μ : ℝ) {σ α y : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hy : 0 < y) : epLogQScoreMu q μ σ α (μ + σ * y) =
      ((α / (2 * σ * Real.Gamma α⁻¹)) ^ (1 - q) * (α / σ)) *
        ((y ^ α) ^ (1 - α⁻¹) * Real.exp (-(1 - q) * y ^ α)) := by
  obtain ⟨h1, h2⟩ := ep_standardized_simpl μ hσ hy
  have hrp : y ^ (α - 1) = (y ^ α) ^ (1 - α⁻¹) := by
    rw [← Real.rpow_mul hy.le, mul_sub, mul_one, mul_inv_cancel₀ hα.ne']
  rw [epLogQScoreMu_apply, ep_pdf_rpow_at_standardized q μ hσ hα hy, h1, h2, hrp]; ring
private lemma epLogQScoreSigma_at_standardized (q μ : ℝ) {σ α y : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hy : 0 < y) : epLogQScoreSigma q μ σ α (μ + σ * y) =
      (α / (2 * σ * Real.Gamma α⁻¹)) ^ (1 - q) * Real.exp (-(1 - q) * y ^ α) *
        (-1 / σ + (α / σ) * y ^ α) := by
  obtain ⟨h1, _⟩ := ep_standardized_simpl μ hσ hy
  rw [epLogQScoreSigma_apply, ep_pdf_rpow_at_standardized q μ hσ hα hy, h1]
private lemma epLogQScoreAlpha_at_standardized (q μ : ℝ) {σ α y : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hy : 0 < y) : epLogQScoreAlpha q μ σ α (μ + σ * y) =
      (α / (2 * σ * Real.Gamma α⁻¹)) ^ (1 - q) * Real.exp (-(1 - q) * y ^ α) *
        ((1 / α + Real.digamma α⁻¹ / α ^ 2) - α⁻¹ * (y ^ α * Real.log (y ^ α))) := by
  obtain ⟨h1, _⟩ := ep_standardized_simpl μ hσ hy
  have hylog : y ^ α * Real.log y = α⁻¹ * (y ^ α * Real.log (y ^ α)) := by
    rw [Real.log_rpow hy]; field_simp [hα.ne']
  rw [epLogQScoreAlpha_apply, ep_pdf_rpow_at_standardized q μ hσ hα hy, h1, hylog]
private lemma tendsto_paperDisplayedLogQScoreMu_nhds (q μ : ℝ) {σ α L : ℝ} (hσ : 0 < σ)
    (h : Tendsto (epLogQScoreMu q μ σ α) atTop (𝓝 L)) :
    Tendsto (paperDisplayedLogQScoreMu q μ σ α) atTop (𝓝 (-σ * L)) := by
  refine (h.const_mul (-σ)).congr' ?_; filter_upwards [eventually_gt_atTop μ] with x hx using
    (paperDisplayedLogQScoreMu_eq_neg_sigma_mul q hσ α hx).symm
private lemma tendsto_paperDisplayedLogQScoreMu_atBot (q μ : ℝ) {σ α : ℝ} (hσ : 0 < σ)
    (h : Tendsto (epLogQScoreMu q μ σ α) atTop atTop) :
    Tendsto (paperDisplayedLogQScoreMu q μ σ α) atTop atBot := by
  refine (h.const_mul_atTop_of_neg (neg_lt_zero.mpr hσ)).congr' ?_
  filter_upwards [eventually_gt_atTop μ] with x hx using
    (paperDisplayedLogQScoreMu_eq_neg_sigma_mul q hσ α hx).symm

/-- Table 1 ($q < 1$, including $0 < q < 1$): `epLogQScoreMu` tends to $0$ as $x \to +\infty$. -/
theorem tendsto_epLogQScoreMu_atTop_of_lt_one {q : ℝ} (hq : q < 1) (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) : Tendsto (epLogQScoreMu q μ σ α) atTop (𝓝 0) := by
  have hF : Tendsto (fun u : ℝ ↦ ((α / (2 * σ * Real.Gamma α⁻¹)) ^ (1 - q) * (α / σ)) *
      (u ^ (1 - α⁻¹) * Real.exp (-(1 - q) * u))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_mul_exp_neg_atTop (1 - α⁻¹) (sub_pos.mpr hq)).const_mul _
  exact tendsto_comp_standardized_rpow μ hσ hα hF
    fun _ hy ↦ epLogQScoreMu_at_standardized q μ hσ hα hy
/-- Table 1 ($q < 1$): `paperDisplayedLogQScoreMu` tends to $0$ as $x \to +\infty$. -/
theorem tendsto_paperDisplayedLogQScoreMu_atTop_of_lt_one {q : ℝ} (hq : q < 1) (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) : Tendsto (paperDisplayedLogQScoreMu q μ σ α) atTop (𝓝 0) := by
  simpa using tendsto_paperDisplayedLogQScoreMu_nhds q μ hσ
    (tendsto_epLogQScoreMu_atTop_of_lt_one hq μ hσ hα)
/-- Table 1 ($q < 1$): `epLogQScoreSigma` tends to $0$ as $x \to +\infty$. -/
theorem tendsto_epLogQScoreSigma_atTop_of_lt_one {q : ℝ} (hq : q < 1) (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) : Tendsto (epLogQScoreSigma q μ σ α) atTop (𝓝 0) := by
  let C := (α / (2 * σ * Real.Gamma α⁻¹)) ^ (1 - q)
  refine tendsto_comp_standardized_rpow μ hσ hα
    (F := fun u ↦ C * ((-1 / σ) * (u ^ (0 : ℝ) * Real.exp (-(1 - q) * u)) +
      (α / σ) * (u ^ (1 : ℝ) * Real.exp (-(1 - q) * u)))) ?_ fun y hy ↦ ?_
  · simpa using (((tendsto_rpow_mul_exp_neg_atTop 0 (sub_pos.mpr hq)).const_mul (-1 / σ)).add
      ((tendsto_rpow_mul_exp_neg_atTop 1 (sub_pos.mpr hq)).const_mul (α / σ))).const_mul C
  · rw [epLogQScoreSigma_at_standardized q μ hσ hα hy, Real.rpow_zero, Real.rpow_one]; ring
/-- Table 1 ($q < 1$): `epLogQScoreAlpha` tends to $0$ as $x \to +\infty$. -/
theorem tendsto_epLogQScoreAlpha_atTop_of_lt_one {q : ℝ} (hq : q < 1) (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) : Tendsto (epLogQScoreAlpha q μ σ α) atTop (𝓝 0) := by
  let C := (α / (2 * σ * Real.Gamma α⁻¹)) ^ (1 - q)
  let K := 1 / α + Real.digamma α⁻¹ / α ^ 2
  refine tendsto_comp_standardized_rpow μ hσ hα
    (F := fun u ↦ C * (K * (u ^ (0 : ℝ) * Real.exp (-(1 - q) * u)) -
      α⁻¹ * (u * Real.log u * Real.exp (-(1 - q) * u)))) ?_ fun y hy ↦ ?_
  · simpa using (((tendsto_rpow_mul_exp_neg_atTop 0 (sub_pos.mpr hq)).const_mul K).sub
      ((tendsto_mul_log_mul_exp_neg_atTop (sub_pos.mpr hq)).const_mul α⁻¹)).const_mul C
  · rw [epLogQScoreAlpha_at_standardized q μ hσ hα hy, Real.rpow_zero]; dsimp only [C, K]; ring
/-- Table 1 ($q < 1$): `epLogQScoreVec` tends to $0$ as $x \to +\infty$. -/
theorem tendsto_epLogQScoreVec_atTop_nhds_zero_of_lt_one {q : ℝ} (hq : q < 1) (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) : Tendsto (epLogQScoreVec q μ σ α) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun j ↦ ?_; fin_cases j
  exacts [tendsto_epLogQScoreMu_atTop_of_lt_one hq μ hσ hα,
    tendsto_epLogQScoreSigma_atTop_of_lt_one hq μ hσ hα,
    tendsto_epLogQScoreAlpha_atTop_of_lt_one hq μ hσ hα]
/-- Table 1 ($q = 1, \alpha = 1$): `epLogQScoreMu 1 μ σ 1` converges to $1 / \sigma$. -/
theorem tendsto_epLogQScoreMu_one_one_atTop (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (epLogQScoreMu 1 μ σ 1) atTop (𝓝 (1 / σ)) := by
  refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_gt_atTop μ] with x hx
  simp only [epLogQScoreMu_apply, sub_self, Real.rpow_zero, Real.sign_of_pos (sub_pos.mpr hx)]
  field_simp [hσ.ne']
/-- Table 1 ($q = 1, \alpha = 1$): `paperDisplayedLogQScoreMu 1 μ σ α` converges to $-\alpha$. -/
theorem tendsto_paperDisplayedLogQScoreMu_one_one_atTop (μ : ℝ) {σ α : ℝ} (hσ : 0 < σ)
    (hα : α = 1) : Tendsto (paperDisplayedLogQScoreMu 1 μ σ α) atTop (𝓝 (-α)) := by
  subst hα; have h := tendsto_paperDisplayedLogQScoreMu_nhds 1 μ hσ
    (tendsto_epLogQScoreMu_one_one_atTop μ hσ)
  rwa [show -σ * (1 / σ) = -(1 : ℝ) by field_simp [hσ.ne']] at h
/-- Table 1 ($q = 1, \alpha < 1$, including $0 < \alpha < 1$): `epLogQScoreMu 1 μ σ α` $\to 0$. -/
theorem tendsto_epLogQScoreMu_one_atTop_of_lt_one (μ : ℝ) {σ α : ℝ} (hσ : 0 < σ) (hα1 : α < 1) :
    Tendsto (epLogQScoreMu 1 μ σ α) atTop (𝓝 0) := by
  rw [tendsto_standardized_atTop_iff μ hσ]
  have hlim : Tendsto (fun y : ℝ ↦ (α / σ) * y ^ (α - 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop (neg_pos.mpr (sub_neg.mpr hα1))).const_mul _
  refine hlim.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  obtain ⟨h1, h2⟩ := ep_standardized_simpl μ hσ hy
  rw [epLogQScoreMu_apply, sub_self, Real.rpow_zero, one_mul, h1, h2, mul_one]
/-- Table 1 ($q = 1, \alpha < 1$): `paperDisplayedLogQScoreMu 1 μ σ α` converges to $0$. -/
theorem tendsto_paperDisplayedLogQScoreMu_one_atTop_of_lt_one (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα1 : α < 1) : Tendsto (paperDisplayedLogQScoreMu 1 μ σ α) atTop (𝓝 0) := by
  simpa using tendsto_paperDisplayedLogQScoreMu_nhds 1 μ hσ
    (tendsto_epLogQScoreMu_one_atTop_of_lt_one μ hσ hα1)
/-- Table 1 ($q = 1, \alpha > 1$): `epLogQScoreMu 1 μ σ α` diverges to $+\infty$ (`atTop`). -/
theorem tendsto_epLogQScoreMu_one_atTop_of_one_lt (μ : ℝ) {σ α : ℝ} (hσ : 0 < σ) (hα1 : 1 < α) :
    Tendsto (epLogQScoreMu 1 μ σ α) atTop atTop := by
  rw [tendsto_standardized_atTop_iff μ hσ]
  refine ((tendsto_rpow_atTop (sub_pos.mpr hα1)).const_mul_atTop'
    (div_pos (zero_lt_one.trans hα1) hσ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  obtain ⟨h1, h2⟩ := ep_standardized_simpl μ hσ hy
  rw [epLogQScoreMu_apply, sub_self, Real.rpow_zero, one_mul, h1, h2, mul_one]
/-- Table 1 ($q = 1, \alpha > 1$): `paperDisplayedLogQScoreMu 1 μ σ α` diverges to $-\infty$. -/
theorem tendsto_paperDisplayedLogQScoreMu_one_atTop_of_one_lt (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα1 : 1 < α) : Tendsto (paperDisplayedLogQScoreMu 1 μ σ α) atTop atBot :=
  tendsto_paperDisplayedLogQScoreMu_atBot 1 μ hσ
    (tendsto_epLogQScoreMu_one_atTop_of_one_lt μ hσ hα1)
/-- Table 1 ($q = 1$, all $\alpha > 0$): `epLogQScoreSigma 1 μ σ α` diverges to $+\infty$. -/
theorem tendsto_epLogQScoreSigma_one_atTop (μ : ℝ) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    Tendsto (epLogQScoreSigma 1 μ σ α) atTop atTop :=
  tendsto_comp_standardized_rpow μ hσ hα (F := fun u ↦ -1 / σ + (α / σ) * u)
    (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop (div_pos hα hσ))) fun y hy ↦ by
      rw [epLogQScoreSigma_at_standardized 1 μ hσ hα hy]; simp
/-- Table 1 ($q = 1$, all $\alpha > 0$): `epLogQScoreAlpha 1 μ σ α` diverges to $-\infty$. -/
theorem tendsto_epLogQScoreAlpha_one_atTop (μ : ℝ) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    Tendsto (epLogQScoreAlpha 1 μ σ α) atTop atBot := by
  let K := 1 / α + Real.digamma α⁻¹ / α ^ 2
  refine tendsto_comp_standardized_rpow μ hσ hα (F := fun u ↦ K + (-α⁻¹) * (u * Real.log u))
    (tendsto_const_nhds.add_atBot ((tendsto_id.atTop_mul_atTop₀
      Real.tendsto_log_atTop).const_mul_atTop_of_neg (neg_lt_zero.mpr (inv_pos.mpr hα)))) fun y hy ↦
    by rw [epLogQScoreAlpha_at_standardized 1 μ hσ hα hy]; simp [K]; ring
/-- Table 1 ($q > 1$, all $\alpha > 0$): `epLogQScoreMu q μ σ α` diverges to $+\infty$. -/
theorem tendsto_epLogQScoreMu_atTop_of_one_lt {q : ℝ} (hq : 1 < q) (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) : Tendsto (epLogQScoreMu q μ σ α) atTop atTop := by
  have hC : 0 < (α / (2 * σ * Real.Gamma α⁻¹)) ^ (1 - q) * (α / σ) :=
    mul_pos (Real.rpow_pos_of_pos (ep_pdf_const_pos hσ hα) _) (div_pos hα hσ)
  refine tendsto_comp_standardized_rpow μ hσ hα
    ((tendsto_rpow_mul_exp_pos_atTop (1 - α⁻¹) (sub_pos.mpr hq)).const_mul_atTop' hC) fun y hy ↦ ?_
  rw [epLogQScoreMu_at_standardized q μ hσ hα hy, show -(1 - q) = q - 1 by ring]
/-- Table 1 ($q > 1$, all $\alpha > 0$): `paperDisplayedLogQScoreMu q μ σ α` tends to $-\infty$. -/
theorem tendsto_paperDisplayedLogQScoreMu_atTop_of_one_lt {q : ℝ} (hq : 1 < q) (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) : Tendsto (paperDisplayedLogQScoreMu q μ σ α) atTop atBot :=
  tendsto_paperDisplayedLogQScoreMu_atBot q μ hσ
    (tendsto_epLogQScoreMu_atTop_of_one_lt hq μ hσ hα)
/-- Table 1 ($q > 1$, all $\alpha > 0$): `epLogQScoreSigma q μ σ α` diverges to $+\infty$. -/
theorem tendsto_epLogQScoreSigma_atTop_of_one_lt {q : ℝ} (hq : 1 < q) (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) : Tendsto (epLogQScoreSigma q μ σ α) atTop atTop := by
  have hC : 0 < (α / (2 * σ * Real.Gamma α⁻¹)) ^ (1 - q) :=
    Real.rpow_pos_of_pos (ep_pdf_const_pos hσ hα) _
  refine tendsto_comp_standardized_rpow μ hσ hα
    (((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hq))).const_mul_atTop'
      hC).atTop_mul_atTop₀ ((tendsto_const_nhds (x := -1 / σ)).add_atTop
        (tendsto_id.const_mul_atTop (div_pos hα hσ)))) fun y hy ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [epLogQScoreSigma_at_standardized q μ hσ hα hy, show -(1 - q) = q - 1 by ring]
/-- Table 1 ($q > 1$, all $\alpha > 0$): `epLogQScoreAlpha q μ σ α` diverges to $-\infty$. -/
theorem tendsto_epLogQScoreAlpha_atTop_of_one_lt {q : ℝ} (hq : 1 < q) (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) : Tendsto (epLogQScoreAlpha q μ σ α) atTop atBot := by
  let C := (α / (2 * σ * Real.Gamma α⁻¹)) ^ (1 - q)
  let K := 1 / α + Real.digamma α⁻¹ / α ^ 2
  have hC : 0 < C := Real.rpow_pos_of_pos (ep_pdf_const_pos hσ hα) _
  have hulog : Tendsto (fun u : ℝ ↦ α⁻¹ * (u * Real.log u) - K) atTop atTop :=
    ((tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop).const_mul_atTop (inv_pos.mpr hα)
      ).atTop_add tendsto_const_nhds
  refine tendsto_comp_standardized_rpow μ hσ hα
    (F := fun u ↦ -((C * Real.exp ((q - 1) * u)) * (α⁻¹ * (u * Real.log u) - K)))
    (tendsto_neg_atTop_atBot.comp (((Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (sub_pos.mpr hq))).const_mul_atTop' hC).atTop_mul_atTop₀ hulog))
    fun y hy ↦ by
      rw [epLogQScoreAlpha_at_standardized q μ hσ hα hy, show -(1 - q) = q - 1 by ring]
      dsimp only [C, K]; ring
private lemma norm_distorted_mul_le {β f R : ℝ} (hβ : 0 < β) (hf : 0 < f) :
    ‖(f / (β + f)) * R‖ ≤ β⁻¹ * ‖f ^ (1 - (0 : ℝ)) * R‖ := by
  have hw0 : 0 ≤ f / (β + f) := div_nonneg hf.le (by linarith)
  have hw_le : f / (β + f) ≤ β⁻¹ * f := by
    rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_left hf.le hβ (by linarith)
  rw [norm_mul, Real.norm_of_nonneg hw0, sub_zero, Real.rpow_one, norm_mul,
    Real.norm_of_nonneg hf.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw_le (norm_nonneg R)
/-- Table 2 ($\beta > 0$, all $\alpha > 0$): `epDistortedScoreMu` tends to $0$. -/
theorem tendsto_epDistortedScoreMu_atTop_of_pos {β : ℝ} (hβ : 0 < β) (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) : Tendsto (epDistortedScoreMu β μ σ α) atTop (𝓝 0) :=
  squeeze_zero_norm (fun x ↦ norm_distorted_mul_le hβ (generalizedNormalPDFReal_pos hσ hα μ x))
    (by simpa using (tendsto_epLogQScoreMu_atTop_of_lt_one zero_lt_one μ hσ hα).norm.const_mul β⁻¹)
/-- Table 2 ($\beta > 0$, all $\alpha > 0$): `paperDisplayedDistortedScoreMu` tends to $0$. -/
theorem tendsto_paperDisplayedDistortedScoreMu_atTop_of_pos {β : ℝ} (hβ : 0 < β) (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) : Tendsto (paperDisplayedDistortedScoreMu β μ σ α) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x ↦ -σ * epDistortedScoreMu β μ σ α x) atTop (𝓝 0) := by
    simpa using (tendsto_epDistortedScoreMu_atTop_of_pos hβ μ hσ hα).const_mul (-σ)
  refine hlim.congr' ?_; filter_upwards [eventually_gt_atTop μ] with x hx using
    (paperDisplayedDistortedScoreMu_eq_neg_sigma_mul β hσ α hx).symm
/-- Table 2 ($\beta > 0$, all $\alpha > 0$): `epDistortedScoreSigma` tends to $0$. -/
theorem tendsto_epDistortedScoreSigma_atTop_of_pos {β : ℝ} (hβ : 0 < β) (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) : Tendsto (epDistortedScoreSigma β μ σ α) atTop (𝓝 0) :=
  squeeze_zero_norm (fun x ↦ norm_distorted_mul_le hβ (generalizedNormalPDFReal_pos hσ hα μ x))
    (by simpa using
      (tendsto_epLogQScoreSigma_atTop_of_lt_one zero_lt_one μ hσ hα).norm.const_mul β⁻¹)
/-- Table 2 ($\beta > 0$, all $\alpha > 0$): `epDistortedScoreAlpha` tends to $0$. -/
theorem tendsto_epDistortedScoreAlpha_atTop_of_pos {β : ℝ} (hβ : 0 < β) (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) : Tendsto (epDistortedScoreAlpha β μ σ α) atTop (𝓝 0) :=
  squeeze_zero_norm (fun x ↦ norm_distorted_mul_le hβ (generalizedNormalPDFReal_pos hσ hα μ x))
    (by simpa using
      (tendsto_epLogQScoreAlpha_atTop_of_lt_one zero_lt_one μ hσ hα).norm.const_mul β⁻¹)
/-- Table 2 ($\beta > 0$, all $\alpha > 0$): `epDistortedScoreVec` tends to $0$. -/
theorem tendsto_epDistortedScoreVec_atTop_nhds_zero_of_pos {β : ℝ} (hβ : 0 < β) (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) : Tendsto (epDistortedScoreVec β μ σ α) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun j ↦ ?_; fin_cases j
  exacts [tendsto_epDistortedScoreMu_atTop_of_pos hβ μ hσ hα,
    tendsto_epDistortedScoreSigma_atTop_of_pos hβ μ hσ hα,
    tendsto_epDistortedScoreAlpha_atTop_of_pos hβ μ hσ hα]
/-- Table 2 ($\beta = 0, \alpha = 1$): `epDistortedScoreMu 0 μ σ 1` converges to $1 / \sigma$. -/
theorem tendsto_epDistortedScoreMu_zero_one_atTop (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (epDistortedScoreMu 0 μ σ 1) atTop (𝓝 (1 / σ)) := by
  simpa only [funext (epDistortedScoreMu_zero hσ zero_lt_one μ)] using
    tendsto_epLogQScoreMu_one_one_atTop μ hσ
/-- Table 2 ($\beta = 0, 0 < \alpha < 1$): `epDistortedScoreMu 0 μ σ α` converges to $0$. -/
theorem tendsto_epDistortedScoreMu_zero_atTop_of_lt_one (μ : ℝ) {σ α : ℝ} (hσ : 0 < σ)
    (hα0 : 0 < α) (hα1 : α < 1) : Tendsto (epDistortedScoreMu 0 μ σ α) atTop (𝓝 0) := by
  simpa only [funext (epDistortedScoreMu_zero hσ hα0 μ)] using
    tendsto_epLogQScoreMu_one_atTop_of_lt_one μ hσ hα1
/-- Table 2 ($\beta = 0, \alpha > 1$): `epDistortedScoreMu 0 μ σ α` diverges to $+\infty$. -/
theorem tendsto_epDistortedScoreMu_zero_atTop_of_one_lt (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα1 : 1 < α) : Tendsto (epDistortedScoreMu 0 μ σ α) atTop atTop := by
  simpa only [funext (epDistortedScoreMu_zero hσ (zero_lt_one.trans hα1) μ)] using
    tendsto_epLogQScoreMu_one_atTop_of_one_lt μ hσ hα1
/-- Table 2 ($\beta = 0$, all $\alpha > 0$): `epDistortedScoreSigma 0 μ σ α` tends to $+\infty$. -/
theorem tendsto_epDistortedScoreSigma_zero_atTop (μ : ℝ) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    Tendsto (epDistortedScoreSigma 0 μ σ α) atTop atTop := by
  simpa only [funext (epDistortedScoreSigma_zero hσ hα μ)] using
    tendsto_epLogQScoreSigma_one_atTop μ hσ hα
/-- Table 2 ($\beta = 0$, all $\alpha > 0$): `epDistortedScoreAlpha 0 μ σ α` tends to $-\infty$. -/
theorem tendsto_epDistortedScoreAlpha_zero_atTop (μ : ℝ) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    Tendsto (epDistortedScoreAlpha 0 μ σ α) atTop atBot := by
  simpa only [funext (epDistortedScoreAlpha_zero hσ hα μ)] using
    tendsto_epLogQScoreAlpha_one_atTop μ hσ hα

/-! ### 4. Headline `iff` robustness characterizations (Section 4.5, line 264) -/

private lemma not_tendsto_nhds_of_tendsto_atTop_real {g : ℝ → ℝ}
    (htop : Tendsto g atTop atTop) (L : ℝ) : ¬ Tendsto g atTop (𝓝 L) := fun hL ↦ by
  obtain ⟨x, hx1, hx2⟩ := ((htop.eventually_gt_atTop (L + 1)).and
    (hL.eventually (Iio_mem_nhds (lt_add_one L)))).exists
  exact lt_irrefl _ (hx1.trans hx2)
/-- Headline $\log_q$ score robustness (`arXiv:2102.03262v1`, line 264): for $\sigma > 0,
\alpha > 0$, `epLogQScoreVec q μ σ α` converges as $x \to +\infty$ iff $q < 1$ (with limit $0$). -/
theorem exists_tendsto_epLogQScoreVec_atTop_iff_lt_one (q μ : ℝ) {σ α : ℝ} (hσ : 0 < σ)
    (hα : 0 < α) : (∃ L : Fin 3 → ℝ, Tendsto (epLogQScoreVec q μ σ α) atTop (𝓝 L)) ↔ q < 1 := by
  refine ⟨fun ⟨L, hL⟩ ↦ ?_,
    fun hq ↦ ⟨0, tendsto_epLogQScoreVec_atTop_nhds_zero_of_lt_one hq μ hσ hα⟩⟩
  rw [tendsto_pi_nhds] at hL; by_contra hnot; rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hgt
  · exact not_tendsto_nhds_of_tendsto_atTop_real
      (tendsto_epLogQScoreSigma_one_atTop μ hσ hα) (L 1) (hL 1)
  · exact not_tendsto_nhds_of_tendsto_atTop_real
      (tendsto_epLogQScoreSigma_atTop_of_one_lt hgt μ hσ hα) (L 1) (hL 1)
/-- Componentwise $\log_q$ score robustness `iff`. -/
theorem exists_tendsto_epLogQScore_components_atTop_iff_lt_one (q μ : ℝ) {σ α : ℝ} (hσ : 0 < σ)
    (hα : 0 < α) : ((∃ Lμ : ℝ, Tendsto (epLogQScoreMu q μ σ α) atTop (𝓝 Lμ)) ∧
      (∃ Lσ : ℝ, Tendsto (epLogQScoreSigma q μ σ α) atTop (𝓝 Lσ)) ∧
      (∃ Lα : ℝ, Tendsto (epLogQScoreAlpha q μ σ α) atTop (𝓝 Lα))) ↔ q < 1 := by
  rw [← exists_tendsto_epLogQScoreVec_atTop_iff_lt_one q μ hσ hα]
  refine ⟨fun ⟨⟨Lμ, hμ⟩, ⟨Lσ, hσ'⟩, ⟨Lα, hα'⟩⟩ ↦ ⟨![Lμ, Lσ, Lα], tendsto_pi_nhds.mpr fun j ↦ ?_⟩,
    fun ⟨L, hL⟩ ↦ by rw [tendsto_pi_nhds] at hL; exact ⟨⟨L 0, hL 0⟩, ⟨L 1, hL 1⟩, ⟨L 2, hL 2⟩⟩⟩
  fin_cases j <;> assumption
/-- Headline distorted log-score robustness (`arXiv:2102.03262v1`, line 264): for $\sigma > 0,
\alpha > 0, \beta \ge 0$, `epDistortedScoreVec` converges at $+\infty$ iff $\beta > 0$. -/
theorem exists_tendsto_epDistortedScoreVec_atTop_iff_pos {β : ℝ} (hβ : 0 ≤ β) (μ : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) :
    (∃ L : Fin 3 → ℝ, Tendsto (epDistortedScoreVec β μ σ α) atTop (𝓝 L)) ↔ 0 < β := by
  refine ⟨fun ⟨L, hL⟩ ↦ ?_,
    fun hp ↦ ⟨0, tendsto_epDistortedScoreVec_atTop_nhds_zero_of_pos hp μ hσ hα⟩⟩
  rw [tendsto_pi_nhds] at hL; rcases eq_or_lt_of_le hβ with rfl | hpos
  · exact (not_tendsto_nhds_of_tendsto_atTop_real
      (tendsto_epDistortedScoreSigma_zero_atTop μ hσ hα) (L 1) (hL 1)).elim
  · exact hpos
/-- Componentwise distorted log-score robustness `iff` for $\beta \ge 0, \sigma > 0, \alpha > 0$. -/
theorem exists_tendsto_epDistortedScore_components_atTop_iff_pos {β : ℝ} (hβ : 0 ≤ β) (μ : ℝ)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    ((∃ Lμ : ℝ, Tendsto (epDistortedScoreMu β μ σ α) atTop (𝓝 Lμ)) ∧
      (∃ Lσ : ℝ, Tendsto (epDistortedScoreSigma β μ σ α) atTop (𝓝 Lσ)) ∧
      (∃ Lα : ℝ, Tendsto (epDistortedScoreAlpha β μ σ α) atTop (𝓝 Lα))) ↔ 0 < β := by
  rw [← exists_tendsto_epDistortedScoreVec_atTop_iff_pos hβ μ hσ hα]
  refine ⟨fun ⟨⟨Lμ, hμ⟩, ⟨Lσ, hσ'⟩, ⟨Lα, hα'⟩⟩ ↦ ⟨![Lμ, Lσ, Lα], tendsto_pi_nhds.mpr fun j ↦ ?_⟩,
    fun ⟨L, hL⟩ ↦ by rw [tendsto_pi_nhds] at hL; exact ⟨⟨L 0, hL 0⟩, ⟨L 1, hL 1⟩, ⟨L 2, hL 2⟩⟩⟩
  fin_cases j <;> assumption
private lemma tendsto_epLogQScoreVec_reflect_imp {l₁ l₂ : Filter ℝ} (q μ σ α : ℝ)
    (hrefl : Tendsto (fun x : ℝ ↦ 2 * μ - x) l₂ l₁)
    (h : ∃ L : Fin 3 → ℝ, Tendsto (epLogQScoreVec q μ σ α) l₁ (𝓝 L)) :
    ∃ L : Fin 3 → ℝ, Tendsto (epLogQScoreVec q μ σ α) l₂ (𝓝 L) := by
  obtain ⟨L, hL⟩ := h; rw [tendsto_pi_nhds] at hL
  refine ⟨![-L 0, L 1, L 2], tendsto_pi_nhds.mpr fun j ↦ ?_⟩; fin_cases j
  · exact (((hL 0).comp hrefl).neg).congr fun x ↦
      neg_eq_iff_eq_neg.mpr (epLogQScoreMu_reflect q μ σ α x)
  · exact ((hL 1).comp hrefl).congr fun x ↦ epLogQScoreSigma_reflect q μ σ α x
  · exact ((hL 2).comp hrefl).congr fun x ↦ epLogQScoreAlpha_reflect q μ σ α x
/-- Reflection corollary (line 235): `epLogQScoreVec` converges at $-\infty$ iff at $+\infty$. -/
theorem exists_tendsto_epLogQScoreVec_atBot_iff_atTop (q μ σ α : ℝ) :
    (∃ L : Fin 3 → ℝ, Tendsto (epLogQScoreVec q μ σ α) atBot (𝓝 L)) ↔
      (∃ L : Fin 3 → ℝ, Tendsto (epLogQScoreVec q μ σ α) atTop (𝓝 L)) :=
  ⟨tendsto_epLogQScoreVec_reflect_imp q μ σ α (by
      simpa [sub_eq_add_neg] using (tendsto_const_nhds (x := 2 * μ)).add_atBot
        tendsto_neg_atTop_atBot),
    tendsto_epLogQScoreVec_reflect_imp q μ σ α (by
      simpa [sub_eq_add_neg] using (tendsto_const_nhds (x := 2 * μ)).add_atTop
        tendsto_neg_atBot_atTop)⟩

end TailLimits

end Papers.arxiv_2102_03262
