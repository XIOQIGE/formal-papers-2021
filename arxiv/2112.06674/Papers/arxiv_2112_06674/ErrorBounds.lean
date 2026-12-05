module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan T. R. Rosenman, Santiago Olivella,
   "Recalibration of Predictive Models as Approximate Probabilistic Updates", arXiv:2112.06674,
   https://arxiv.org/abs/2112.06674. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
* Authors: Evan T. R. Rosenman, Santiago Olivella
* Title: Recalibration of Predictive Models as Approximate Probabilistic Updates
* Source: arXiv:2112.06674 (v1), https://arxiv.org/abs/2112.06674
* Copyright: Copyright © 2021 Evan T. R. Rosenman, Santiago Olivella. Retained under CC BY 4.0.
* License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
* Disclaimer of warranties: Provided "as-is" without warranty under Section 5 of CC BY 4.0.
* Modification notice: Lean 4 formalization adapted from the arXiv preprint above.
* Non-endorsement: The original authors do not endorse this adaptation.
-/

public import PaperLib.Probability.AntiConcentration.PoissonBinomial
public import Papers.arxiv_2112_06674.PosteriorBounds

/-!
# Finite-Sample Error Bounds, Sensitivity, and Variance Maximality (`arXiv:2112.06674v1`)

This module formalizes the finite-sample bounds in Section 3.2 (Inequality (4)
`\label{eq:double-bounds}` and the variance-maximality characterization at $p_j = 1/2$) and
Appendix D (`\label{sec:prfThm3}`: relative deviation bound on $|\alpha - \phi_i| / \phi_i$, exact
second-order Taylor expansion of $\tilde p_i - p_i^\star$, uniform $1/4$ sensitivity bound, and
finite-sample ratio-gap error bound) of Rosenman and Olivella (`arXiv:2112.06674v1`).

## Main definitions and results

* `Papers.arxiv_2112_06674.lowerRatioBound`, `Papers.arxiv_2112_06674.upperRatioBound`:
  the outer Poisson–Binomial consecutive-mass ratios
  $L(p, D) = \mathbb{P}(S = D + 1) / \mathbb{P}(S = D)$ and
  $U(p, D) = \mathbb{P}(S = D) / \mathbb{P}(S = D - 1)$ bounding all leave-one-out ratios $\phi_i$
  and the logit-shift multiplier $\alpha$.
* `Papers.arxiv_2112_06674.double_bounds_alpha_and_phi`:
  Inequality (4) (`\label{eq:double-bounds}`, Section 3.2, lines 194–198),
  $L(p, D) \le \min_i \phi_i \le \alpha \le \max_i \phi_i \le U(p, D)$.
* `Papers.arxiv_2112_06674.abs_logitShiftAlpha_sub_leaveOneOutRatioPhi_div_le`:
  the relative error bound on $|\alpha - \phi_i| / \phi_i$ in Appendix D (line 364).
* `Papers.arxiv_2112_06674.logitShiftSensitivity`,
  `Papers.arxiv_2112_06674.abs_logitShiftSensitivity_le_quarter`,
  `Papers.arxiv_2112_06674.logitShiftScore_sub_posteriorScore_taylor`:
  the exact second-order Taylor decomposition of $\tilde p_i - p_i^\star$ around $\phi_i$
  (Appendix D, lines 376–381) and the uniform bound
  $|(1 - p_i) p_i \phi_i / (p_i + \phi_i - p_i \phi_i)^2| \le 1/4$ (Appendix D, line 384).
* `Papers.arxiv_2112_06674.abs_logitShiftScore_sub_posteriorScore_le_quarter_mul_ratio_gap`:
  the exact finite-sample error bound
  $|\tilde p_i - p_i^\star| \le
  (1 / 4) (\mathbb{P}(S = D)^2 / (\mathbb{P}(S = D - 1)\,\mathbb{P}(S = D + 1)) - 1)$.
* `Papers.arxiv_2112_06674.poissonBinomialMean`,
  `Papers.arxiv_2112_06674.poissonBinomialVar_le_card_div_four`,
  `Papers.arxiv_2112_06674.poissonBinomialVar_eq_card_div_four_iff`:
  the Poisson–Binomial mean $\mu = \sum_j p_j$ (Appendix D, line 366) and the proof that
  `ProbabilityTheory.poissonBinomialVar p` satisfies $\sigma^2 \le |\mathcal{V}| / 4$ with
  equality if and only if $p_j = 1/2$ for all $j \in \mathcal{V}$ (Section 3.2, line 237).
-/

public section

open scoped BigOperators ENNReal NNReal Real unitInterval
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2112_06674

/-! ### 1. Section 3.2: Inequality (4) and Appendix D relative bound -/

section DoubleBounds

variable {ι : Type*} [Fintype ι]

/-- The lower outer Poisson–Binomial consecutive-mass ratio
$L(p, D) = \mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D + 1) /
\mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D)$
from Theorem 2 and Inequality (4). -/
@[expose] noncomputable def lowerRatioBound (p : ι → unitInterval) (D : ℕ) : ℝ :=
  (TauCeti.Probability.poissonBinomialMeasure p).real {D + 1} /
    (TauCeti.Probability.poissonBinomialMeasure p).real {D}

/-- Unfolding formula for `lowerRatioBound`. -/
lemma lowerRatioBound_def (p : ι → unitInterval) (D : ℕ) :
    lowerRatioBound p D =
      (TauCeti.Probability.poissonBinomialMeasure p).real {D + 1} /
        (TauCeti.Probability.poissonBinomialMeasure p).real {D} :=
  rfl

/-- The upper outer Poisson–Binomial consecutive-mass ratio
$U(p, D) = \mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D) /
\mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D - 1)$
from Theorem 2 and Inequality (4). -/
@[expose] noncomputable def upperRatioBound (p : ι → unitInterval) (D : ℕ) : ℝ :=
  (TauCeti.Probability.poissonBinomialMeasure p).real {D} /
    (TauCeti.Probability.poissonBinomialMeasure p).real {D - 1}

/-- Unfolding formula for `upperRatioBound`. -/
lemma upperRatioBound_def (p : ι → unitInterval) (D : ℕ) :
    upperRatioBound p D =
      (TauCeti.Probability.poissonBinomialMeasure p).real {D} /
        (TauCeti.Probability.poissonBinomialMeasure p).real {D - 1} :=
  rfl

/-- Under $0 < p_k < 1$ and $D < |\iota|$, the lower outer ratio $L(p, D)$ is strictly positive. -/
theorem lowerRatioBound_pos {p : ι → unitInterval} (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1)
    {D : ℕ} (hD2 : D < Fintype.card ι) :
    0 < lowerRatioBound p D := by
  rw [lowerRatioBound_def]
  exact div_pos
    (poissonBinomialMeasure_real_singleton_pos hp (by omega))
    (poissonBinomialMeasure_real_singleton_pos hp hD2.le)

/-- Under $0 < p_k < 1$ and $D \le |\iota|$, the upper outer ratio $U(p, D)$ is strictly
positive. -/
theorem upperRatioBound_pos {p : ι → unitInterval} (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1)
    {D : ℕ} (hD2 : D ≤ Fintype.card ι) :
    0 < upperRatioBound p D := by
  rw [upperRatioBound_def]
  exact div_pos
    (poissonBinomialMeasure_real_singleton_pos hp hD2)
    (poissonBinomialMeasure_real_singleton_pos hp (by omega))

variable [DecidableEq ι]

/-- Theorem 2 restated in terms of `lowerRatioBound` and `upperRatioBound`: for every $i \in \iota$
and $1 \le D \le |\iota|$, $L(p, D) \le \phi_i \le U(p, D)$. -/
theorem lowerRatioBound_le_leaveOneOutRatioPhi_and_le_upperRatioBound {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D ≤ Fintype.card ι)
    (i : ι) :
    lowerRatioBound p D ≤ leaveOneOutRatioPhi p D i ∧
      leaveOneOutRatioPhi p D i ≤ upperRatioBound p D :=
  bounds_on_phi hp hD1 hD2 i

/-- The lower outer ratio $L(p, D)$ bounds $\min_{i \in \mathcal{V}} \phi_i$ from below
(first inequality of Inequality (4) `\label{eq:double-bounds}`). -/
theorem lowerRatioBound_le_inf'_leaveOneOutRatioPhi [Nonempty ι] {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D ≤ Fintype.card ι) :
    lowerRatioBound p D ≤
      Finset.univ.inf' Finset.univ_nonempty (leaveOneOutRatioPhi p D) :=
  (Finset.le_inf'_iff Finset.univ_nonempty (leaveOneOutRatioPhi p D)).mpr fun i _ ↦
    (bounds_on_phi hp hD1 hD2 i).1

/-- The upper outer ratio $U(p, D)$ bounds $\max_{i \in \mathcal{V}} \phi_i$ from above
(fourth inequality of Inequality (4) `\label{eq:double-bounds}`). -/
theorem sup'_leaveOneOutRatioPhi_le_upperRatioBound [Nonempty ι] {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D ≤ Fintype.card ι) :
    Finset.univ.sup' Finset.univ_nonempty (leaveOneOutRatioPhi p D) ≤
      upperRatioBound p D :=
  (Finset.sup'_le_iff Finset.univ_nonempty (leaveOneOutRatioPhi p D)).mpr fun i _ ↦
    (bounds_on_phi hp hD1 hD2 i).2

/-- **Inequality (4) (`\label{eq:double-bounds}`, Section 3.2, lines 194–198): Combined chain of
bounds on $\min_i \phi_i$, $\alpha$, and $\max_i \phi_i$.**
Combining Theorem 1 and Theorem 2, for
$0 < p_k < 1$ and $1 \le D < |\mathcal{V}|$:
$L(p, D) \le \min_i \phi_i \le \alpha \le \max_i \phi_i \le U(p, D)$. -/
theorem double_bounds_alpha_and_phi [Nonempty ι] {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D < Fintype.card ι) :
    lowerRatioBound p D ≤
        Finset.univ.inf' Finset.univ_nonempty (leaveOneOutRatioPhi p D) ∧
      Finset.univ.inf' Finset.univ_nonempty (leaveOneOutRatioPhi p D) ≤
        logitShiftAlpha (fun i ↦ (p i : ℝ)) (D : ℝ) ∧
      logitShiftAlpha (fun i ↦ (p i : ℝ)) (D : ℝ) ≤
        Finset.univ.sup' Finset.univ_nonempty (leaveOneOutRatioPhi p D) ∧
      Finset.univ.sup' Finset.univ_nonempty (leaveOneOutRatioPhi p D) ≤
        upperRatioBound p D := by
  have hα := bounds_on_alpha hp hD1 hD2
  exact ⟨lowerRatioBound_le_inf'_leaveOneOutRatioPhi hp hD1 hD2.le,
    hα.1, hα.2, sup'_leaveOneOutRatioPhi_le_upperRatioBound hp hD1 hD2.le⟩

omit [DecidableEq ι] in
/-- Outer bounds from Inequality (4) applied directly to the
logit-shift multiplier $\alpha$: $L(p, D) \le \alpha \le U(p, D)$. -/
theorem lowerRatioBound_le_logitShiftAlpha_and_le_upperRatioBound [Nonempty ι]
    {p : ι → unitInterval} (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D)
    (hD2 : D < Fintype.card ι) :
    lowerRatioBound p D ≤ logitShiftAlpha (fun i ↦ (p i : ℝ)) (D : ℝ) ∧
      logitShiftAlpha (fun i ↦ (p i : ℝ)) (D : ℝ) ≤ upperRatioBound p D := by
  classical
  rcases double_bounds_alpha_and_phi hp hD1 hD2 with ⟨h1, h2, h3, h4⟩
  exact ⟨h1.trans h2, h3.trans h4⟩

/-- The absolute deviation $|\alpha - \phi_i|$ is bounded above by the width $U(p, D) - L(p, D)$
of the outer interval in Inequality (4). -/
theorem abs_logitShiftAlpha_sub_leaveOneOutRatioPhi_le {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D < Fintype.card ι)
    (i : ι) :
    |logitShiftAlpha (fun j ↦ (p j : ℝ)) (D : ℝ) - leaveOneOutRatioPhi p D i| ≤
      upperRatioBound p D - lowerRatioBound p D := by
  have : Nonempty ι := ⟨i⟩
  rcases lowerRatioBound_le_logitShiftAlpha_and_le_upperRatioBound hp hD1 hD2 with ⟨hα1, hα2⟩
  rcases lowerRatioBound_le_leaveOneOutRatioPhi_and_le_upperRatioBound hp hD1 hD2.le i with
    ⟨hφ1, hφ2⟩
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **Relative deviation bound on $\alpha$ vs. $\phi_i$ (Appendix D `\label{sec:prfThm3}`,
line 364).**
Under the bounds of Inequality (4),
$|\alpha - \phi_i| / \phi_i \le (U(p, D) - L(p, D)) / L(p, D)$. -/
theorem abs_logitShiftAlpha_sub_leaveOneOutRatioPhi_div_le {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D < Fintype.card ι)
    (i : ι) :
    |logitShiftAlpha (fun j ↦ (p j : ℝ)) (D : ℝ) - leaveOneOutRatioPhi p D i| /
        leaveOneOutRatioPhi p D i ≤
      (upperRatioBound p D - lowerRatioBound p D) / lowerRatioBound p D := by
  have hL_pos : 0 < lowerRatioBound p D := lowerRatioBound_pos hp hD2
  rcases lowerRatioBound_le_leaveOneOutRatioPhi_and_le_upperRatioBound hp hD1 hD2.le i with
    ⟨hφ1, hφ2⟩
  have habs := abs_logitShiftAlpha_sub_leaveOneOutRatioPhi_le hp hD1 hD2 i
  calc
    |logitShiftAlpha (fun j ↦ (p j : ℝ)) (D : ℝ) - leaveOneOutRatioPhi p D i| /
        leaveOneOutRatioPhi p D i
      ≤ (upperRatioBound p D - lowerRatioBound p D) / leaveOneOutRatioPhi p D i :=
        div_le_div_of_nonneg_right habs (leaveOneOutRatioPhi_nonneg p D i)
    _ ≤ (upperRatioBound p D - lowerRatioBound p D) / lowerRatioBound p D :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr (hφ1.trans hφ2)) hL_pos hφ1

omit [DecidableEq ι] in
/-- Algebraic simplification of the outer relative ratio gap in Appendix D (lines 364 and 370):
$$\frac{U(p, D) - L(p, D)}{L(p, D)} =
\frac{\mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D)^2}
{\mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D - 1)\,\mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D + 1)}
- 1.$$ -/
theorem upperRatioBound_sub_lowerRatioBound_div_eq {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD2 : D < Fintype.card ι) :
    (upperRatioBound p D - lowerRatioBound p D) / lowerRatioBound p D =
      (TauCeti.Probability.poissonBinomialMeasure p).real {D} ^ 2 /
        ((TauCeti.Probability.poissonBinomialMeasure p).real {D - 1} *
          (TauCeti.Probability.poissonBinomialMeasure p).real {D + 1}) - 1 := by
  have hD_pos : 0 < (TauCeti.Probability.poissonBinomialMeasure p).real {D} :=
    poissonBinomialMeasure_real_singleton_pos hp hD2.le
  have hD_sub_pos : 0 < (TauCeti.Probability.poissonBinomialMeasure p).real {D - 1} :=
    poissonBinomialMeasure_real_singleton_pos hp (by omega)
  have hD_add_pos : 0 < (TauCeti.Probability.poissonBinomialMeasure p).real {D + 1} :=
    poissonBinomialMeasure_real_singleton_pos hp (by omega)
  rw [upperRatioBound_def, lowerRatioBound_def]
  field_simp [hD_pos.ne', hD_sub_pos.ne', hD_add_pos.ne']

end DoubleBounds

/-! ### 2. Appendix D: Taylor decomposition of $\tilde p_i - p_i^\star$ and sensitivity bound -/

section TaylorAndSensitivity

/-- The first-order relative sensitivity coefficient
$\frac{(1 - p_i) p_i \phi_i}{(p_i + \phi_i - p_i \phi_i)^2}$ appearing in the Taylor expansion of
$\tilde p_i = f(p_i, \alpha)$ around $\phi_i$ in Appendix D (lines 379–384). -/
@[expose] noncomputable def logitShiftSensitivity (q φ : ℝ) : ℝ :=
  (1 - q) * q * φ / (q + φ - q * φ) ^ 2

/-- Unfolding formula for `logitShiftSensitivity`. -/
lemma logitShiftSensitivity_def (q φ : ℝ) :
    logitShiftSensitivity q φ = (1 - q) * q * φ / (q + φ - q * φ) ^ 2 :=
  rfl

/-- For $q \in [0, 1]$ and $\phi \ge 0$, `logitShiftSensitivity q φ` is nonnegative. -/
theorem logitShiftSensitivity_nonneg {q φ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hφ : 0 ≤ φ) :
    0 ≤ logitShiftSensitivity q φ := by
  rw [logitShiftSensitivity_def]
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  positivity

/-- For all $q, \phi \in \mathbb{R}$, `logitShiftSensitivity q φ ≤ 1 / 4`. -/
theorem logitShiftSensitivity_le_quarter (q φ : ℝ) :
    logitShiftSensitivity q φ ≤ 1 / 4 := by
  rw [logitShiftSensitivity_def]
  by_cases hden : q + φ - q * φ = 0
  · simp [hden]
  · have hden_sq : 0 < (q + φ - q * φ) ^ 2 := sq_pos_of_ne_zero hden
    rw [div_le_div_iff₀ hden_sq (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg (q - (1 - q) * φ)]

/-- **Uniform sensitivity bound in Appendix D (line 384).**
For $0 < p_i < 1$ and $0 < \phi_i$ (and more generally $0 \le p_i \le 1$, $0 \le \phi_i$),
$$\left|\frac{(1 - p_i) p_i \phi_i}{(p_i + \phi_i - p_i \phi_i)^2}\right| \le \frac{1}{4}.$$ -/
theorem abs_logitShiftSensitivity_le_quarter {q φ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hφ : 0 ≤ φ) :
    |logitShiftSensitivity q φ| ≤ 1 / 4 := by
  rw [abs_of_nonneg (logitShiftSensitivity_nonneg hq0 hq1 hφ)]
  exact logitShiftSensitivity_le_quarter q φ

/-- **Exact second-order Taylor decomposition of $f(q, \alpha)$ around $\phi$ (Appendix D,
lines 376–380).**
For $0 < q < 1$, $\alpha > 0$, and $\phi > 0$:
$$f(q, \alpha) = f(q, \phi) -
\frac{(1 - q) q \phi}{(q + \phi - q \phi)^2}\left(\frac{\alpha - \phi}{\phi}\right) +
\frac{(1 - q)^2 q \phi^2}{(q + \phi - q \phi)^2 (q + (1 - q)\alpha)}
\left(\frac{\alpha - \phi}{\phi}\right)^2.$$ -/
theorem logitShiftUnit_eq_taylor {q α φ : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hφ : 0 < φ) :
    logitShiftUnit q α =
      logitShiftUnit q φ -
        logitShiftSensitivity q φ * ((α - φ) / φ) +
        (1 - q) ^ 2 * q * φ ^ 2 /
          ((q + φ - q * φ) ^ 2 * (q + (1 - q) * α)) *
          ((α - φ) / φ) ^ 2 := by
  have hq0 : q ≠ 0 := hq.1.ne'
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hφ0 : φ ≠ 0 := hφ.ne'
  have hden_α : q + (1 - q) * α ≠ 0 := by nlinarith [hq.1, h1q, hα]
  have hden_φ : q + (1 - q) * φ ≠ 0 := by nlinarith [hq.1, h1q, hφ]
  have hden_φ' : q + φ - q * φ ≠ 0 := by nlinarith [hq.1, h1q, hφ]
  rw [logitShiftUnit_eq_div hq0, logitShiftUnit_eq_div hq0, logitShiftSensitivity_def]
  field_simp [hφ0, hden_α, hden_φ, hden_φ']
  ring

/-- Global non-asymptotic Lipschitz bound on $f(q, \alpha) - f(q, \phi)$ whenever
$\alpha, \phi \ge L > 0$:
$$|f(q, \alpha) - f(q, \phi)| \le \frac{1}{4}\frac{|\alpha - \phi|}{L}.$$ -/
theorem abs_logitShiftUnit_sub_logitShiftUnit_le_quarter_mul_div {q α φ L : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hL : 0 < L) (hLα : L ≤ α) (hLφ : L ≤ φ) :
    |logitShiftUnit q α - logitShiftUnit q φ| ≤ (1 / 4 : ℝ) * (|α - φ| / L) := by
  rcases eq_or_lt_of_le' hq0 with rfl | hq_pos
  · have h0 : logitShiftUnit 0 α = logitShiftUnit 0 φ := by simp [logitShiftUnit_def]
    rw [h0, sub_self, abs_zero]
    positivity
  · rcases eq_or_lt_of_le hq1 with rfl | hq_lt1
    · have h1 : logitShiftUnit 1 α = logitShiftUnit 1 φ := by simp [logitShiftUnit_def]
      rw [h1, sub_self, abs_zero]
      positivity
    · have h1q : 0 < 1 - q := sub_pos.mpr hq_lt1
      have hdenL : 0 < q + (1 - q) * L := by nlinarith
      have hdenα : q + (1 - q) * L ≤ q + (1 - q) * α := by nlinarith
      have hdenφ : q + (1 - q) * L ≤ q + (1 - q) * φ := by nlinarith
      have hden_prod : 4 * (q * (1 - q) * L) ≤
          (q + (1 - q) * α) * (q + (1 - q) * φ) := by
        have hsq : 4 * (q * (1 - q) * L) ≤ (q + (1 - q) * L) ^ 2 := by
          nlinarith [sq_nonneg (q - (1 - q) * L)]
        have hmono : (q + (1 - q) * L) ^ 2 ≤ (q + (1 - q) * α) * (q + (1 - q) * φ) := by
          rw [sq]
          exact mul_le_mul hdenα hdenφ hdenL.le (hdenL.le.trans hdenα)
        exact hsq.trans hmono
      have hdenα_pos : 0 < q + (1 - q) * α := hdenL.trans_le hdenα
      have hdenφ_pos : 0 < q + (1 - q) * φ := hdenL.trans_le hdenφ
      have hden_pos : 0 < (q + (1 - q) * α) * (q + (1 - q) * φ) :=
        mul_pos hdenα_pos hdenφ_pos
      have hdiff : logitShiftUnit q α - logitShiftUnit q φ =
          q * (1 - q) * (φ - α) / ((q + (1 - q) * α) * (q + (1 - q) * φ)) := by
        rw [logitShiftUnit_eq_div hq_pos.ne', logitShiftUnit_eq_div hq_pos.ne']
        field_simp [hdenα_pos.ne', hdenφ_pos.ne']
        ring
      rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hq_pos h1q), abs_sub_comm φ α,
        abs_of_pos hden_pos, one_div_mul_eq_div, div_div,
        div_le_div_iff₀ hden_pos (by positivity : 0 < L * 4)]
      nlinarith [abs_nonneg (α - φ)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exact second-order Taylor expansion of the logit-shift score $\tilde p_i$ around the
posterior score $p_i^\star$ (Appendix D, lines 376–381).** -/
theorem logitShiftScore_sub_posteriorScore_taylor {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D < Fintype.card ι)
    (i : ι) :
    logitShiftScore (fun j ↦ (p j : ℝ)) (D : ℝ) i - posteriorScore p D i =
      -logitShiftSensitivity (p i : ℝ) (leaveOneOutRatioPhi p D i) *
          ((logitShiftAlpha (fun j ↦ (p j : ℝ)) (D : ℝ) - leaveOneOutRatioPhi p D i) /
            leaveOneOutRatioPhi p D i) +
        (1 - (p i : ℝ)) ^ 2 * (p i : ℝ) * leaveOneOutRatioPhi p D i ^ 2 /
          (((p i : ℝ) + leaveOneOutRatioPhi p D i -
              (p i : ℝ) * leaveOneOutRatioPhi p D i) ^ 2 *
            ((p i : ℝ) + (1 - (p i : ℝ)) * logitShiftAlpha (fun j ↦ (p j : ℝ)) (D : ℝ))) *
          ((logitShiftAlpha (fun j ↦ (p j : ℝ)) (D : ℝ) - leaveOneOutRatioPhi p D i) /
            leaveOneOutRatioPhi p D i) ^ 2 := by
  rw [logitShiftScore_def, ← logitShiftUnit_leaveOneOutRatioPhi hp hD1 hD2.le i,
    logitShiftUnit_eq_taylor (hp i) (logitShiftAlpha_pos _ _)
      (leaveOneOutRatioPhi_pos hp hD1 hD2 i)]
  ring

/-- **Finite-sample error bound on $|\tilde p_i - p_i^\star|$ (Section 3.2 and Appendix D).**
For every unit $i \in \iota$ and $1 \le D < |\iota|$, the absolute difference between the
logit-shift approximation $\tilde p_i$ and the exact posterior score $p_i^\star$ is bounded by
one-quarter of the outer relative ratio gap from Inequality (4):
$$|\tilde p_i - p_i^\star| \le
\frac{1}{4}\frac{U(p, D) - L(p, D)}{L(p, D)} =
\frac{1}{4}\left(\frac{\mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D)^2}
{\mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D - 1)\,\mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D + 1)}
- 1\right).$$ -/
theorem abs_logitShiftScore_sub_posteriorScore_le_quarter_mul_ratio_gap {p : ι → unitInterval}
    (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) {D : ℕ} (hD1 : 1 ≤ D) (hD2 : D < Fintype.card ι)
    (i : ι) :
    |logitShiftScore (fun j ↦ (p j : ℝ)) (D : ℝ) i - posteriorScore p D i| ≤
      (1 / 4 : ℝ) *
        ((TauCeti.Probability.poissonBinomialMeasure p).real {D} ^ 2 /
          ((TauCeti.Probability.poissonBinomialMeasure p).real {D - 1} *
            (TauCeti.Probability.poissonBinomialMeasure p).real {D + 1}) - 1) := by
  have : Nonempty ι := ⟨i⟩
  have hL_pos : 0 < lowerRatioBound p D := lowerRatioBound_pos hp hD2
  have hLα : lowerRatioBound p D ≤ logitShiftAlpha (fun j ↦ (p j : ℝ)) (D : ℝ) :=
    (lowerRatioBound_le_logitShiftAlpha_and_le_upperRatioBound hp hD1 hD2).1
  have hLφ : lowerRatioBound p D ≤ leaveOneOutRatioPhi p D i :=
    (bounds_on_phi hp hD1 hD2.le i).1
  have habs := abs_logitShiftAlpha_sub_leaveOneOutRatioPhi_le hp hD1 hD2 i
  rw [logitShiftScore_def, ← logitShiftUnit_leaveOneOutRatioPhi hp hD1 hD2.le i,
    ← upperRatioBound_sub_lowerRatioBound_div_eq hp hD2]
  calc
    |logitShiftUnit (p i : ℝ) (logitShiftAlpha (fun j ↦ (p j : ℝ)) (D : ℝ)) -
        logitShiftUnit (p i : ℝ) (leaveOneOutRatioPhi p D i)|
      ≤ (1 / 4 : ℝ) *
          (|logitShiftAlpha (fun j ↦ (p j : ℝ)) (D : ℝ) - leaveOneOutRatioPhi p D i| /
            lowerRatioBound p D) :=
        abs_logitShiftUnit_sub_logitShiftUnit_le_quarter_mul_div (p i).2.1 (p i).2.2 hL_pos hLα hLφ
    _ ≤ (1 / 4 : ℝ) * ((upperRatioBound p D - lowerRatioBound p D) / lowerRatioBound p D) := by
        refine mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right habs hL_pos.le) (by norm_num)

end TaylorAndSensitivity

/-! ### 3. Poisson–Binomial mean and variance maximality at $p_j = 1/2$ -/

section MeanAndVariance

variable {ι : Type*} [Fintype ι]

/-- The Poisson–Binomial mean $\mu = \sum_{j \in \mathcal{V}} p_j$ (Appendix D, line 366). -/
@[expose] def poissonBinomialMean (p : ι → unitInterval) : ℝ :=
  ∑ j : ι, (p j : ℝ)

/-- Unfolding formula for `poissonBinomialMean`. -/
lemma poissonBinomialMean_def (p : ι → unitInterval) :
    poissonBinomialMean p = ∑ j : ι, (p j : ℝ) :=
  rfl

private lemma bernoulliVar_le_quarter (q : ℝ) : q * (1 - q) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (q - 1 / 2)]

private lemma bernoulliVar_eq_quarter_iff (q : ℝ) : q * (1 - q) = 1 / 4 ↔ q = 1 / 2 := by
  constructor
  · intro h
    have hsq : (q - 1 / 2) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hsq]
  · rintro rfl
    norm_num

/-- **Variance upper bound for the Poisson–Binomial distribution (Section 3.2, line 237).**
For any parameter vector $p : \iota \to [0, 1]$,
$\sum_{j \in \mathcal{V}} p_j(1 - p_j) \le |\mathcal{V}| / 4$. -/
theorem poissonBinomialVar_le_card_div_four (p : ι → unitInterval) :
    ProbabilityTheory.poissonBinomialVar p ≤ (Fintype.card ι : ℝ) / 4 := by
  rw [ProbabilityTheory.poissonBinomialVar_def]
  calc
    ∑ j : ι, (p j : ℝ) * (1 - (p j : ℝ))
      ≤ ∑ _j : ι, (1 / 4 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ bernoulliVar_le_quarter (p j : ℝ)
    _ = (Fintype.card ι : ℝ) / 4 := by
        simp [div_eq_mul_inv]

/-- **Variance maximality characterization at $p_j = 1/2$ (Section 3.2, lines 237–238).**
The variance $\sigma^2 = \sum_{j \in \mathcal{V}} p_j(1 - p_j)$ of the Poisson–Binomial
distribution achieves its global maximum $|\mathcal{V}| / 4$ if and only if every underlying
probability equals $1/2$. -/
theorem poissonBinomialVar_eq_card_div_four_iff (p : ι → unitInterval) :
    ProbabilityTheory.poissonBinomialVar p = (Fintype.card ι : ℝ) / 4 ↔
      ∀ j : ι, (p j : ℝ) = 1 / 2 := by
  have hconst : (Fintype.card ι : ℝ) / 4 = ∑ _j : ι, (1 / 4 : ℝ) := by
    simp [div_eq_mul_inv]
  rw [ProbabilityTheory.poissonBinomialVar_def, hconst,
    Finset.sum_eq_sum_iff_of_le (fun j _ ↦ bernoulliVar_le_quarter (p j : ℝ))]
  simp only [Finset.mem_univ, forall_true_left, bernoulliVar_eq_quarter_iff]

end MeanAndVariance

end Papers.arxiv_2112_06674
