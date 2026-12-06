module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingao Yuan, Zuofeng Shang, "Heterogeneous
   Dense Subhypergraph Detection", arXiv:2104.04047 (v1), https://arxiv.org/abs/2104.04047.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.ChernoffKL
public import Papers.arxiv_2104_04047.Model

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Log-Odds Tilt, Binary KL Divergence, Likelihood Ratios, and Second-Moment Risk Bound

This module develops the Bernoulli tilt, cumulant generating function, binary KL divergence,
likelihood ratio $L_S$, truncated averaged likelihood ratio $\widetilde{L}$, Radon–Nikodym
change-of-measure identities, and second-moment testing risk lower bound from Section 2
(Proof of Theorem 2.1, `main.tex:270–300`) of Mingao Yuan and Zuofeng Shang, *Heterogeneous Dense
Subhypergraph Detection* (`arXiv:2104.04047v1`).

## Main declarations

- `Papers.arxiv_2104_04047.logOddsTilt`, `Papers.arxiv_2104_04047.bernoulliCGF`,
  `Papers.arxiv_2104_04047.bernoulliKL`, `Papers.arxiv_2104_04047.deltaOne`,
  `Papers.arxiv_2104_04047.deltaTwo`,
  `Papers.arxiv_2104_04047.tilted_exponent_eq_deltaTwo`: Bernoulli tilt, CGF, binary KL
  divergence, and second-moment exponents.
- `Papers.arxiv_2104_04047.edgeLRFactor`, `Papers.arxiv_2104_04047.subhypergraphLR`,
  `Papers.arxiv_2104_04047.avgLR`, `Papers.arxiv_2104_04047.truncAvgLR`,
  `Papers.arxiv_2104_04047.integral_truncAvgLR_nullMeasure`,
  `Papers.arxiv_2104_04047.setIntegral_truncAvgLR_le_avg_plantedMeasure`,
  `Papers.arxiv_2104_04047.testRisk_ge_one_sub_l1_of_density`,
  `Papers.arxiv_2104_04047.testRisk_ge_of_second_moment`: likelihood ratio identities,
  sub-density domination, and the $L^1$/$L^2$ risk lower bounds.

## Source correspondence

- `main.tex`:
  - Section 2 (Proof of Theorem 2.1, `main.tex:270–300`):
    `logOddsTilt`, `bernoulliCGF`, `bernoulliKL`, `subhypergraphLR`, `avgLR`, `truncAvgLR`,
    `integral_truncAvgLR_nullMeasure`, `testRisk_ge_of_second_moment`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory unitInterval ENNReal NNReal

namespace Papers.arxiv_2104_04047

/-! ### 1. Log-odds tilt, cumulant generating function, binary KL, and second-moment exponents -/

section TiltAndKL

/-- The Bernoulli log-odds tilt parameter $\theta_p(q) = \log \frac{q(1 - p)}{p(1 - q)}$. -/
@[nolint defsWithUnderscore]
noncomputable def logOddsTilt (p q : ℝ) : ℝ := log (q * (1 - p) / (p * (1 - q)))

/-- Definitional unfolding of `logOddsTilt`. -/
theorem logOddsTilt_def (p q : ℝ) : logOddsTilt p q = log (q * (1 - p) / (p * (1 - q))) := by
  rfl

/-- Diagonal vanishing `logOddsTilt p p = 0`. -/
@[simp, grind =]
theorem logOddsTilt_self (p : ℝ) : logOddsTilt p p = 0 := by
  rw [logOddsTilt_def]
  by_cases hp0 : p = 0
  · simp [hp0]
  by_cases hp1 : p = 1
  · simp [hp1]
  rw [div_self (mul_ne_zero hp0 (sub_ne_zero.mpr (Ne.symm hp1))), log_one]

/-- Decomposition $\theta_p(q) = \log(q / p) - \log((1 - q) / (1 - p))$ for $p, q \in (0, 1)$. -/
theorem logOddsTilt_eq_sub_log {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    logOddsTilt p q = log (q / p) - log ((1 - q) / (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hdiv : q * (1 - p) / (p * (1 - q)) = (q / p) / ((1 - q) / (1 - p)) := by
    field_simp [hp0.ne', h1p.ne', h1q.ne']
  rw [logOddsTilt_def, hdiv, log_div (div_pos hq0 hp0).ne' (div_pos h1q h1p).ne']

/-- Exponential of `logOddsTilt p q` for $p, q \in (0, 1)$. -/
theorem exp_logOddsTilt {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    rexp (logOddsTilt p q) = q * (1 - p) / (p * (1 - q)) :=
  exp_log (div_pos (mul_pos hq0 (sub_pos.mpr hp1)) (mul_pos hp0 (sub_pos.mpr hq1)))

/-- When $0 < p < q < 1$, `logOddsTilt p q` is strictly positive. -/
theorem logOddsTilt_pos_of_lt {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    0 < logOddsTilt p q := by
  rw [logOddsTilt_def]
  exact log_pos ((one_lt_div (mul_pos hp0 (sub_pos.mpr hq1))).mpr (by nlinarith))

/-- The Bernoulli cumulant generating function $\Lambda_p(\theta) = \log(1 - p + p e^\theta)$. -/
@[nolint defsWithUnderscore]
noncomputable def bernoulliCGF (p θ : ℝ) : ℝ := log (1 - p + p * rexp θ)

/-- Definitional unfolding of `bernoulliCGF`. -/
theorem bernoulliCGF_def (p θ : ℝ) : bernoulliCGF p θ = log (1 - p + p * rexp θ) := by rfl

/-- At tilt $\theta = 0$, $\Lambda_p(0) = 0$. -/
@[simp, grind =]
theorem bernoulliCGF_zero (p : ℝ) : bernoulliCGF p 0 = 0 := by simp [bernoulliCGF_def]

/-- Evaluating $\Lambda_p$ at $\theta_p(q)$ gives $-\log \frac{1 - q}{1 - p}$ for
$p, q \in (0, 1)$. -/
theorem bernoulliCGF_logOddsTilt {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) : bernoulliCGF p (logOddsTilt p q) = -log ((1 - q) / (1 - p)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [bernoulliCGF_def, exp_logOddsTilt hp0 hp1 hq0 hq1]
  have hinner : 1 - p + p * (q * (1 - p) / (p * (1 - q))) = (1 - p) / (1 - q) := by
    field_simp [hp0.ne', h1q.ne']
    ring
  rw [hinner, ← log_inv, inv_div]

/-- The binary KL divergence $H_p(q) = q \log \frac{q}{p} + (1 - q) \log \frac{1 - q}{1 - p}$. -/
@[nolint defsWithUnderscore]
noncomputable def bernoulliKL (p q : ℝ) : ℝ := InformationTheory.binaryKLDiv q p

/-- Definitional unfolding of `bernoulliKL`. -/
theorem bernoulliKL_def (p q : ℝ) : bernoulliKL p q = InformationTheory.binaryKLDiv q p := by rfl

/-- Explicit formula $H_p(q) = q \log(q / p) + (1 - q) \log((1 - q) / (1 - p))$. -/
@[simp, grind =]
theorem bernoulliKL_apply (p q : ℝ) :
    bernoulliKL p q = q * log (q / p) + (1 - q) * log ((1 - q) / (1 - p)) := by rfl

/-- Diagonal vanishing $H_p(p) = 0$. -/
@[grind =]
theorem bernoulliKL_self (p : ℝ) : bernoulliKL p p = 0 := InformationTheory.binaryKLDiv_self p

/-- Nonnegativity $0 \le H_p(q)$ for $p \in (0, 1)$ and $q \in [0, 1]$. -/
theorem bernoulliKL_nonneg {p q : ℝ} (hp : p ∈ Ioo 0 1) (hq : q ∈ Icc 0 1) :
    0 ≤ bernoulliKL p q :=
  InformationTheory.binaryKLDiv_nonneg hq hp

/-- **Poissonian lower bound on $H_p(q)$**: for $p \in (0, 1)$ and $q \in [0, 1]$,
$p \, h(q / p - 1) \le H_p(q)$. -/
theorem mul_klRate_le_bernoulliKL {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : p * klRate (q / p - 1) ≤ bernoulliKL p q := by
  have h1 := PaperLib.InformationTheory.binaryKLDiv_ge_mul_log_div_add_sub hq0 hq1 hp0 hp1
  have h2 : p * klRate (q / p - 1) = q * log (q / p) + (p - q) := by
    rw [klRate_apply, sub_add_cancel]
    field_simp [hp0.ne']
    ring
  rwa [bernoulliKL_def, h2]

/-- **Cross-tilt Legendre identity**: for $p, q_1, q_2 \in (0, 1)$,
$q_2 \theta_p(q_1) - \Lambda_p(\theta_p(q_1)) = H_p(q_2) - H_{q_1}(q_2)$. -/
theorem mul_logOddsTilt_sub_bernoulliCGF_eq_sub_bernoulliKL {p q₁ q₂ : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1) :
    q₂ * logOddsTilt p q₁ - bernoulliCGF p (logOddsTilt p q₁) =
      bernoulliKL p q₂ - bernoulliKL q₁ q₂ := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1q₁ : 0 < 1 - q₁ := sub_pos.mpr hq₁1
  have h1q₂ : 0 < 1 - q₂ := sub_pos.mpr hq₂1
  rw [bernoulliCGF_logOddsTilt hp0 hp1 hq₁0 hq₁1, logOddsTilt_eq_sub_log hp0 hp1 hq₁0 hq₁1,
    bernoulliKL_apply, bernoulliKL_apply]
  have hlog1 : log (q₂ / p) - log (q₂ / q₁) = log (q₁ / p) := by
    rw [← log_div (div_pos hq₂0 hp0).ne' (div_pos hq₂0 hq₁0).ne']
    congr 1
    field_simp [hp0.ne', hq₁0.ne', hq₂0.ne']
  have hlog2 : log ((1 - q₂) / (1 - p)) - log ((1 - q₂) / (1 - q₁)) =
      log ((1 - q₁) / (1 - p)) := by
    rw [← log_div (div_pos h1q₂ h1p).ne' (div_pos h1q₂ h1q₁).ne']
    congr 1
    field_simp [h1p.ne', h1q₁.ne', h1q₂.ne']
  rw [← hlog1, ← hlog2]
  ring

/-- **Legendre duality between $\Lambda_p$ and $H_p$**: for $p, q \in (0, 1)$,
$q \theta_p(q) - \Lambda_p(\theta_p(q)) = H_p(q)$. -/
theorem mul_logOddsTilt_sub_bernoulliCGF {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) : q * logOddsTilt p q - bernoulliCGF p (logOddsTilt p q) = bernoulliKL p q := by
  rw [mul_logOddsTilt_sub_bernoulliCGF_eq_sub_bernoulliKL hp0 hp1 hq0 hq1 hq0 hq1,
    bernoulliKL_self, sub_zero]

/-- The untitled second-moment edge exponent
$\Delta_p^{(1)}(\rho) = \log\bigl(1 + \frac{p(\rho - 1)^2}{1 - p}\bigr)$. -/
@[nolint defsWithUnderscore]
noncomputable def deltaOne (p ρ : ℝ) : ℝ := log (1 + p * (ρ - 1) ^ 2 / (1 - p))

/-- Definitional unfolding of `deltaOne`. -/
theorem deltaOne_def (p ρ : ℝ) : deltaOne p ρ = log (1 + p * (ρ - 1) ^ 2 / (1 - p)) := by rfl

/-- For $p \in [0, 1)$, $\Delta_p^{(1)}(\rho) \ge 0$. -/
theorem deltaOne_nonneg {p ρ : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) : 0 ≤ deltaOne p ρ := by
  rw [deltaOne_def]
  have : 0 ≤ p * (ρ - 1) ^ 2 / (1 - p) :=
    div_nonneg (mul_nonneg hp0 (sq_nonneg _)) (sub_pos.mpr hp1).le
  exact log_nonneg (by linarith)

/-- Upper bound $\Delta_p^{(1)}(\rho) \le \frac{p(\rho - 1)^2}{1 - p}$ for $p \in [0, 1)$. -/
theorem deltaOne_le {p ρ : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    deltaOne p ρ ≤ p * (ρ - 1) ^ 2 / (1 - p) := by
  rw [deltaOne_def]
  have : 0 ≤ p * (ρ - 1) ^ 2 / (1 - p) :=
    div_nonneg (mul_nonneg hp0 (sq_nonneg _)) (sub_pos.mpr hp1).le
  linarith [log_le_sub_one_of_pos (by linarith : 0 < 1 + p * (ρ - 1) ^ 2 / (1 - p))]

/-- The tilted second-moment edge exponent
$\Delta_p^{(2)}(\rho, \zeta) = H_p(\zeta p) - 2 H_{\rho p}(\zeta p)$. -/
@[nolint defsWithUnderscore]
noncomputable def deltaTwo (p ρ ζ : ℝ) : ℝ :=
  bernoulliKL p (ζ * p) - 2 * bernoulliKL (ρ * p) (ζ * p)

/-- Definitional unfolding of `deltaTwo`. -/
theorem deltaTwo_def (p ρ ζ : ℝ) :
    deltaTwo p ρ ζ = bernoulliKL p (ζ * p) - 2 * bernoulliKL (ρ * p) (ζ * p) := by rfl

/-- **Exact tilted-exponent attainment identity** at $\theta_p(\zeta p) / (2 \theta_p(\rho p))$. -/
theorem tilted_exponent_eq_deltaTwo {p ρ ζ : ℝ} (hp : p ∈ Ioo 0 1) (hρp : ρ * p ∈ Ioo 0 1)
    (hζp : ζ * p ∈ Ioo 0 1) (hθ : logOddsTilt p (ρ * p) ≠ 0) :
    let x := logOddsTilt p (ζ * p) / (2 * logOddsTilt p (ρ * p))
    bernoulliCGF p (2 * x * logOddsTilt p (ρ * p)) +
      2 * (1 - x) * logOddsTilt p (ρ * p) * (ζ * p) -
      2 * bernoulliCGF p (logOddsTilt p (ρ * p)) = deltaTwo p ρ ζ := by
  intro x
  have h2θ : 2 * logOddsTilt p (ρ * p) ≠ 0 := mul_ne_zero two_ne_zero hθ
  have hx1 : 2 * x * logOddsTilt p (ρ * p) = logOddsTilt p (ζ * p) := by
    calc
      2 * x * logOddsTilt p (ρ * p) = x * (2 * logOddsTilt p (ρ * p)) := by ring
      _ = logOddsTilt p (ζ * p) := div_mul_cancel₀ _ h2θ
  have hx2 : 2 * (1 - x) * logOddsTilt p (ρ * p) =
      2 * logOddsTilt p (ρ * p) - logOddsTilt p (ζ * p) := by
    linarith [show 2 * (1 - x) * logOddsTilt p (ρ * p) =
      2 * logOddsTilt p (ρ * p) - 2 * x * logOddsTilt p (ρ * p) by ring]
  rw [hx1, hx2, deltaTwo_def]
  linarith [mul_logOddsTilt_sub_bernoulliCGF hp.1 hp.2 hζp.1 hζp.2,
    mul_logOddsTilt_sub_bernoulliCGF_eq_sub_bernoulliKL hp.1 hp.2 hρp.1 hρp.2 hζp.1 hζp.2]

end TiltAndKL

/-! ### 2. Likelihood ratio $L_S$, truncated likelihood ratio $\tilde{L}$, and risk lower bound -/

section LikelihoodRatioAndRisk

/-- Single-edge likelihood ratio factor $(q / p)^a ((1 - q) / (1 - p))^{1 - a}$. -/
@[nolint defsWithUnderscore]
noncomputable def edgeLRFactor (p q : ℝ) (a : ℕ) : ℝ :=
  (q / p) ^ a * ((1 - q) / (1 - p)) ^ (1 - a)

/-- Definitional unfolding of `edgeLRFactor`. -/
theorem edgeLRFactor_def (p q : ℝ) (a : ℕ) :
    edgeLRFactor p q a = (q / p) ^ a * ((1 - q) / (1 - p)) ^ (1 - a) := by rfl

/-- Evaluation of `edgeLRFactor` at $a = 0$. -/
@[simp, grind =]
theorem edgeLRFactor_zero (p q : ℝ) : edgeLRFactor p q 0 = (1 - q) / (1 - p) := by
  simp [edgeLRFactor_def]

/-- Evaluation of `edgeLRFactor` at $a = 1$. -/
@[simp, grind =]
theorem edgeLRFactor_one (p q : ℝ) : edgeLRFactor p q 1 = q / p := by simp [edgeLRFactor_def]

/-- Nonnegativity of `edgeLRFactor p q a` when $0 \le p \le 1$ and $0 \le q \le 1$. -/
theorem edgeLRFactor_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (a : ℕ) : 0 ≤ edgeLRFactor p q a :=
  mul_nonneg (pow_nonneg (div_nonneg hq0 hp0) _)
    (pow_nonneg (div_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hp1)) _)

/-- Exponential representation of `edgeLRFactor p q a` for $a \in \{0, 1\}$ and
$p, q \in (0, 1)$. -/
theorem edgeLRFactor_eq_exp {p q : ℝ} {a : ℕ} (ha : a = 0 ∨ a = 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    edgeLRFactor p q a = rexp ((a : ℝ) * logOddsTilt p q - bernoulliCGF p (logOddsTilt p q)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rcases ha with rfl | rfl
  · rw [edgeLRFactor_zero, Nat.cast_zero, zero_mul, zero_sub,
      bernoulliCGF_logOddsTilt hp0 hp1 hq0 hq1, neg_neg, exp_log (div_pos h1q h1p)]
  · rw [edgeLRFactor_one, Nat.cast_one, one_mul, bernoulliCGF_logOddsTilt hp0 hp1 hq0 hq1,
      logOddsTilt_eq_sub_log hp0 hp1 hq0 hq1, sub_neg_eq_add, sub_add_cancel,
      exp_log (div_pos hq0 hp0)]

/-- Single-coordinate change-of-measure identity for `edgeLRFactor` on $\{0, 1\}$. -/
theorem edgeLRFactor_mul_bernoulliMeasure_real_singleton (p q : unitInterval) (hp1 : (p : ℝ) < 1)
    (hpq0 : (p : ℝ) = 0 → (q : ℝ) = 0) (a : ℕ) :
    edgeLRFactor (p : ℝ) (q : ℝ) a * (Ber((1 : ℕ), 0, p)).real {a} =
      (Ber((1 : ℕ), 0, q)).real {a} := by
  have h1p : (1 : ℝ) - (p : ℝ) ≠ 0 := (sub_pos.mpr hp1).ne'
  by_cases ha0 : a = 0
  · subst ha0
    rw [edgeLRFactor_zero,
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by simp) rfl,
      bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton 0) (by simp) rfl,
      div_mul_cancel₀ _ h1p]
  · by_cases ha1 : a = 1
    · subst ha1
      rw [edgeLRFactor_one,
        bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by simp),
        bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton 1) rfl (by simp)]
      by_cases hp0 : (p : ℝ) = 0
      · rw [hp0, hpq0 hp0, mul_zero]
      · exact div_mul_cancel₀ _ hp0
    · rw [bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton a)
          (by simpa [eq_comm] using ha1) (by simpa [eq_comm] using ha0),
        bernoulliMeasure_real_apply_of_notMem_of_notMem q (measurableSet_singleton a)
          (by simpa [eq_comm] using ha1) (by simpa [eq_comm] using ha0), mul_zero]

/-- The likelihood ratio statistic $L_S(\omega)$ for a candidate planted vertex set `S` and
multiplier `ρ`. -/
@[nolint defsWithUnderscore]
noncomputable def subhypergraphLR {m N : ℕ} (p : Hyperedge m N → unitInterval) (S : Finset (Fin N))
    (ρ : ℝ) (ω : HypergraphSample m N) : ℝ :=
  ∏ e ∈ subHyperedges m S, edgeLRFactor (p e : ℝ) (ρ * (p e : ℝ)) (ω e)

/-- Definitional unfolding of `subhypergraphLR`. -/
theorem subhypergraphLR_def {m N : ℕ} (p : Hyperedge m N → unitInterval) (S : Finset (Fin N))
    (ρ : ℝ) (ω : HypergraphSample m N) :
    subhypergraphLR p S ρ ω =
      ∏ e ∈ subHyperedges m S, edgeLRFactor (p e : ℝ) (ρ * (p e : ℝ)) (ω e) := by rfl

/-- `subhypergraphLR p S ρ ω` is nonnegative whenever $0 \le \rho$ and $\rho p_e \le 1$ for all
$e \subseteq S$. -/
theorem subhypergraphLR_nonneg {m N : ℕ} (p : Hyperedge m N → unitInterval) (S : Finset (Fin N))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ∀ e ∈ subHyperedges m S, ρ * (p e : ℝ) ≤ 1)
    (ω : HypergraphSample m N) : 0 ≤ subhypergraphLR p S ρ ω :=
  Finset.prod_nonneg fun e he ↦
    edgeLRFactor_nonneg (unitInterval.nonneg (p e)) (unitInterval.le_one (p e))
      (mul_nonneg hρ0 (unitInterval.nonneg (p e))) (hρ1 e he) (ω e)

/-- **Exponential representation of $L_S$** in terms of `logOddsTilt` and `bernoulliCGF`. -/
theorem subhypergraphLR_eq_exp_sum {m N : ℕ} (p : Hyperedge m N → unitInterval) (S : Finset (Fin N))
    (ρ : ℝ) (ω : HypergraphSample m N)
    (h : ∀ e ∈ subHyperedges m S, (ω e = 0 ∨ ω e = 1) ∧ 0 < (p e : ℝ) ∧ (p e : ℝ) < 1 ∧
      0 < ρ * (p e : ℝ) ∧ ρ * (p e : ℝ) < 1) :
    subhypergraphLR p S ρ ω =
      rexp (∑ e ∈ subHyperedges m S, ((ω e : ℝ) * logOddsTilt (p e : ℝ) (ρ * (p e : ℝ)) -
        bernoulliCGF (p e : ℝ) (logOddsTilt (p e : ℝ) (ρ * (p e : ℝ))))) := by
  rw [subhypergraphLR_def, exp_sum]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rcases h e he with ⟨hω, hp0, hp1, hq0, hq1⟩
  exact edgeLRFactor_eq_exp hω hp0 hp1 hq0 hq1

/-- The unconditional (averaged) likelihood ratio statistic
$L(\omega) = \binom{N}{n}^{-1} \sum_{|S| = n} L_S(\omega)$. -/
@[nolint defsWithUnderscore]
noncomputable def avgLR {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ)
    (ρ : Finset (Fin N) → ℝ) (ω : HypergraphSample m N) : ℝ :=
  (N.choose n : ℝ)⁻¹ *
    ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, subhypergraphLR p S (ρ S) ω

/-- Definitional unfolding of `avgLR`. -/
theorem avgLR_def {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ) (ρ : Finset (Fin N) → ℝ)
    (ω : HypergraphSample m N) :
    avgLR p n ρ ω = (N.choose n : ℝ)⁻¹ *
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, subhypergraphLR p S (ρ S) ω := by rfl

/-- The truncated averaged likelihood ratio statistic
$\tilde{L}(\omega) = \binom{N}{n}^{-1} \sum_{|S| = n} L_S(\omega) \mathbf{1}_{\Gamma_S}(\omega)$.
-/
@[nolint defsWithUnderscore]
noncomputable def truncAvgLR {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ)
    (ρ : Finset (Fin N) → ℝ) (Γ : Finset (Fin N) → Set (HypergraphSample m N))
    (ω : HypergraphSample m N) : ℝ :=
  (N.choose n : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
    (Γ S).indicator (subhypergraphLR p S (ρ S)) ω

/-- Definitional unfolding of `truncAvgLR`. -/
theorem truncAvgLR_def {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ)
    (ρ : Finset (Fin N) → ℝ) (Γ : Finset (Fin N) → Set (HypergraphSample m N))
    (ω : HypergraphSample m N) :
    truncAvgLR p n ρ Γ ω = (N.choose n : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
      (Γ S).indicator (subhypergraphLR p S (ρ S)) ω := by rfl

/-- Finite support finset $\{0, 1\}^{\mathrm{Hyperedge}\ m\ N}$ of `{0, 1}`-valued hypergraph
samples. -/
@[nolint defsWithUnderscore]
def binarySampleFinset (m N : ℕ) : Finset (HypergraphSample m N) :=
  Fintype.piFinset fun _ : Hyperedge m N ↦ ({0, 1} : Finset ℕ)

/-- Membership in `binarySampleFinset m N` means every edge indicator lies in `{0, 1}`. -/
@[simp, grind =]
theorem mem_binarySampleFinset_iff {m N : ℕ} {ω : HypergraphSample m N} :
    ω ∈ binarySampleFinset m N ↔ ∀ e : Hyperedge m N, ω e = 0 ∨ ω e = 1 := by
  simp [binarySampleFinset]

private lemma restrict_binarySampleFinset_of_hasLaw {m N : ℕ} {μ : Measure (HypergraphSample m N)}
    {q : Hyperedge m N → unitInterval}
    (hLaw : ∀ e : Hyperedge m N,
      HasLaw (fun ω : HypergraphSample m N ↦ ω e) Ber((1 : ℕ), 0, q e) μ) :
    μ.restrict (binarySampleFinset m N : Set (HypergraphSample m N)) = μ := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  change μ (binarySampleFinset m N : Set (HypergraphSample m N))ᶜ = 0
  have hcompl : (binarySampleFinset m N : Set (HypergraphSample m N))ᶜ =
      ⋃ e : Hyperedge m N, {ω : HypergraphSample m N | ω e ∉ ({0, 1} : Set ℕ)} := by
    ext ω; simp [binarySampleFinset, not_or]
  rw [hcompl, measure_iUnion_null_iff]
  intro e
  have hpre : {ω : HypergraphSample m N | ω e ∉ ({0, 1} : Set ℕ)} =
      (fun ω : HypergraphSample m N ↦ ω e) ⁻¹' ({0, 1} : Set ℕ)ᶜ := rfl
  rw [hpre, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, (hLaw e).map_eq]
  exact bernoulliMeasure_apply_of_notMem_of_notMem (q e) MeasurableSet.of_discrete
    (by simp) (by simp)

/-- Every real-valued function on `HypergraphSample m N` is integrable under `nullMeasure p`. -/
theorem integrable_nullMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (f : HypergraphSample m N → ℝ) : Integrable f (nullMeasure p) := by
  have hint : IntegrableOn f (binarySampleFinset m N) (nullMeasure p) := IntegrableOn.finset
  rwa [IntegrableOn, restrict_binarySampleFinset_of_hasLaw (hasLaw_eval_nullMeasure p)] at hint

/-- Every real-valued function on `HypergraphSample m N` is integrable under
`plantedMeasure p S ρ`. -/
theorem integrable_plantedMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval) (S : Finset (Fin N))
    (ρ : ℝ) (f : HypergraphSample m N → ℝ) : Integrable f (plantedMeasure p S ρ) := by
  have hint : IntegrableOn f (binarySampleFinset m N) (plantedMeasure p S ρ) := IntegrableOn.finset
  rwa [IntegrableOn, restrict_binarySampleFinset_of_hasLaw (hasLaw_eval_plantedMeasure p S ρ)]
    at hint

/-- Bochner integration under `nullMeasure p` reduces to a finite sum over
`binarySampleFinset m N`. -/
theorem integral_nullMeasure_eq_sum {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (f : HypergraphSample m N → ℝ) :
    ∫ ω, f ω ∂(nullMeasure p) = ∑ ω ∈ binarySampleFinset m N, (nullMeasure p).real {ω} * f ω := by
  conv_lhs => rw [← restrict_binarySampleFinset_of_hasLaw (hasLaw_eval_nullMeasure p)]
  rw [setIntegral_finset (binarySampleFinset m N) IntegrableOn.finset]
  simp [smul_eq_mul]

/-- Bochner integration under `plantedMeasure p S ρ` reduces to a finite sum over
`binarySampleFinset m N`. -/
theorem integral_plantedMeasure_eq_sum {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) (ρ : ℝ) (f : HypergraphSample m N → ℝ) :
    ∫ ω, f ω ∂(plantedMeasure p S ρ) =
      ∑ ω ∈ binarySampleFinset m N, (plantedMeasure p S ρ).real {ω} * f ω := by
  conv_lhs => rw [← restrict_binarySampleFinset_of_hasLaw (hasLaw_eval_plantedMeasure p S ρ)]
  rw [setIntegral_finset (binarySampleFinset m N) IntegrableOn.finset]
  simp [smul_eq_mul]

private lemma measureReal_singleton_of_iIndepFun_hasLaw {m N : ℕ}
    {μ : Measure (HypergraphSample m N)} {q : Hyperedge m N → unitInterval}
    (hIndep : iIndepFun (fun (e : Hyperedge m N) (ω : HypergraphSample m N) ↦ ω e) μ)
    (hLaw : ∀ e : Hyperedge m N, HasLaw (fun ω : HypergraphSample m N ↦ ω e) Ber((1 : ℕ), 0, q e) μ)
    (ω : HypergraphSample m N) :
    μ.real {ω} = ∏ e : Hyperedge m N, (Ber((1 : ℕ), 0, q e)).real {ω e} := by
  have hset : ({ω} : Set (HypergraphSample m N)) =
      ⋂ e ∈ (Finset.univ : Finset (Hyperedge m N)),
        (fun ω' : HypergraphSample m N ↦ ω' e) ⁻¹' ({ω e} : Set ℕ) := by
    ext ω'; simp [funext_iff]
  have hprod := hIndep.measure_inter_preimage_eq_mul (S := Finset.univ)
    (sets := fun e ↦ ({ω e} : Set ℕ)) (fun _ _ ↦ MeasurableSet.of_discrete)
  rw [measureReal_def, hset, hprod, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, (hLaw e).map_eq,
    measureReal_def]

/-- The `nullMeasure p` mass of $\{\omega\}$ equals the product of its marginal Bernoulli masses. -/
theorem nullMeasure_real_singleton {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (ω : HypergraphSample m N) :
    (nullMeasure p).real {ω} = ∏ e : Hyperedge m N, (Ber((1 : ℕ), 0, p e)).real {ω e} :=
  measureReal_singleton_of_iIndepFun_hasLaw (iIndepFun_eval_nullMeasure p)
    (hasLaw_eval_nullMeasure p) ω

/-- The `plantedMeasure p S ρ` mass of $\{\omega\}$ equals the product of its marginal masses. -/
theorem plantedMeasure_real_singleton {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) (ρ : ℝ) (ω : HypergraphSample m N) :
    (plantedMeasure p S ρ).real {ω} =
      ∏ e : Hyperedge m N, (Ber((1 : ℕ), 0, plantedProb p S ρ e)).real {ω e} :=
  measureReal_singleton_of_iIndepFun_hasLaw (iIndepFun_eval_plantedMeasure p S ρ)
    (hasLaw_eval_plantedMeasure p S ρ) ω

/-- **Product-expectation factorization under `nullMeasure p`**. -/
theorem integral_prod_nullMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (ψ : Hyperedge m N → ℕ → ℝ) :
    ∫ ω, (∏ e : Hyperedge m N, ψ e (ω e)) ∂(nullMeasure p) =
      ∏ e : Hyperedge m N, ((1 - (p e : ℝ)) * ψ e 0 + (p e : ℝ) * ψ e 1) := by
  rw [integral_nullMeasure_eq_sum]
  simp_rw [nullMeasure_real_singleton, ← Finset.prod_mul_distrib]
  rw [binarySampleFinset, Finset.sum_prod_piFinset ({0, 1} : Finset ℕ)
    (fun e a ↦ (Ber((1 : ℕ), 0, p e)).real {a} * ψ e a)]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_pair zero_ne_one,
    bernoulliMeasure_real_apply_of_notMem_of_mem (p e) (measurableSet_singleton 0) (by simp) rfl,
    bernoulliMeasure_real_apply_of_mem_of_notMem (p e) (measurableSet_singleton 1) rfl (by simp)]

/-- Pointwise Radon–Nikodym density identity $L_S(\omega) \mathbb{P}_0(\{\omega\}) =
\mathbb{P}_S(\{\omega\})$. -/
theorem subhypergraphLR_mul_nullMeasure_real_singleton {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hp1 : ∀ e ∈ subHyperedges m S, (p e : ℝ) < 1)
    (hρ1 : ∀ e ∈ subHyperedges m S, ρ * (p e : ℝ) ≤ 1) (ω : HypergraphSample m N) :
    subhypergraphLR p S ρ ω * (nullMeasure p).real {ω} = (plantedMeasure p S ρ).real {ω} := by
  classical
  rw [plantedMeasure_real_singleton, nullMeasure_real_singleton, subhypergraphLR_def]
  have hfactor : (∏ e ∈ subHyperedges m S, edgeLRFactor (p e : ℝ) (ρ * (p e : ℝ)) (ω e)) =
      ∏ e : Hyperedge m N,
        if e ∈ subHyperedges m S then edgeLRFactor (p e : ℝ) (ρ * (p e : ℝ)) (ω e) else 1 := by
    rw [← Finset.prod_filter]; congr 1; ext e; simp
  rw [hfactor, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  split_ifs with he
  · have heS : (e : Finset (Fin N)) ⊆ S := mem_subHyperedges_iff.mp he
    have hcoe : (plantedProb p S ρ e : ℝ) = ρ * (p e : ℝ) :=
      coe_plantedProb_of_subset p S ρ heS hρ0 (hρ1 e he)
    rw [← hcoe]
    exact edgeLRFactor_mul_bernoulliMeasure_real_singleton (p e) (plantedProb p S ρ e) (hp1 e he)
      (fun hp0 ↦ by rw [hcoe, hp0, mul_zero]) (ω e)
  · have heS : ¬ (e : Finset (Fin N)) ⊆ S := by simpa [mem_subHyperedges_iff] using he
    rw [one_mul, plantedProb_of_not_subset p S ρ heS]

/-- **Change-of-measure identity**: $\int \mathbf{1}_A(\omega) L_S(\omega) \, d\mathbb{P}_0 =
\mathbb{P}_S(A)$. -/
theorem integral_indicator_subhypergraphLR_nullMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (S : Finset (Fin N)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hp1 : ∀ e ∈ subHyperedges m S, (p e : ℝ) < 1)
    (hρ1 : ∀ e ∈ subHyperedges m S, ρ * (p e : ℝ) ≤ 1) (A : Set (HypergraphSample m N)) :
    ∫ ω, A.indicator (subhypergraphLR p S ρ) ω ∂(nullMeasure p) =
      (plantedMeasure p S ρ).real A := by
  classical
  have hA : ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂(plantedMeasure p S ρ) =
      (plantedMeasure p S ρ).real A := by
    rw [integral_indicator MeasurableSet.of_discrete, setIntegral_one_eq_measureReal]
  rw [← hA, integral_plantedMeasure_eq_sum, integral_nullMeasure_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ A
  · simp only [indicator_of_mem hω, mul_one]
    rw [mul_comm, subhypergraphLR_mul_nullMeasure_real_singleton p S hρ0 hp1 hρ1 ω]
  · simp [indicator_of_notMem hω]

/-- For any event `A` and truncation event `Γ_S`,
$\int_{\omega \in A} \mathbf{1}_{\Gamma_S}(\omega) L_S(\omega) \, d\mathbb{P}_0 \le
\mathbb{P}_S(A)$. -/
theorem plantedMeasure_real_ge_integral_indicator_subhypergraphLR {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (S : Finset (Fin N)) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hp1 : ∀ e ∈ subHyperedges m S, (p e : ℝ) < 1)
    (hρ1 : ∀ e ∈ subHyperedges m S, ρ * (p e : ℝ) ≤ 1) (A ΓS : Set (HypergraphSample m N)) :
    ∫ ω in A, ΓS.indicator (subhypergraphLR p S ρ) ω ∂(nullMeasure p) ≤
      (plantedMeasure p S ρ).real A := by
  have hind := integral_indicator (μ := nullMeasure p) (s := A)
    (f := ΓS.indicator (subhypergraphLR p S ρ)) MeasurableSet.of_discrete
  rw [← hind, indicator_indicator,
    integral_indicator_subhypergraphLR_nullMeasure p S hρ0 hp1 hρ1 (A ∩ ΓS)]
  exact measureReal_mono inter_subset_left

/-- **First-moment identity**: $\mathbb{E}_0[\tilde{L}] = \binom{N}{n}^{-1} \sum_{|S| = n}
\mathbb{P}_S(\Gamma_S)$. -/
theorem integral_truncAvgLR_nullMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval) (n : ℕ)
    (ρ : Finset (Fin N) → ℝ) (Γ : Finset (Fin N) → Set (HypergraphSample m N))
    (hρ0 : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, 0 ≤ ρ S)
    (hp1 : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
      ∀ e ∈ subHyperedges m S, (p e : ℝ) < 1)
    (hρ1 : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
      ∀ e ∈ subHyperedges m S, ρ S * (p e : ℝ) ≤ 1) :
    ∫ ω, truncAvgLR p n ρ Γ ω ∂(nullMeasure p) =
      (N.choose n : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
        (plantedMeasure p S (ρ S)).real (Γ S) := by
  unfold truncAvgLR
  rw [integral_const_mul, integral_finsetSum _ (fun S _ ↦ integrable_nullMeasure p _)]
  congr 1
  exact Finset.sum_congr rfl fun S hS ↦
    integral_indicator_subhypergraphLR_nullMeasure p S (hρ0 S hS) (hp1 S hS) (hρ1 S hS) (Γ S)

/-- Sub-density domination $\int_A \tilde{L} \, d\mathbb{P}_0 \le \binom{N}{n}^{-1} \sum_{|S| = n}
\mathbb{P}_S(A)$. -/
theorem setIntegral_truncAvgLR_le_avg_plantedMeasure {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (n : ℕ) (ρ : Finset (Fin N) → ℝ) (Γ : Finset (Fin N) → Set (HypergraphSample m N))
    (hρ0 : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, 0 ≤ ρ S)
    (hp1 : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
      ∀ e ∈ subHyperedges m S, (p e : ℝ) < 1)
    (hρ1 : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
      ∀ e ∈ subHyperedges m S, ρ S * (p e : ℝ) ≤ 1)
    (A : Set (HypergraphSample m N)) :
    ∫ ω in A, truncAvgLR p n ρ Γ ω ∂(nullMeasure p) ≤
      (N.choose n : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, (plantedMeasure p S (ρ S)).real A := by
  unfold truncAvgLR
  rw [integral_const_mul,
    integral_finsetSum _ (fun S _ ↦ (integrable_nullMeasure p _).integrableOn)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact plantedMeasure_real_ge_integral_indicator_subhypergraphLR p S (hρ0 S hS) (hp1 S hS)
    (hρ1 S hS) A (Γ S)

/-- **$L^1$ risk lower bound from sub-density domination**:
$\phi_N(T) \ge \mathbb{E}_0[\mathrm{truncL}] - \mathbb{E}_0[|\mathrm{truncL} - 1|]$. -/
theorem testRisk_ge_one_sub_l1_of_density {m N : ℕ} (p : Hyperedge m N → unitInterval) {n : ℕ}
    (hn : n ≤ N) (ρ : Finset (Fin N) → ℝ) (T : HypergraphSample m N → ℕ)
    (hT : ∀ ω, T ω = 0 ∨ T ω = 1) (truncL : HypergraphSample m N → ℝ)
    (hdens : ∀ A : Set (HypergraphSample m N), MeasurableSet A →
      ∫ ω in A, truncL ω ∂(nullMeasure p) ≤
        (N.choose n : ℝ)⁻¹ *
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, (plantedMeasure p S (ρ S)).real A) :
    ∫ ω, truncL ω ∂(nullMeasure p) - ∫ ω, |truncL ω - 1| ∂(nullMeasure p) ≤
      testRisk p n ρ T := by
  let A₀ : Set (HypergraphSample m N) := {ω | T ω = 0}
  let A₁ : Set (HypergraphSample m N) := {ω | T ω = 1}
  have hA₁_meas : MeasurableSet A₁ := MeasurableSet.of_discrete
  have hA₀_meas : MeasurableSet A₀ := MeasurableSet.of_discrete
  have hcompl : A₁ᶜ = A₀ := by
    ext ω; simp only [A₀, A₁, mem_compl_iff, mem_ofPred_eq]; rcases hT ω with h | h <;> simp [h]
  have havg_le : (N.choose n : ℝ)⁻¹ *
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, (plantedMeasure p S (ρ S)).real A₀ ≤
      maxTypeIIError p n ρ T := by
    have hchp : (0 : ℝ) < (N.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
    have hsum_le :
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, (plantedMeasure p S (ρ S)).real A₀ ≤
          ∑ _S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, maxTypeIIError p n ρ T :=
      Finset.sum_le_sum fun S hS ↦ le_maxTypeIIError p ρ T (Finset.mem_powersetCard.mp hS).2
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_le
    exact (inv_mul_le_iff₀ hchp).mpr hsum_le
  have hsplit : ∫ ω in A₁, truncL ω ∂(nullMeasure p) + ∫ ω in A₀, truncL ω ∂(nullMeasure p) =
      ∫ ω, truncL ω ∂(nullMeasure p) := by
    rw [← hcompl]; exact integral_add_compl hA₁_meas (integrable_nullMeasure p truncL)
  have hdiff : ∫ ω in A₁, ((1 : ℝ) - truncL ω) ∂(nullMeasure p) =
      (nullMeasure p).real A₁ - ∫ ω in A₁, truncL ω ∂(nullMeasure p) := by
    rw [integral_sub (integrable_nullMeasure p _).integrableOn
      (integrable_nullMeasure p truncL).integrableOn, setIntegral_one_eq_measureReal]
  have h1 : ∫ ω in A₁, (-|truncL ω - 1|) ∂(nullMeasure p) ≤
      ∫ ω in A₁, ((1 : ℝ) - truncL ω) ∂(nullMeasure p) := by
    refine setIntegral_mono_on (integrable_nullMeasure p _).integrableOn
      (integrable_nullMeasure p _).integrableOn hA₁_meas fun ω _ ↦ ?_
    linarith [le_abs_self (truncL ω - 1)]
  have h2 : ∫ ω in A₁, |truncL ω - 1| ∂(nullMeasure p) ≤
      ∫ ω, |truncL ω - 1| ∂(nullMeasure p) :=
    setIntegral_le_integral (integrable_nullMeasure p _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
  rw [integral_neg] at h1
  have hA₀_ge := hdens A₀ hA₀_meas
  rw [testRisk_def]
  change ∫ ω, truncL ω ∂(nullMeasure p) - ∫ ω, |truncL ω - 1| ∂(nullMeasure p) ≤
    (nullMeasure p).real A₁ + maxTypeIIError p n ρ T
  linarith

private lemma integral_abs_le_sqrt_integral_sq {m N : ℕ} (p : Hyperedge m N → unitInterval)
    (g : HypergraphSample m N → ℝ) :
    ∫ ω, |g ω| ∂(nullMeasure p) ≤ sqrt (∫ ω, (g ω) ^ 2 ∂(nullMeasure p)) := by
  let V : ℝ := ∫ ω, (g ω) ^ 2 ∂(nullMeasure p)
  have hV_nn : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let r : ℝ := sqrt V + ε
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (sqrt_nonneg V) hε
  have hV_le : V ≤ r ^ 2 := by
    calc
      V = (sqrt V) ^ 2 := (sq_sqrt hV_nn).symm
      _ ≤ r ^ 2 := by dsimp only [r]; nlinarith [sqrt_nonneg V]
  have hpt : ∀ ω, |g ω| ≤ (1 / (2 * r)) * (g ω) ^ 2 + r / 2 := fun ω ↦ by
    have hsq : 0 ≤ (|g ω| - r) ^ 2 := sq_nonneg _
    have hexp : (|g ω| - r) ^ 2 = (g ω) ^ 2 - 2 * r * |g ω| + r ^ 2 := by
      calc
        (|g ω| - r) ^ 2 = |g ω| ^ 2 - 2 * r * |g ω| + r ^ 2 := by ring
        _ = (g ω) ^ 2 - 2 * r * |g ω| + r ^ 2 := by rw [sq_abs]
    have hdiv : |g ω| ≤ ((g ω) ^ 2 + r ^ 2) / (2 * r) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    calc
      |g ω| ≤ ((g ω) ^ 2 + r ^ 2) / (2 * r) := hdiv
      _ = (1 / (2 * r)) * (g ω) ^ 2 + r / 2 := by field_simp [hr_pos.ne']
  have hint := integral_mono (integrable_nullMeasure p _) (integrable_nullMeasure p _) hpt
  rw [integral_add (integrable_nullMeasure p _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hint
  have h1 : (1 / (2 * r)) * V ≤ (1 / (2 * r)) * r ^ 2 :=
    mul_le_mul_of_nonneg_left hV_le (by positivity)
  have h2 : (1 / (2 * r)) * r ^ 2 + r / 2 = r := by field_simp [hr_pos.ne']; ring
  linarith

/-- **Second-moment risk lower bound**:
$\phi_N(T) \ge \mathbb{E}_0[\mathrm{truncL}] - \sqrt{\mathbb{E}_0[(\mathrm{truncL} - 1)^2]}$. -/
theorem testRisk_ge_of_second_moment {m N : ℕ} (p : Hyperedge m N → unitInterval) {n : ℕ}
    (hn : n ≤ N) (ρ : Finset (Fin N) → ℝ) (T : HypergraphSample m N → ℕ)
    (hT : ∀ ω, T ω = 0 ∨ T ω = 1) (truncL : HypergraphSample m N → ℝ)
    (hdens : ∀ A : Set (HypergraphSample m N), MeasurableSet A →
      ∫ ω in A, truncL ω ∂(nullMeasure p) ≤
        (N.choose n : ℝ)⁻¹ *
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, (plantedMeasure p S (ρ S)).real A) :
    ∫ ω, truncL ω ∂(nullMeasure p) - sqrt (∫ ω, (truncL ω - 1) ^ 2 ∂(nullMeasure p)) ≤
      testRisk p n ρ T := by
  linarith [testRisk_ge_one_sub_l1_of_density p hn ρ T hT truncL hdens,
    integral_abs_le_sqrt_integral_sq p (fun ω ↦ truncL ω - 1)]

/-- Edge rate of a constant edge-probability profile `p = fun _ ↦ c` on `D` with `m ≤ D.card`. -/
lemma edgeRate_const {m N : ℕ} (c : unitInterval) {D : Finset (Fin N)} (hD : m ≤ D.card) :
    edgeRate (fun _ : Hyperedge m N ↦ c) D = (c : ℝ) := by
  have hch : (D.card.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hD).ne'
  rw [edgeRate_def, nullExpectedEdges_def, Finset.sum_const, card_subHyperedges, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hch]

end LikelihoodRatioAndRisk

end Papers.arxiv_2104_04047
