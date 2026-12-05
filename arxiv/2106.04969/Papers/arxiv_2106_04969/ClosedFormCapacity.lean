module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stelios Louka, Christos Kourtellaris,
   Charalambos D. Charalambous, "Feedback Capacity Formulas of AGN Channels Driven by
   Nonstationary Autoregressive Moving Average Noise", arXiv:2106.04969 (v1),
   https://arxiv.org/abs/2106.04969. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04969.AdmissibleCapacity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Closed-Form Feedback Capacity and Repaired Threshold Regimes

Closed-form feedback capacity formulas, optimal time-invariant strategy parameters, sharp minimal
power threshold characterization, unique-maximizer analysis, and boundary/degenerate regime
theorems for $\mathrm{ARMA}(a,c)$ AGN channels in `arXiv:2106.04969v1`.

## Main declarations

- `Papers.arxiv_2106_04969.evaG`, `Papers.arxiv_2106_04969.optK`,
  `Papers.arxiv_2106_04969.optLambda`, `Papers.arxiv_2106_04969.optKZ`,
  `Papers.arxiv_2106_04969.evaCapacityFormula`: closed-form quantities of
  Theorem `\ref{theo:eva}`.
- `Papers.arxiv_2106_04969.paperKappaMin`, `Papers.arxiv_2106_04969.evaRadicand`,
  `Papers.arxiv_2106_04969.trueKappaMin`, `Papers.arxiv_2106_04969.negRootKappa`,
  `Papers.arxiv_2106_04969.InPaperRegimeA`, `Papers.arxiv_2106_04969.InPaperRegimeB`:
  printed vs. sharp minimal power threshold and parameter-regime predicates.
- `Papers.arxiv_2106_04969.trueKappaMin_nonneg`,
  `Papers.arxiv_2106_04969.optK_pos_and_optKZ_pos_iff`,
  `Papers.arxiv_2106_04969.theo_eva_repaired`,
  `Papers.arxiv_2106_04969.unique_maximizer_theo_eva`,
  `Papers.arxiv_2106_04969.tiRate_zero_lt_tiFeedbackCapacity_iff`:
  sharp threshold equivalence, closed-form feedback capacity for all $|c| > 1$ and $a \neq c$
  above `trueKappaMin`, uniqueness of the optimal feedback strategy, and exact criterion
  $a c \neq 1$ for strict feedback gain over i.i.d. nonfeedback inputs.
- `Papers.arxiv_2106_04969.tiFeedbackCapacity_eq_awgn_of_eq`,
  `Papers.arxiv_2106_04969.tiFeedbackCapacity_zero_power`,
  `Papers.arxiv_2106_04969.no_attained_eva_bound_of_le_trueKappaMin`,
  `Papers.arxiv_2106_04969.tiRate_zero_lt_tiFeedbackCapacity_of_mul_ne_one`:
  white-noise reduction $c = a$, zero-power capacity $\kappa = 0$, non-attainment of the
  sum-of-squares upper bound for $\kappa \le \kappa_{\min}^*$, and strict feedback gain
  across all regimes whenever $a \neq c$ and $a c \neq 1$.

## Source correspondence

- Section 2.3 (Theorem `\ref{theo:eva}`, equations `\ref{reg.1}`, `\ref{reg.2}`, `\ref{kmin}`,
  `\ref{sol_1}`, `\ref{sol_12}`, `\ref{case_11}`, `\ref{case_12}`, `\ref{case_13}`, L851, and
  post-theorem discussion L860) of
  `FB_Capacity_AGN_ARMA_Noise_2021-02-02.tex`.

## Formalization Notes

- **Theorem `\ref{theo:eva}` (`\ref{kmin}`, `\ref{reg.1}`–`\ref{reg.2}`, L860 in
  `arXiv:2106.04969v1`)**:
  1. In `\ref{kmin}`, the printed threshold `paperKappaMin` has the opposite sign on the rational
     term $2 a c - a c^3 - c^2$ inside the numerator (and omits $|1 - a c|$ on the radical when
     $1 - a c < 0$). Even inside Regime A (e.g. $a = 0, c = 2, K_W = 1, \kappa = 1/6$),
     $\kappa > \kappa_{\min}^{\mathrm{printed}}$ holds while $K_Z^{\infty,*} < 0$. The exact
     threshold for $K^{\infty,*} > 0$ and $K_Z^{\infty,*} > 0$ (with $\kappa \ge 0$) is
     `trueKappaMin`.
  2. The restrictions to Regimes A and B (and $c \neq \pm\sqrt{2}$) are unnecessary: for every
     $|c| > 1$, $a \neq c$, $K_W > 0$, and $\kappa > \kappa_{\min}^*$, the closed-form tuple
     $(\Lambda^{\infty,*}, K_Z^{\infty,*})$ is admissible and uniquely attains
     `tiFeedbackCapacity = evaCapacityFormula` (`theo_eva_repaired`).
  3. Line 860 states that outside Regimes A and B or for $\kappa \le \kappa_{\min}$ no feedback
     strategy exists; in fact, for every $K_W > 0$, $\kappa > 0$, $a \neq c$, and $a c \neq 1$
     (including $|c| \le 1$ and $0 < \kappa \le \kappa_{\min}^*$), admissible feedback strategies
     strictly exceed the i.i.d. nonfeedback rate `tiRate a c kW (0, κ)`.
-/

@[expose] public section

namespace Papers.arxiv_2106_04969

/-! ### 1. Closed-form quantities and threshold predicates of Theorem `\ref{theo:eva}` -/

section ClosedFormDefs

/-- Auxiliary denominator/numerator quantity
$g = K_W (2 a - c + a^2 c^3 - 2 a^2 c) + c \kappa (c^2 - 1)^2$ in Theorem `\ref{theo:eva}`. -/
def evaG (a c kW κ : ℝ) : ℝ :=
  kW * (2 * a - c + a ^ 2 * c ^ 3 - 2 * a ^ 2 * c) + c * κ * (c ^ 2 - 1) ^ 2

/-- Definitional unfolding of `evaG`. -/
theorem evaG_def (a c kW κ : ℝ) :
    evaG a c kW κ =
      kW * (2 * a - c + a ^ 2 * c ^ 3 - 2 * a ^ 2 * c) + c * κ * (c ^ 2 - 1) ^ 2 := rfl

/-- Evaluation of `evaG`. -/
@[simp, grind =]
theorem evaG_apply (a c kW κ : ℝ) :
    evaG a c kW κ =
      kW * (2 * a - c + a ^ 2 * c ^ 3 - 2 * a ^ 2 * c) + c * κ * (c ^ 2 - 1) ^ 2 := rfl

/-- Factored form $g = K_W (1 - a c) (2 a - c - a c^2) + c \kappa (c^2 - 1)^2$ of `evaG`. -/
theorem evaG_eq (a c kW κ : ℝ) :
    evaG a c kW κ = kW * (1 - a * c) * (2 * a - c - a * c ^ 2) + c * κ * (c ^ 2 - 1) ^ 2 := by
  rw [evaG_apply]
  ring

/-- Closed-form optimal error covariance $K^{\infty,*} = g / (c (c^2 - 1) (a - c)^2)$. -/
noncomputable def optK (a c kW κ : ℝ) : ℝ :=
  evaG a c kW κ / (c * (c ^ 2 - 1) * (a - c) ^ 2)

/-- Definitional unfolding of `optK`. -/
theorem optK_def (a c kW κ : ℝ) :
    optK a c kW κ = evaG a c kW κ / (c * (c ^ 2 - 1) * (a - c) ^ 2) := rfl

/-- Evaluation of `optK`. -/
@[simp, grind =]
theorem optK_apply (a c kW κ : ℝ) :
    optK a c kW κ = evaG a c kW κ / (c * (c ^ 2 - 1) * (a - c) ^ 2) := rfl

/-- Closed-form optimal feedback gain $\Lambda^{\infty,*} = K_W (a - c)^2 (1 - a c) / g$. -/
noncomputable def optLambda (a c kW κ : ℝ) : ℝ :=
  kW * (a - c) ^ 2 * (1 - a * c) / evaG a c kW κ

/-- Definitional unfolding of `optLambda`. -/
theorem optLambda_def (a c kW κ : ℝ) :
    optLambda a c kW κ = kW * (a - c) ^ 2 * (1 - a * c) / evaG a c kW κ := rfl

/-- Evaluation of `optLambda`. -/
@[simp, grind =]
theorem optLambda_apply (a c kW κ : ℝ) :
    optLambda a c kW κ = kW * (a - c) ^ 2 * (1 - a * c) / evaG a c kW κ := rfl

/-- Closed-form optimal innovations variance
$K_Z^{\infty,*} = (c \kappa (c^2 - 1) g - K_W^2 (a - c)^2 (1 - a c)^2) / (c (c^2 - 1) g)$. -/
noncomputable def optKZ (a c kW κ : ℝ) : ℝ :=
  (c * κ * (c ^ 2 - 1) * evaG a c kW κ - kW ^ 2 * (a - c) ^ 2 * (1 - a * c) ^ 2) /
    (c * (c ^ 2 - 1) * evaG a c kW κ)

/-- Definitional unfolding of `optKZ`. -/
theorem optKZ_def (a c kW κ : ℝ) :
    optKZ a c kW κ =
      (c * κ * (c ^ 2 - 1) * evaG a c kW κ - kW ^ 2 * (a - c) ^ 2 * (1 - a * c) ^ 2) /
        (c * (c ^ 2 - 1) * evaG a c kW κ) := rfl

/-- Evaluation of `optKZ`. -/
@[simp, grind =]
theorem optKZ_apply (a c kW κ : ℝ) :
    optKZ a c kW κ =
      (c * κ * (c ^ 2 - 1) * evaG a c kW κ - kW ^ 2 * (a - c) ^ 2 * (1 - a * c) ^ 2) /
        (c * (c ^ 2 - 1) * evaG a c kW κ) := rfl

/-- Closed-form feedback capacity expression
$\frac{1}{2} \log\bigl((c K_W (c - 2 a + a^2 c) + c^2 \kappa (c^2 - 1)) / (K_W (c^2 - 1))\bigr)$.
-/
noncomputable def evaCapacityFormula (a c kW κ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    Real.log ((c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * κ * (c ^ 2 - 1)) / (kW * (c ^ 2 - 1)))

/-- Definitional unfolding of `evaCapacityFormula`. -/
theorem evaCapacityFormula_def (a c kW κ : ℝ) :
    evaCapacityFormula a c kW κ =
      (1 / 2 : ℝ) *
        Real.log
          ((c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * κ * (c ^ 2 - 1)) / (kW * (c ^ 2 - 1))) :=
  rfl

/-- Evaluation of `evaCapacityFormula`. -/
@[simp, grind =]
theorem evaCapacityFormula_apply (a c kW κ : ℝ) :
    evaCapacityFormula a c kW κ =
      (1 / 2 : ℝ) *
        Real.log
          ((c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * κ * (c ^ 2 - 1)) / (kW * (c ^ 2 - 1))) :=
  rfl

/-- Exact printed minimal-power formula $\kappa_{\min}$ from equation `\ref{kmin}`. -/
noncomputable def paperKappaMin (a c kW : ℝ) : ℝ :=
  kW * (1 - a * c) *
    (2 * a * c - a * c ^ 3 - c ^ 2 +
      √(c ^ 3 * (a ^ 2 * c ^ 3 - 6 * a * c ^ 2 + 4 * a + 4 * c ^ 3 - 3 * c))) /
    (2 * c ^ 2 * (c ^ 2 - 1) ^ 2)

/-- Definitional unfolding of `paperKappaMin`. -/
theorem paperKappaMin_def (a c kW : ℝ) :
    paperKappaMin a c kW =
      kW * (1 - a * c) *
        (2 * a * c - a * c ^ 3 - c ^ 2 +
          √(c ^ 3 * (a ^ 2 * c ^ 3 - 6 * a * c ^ 2 + 4 * a + 4 * c ^ 3 - 3 * c))) /
        (2 * c ^ 2 * (c ^ 2 - 1) ^ 2) := rfl

/-- Evaluation of `paperKappaMin`. -/
@[simp, grind =]
theorem paperKappaMin_apply (a c kW : ℝ) :
    paperKappaMin a c kW =
      kW * (1 - a * c) *
        (2 * a * c - a * c ^ 3 - c ^ 2 +
          √(c ^ 3 * (a ^ 2 * c ^ 3 - 6 * a * c ^ 2 + 4 * a + 4 * c ^ 3 - 3 * c))) /
        (2 * c ^ 2 * (c ^ 2 - 1) ^ 2) := rfl

/-- Discriminant polynomial $c^2 (a^2 c^4 - 6 a c^3 + 4 a c + 4 c^4 - 3 c^2)$ governing the
innovations-variance threshold quadratic. -/
def evaRadicand (a c : ℝ) : ℝ :=
  c ^ 2 * (a ^ 2 * c ^ 4 - 6 * a * c ^ 3 + 4 * a * c + 4 * c ^ 4 - 3 * c ^ 2)

/-- Definitional unfolding of `evaRadicand`. -/
theorem evaRadicand_def (a c : ℝ) :
    evaRadicand a c =
      c ^ 2 * (a ^ 2 * c ^ 4 - 6 * a * c ^ 3 + 4 * a * c + 4 * c ^ 4 - 3 * c ^ 2) := rfl

/-- Evaluation of `evaRadicand`. -/
@[simp, grind =]
theorem evaRadicand_apply (a c : ℝ) :
    evaRadicand a c =
      c ^ 2 * (a ^ 2 * c ^ 4 - 6 * a * c ^ 3 + 4 * a * c + 4 * c ^ 4 - 3 * c ^ 2) := rfl

/-- Sum-of-squares decomposition of `evaRadicand` when $|c| \ge 1$. -/
theorem evaRadicand_eq_sos (a c : ℝ) :
    evaRadicand a c =
      (2 * a * c - c ^ 2 - a * c ^ 3) ^ 2 + 4 * c ^ 2 * (c ^ 2 - 1) * (a - c) ^ 2 := by
  rw [evaRadicand_apply]
  ring

/-- Polynomial identity matching `evaRadicand` with the radicand in `paperKappaMin`. -/
theorem evaRadicand_eq_printed (a c : ℝ) :
    evaRadicand a c =
      c ^ 3 * (a ^ 2 * c ^ 3 - 6 * a * c ^ 2 + 4 * a + 4 * c ^ 3 - 3 * c) := by
  rw [evaRadicand_apply]
  ring

/-- Nonnegativity of `evaRadicand` whenever $1 \le |c|$. -/
theorem evaRadicand_nonneg {a c : ℝ} (hc : 1 ≤ |c|) : 0 ≤ evaRadicand a c := by
  have hcsq : 1 ≤ c ^ 2 := by
    have h1 : (1 : ℝ) ^ 2 ≤ |c| ^ 2 := pow_le_pow_left₀ zero_le_one hc 2
    simpa [sq_abs] using h1
  have hc1 : 0 ≤ c ^ 2 - 1 := sub_nonneg.mpr hcsq
  rw [evaRadicand_eq_sos]
  positivity

/-- Strict positivity of `evaRadicand` whenever $1 < |c|$ and $a \neq c$. -/
theorem evaRadicand_pos {a c : ℝ} (hc : 1 < |c|) (hac : a ≠ c) : 0 < evaRadicand a c := by
  have hcsq : 1 < c ^ 2 := by
    have h1 : (1 : ℝ) ^ 2 < |c| ^ 2 := pow_lt_pow_left₀ hc zero_le_one (by norm_num)
    simpa [sq_abs] using h1
  have hc1 : 0 < c ^ 2 - 1 := sub_pos.mpr hcsq
  have hc2 : 0 < c ^ 2 := by linarith
  have hac2 : 0 < (a - c) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hac)
  have hterm : 0 < 4 * c ^ 2 * (c ^ 2 - 1) * (a - c) ^ 2 := by positivity
  rw [evaRadicand_eq_sos]
  linarith [sq_nonneg (2 * a * c - c ^ 2 - a * c ^ 3)]

/-- Sharp minimal power threshold $\kappa_{\min}^*$ above which $K^{\infty,*} > 0$ and
$K_Z^{\infty,*} > 0$. -/
noncomputable def trueKappaMin (a c kW : ℝ) : ℝ :=
  kW * (-(1 - a * c) * (2 * a * c - c ^ 2 - a * c ^ 3) + |1 - a * c| * √(evaRadicand a c)) /
    (2 * c ^ 2 * (c ^ 2 - 1) ^ 2)

/-- Definitional unfolding of `trueKappaMin`. -/
theorem trueKappaMin_def (a c kW : ℝ) :
    trueKappaMin a c kW =
      kW * (-(1 - a * c) * (2 * a * c - c ^ 2 - a * c ^ 3) + |1 - a * c| * √(evaRadicand a c)) /
        (2 * c ^ 2 * (c ^ 2 - 1) ^ 2) := rfl

/-- Evaluation of `trueKappaMin`. -/
@[simp, grind =]
theorem trueKappaMin_apply (a c kW : ℝ) :
    trueKappaMin a c kW =
      kW * (-(1 - a * c) * (2 * a * c - c ^ 2 - a * c ^ 3) + |1 - a * c| * √(evaRadicand a c)) /
        (2 * c ^ 2 * (c ^ 2 - 1) ^ 2) := rfl

/-- Companion nonpositive quadratic root associated with the $K_Z^{\infty,*}$ numerator. -/
noncomputable def negRootKappa (a c kW : ℝ) : ℝ :=
  kW * (-(1 - a * c) * (2 * a * c - c ^ 2 - a * c ^ 3) - |1 - a * c| * √(evaRadicand a c)) /
    (2 * c ^ 2 * (c ^ 2 - 1) ^ 2)

/-- Definitional unfolding of `negRootKappa`. -/
theorem negRootKappa_def (a c kW : ℝ) :
    negRootKappa a c kW =
      kW * (-(1 - a * c) * (2 * a * c - c ^ 2 - a * c ^ 3) - |1 - a * c| * √(evaRadicand a c)) /
        (2 * c ^ 2 * (c ^ 2 - 1) ^ 2) := rfl

/-- Evaluation of `negRootKappa`. -/
@[simp, grind =]
theorem negRootKappa_apply (a c kW : ℝ) :
    negRootKappa a c kW =
      kW * (-(1 - a * c) * (2 * a * c - c ^ 2 - a * c ^ 3) - |1 - a * c| * √(evaRadicand a c)) /
        (2 * c ^ 2 * (c ^ 2 - 1) ^ 2) := rfl

/-- Printed parameter Regime A (`\ref{reg.1}`) of Theorem `\ref{theo:eva}`. -/
def InPaperRegimeA (a c : ℝ) : Prop :=
  (1 < c ∧ c ≠ √2) ∧ -c / (c ^ 2 - 2) ≤ a ∧ a ≤ 1 / c

/-- Definitional unfolding of `InPaperRegimeA`. -/
theorem inPaperRegimeA_def (a c : ℝ) :
    InPaperRegimeA a c = ((1 < c ∧ c ≠ √2) ∧ -c / (c ^ 2 - 2) ≤ a ∧ a ≤ 1 / c) := rfl

/-- Equivalence characterization of `InPaperRegimeA`. -/
@[simp, grind =]
theorem inPaperRegimeA_iff (a c : ℝ) :
    InPaperRegimeA a c ↔ (1 < c ∧ c ≠ √2) ∧ -c / (c ^ 2 - 2) ≤ a ∧ a ≤ 1 / c := Iff.rfl

/-- Printed parameter Regime B (`\ref{reg.2}`) of Theorem `\ref{theo:eva}`. -/
def InPaperRegimeB (a c : ℝ) : Prop :=
  (c < -1 ∧ c ≠ -√2) ∧ (a ≤ 1 / c ∨ -c / (c ^ 2 - 2) ≤ a)

/-- Definitional unfolding of `InPaperRegimeB`. -/
theorem inPaperRegimeB_def (a c : ℝ) :
    InPaperRegimeB a c = ((c < -1 ∧ c ≠ -√2) ∧ (a ≤ 1 / c ∨ -c / (c ^ 2 - 2) ≤ a)) := rfl

/-- Equivalence characterization of `InPaperRegimeB`. -/
@[simp, grind =]
theorem inPaperRegimeB_iff (a c : ℝ) :
    InPaperRegimeB a c ↔ (c < -1 ∧ c ≠ -√2) ∧ (a ≤ 1 / c ∨ -c / (c ^ 2 - 2) ≤ a) := Iff.rfl

end ClosedFormDefs

/-! ### 2. Threshold characterization and repaired Theorem `\ref{theo:eva}` -/

section RepairedTheoremEva

private theorem one_lt_sq_of_one_lt_abs {c : ℝ} (hc : 1 < |c|) : 1 < c ^ 2 := by
  have h1 : (1 : ℝ) ^ 2 < |c| ^ 2 := pow_lt_pow_left₀ hc zero_le_one (by norm_num)
  simpa [sq_abs] using h1

private theorem abs_linear_le_sqrt_evaRadicand {a c : ℝ} (hc : 1 ≤ |c|) :
    |2 * a * c - c ^ 2 - a * c ^ 3| ≤ √(evaRadicand a c) := by
  have hcsq : 1 ≤ c ^ 2 := by
    have h1 : (1 : ℝ) ^ 2 ≤ |c| ^ 2 := pow_le_pow_left₀ zero_le_one hc 2
    simpa [sq_abs] using h1
  have hc1 : 0 ≤ c ^ 2 - 1 := sub_nonneg.mpr hcsq
  have hle : (2 * a * c - c ^ 2 - a * c ^ 3) ^ 2 ≤ evaRadicand a c := by
    rw [evaRadicand_eq_sos]
    have hterm : 0 ≤ 4 * c ^ 2 * (c ^ 2 - 1) * (a - c) ^ 2 := by positivity
    linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

private theorem abs_linear_lt_sqrt_evaRadicand {a c : ℝ} (hc : 1 < |c|) (hac : a ≠ c) :
    |2 * a * c - c ^ 2 - a * c ^ 3| < √(evaRadicand a c) := by
  have hcsq : 1 < c ^ 2 := one_lt_sq_of_one_lt_abs hc
  have hc1 : 0 < c ^ 2 - 1 := sub_pos.mpr hcsq
  have hc2 : 0 < c ^ 2 := by linarith
  have hac2 : 0 < (a - c) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hac)
  have hlt : (2 * a * c - c ^ 2 - a * c ^ 3) ^ 2 < evaRadicand a c := by
    rw [evaRadicand_eq_sos]
    have hterm : 0 < 4 * c ^ 2 * (c ^ 2 - 1) * (a - c) ^ 2 := by positivity
    linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt

/-- Nonnegativity of `trueKappaMin` for $K_W > 0$ and $1 < |c|$. -/
theorem trueKappaMin_nonneg {a c kW : ℝ} (hkW : 0 < kW) (hc : 1 < |c|) :
    0 ≤ trueKappaMin a c kW := by
  have hcsq : 1 < c ^ 2 := one_lt_sq_of_one_lt_abs hc
  have hc1 : 0 < c ^ 2 - 1 := sub_pos.mpr hcsq
  have hc2 : 0 < c ^ 2 := by linarith
  have hle := abs_linear_le_sqrt_evaRadicand hc.le (a := a)
  have hmul :
      |(1 - a * c) * (2 * a * c - c ^ 2 - a * c ^ 3)| ≤
        |1 - a * c| * √(evaRadicand a c) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have hnum : 0 ≤ -(1 - a * c) * (2 * a * c - c ^ 2 - a * c ^ 3) +
      |1 - a * c| * √(evaRadicand a c) := by
    have habs := le_abs_self ((1 - a * c) * (2 * a * c - c ^ 2 - a * c ^ 3))
    linarith
  rw [trueKappaMin_apply]
  exact div_nonneg (mul_nonneg hkW.le hnum) (by positivity)

/-- Nonpositivity of `negRootKappa` for $K_W > 0$ and $1 < |c|$. -/
theorem negRootKappa_nonpos {a c kW : ℝ} (hkW : 0 < kW) (hc : 1 < |c|) :
    negRootKappa a c kW ≤ 0 := by
  have hcsq : 1 < c ^ 2 := one_lt_sq_of_one_lt_abs hc
  have hc1 : 0 < c ^ 2 - 1 := sub_pos.mpr hcsq
  have hc2 : 0 < c ^ 2 := by linarith
  have hle := abs_linear_le_sqrt_evaRadicand hc.le (a := a)
  have hmul :
      |(1 - a * c) * (2 * a * c - c ^ 2 - a * c ^ 3)| ≤
        |1 - a * c| * √(evaRadicand a c) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have hnum : -(1 - a * c) * (2 * a * c - c ^ 2 - a * c ^ 3) -
      |1 - a * c| * √(evaRadicand a c) ≤ 0 := by
    have habs := neg_abs_le ((1 - a * c) * (2 * a * c - c ^ 2 - a * c ^ 3))
    linarith
  rw [negRootKappa_apply]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hkW.le hnum) (by positivity)

/-- For $K_W > 0$, $1 < |c|$, and $a \neq c$, `trueKappaMin` vanishes if and only if $a c = 1$. -/
theorem trueKappaMin_eq_zero_iff {a c kW : ℝ} (hkW : 0 < kW) (hc : 1 < |c|) (hac : a ≠ c) :
    trueKappaMin a c kW = 0 ↔ a * c = 1 := by
  have hcsq : 1 < c ^ 2 := one_lt_sq_of_one_lt_abs hc
  have hc1 : 0 < c ^ 2 - 1 := sub_pos.mpr hcsq
  have hc2 : 0 < c ^ 2 := by linarith
  have hden : 0 < 2 * c ^ 2 * (c ^ 2 - 1) ^ 2 := by positivity
  constructor
  · intro h0
    by_contra hne
    have h1ac : 0 < |1 - a * c| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hlt := abs_linear_lt_sqrt_evaRadicand hc hac
    have hmul :
        |(1 - a * c) * (2 * a * c - c ^ 2 - a * c ^ 3)| <
          |1 - a * c| * √(evaRadicand a c) := by
      rw [abs_mul]
      exact mul_lt_mul_of_pos_left hlt h1ac
    have hnum : 0 < -(1 - a * c) * (2 * a * c - c ^ 2 - a * c ^ 3) +
        |1 - a * c| * √(evaRadicand a c) := by
      have habs := le_abs_self ((1 - a * c) * (2 * a * c - c ^ 2 - a * c ^ 3))
      linarith
    have hpos : 0 < trueKappaMin a c kW := by
      rw [trueKappaMin_apply]
      exact div_pos (mul_pos hkW hnum) hden
    linarith
  · intro hac1
    have hsub : 1 - a * c = 0 := by linarith
    simp [trueKappaMin_apply, hsub]

/-- Strict positivity of `trueKappaMin` when $K_W > 0$, $1 < |c|$, $a \neq c$, and
$a c \neq 1$. -/
theorem trueKappaMin_pos_iff {a c kW : ℝ} (hkW : 0 < kW) (hc : 1 < |c|) (hac : a ≠ c) :
    0 < trueKappaMin a c kW ↔ a * c ≠ 1 := by
  have hnn := trueKappaMin_nonneg (a := a) hkW hc
  constructor
  · intro hpos hac1
    linarith [(trueKappaMin_eq_zero_iff hkW hc hac).mpr hac1]
  · intro hac1
    exact lt_of_le_of_ne hnn (Ne.symm ((trueKappaMin_eq_zero_iff hkW hc hac).not.mpr hac1))

private theorem optKZ_num_eq_quad_roots_aux {a c kW κ Y : ℝ} (hc0 : c ≠ 0) (hc1 : c ^ 2 - 1 ≠ 0)
    (hY : Y ^ 2 =
      (1 - a * c) ^ 2 *
        ((2 * a * c - c ^ 2 - a * c ^ 3) ^ 2 + 4 * c ^ 2 * (c ^ 2 - 1) * (a - c) ^ 2)) :
    c * κ * (c ^ 2 - 1) * evaG a c kW κ - kW ^ 2 * (a - c) ^ 2 * (1 - a * c) ^ 2 =
      c ^ 2 * (c ^ 2 - 1) ^ 3 *
        (κ - kW * (-(1 - a * c) * (2 * a * c - c ^ 2 - a * c ^ 3) + Y) /
          (2 * c ^ 2 * (c ^ 2 - 1) ^ 2)) *
        (κ - kW * (-(1 - a * c) * (2 * a * c - c ^ 2 - a * c ^ 3) - Y) /
          (2 * c ^ 2 * (c ^ 2 - 1) ^ 2)) := by
  rw [evaG_eq]
  field_simp [hc0, hc1]
  linear_combination kW ^ 2 * hY

/-- Exact quadratic factorization of the numerator of `optKZ` in terms of `trueKappaMin` and
`negRootKappa` when $1 < |c|$. -/
theorem optKZ_num_eq_quad_roots {a c kW κ : ℝ} (hc : 1 < |c|) :
    c * κ * (c ^ 2 - 1) * evaG a c kW κ - kW ^ 2 * (a - c) ^ 2 * (1 - a * c) ^ 2 =
      c ^ 2 * (c ^ 2 - 1) ^ 3 * (κ - trueKappaMin a c kW) * (κ - negRootKappa a c kW) := by
  have hcsq : 1 < c ^ 2 := one_lt_sq_of_one_lt_abs hc
  have hc1 : c ^ 2 - 1 ≠ 0 := (sub_pos.mpr hcsq).ne'
  have hc0 : c ≠ 0 := by intro h0; rw [h0, abs_zero] at hc; linarith
  rw [trueKappaMin_apply, negRootKappa_apply]
  refine optKZ_num_eq_quad_roots_aux hc0 hc1 ?_
  rw [mul_pow, sq_abs, Real.sq_sqrt (evaRadicand_nonneg hc.le), evaRadicand_eq_sos]

/-- When $K_W > 0$, $1 < |c|$, $a \neq c$, and $\kappa > \kappa_{\min}^*$, $c \cdot g > 0$ (so
$g \neq 0$), $K^{\infty,*} > 0$, and $K_Z^{\infty,*} > 0$. -/
theorem mul_evaG_pos_and_optK_pos_and_optKZ_pos {a c kW κ : ℝ} (hkW : 0 < kW) (hc : 1 < |c|)
    (hac : a ≠ c) (hκ : trueKappaMin a c kW < κ) :
    0 < c * evaG a c kW κ ∧ 0 < optK a c kW κ ∧ 0 < optKZ a c kW κ := by
  have hcsq : 1 < c ^ 2 := one_lt_sq_of_one_lt_abs hc
  have hc1 : 0 < c ^ 2 - 1 := sub_pos.mpr hcsq
  have hc2 : 0 < c ^ 2 := by linarith
  have hkmin_nn : 0 ≤ trueKappaMin a c kW := trueKappaMin_nonneg hkW hc
  have hneg_np : negRootKappa a c kW ≤ 0 := negRootKappa_nonpos hkW hc
  have hκ_pos : 0 < κ := lt_of_le_of_lt hkmin_nn hκ
  have h1 : 0 < κ - trueKappaMin a c kW := sub_pos.mpr hκ
  have h2 : 0 < κ - negRootKappa a c kW := by linarith
  have hQ : 0 < c * κ * (c ^ 2 - 1) * evaG a c kW κ - kW ^ 2 * (a - c) ^ 2 * (1 - a * c) ^ 2 := by
    rw [optKZ_num_eq_quad_roots hc]
    positivity
  have hcevaG : 0 < c * evaG a c kW κ := by
    have hsq : 0 ≤ kW ^ 2 * (a - c) ^ 2 * (1 - a * c) ^ 2 := by positivity
    have hprod : 0 < (κ * (c ^ 2 - 1)) * (c * evaG a c kW κ) := by linarith
    exact pos_of_mul_pos_right hprod (mul_pos hκ_pos hc1).le
  have hac2 : 0 < (a - c) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hac)
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hcevaG.ne'
  have hoptK : 0 < optK a c kW κ := by
    have hrew : optK a c kW κ = (c * evaG a c kW κ) / (c ^ 2 * (c ^ 2 - 1) * (a - c) ^ 2) := by
      rw [optK_apply]
      field_simp [hc0]
    rw [hrew]
    exact div_pos hcevaG (by positivity)
  have hoptKZ : 0 < optKZ a c kW κ := by
    have hden : 0 < c * (c ^ 2 - 1) * evaG a c kW κ := by
      have hrew : c * (c ^ 2 - 1) * evaG a c kW κ = (c ^ 2 - 1) * (c * evaG a c kW κ) := by ring
      rw [hrew]
      exact mul_pos hc1 hcevaG
    rw [optKZ_apply]
    exact div_pos hQ hden
  exact ⟨hcevaG, hoptK, hoptKZ⟩

/-- Exact characterization of `trueKappaMin`: for $K_W > 0$, $1 < |c|$, and $a \neq c$,
$\kappa \ge 0$, $K^{\infty,*} > 0$, and $K_Z^{\infty,*} > 0$ hold simultaneously if and only if
$\kappa > \kappa_{\min}^*$. -/
theorem optK_pos_and_optKZ_pos_iff {a c kW κ : ℝ} (hkW : 0 < kW) (hc : 1 < |c|) (hac : a ≠ c) :
    (0 ≤ κ ∧ 0 < optK a c kW κ ∧ 0 < optKZ a c kW κ) ↔ trueKappaMin a c kW < κ := by
  constructor
  · rintro ⟨hκ_nn, hoptK, hoptKZ⟩
    have hcsq : 1 < c ^ 2 := one_lt_sq_of_one_lt_abs hc
    have hc1 : 0 < c ^ 2 - 1 := sub_pos.mpr hcsq
    have hc2 : 0 < c ^ 2 := by linarith
    have hac2 : 0 < (a - c) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hac)
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hc
      linarith
    have hcevaG : 0 < c * evaG a c kW κ := by
      have hrew : optK a c kW κ = (c * evaG a c kW κ) / (c ^ 2 * (c ^ 2 - 1) * (a - c) ^ 2) := by
        rw [optK_apply]
        field_simp [hc0]
      rw [hrew] at hoptK
      exact (div_pos_iff_of_pos_right (by positivity)).mp hoptK
    have hden : 0 < c * (c ^ 2 - 1) * evaG a c kW κ := by
      have hrew : c * (c ^ 2 - 1) * evaG a c kW κ = (c ^ 2 - 1) * (c * evaG a c kW κ) := by ring
      rw [hrew]
      exact mul_pos hc1 hcevaG
    have hQ :
        0 < c * κ * (c ^ 2 - 1) * evaG a c kW κ - kW ^ 2 * (a - c) ^ 2 * (1 - a * c) ^ 2 := by
      rw [optKZ_apply] at hoptKZ
      exact (div_pos_iff_of_pos_right hden).mp hoptKZ
    rw [optKZ_num_eq_quad_roots hc] at hQ
    have hneg_np : negRootKappa a c kW ≤ 0 := negRootKappa_nonpos hkW hc
    have hfac_nn : 0 ≤ κ - negRootKappa a c kW := by linarith
    have hlead : 0 < c ^ 2 * (c ^ 2 - 1) ^ 3 := by positivity
    have hprod : 0 < (κ - trueKappaMin a c kW) * (κ - negRootKappa a c kW) := by
      have hQ' : 0 < (c ^ 2 * (c ^ 2 - 1) ^ 3) *
          ((κ - trueKappaMin a c kW) * (κ - negRootKappa a c kW)) := by linarith
      exact pos_of_mul_pos_right hQ' hlead.le
    rcases hfac_nn.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero] at hprod
      exact absurd hprod (lt_irrefl _)
    · have hsub : 0 < κ - trueKappaMin a c kW := pos_of_mul_pos_left hprod hpos.le
      linarith
  · intro hκ
    obtain ⟨_, hoptK, hoptKZ⟩ := mul_evaG_pos_and_optK_pos_and_optKZ_pos hkW hc hac hκ
    exact ⟨le_trans (trueKappaMin_nonneg hkW hc) hκ.le, hoptK, hoptKZ⟩

/-- Any strictly positive ARE solution in the unstable pole regime $1 < |c|$ with $K_W > 0$ and
$K_Z \ge 0$ necessarily has nonzero observation coefficient $C = \Lambda + c - a \neq 0$ (hence
detectability). -/
theorem obsMatrixC_ne_zero_of_isARESol_of_one_lt_abs {a c kW lam kZ K : ℝ} (hkW : 0 < kW)
    (hc : 1 < |c|) (hkZ : 0 ≤ kZ) (hK : 0 < K) (hARE : isARESol a c kW lam kZ K) :
    obsMatrixC a c lam ≠ 0 := by
  intro hC
  have hcsq : 1 < c ^ 2 := one_lt_sq_of_one_lt_abs hc
  have hc1 : 0 < c ^ 2 - 1 := sub_pos.mpr hcsq
  have hpoly := (isARESol_iff_poly hkW hkZ).mp hARE |>.2
  have hlam : lam - a = -c := by
    have h0 : lam + c - a = 0 := by simpa only [obsMatrixC_apply] using hC
    linarith
  have hsq : (lam - a) ^ 2 - 1 = c ^ 2 - 1 := by
    rw [hlam]
    ring
  rw [hC, hsq] at hpoly
  have hpos : 0 < (c ^ 2 - 1) * (kW + kZ) * K + kW * kZ := by
    have h1 : 0 < (c ^ 2 - 1) * (kW + kZ) * K := by positivity
    have h2 : 0 ≤ kW * kZ := by positivity
    linarith
  linarith

/-- Repaired sharp closed-form feedback capacity theorem (Theorem `\ref{theo:eva}` without
artificial Regime A/B or $c \neq \pm\sqrt{2}$ restrictions): for all $K_W > 0$, $1 < |c|$,
$a \neq c$, and $\kappa > \kappa_{\min}^*$, the closed-form pair
$(\Lambda^{\infty,*}, K_Z^{\infty,*})$ belongs to ${\cal P}^\infty(\kappa)$, satisfies
$K^\infty = K^{\infty,*}$ and steady-state power $\kappa$, and attains
`tiFeedbackCapacity a c kW κ = evaCapacityFormula a c kW κ`. -/
theorem theo_eva_repaired {a c kW κ : ℝ} (hkW : 0 < kW) (hc : 1 < |c|) (hac : a ≠ c)
    (hκ : trueKappaMin a c kW < κ) :
    (optLambda a c kW κ, optKZ a c kW κ) ∈ admissibleSetPower a c kW κ ∧
      uniqueStabilizingARE a c kW (optLambda a c kW κ) (optKZ a c kW κ) = optK a c kW κ ∧
      powerObj (optLambda a c kW κ) (optKZ a c kW κ) (optK a c kW κ) = κ ∧
      innovVar a c kW (optK a c kW κ) (optLambda a c kW κ) (optKZ a c kW κ) =
        (c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * κ * (c ^ 2 - 1)) / (c ^ 2 - 1) ∧
      tiRate a c kW (optLambda a c kW κ, optKZ a c kW κ) = evaCapacityFormula a c kW κ ∧
      tiFeedbackCapacity a c kW κ = evaCapacityFormula a c kW κ := by
  obtain ⟨hcevaG, hoptK, hoptKZ⟩ := mul_evaG_pos_and_optK_pos_and_optKZ_pos hkW hc hac hκ
  have hcsq : 1 < c ^ 2 := one_lt_sq_of_one_lt_abs hc
  have hc1 : 0 < c ^ 2 - 1 := sub_pos.mpr hcsq
  have hc1_ne : c ^ 2 - 1 ≠ 0 := hc1.ne'
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hcevaG.ne'
  have hac_ne : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hevaG_ne : evaG a c kW κ ≠ 0 := right_ne_zero_of_mul hcevaG.ne'
  have hARE : isARESol a c kW (optLambda a c kW κ) (optKZ a c kW κ) (optK a c kW κ) := by
    rw [isARESol_iff_poly hkW hoptKZ.le]
    refine ⟨hoptK.le, ?_⟩
    rw [obsMatrixC_apply, optLambda_apply, optKZ_apply, optK_apply]
    field_simp [hc0, hc1_ne, hac_ne, hevaG_ne]
    rw [evaG_apply]
    ring
  have hC_ne : obsMatrixC a c (optLambda a c kW κ) ≠ 0 :=
    obsMatrixC_ne_zero_of_isARESol_of_one_lt_abs hkW hc hoptKZ.le hoptK hARE
  have hdet : IsDetectable a c (optLambda a c kW κ) := isDetectable_iff.mpr (Or.inl hC_ne)
  have hstab : IsStabilizable a c kW (optLambda a c kW κ) (optKZ a c kW κ) :=
    (isStabilizable_iff hkW hoptKZ.le).mpr (Or.inl hoptKZ)
  have hKeq :
      uniqueStabilizingARE a c kW (optLambda a c kW κ) (optKZ a c kW κ) = optK a c kW κ :=
    (uniqueStabilizingARE_unique hkW hoptKZ.le hdet hstab hARE).symm
  have hpow : powerObj (optLambda a c kW κ) (optKZ a c kW κ) (optK a c kW κ) = κ := by
    rw [powerObj_apply, optLambda_apply, optKZ_apply, optK_apply]
    field_simp [hc0, hc1_ne, hac_ne, hevaG_ne]
    ring
  have hmem : (optLambda a c kW κ, optKZ a c kW κ) ∈ admissibleSetPower a c kW κ := by
    refine ⟨⟨hoptKZ.le, hdet, hstab⟩, ?_⟩
    rw [hKeq, hpow]
  have hinnov :
      innovVar a c kW (optK a c kW κ) (optLambda a c kW κ) (optKZ a c kW κ) =
        (c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * κ * (c ^ 2 - 1)) / (c ^ 2 - 1) := by
    rw [innovVar_apply, optLambda_apply, optKZ_apply, optK_apply]
    field_simp [hc0, hc1_ne, hac_ne, hevaG_ne]
    rw [evaG_apply]
    ring
  have hrate :
      tiRate a c kW (optLambda a c kW κ, optKZ a c kW κ) = evaCapacityFormula a c kW κ := by
    rw [tiRate_apply, infoObj_apply, hKeq, hinnov, evaCapacityFormula_apply]
    congr 2
    field_simp [hc1_ne, hkW.ne']
  have hmax : ∀ q ∈ admissibleSetPower a c kW κ,
      tiRate a c kW q ≤ tiRate a c kW (optLambda a c kW κ, optKZ a c kW κ) := by
    intro q hq
    have hKq : 0 ≤ uniqueStabilizingARE a c kW q.1 q.2 :=
      uniqueStabilizingARE_nonneg hkW hq.1.1 hq.1.2.1 hq.1.2.2
    have hIq : 0 < innovVar a c kW (uniqueStabilizingARE a c kW q.1 q.2) q.1 q.2 :=
      innovVar_pos hkW hKq hq.1.1
    have hub := innovVar_le_of_one_lt_abs hkW hc hq
    rw [← hinnov] at hub
    rw [tiRate_apply, tiRate_apply, infoObj_apply, infoObj_apply, hKeq]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos hIq hkW) (div_le_div_of_nonneg_right hub hkW.le)) (by norm_num)
  have hcap : tiFeedbackCapacity a c kW κ = evaCapacityFormula a c kW κ := by
    rw [thmf_eq_max_of_attained hmem hmax, hrate]
  exact ⟨hmem, hKeq, hpow, hinnov, hrate, hcap⟩

/-- Equality characterization in the sum-of-squares upper bound: for $K_W > 0$, $1 < |c|$,
$a \neq c$, $\kappa \ge 0$, and $p \in {\cal P}^\infty(\kappa)$ (with either $\kappa > 0$ or
$a c \neq 1$), `tiRate a c kW p` equals `evaCapacityFormula a c kW κ` if and only if
$\kappa > \kappa_{\min}^*$ and $p = (\Lambda^{\infty,*}, K_Z^{\infty,*})$. -/
theorem tiRate_eq_evaCapacityFormula_iff {a c kW κ : ℝ} {p : ℝ × ℝ} (hkW : 0 < kW)
    (hc : 1 < |c|) (hac : a ≠ c) (hκ : 0 ≤ κ) (hndeg : 0 < κ ∨ a * c ≠ 1)
    (hp : p ∈ admissibleSetPower a c kW κ) :
    tiRate a c kW p = evaCapacityFormula a c kW κ ↔
      trueKappaMin a c kW < κ ∧ p = (optLambda a c kW κ, optKZ a c kW κ) := by
  have hcsq : 1 < c ^ 2 := one_lt_sq_of_one_lt_abs hc
  have hc1 : 0 < c ^ 2 - 1 := sub_pos.mpr hcsq
  have hc2 : 0 < c ^ 2 := by linarith
  have hc0 : c ≠ 0 := by intro h0; rw [h0, abs_zero] at hc; linarith
  have hac_ne : a - c ≠ 0 := sub_ne_zero.mpr hac
  constructor
  · intro heq
    set K := uniqueStabilizingARE a c kW p.1 p.2
    have hK : 0 ≤ K := uniqueStabilizingARE_nonneg hkW hp.1.1 hp.1.2.1 hp.1.2.2
    have hkZ : 0 ≤ p.2 := hp.1.1
    have hARE : isARESol a c kW p.1 p.2 K :=
      uniqueStabilizingARE_aresol hkW hp.1.1 hp.1.2.1 hp.1.2.2
    have hI : 0 < innovVar a c kW K p.1 p.2 := innovVar_pos hkW hK hkZ
    have hnum_pos :
        0 < (c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * κ * (c ^ 2 - 1)) / (c ^ 2 - 1) := by
      have hid : c * kW * (c - 2 * a + a ^ 2 * c) =
          kW * ((a * c - 1) ^ 2 + (c ^ 2 - 1)) := by ring
      rw [hid]
      positivity
    have hinnov_eq :
        innovVar a c kW K p.1 p.2 =
          (c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * κ * (c ^ 2 - 1)) / (c ^ 2 - 1) := by
      rw [tiRate_apply, infoObj_apply, evaCapacityFormula_apply] at heq
      have hlog :
          Real.log (innovVar a c kW K p.1 p.2 / kW) =
            Real.log
              ((c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * κ * (c ^ 2 - 1)) /
                (kW * (c ^ 2 - 1))) := by linarith
      have hdiv_eq := Real.log_injOn_pos (div_pos hI hkW) (by
        have hrew :
            (c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * κ * (c ^ 2 - 1)) / (kW * (c ^ 2 - 1)) =
              ((c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * κ * (c ^ 2 - 1)) / (c ^ 2 - 1)) /
                kW := by
          field_simp [hc1.ne', hkW.ne']
        rw [hrew]
        exact div_pos hnum_pos hkW) hlog
      field_simp [hkW.ne', hc1.ne'] at hdiv_eq ⊢
      linarith
    have hsos := are_sos_upper_bound κ hc1.ne' hI.ne' hARE.2
    rw [hinnov_eq, sub_self, mul_zero] at hsos
    have hpow_nn : 0 ≤ κ - powerObj p.1 p.2 K := sub_nonneg.mpr hp.2
    have hterm1_nn :
        0 ≤ c ^ 2 * (c ^ 2 - 1) * ((c ^ 2 - 1) * K + kW) * (κ - powerObj p.1 p.2 K) := by
      positivity
    have hterm2_nn : 0 ≤ (c * (c ^ 2 - 1) * (p.1 * K) + kW * (a * c - 1)) ^ 2 := sq_nonneg _
    have hpow_eq : powerObj p.1 p.2 K = κ := by
      have h1 : c ^ 2 * (c ^ 2 - 1) * ((c ^ 2 - 1) * K + kW) * (κ - powerObj p.1 p.2 K) = 0 := by
        linarith
      have hpref : 0 < c ^ 2 * (c ^ 2 - 1) * ((c ^ 2 - 1) * K + kW) := by positivity
      linarith [(mul_eq_zero.mp h1).resolve_left hpref.ne']
    have hu_eq : c * (c ^ 2 - 1) * (p.1 * K) = kW * (1 - a * c) := by
      have h2 : (c * (c ^ 2 - 1) * (p.1 * K) + kW * (a * c - 1)) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp h2]
    have hK_lin : c * (c ^ 2 - 1) * (a - c) ^ 2 * K = evaG a c kW κ := by
      have hinnov' :
          (c ^ 2 - 1) * (powerObj p.1 p.2 K + 2 * (c - a) * (p.1 * K) + (c - a) ^ 2 * K + kW) =
            c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * κ * (c ^ 2 - 1) := by
        have hrew :
            innovVar a c kW K p.1 p.2 =
              powerObj p.1 p.2 K + 2 * (c - a) * (p.1 * K) + (c - a) ^ 2 * K + kW := by
          rw [innovVar_apply, powerObj_apply]
          ring
        rw [hrew] at hinnov_eq
        field_simp [hc1.ne'] at hinnov_eq
        linarith
      rw [hpow_eq] at hinnov'
      rw [evaG_apply]
      linear_combination c * hinnov' + 2 * (a - c) * hu_eq
    have hK_eq_optK : K = optK a c kW κ := by
      rw [optK_apply]
      field_simp [hc0, hc1.ne', hac_ne]
      linarith
    have hkZ_pos : 0 < p.2 := by
      rcases hkZ.eq_or_lt with hkZ0 | hkZpos
      · exfalso
        have hK0 : K = 0 := by
          have hd : IsDetectable a c p.1 := hp.1.2.1
          have hs : IsStabilizable a c kW p.1 0 := hkZ0 ▸ hp.1.2.2
          have hu := uniqueStabilizingARE_unique hkW le_rfl hd hs (isARESol_zero_kZ_zero hkW)
          dsimp [K]
          rw [← hkZ0, ← hu]
        have hκ0 : κ = 0 := by
          rw [← hpow_eq, powerObj_apply, hK0, ← hkZ0, mul_zero, add_zero]
        have hac1 : a * c = 1 := by
          rw [hK0, mul_zero, mul_zero] at hu_eq
          have hsub : 1 - a * c = 0 := (mul_eq_zero.mp hu_eq.symm).resolve_left hkW.ne'
          linarith
        rcases hndeg with hκpos | hne
        · linarith
        · exact hne hac1
      · exact hkZpos
    have hK_pos : 0 < K := by
      rcases hK.eq_or_lt with hK0 | hKpos
      · exfalso
        have hpoly := (isARESol_iff_poly hkW hkZ).mp hARE |>.2
        rw [← hK0] at hpoly
        have hmul0 : kW * p.2 = 0 := by linarith
        nlinarith
      · exact hKpos
    have hoptK_pos : 0 < optK a c kW κ := hK_eq_optK ▸ hK_pos
    have hevaG_ne : evaG a c kW κ ≠ 0 := by
      rw [← hK_lin]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 hc1.ne') (pow_ne_zero 2 hac_ne)) hK_pos.ne'
    have hp1_eq : p.1 = optLambda a c kW κ := by
      rw [optLambda_apply, ← hK_lin, eq_div_iff]
      · linear_combination (a - c) ^ 2 * hu_eq
      · rw [hK_lin]
        exact hevaG_ne
    have hp2_eq : p.2 = optKZ a c kW κ := by
      have hp2_pow : p.2 = κ - p.1 ^ 2 * K := by
        rw [powerObj_apply] at hpow_eq
        linarith
      rw [hp2_pow, hp1_eq, hK_eq_optK, optLambda_apply, optK_apply, optKZ_apply]
      field_simp [hc0, hc1.ne', hac_ne, hevaG_ne]
    have hoptKZ_pos : 0 < optKZ a c kW κ := hp2_eq ▸ hkZ_pos
    have hκ_gt : trueKappaMin a c kW < κ :=
      (optK_pos_and_optKZ_pos_iff hkW hc hac).mp ⟨hκ, hoptK_pos, hoptKZ_pos⟩
    exact ⟨hκ_gt, Prod.ext hp1_eq hp2_eq⟩
  · rintro ⟨hκ_gt, rfl⟩
    exact (theo_eva_repaired hkW hc hac hκ_gt).2.2.2.2.1

/-- Uniqueness of the optimal strategy in Theorem `\ref{theo:eva}`: for $K_W > 0$, $1 < |c|$,
$a \neq c$, and $\kappa > \kappa_{\min}^*$, an admissible strategy $p \in {\cal P}^\infty(\kappa)$
attains `tiFeedbackCapacity a c kW κ` if and only if
$p = (\Lambda^{\infty,*}, K_Z^{\infty,*})$. -/
theorem unique_maximizer_theo_eva {a c kW κ : ℝ} {p : ℝ × ℝ} (hkW : 0 < kW) (hc : 1 < |c|)
    (hac : a ≠ c) (hκ : trueKappaMin a c kW < κ) (hp : p ∈ admissibleSetPower a c kW κ) :
    tiRate a c kW p = tiFeedbackCapacity a c kW κ ↔
      p = (optLambda a c kW κ, optKZ a c kW κ) := by
  have hκ_pos : 0 < κ := lt_of_le_of_lt (trueKappaMin_nonneg hkW hc) hκ
  rw [(theo_eva_repaired hkW hc hac hκ).2.2.2.2.2,
    tiRate_eq_evaCapacityFormula_iff hkW hc hac hκ_pos.le (Or.inl hκ_pos) hp]
  exact and_iff_right hκ

/-- Vanishing criterion for `optLambda`: when $K_W > 0$, $1 < |c|$, $a \neq c$, and
$\kappa > \kappa_{\min}^*$, $\Lambda^{\infty,*} = 0$ if and only if $a c = 1$. -/
theorem optLambda_eq_zero_iff {a c kW κ : ℝ} (hkW : 0 < kW) (hc : 1 < |c|) (hac : a ≠ c)
    (hκ : trueKappaMin a c kW < κ) :
    optLambda a c kW κ = 0 ↔ a * c = 1 := by
  obtain ⟨hcevaG, _, _⟩ := mul_evaG_pos_and_optK_pos_and_optKZ_pos hkW hc hac hκ
  have hevaG_ne : evaG a c kW κ ≠ 0 := right_ne_zero_of_mul hcevaG.ne'
  have hac_ne : (a - c) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hac)
  rw [optLambda_apply, div_eq_zero_iff, or_iff_left hevaG_ne, mul_eq_zero,
    or_iff_right (mul_ne_zero hkW.ne' hac_ne)]
  constructor <;> intro h <;> linarith

/-- The i.i.d. nonfeedback strategy $(0, \kappa)$ lies in `admissibleSetPower a c kW κ` whenever
$K_W > 0$, $\kappa > 0$, and $a \neq c$. -/
private theorem zero_kappa_mem_admissibleSetPower {a c kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 < κ)
    (hac : a ≠ c) :
    (0, κ) ∈ admissibleSetPower a c kW κ := by
  have hdet : IsDetectable a c 0 := by
    refine isDetectable_iff.mpr (Or.inl ?_)
    rw [obsMatrixC_apply, zero_add]
    exact sub_ne_zero.mpr hac.symm
  have hstab : IsStabilizable a c kW 0 κ := (isStabilizable_iff hkW hκ.le).mpr (Or.inl hκ)
  refine ⟨⟨hκ.le, hdet, hstab⟩, ?_⟩
  simp [powerObj_apply]

/-- When $a c = 1$, $K_W > 0$, $1 < |c|$, $a \neq c$, and $\kappa > 0$, the optimal strategy
reduces to $(0, \kappa)$ and i.i.d. nonfeedback inputs already achieve `tiFeedbackCapacity`. -/
theorem tiRate_zero_eq_tiFeedbackCapacity_of_mul_eq_one {a c kW κ : ℝ} (hkW : 0 < kW)
    (hc : 1 < |c|) (hac : a ≠ c) (hκ : 0 < κ) (hac1 : a * c = 1) :
    optLambda a c kW κ = 0 ∧ optKZ a c kW κ = κ ∧
      tiRate a c kW (0, κ) = tiFeedbackCapacity a c kW κ := by
  have hkmin0 : trueKappaMin a c kW = 0 := (trueKappaMin_eq_zero_iff hkW hc hac).mpr hac1
  have hκ_gt : trueKappaMin a c kW < κ := hkmin0.symm ▸ hκ
  obtain ⟨hcevaG, _, _⟩ := mul_evaG_pos_and_optK_pos_and_optKZ_pos hkW hc hac hκ_gt
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hcevaG.ne'
  have hc1_ne : c ^ 2 - 1 ≠ 0 := (sub_pos.mpr (one_lt_sq_of_one_lt_abs hc)).ne'
  have hevaG_ne : evaG a c kW κ ≠ 0 := right_ne_zero_of_mul hcevaG.ne'
  have hsub : 1 - a * c = 0 := by linarith
  have hlam0 : optLambda a c kW κ = 0 := by simp [optLambda_apply, hsub]
  have hkZ_eq : optKZ a c kW κ = κ := by
    rw [optKZ_apply, hsub]
    field_simp [hc0, hc1_ne, hevaG_ne]
    ring
  obtain ⟨_, _, _, _, hrate, hcap⟩ := theo_eva_repaired hkW hc hac hκ_gt
  rw [hlam0, hkZ_eq] at hrate
  exact ⟨hlam0, hkZ_eq, hrate.trans hcap.symm⟩

/-- Exact strict-feedback-gain criterion in Theorem `\ref{theo:eva}`: for $K_W > 0$, $1 < |c|$,
$a \neq c$, and $\kappa > \kappa_{\min}^*$, feedback strictly increases capacity over the i.i.d.
nonfeedback strategy $(0, \kappa)$ if and only if $a c \neq 1$. -/
theorem tiRate_zero_lt_tiFeedbackCapacity_iff {a c kW κ : ℝ} (hkW : 0 < kW) (hc : 1 < |c|)
    (hac : a ≠ c) (hκ : trueKappaMin a c kW < κ) :
    tiRate a c kW (0, κ) < tiFeedbackCapacity a c kW κ ↔ a * c ≠ 1 := by
  have hκ_pos : 0 < κ := lt_of_le_of_lt (trueKappaMin_nonneg hkW hc) hκ
  have hmem0 : (0, κ) ∈ admissibleSetPower a c kW κ :=
    zero_kappa_mem_admissibleSetPower hkW hκ_pos hac
  have hle : tiRate a c kW (0, κ) ≤ tiFeedbackCapacity a c kW κ :=
    le_tiFeedbackCapacity hkW hκ_pos.le hmem0
  rw [lt_iff_le_and_ne, and_iff_right hle, Ne,
    unique_maximizer_theo_eva hkW hc hac hκ hmem0]
  constructor
  · intro hne hac1
    obtain ⟨hlam0, hkZ_eq, _⟩ :=
      tiRate_zero_eq_tiFeedbackCapacity_of_mul_eq_one hkW hc hac hκ_pos hac1
    exact hne (Prod.ext hlam0.symm hkZ_eq.symm)
  · intro hac1 heq
    have hlam0 : optLambda a c kW κ = 0 := (congrArg Prod.fst heq).symm
    exact hac1 ((optLambda_eq_zero_iff hkW hc hac hκ).mp hlam0)

end RepairedTheoremEva

/-! ### 3. Zero-power, white-noise ($c = a$), sub-threshold, and feedback-gain regimes -/

section BoundaryAndGeneralRegimes

/-- Zero-power feedback capacity vanishes identically for all $a, c \in \mathbb{R}$ and
$K_W > 0$. -/
theorem tiFeedbackCapacity_zero_power {a c kW : ℝ} (hkW : 0 < kW) :
    tiFeedbackCapacity a c kW 0 = 0 := by
  refine le_antisymm (tiFeedbackCapacity_le hkW le_rfl (fun p hp ↦ ?_))
    (tiFeedbackCapacity_nonneg hkW le_rfl)
  set K := uniqueStabilizingARE a c kW p.1 p.2
  have hK : 0 ≤ K := uniqueStabilizingARE_nonneg hkW hp.1.1 hp.1.2.1 hp.1.2.2
  have hkZ : 0 ≤ p.2 := hp.1.1
  have hpow : p.1 ^ 2 * K + p.2 ≤ 0 := by simpa only [powerObj_apply] using hp.2
  have hkZ0 : p.2 = 0 := by
    have h1 : 0 ≤ p.1 ^ 2 * K := mul_nonneg (sq_nonneg _) hK
    linarith
  have hK0 : K = 0 := by
    have hd : IsDetectable a c p.1 := hp.1.2.1
    have hs : IsStabilizable a c kW p.1 0 := hkZ0 ▸ hp.1.2.2
    have hu := uniqueStabilizingARE_unique hkW le_rfl hd hs (isARESol_zero_kZ_zero hkW)
    dsimp [K]
    rw [hkZ0, ← hu]
  rw [tiRate_apply, infoObj_apply]
  change (1 / 2 : ℝ) * Real.log (innovVar a c kW K p.1 p.2 / kW) ≤ 0
  rw [innovVar_apply, hK0, hkZ0, mul_zero, add_zero, zero_add, div_self hkW.ne', Real.log_one,
    mul_zero]

/-- In the degenerate white-noise case $c = a$, the innovation variance equals
`powerObj lam kZ K + kW` identically. -/
theorem innovVar_eq_powerObj_add_kW_of_eq (a kW K lam kZ : ℝ) :
    innovVar a a kW K lam kZ = powerObj lam kZ K + kW := by
  rw [innovVar_apply, powerObj_apply]
  ring

/-- Upper bound `innovVar ≤ κ + kW` on `admissibleSetPower` in the white-noise case $c = a$. -/
theorem innovVar_le_awgn_of_eq {a kW κ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ admissibleSetPower a a kW κ) :
    innovVar a a kW (uniqueStabilizingARE a a kW p.1 p.2) p.1 p.2 ≤ κ + kW := by
  rw [innovVar_eq_powerObj_add_kW_of_eq]
  linarith [hp.2]

/-- In the degenerate white-noise case $c = a$ ($V_t = W_t$ after initialization), the
time-invariant feedback capacity equals the AWGN capacity $\frac{1}{2} \log((\kappa + K_W) / K_W)$
for all $a \in \mathbb{R}$, $K_W > 0$, and $\kappa \ge 0$. -/
theorem tiFeedbackCapacity_eq_awgn_of_eq {a kW κ : ℝ} (hkW : 0 < kW) (hκ : 0 ≤ κ) :
    tiFeedbackCapacity a a kW κ = (1 / 2 : ℝ) * Real.log ((κ + kW) / kW) := by
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · rw [tiFeedbackCapacity_zero_power hkW, zero_add, div_self hkW.ne', Real.log_one, mul_zero]
  · have hub : ∀ q ∈ admissibleSetPower a a kW κ,
        tiRate a a kW q ≤ (1 / 2 : ℝ) * Real.log ((κ + kW) / kW) := by
      intro q hq
      have hKq : 0 ≤ uniqueStabilizingARE a a kW q.1 q.2 :=
        uniqueStabilizingARE_nonneg hkW hq.1.1 hq.1.2.1 hq.1.2.2
      have hIq : 0 < innovVar a a kW (uniqueStabilizingARE a a kW q.1 q.2) q.1 q.2 :=
        innovVar_pos hkW hKq hq.1.1
      rw [tiRate_apply, infoObj_apply]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (div_pos hIq hkW)
          (div_le_div_of_nonneg_right (innovVar_le_awgn_of_eq hq) hkW.le))
        (by norm_num)
    suffices hatt : ∃ p ∈ admissibleSetPower a a kW κ,
        tiRate a a kW p = (1 / 2 : ℝ) * Real.log ((κ + kW) / kW) by
      obtain ⟨p, hp, hp_eq⟩ := hatt
      rw [thmf_eq_max_of_attained hp (fun q hq ↦ hp_eq.symm ▸ hub q hq), hp_eq]
    rcases lt_trichotomy |a| 1 with ha | ha | ha
    · have hdet : IsDetectable a a 0 := isDetectable_iff.mpr (Or.inr ha)
      have hstab : IsStabilizable a a kW 0 κ :=
        (isStabilizable_iff hkW hκ_pos.le).mpr (Or.inl hκ_pos)
      have hmem : (0, κ) ∈ admissibleSetPower a a kW κ := by
        refine ⟨⟨hκ_pos.le, hdet, hstab⟩, ?_⟩
        simp [powerObj_apply]
      refine ⟨(0, κ), hmem, ?_⟩
      rw [tiRate_apply, infoObj_apply, innovVar_eq_powerObj_add_kW_of_eq]
      simp [powerObj_apply]
    · have ha0 : a ≠ 0 := by intro h0; rw [h0, abs_zero] at ha; linarith
      obtain ⟨r, hr_pos, hr_eq⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 + 2 * kW * r - kW * κ = 0 := by
        refine ⟨-kW + √(kW ^ 2 + kW * κ), ?_, ?_⟩
        · have hlt : kW ^ 2 < kW ^ 2 + kW * κ := lt_add_of_pos_right _ (mul_pos hkW hκ_pos)
          have hsqrt : kW < √(kW ^ 2 + kW * κ) :=
            calc kW = √(kW ^ 2) := (Real.sqrt_sq hkW.le).symm
              _ < √(kW ^ 2 + kW * κ) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
          linarith
        · have hsq : √(kW ^ 2 + kW * κ) ^ 2 = kW ^ 2 + kW * κ := Real.sq_sqrt (by positivity)
          linear_combination hsq
      set lam := κ / (2 * a * r)
      set kZ := κ / 2
      set K := 2 * r ^ 2 / κ
      have hkZ_pos : 0 < kZ := div_pos hκ_pos (by norm_num)
      have hK_pos : 0 < K := div_pos (by positivity) hκ_pos
      have hlam_ne : lam ≠ 0 :=
        div_ne_zero hκ_pos.ne' (mul_ne_zero (mul_ne_zero (by norm_num) ha0) hr_pos.ne')
      have hARE : isARESol a a kW lam kZ K := by
        rw [isARESol_iff_poly hkW hkZ_pos.le]
        refine ⟨hK_pos.le, ?_⟩
        rw [obsMatrixC_apply, add_sub_cancel_right]
        have hid : lam ^ 2 * K ^ 2 - (kW * ((lam - a) ^ 2 - 1) + (a ^ 2 - 1) * kZ) * K -
            kW * kZ = r ^ 2 + 2 * kW * r - kW * κ := by
          rcases eq_or_eq_neg_of_abs_eq ha with rfl | rfl <;>
          · dsimp [lam, K, kZ]
            field_simp [hκ_pos.ne', hr_pos.ne']
            ring
        rw [hid, hr_eq]
      have hdet : IsDetectable a a lam :=
        isDetectable_iff.mpr (Or.inl (by simpa [obsMatrixC_apply] using hlam_ne))
      have hstab : IsStabilizable a a kW lam kZ :=
        (isStabilizable_iff hkW hkZ_pos.le).mpr (Or.inl hkZ_pos)
      have hKeq : uniqueStabilizingARE a a kW lam kZ = K :=
        (uniqueStabilizingARE_unique hkW hkZ_pos.le hdet hstab hARE).symm
      have hpow : powerObj lam kZ K = κ := by
        rcases eq_or_eq_neg_of_abs_eq ha with rfl | rfl <;>
        · rw [powerObj_apply]
          dsimp [lam, K, kZ]
          field_simp [hκ_pos.ne', hr_pos.ne']
          ring
      refine ⟨(lam, kZ), ⟨⟨hkZ_pos.le, hdet, hstab⟩, by rw [hKeq, hpow]⟩, ?_⟩
      rw [tiRate_apply, infoObj_apply, hKeq, innovVar_eq_powerObj_add_kW_of_eq, hpow]
    · have ha2 : 1 < a ^ 2 := one_lt_sq_of_one_lt_abs ha
      have ha1 : 0 < a ^ 2 - 1 := sub_pos.mpr ha2
      have ha0 : a ≠ 0 := by intro h0; rw [h0, abs_zero] at ha; linarith
      set lam := (a ^ 2 - 1) / a
      set kZ := κ / a ^ 2
      set K := κ / (a ^ 2 - 1)
      have hkZ_pos : 0 < kZ := div_pos hκ_pos (sq_pos_iff.mpr ha0)
      have hK_pos : 0 < K := div_pos hκ_pos ha1
      have hlam_ne : lam ≠ 0 := div_ne_zero ha1.ne' ha0
      have hARE : isARESol a a kW lam kZ K := by
        rw [isARESol_iff_poly hkW hkZ_pos.le]
        refine ⟨hK_pos.le, ?_⟩
        rw [obsMatrixC_apply, add_sub_cancel_right]
        dsimp [lam, kZ, K]
        field_simp [ha0, ha1.ne']
        ring
      have hdet : IsDetectable a a lam :=
        isDetectable_iff.mpr (Or.inl (by simpa [obsMatrixC_apply] using hlam_ne))
      have hstab : IsStabilizable a a kW lam kZ :=
        (isStabilizable_iff hkW hkZ_pos.le).mpr (Or.inl hkZ_pos)
      have hKeq : uniqueStabilizingARE a a kW lam kZ = K :=
        (uniqueStabilizingARE_unique hkW hkZ_pos.le hdet hstab hARE).symm
      have hpow : powerObj lam kZ K = κ := by
        rw [powerObj_apply]
        dsimp [lam, kZ, K]
        field_simp [ha0, ha1.ne']
        ring
      refine ⟨(lam, kZ), ⟨⟨hkZ_pos.le, hdet, hstab⟩, by rw [hKeq, hpow]⟩, ?_⟩
      rw [tiRate_apply, infoObj_apply, hKeq, innovVar_eq_powerObj_add_kW_of_eq, hpow]

/-- Non-attainment of `evaCapacityFormula` on `admissibleSetPower` whenever
$0 \le \kappa \le \kappa_{\min}^*$ and either $\kappa > 0$ or $a c \neq 1$: every admissible
strategy $p \in {\cal P}^\infty(\kappa)$ satisfies a strict inequality
`tiRate a c kW p < evaCapacityFormula a c kW κ`. -/
theorem no_attained_eva_bound_of_le_trueKappaMin {a c kW κ : ℝ} (hkW : 0 < kW) (hc : 1 < |c|)
    (hac : a ≠ c) (hκ_nn : 0 ≤ κ) (hκ_le : κ ≤ trueKappaMin a c kW)
    (hndeg : 0 < κ ∨ a * c ≠ 1) :
    ∀ p ∈ admissibleSetPower a c kW κ, tiRate a c kW p < evaCapacityFormula a c kW κ := by
  intro p hp
  have hcsq : 1 < c ^ 2 := one_lt_sq_of_one_lt_abs hc
  have hc1 : 0 < c ^ 2 - 1 := sub_pos.mpr hcsq
  have hK : 0 ≤ uniqueStabilizingARE a c kW p.1 p.2 :=
    uniqueStabilizingARE_nonneg hkW hp.1.1 hp.1.2.1 hp.1.2.2
  have hI : 0 < innovVar a c kW (uniqueStabilizingARE a c kW p.1 p.2) p.1 p.2 :=
    innovVar_pos hkW hK hp.1.1
  have hub := innovVar_le_of_one_lt_abs hkW hc hp
  have hle : tiRate a c kW p ≤ evaCapacityFormula a c kW κ := by
    rw [tiRate_apply, infoObj_apply, evaCapacityFormula_apply]
    have hrew :
        (c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * κ * (c ^ 2 - 1)) / (kW * (c ^ 2 - 1)) =
          ((c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * κ * (c ^ 2 - 1)) / (c ^ 2 - 1)) / kW := by
      field_simp [hc1.ne', hkW.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos hI hkW) (div_le_div_of_nonneg_right hub hkW.le)) (by norm_num)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hgt := (tiRate_eq_evaCapacityFormula_iff hkW hc hac hκ_nn hndeg hp).mp heq |>.1
  linarith

private theorem exists_pos_quad_root {A B C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ A * K ^ 2 - B * K - C = 0 := by
  set D := B ^ 2 + 4 * A * C
  refine ⟨(B + √D) / (2 * A), ?_, ?_⟩
  · have hlt : B ^ 2 < D := lt_add_of_pos_right _ (by positivity)
    have habs : |B| < √D := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    exact div_pos (by linarith [(abs_lt.mp habs).1]) (by positivity)
  · have hsq : √D ^ 2 = D := Real.sq_sqrt (by positivity)
    field_simp [hA.ne']
    dsimp [D] at hsq
    linear_combination hsq

private theorem exists_small_signed_step {S M₁ M₂ M₃ M₄ : ℝ} (hS : S ≠ 0) (h1 : 0 < M₁)
    (h2 : 0 < M₂) (h3 : 0 < M₃) (h4 : 0 < M₄) :
    ∃ u : ℝ, 0 < |u| ∧ |u| ≤ 1 ∧ |u| ≤ M₁ ∧ |u| < M₂ ∧ |u| < M₃ ∧ |u| ≤ M₄ ∧
      u * S = |u| * |S| := by
  set δ := min (min 1 M₁) (min (M₂ / 2) (min (M₃ / 2) M₄))
  have hδ : 0 < δ := lt_min (lt_min zero_lt_one h1)
    (lt_min (div_pos h2 (by norm_num)) (lt_min (div_pos h3 (by norm_num)) h4))
  set u := if 0 < S then δ else -δ
  have habs : |u| = δ := by dsimp [u]; split_ifs <;> simp [abs_of_pos hδ]
  refine ⟨u, habs ▸ hδ,
    habs ▸ le_trans (min_le_left _ _) (min_le_left _ _),
    habs ▸ le_trans (min_le_left _ _) (min_le_right _ _),
    ?_, ?_,
    habs ▸ le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)),
    ?_⟩
  · have hle : |u| ≤ M₂ / 2 := habs ▸ le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  · have hle : |u| ≤ M₃ / 2 :=
      habs ▸ le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith
  · rw [habs]
    dsimp [u]
    split_ifs with hSp
    · rw [abs_of_pos hSp]
    · rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt hSp) hS)]
      ring

/-- Universal strict feedback gain over i.i.d. nonfeedback inputs: for all noise parameters
$a, c \in \mathbb{R}$ with $a \neq c$ and $a c \neq 1$, and all $K_W > 0$, $\kappa > 0$
(including $|c| \le 1$ and $0 < \kappa \le \kappa_{\min}^*$), feedback strictly increases
steady-state capacity over $(0, \kappa)$. -/
theorem tiRate_zero_lt_tiFeedbackCapacity_of_mul_ne_one {a c kW κ : ℝ} (hkW : 0 < kW)
    (hκ : 0 < κ) (hac : a ≠ c) (hac1 : a * c ≠ 1) :
    tiRate a c kW (0, κ) < tiFeedbackCapacity a c kW κ := by
  have hmem0 : (0, κ) ∈ admissibleSetPower a c kW κ :=
    zero_kappa_mem_admissibleSetPower hkW hκ hac
  obtain ⟨K₀, hK₀_eq⟩ : ∃ K₀, uniqueStabilizingARE a c kW 0 κ = K₀ := ⟨_, rfl⟩
  have hK₀_nn : 0 ≤ K₀ :=
    hK₀_eq ▸ uniqueStabilizingARE_nonneg hkW hmem0.1.1 hmem0.1.2.1 hmem0.1.2.2
  have hARE0 : isARESol a c kW 0 κ K₀ :=
    hK₀_eq ▸ uniqueStabilizingARE_aresol hkW hmem0.1.1 hmem0.1.2.1 hmem0.1.2.2
  have hpoly0 :
      (c - a) ^ 2 * K₀ ^ 2 - ((c ^ 2 - 1) * κ - (1 - a ^ 2) * kW) * K₀ - kW * κ = 0 := by
    have hp := (isARESol_iff_poly hkW hκ.le).mp hARE0 |>.2
    rw [obsMatrixC_apply] at hp
    linarith
  have hK₀ : 0 < K₀ := by
    rcases hK₀_nn.eq_or_lt with rfl | hpos
    · exfalso
      have hkWκ : kW * κ = 0 := by linarith
      exact mul_ne_zero hkW.ne' hκ.ne' hkWκ
    · exact hpos
  have hca : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hca2 : 0 < (c - a) ^ 2 := sq_pos_iff.mpr hca
  obtain ⟨S, hS_def⟩ : ∃ S, S = 2 * (c - a) * kW * (κ - a * (c - a) * K₀) := ⟨_, rfl⟩
  have hS_ne : S ≠ 0 := by
    rw [hS_def]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hca) hkW.ne') ?_
    intro hκ_eq
    have hfac : K₀ * (1 - a * c) * (c * (c - a) * K₀ + kW) = 0 := by
      linear_combination hpoly0 + ((c ^ 2 - 1) * K₀ + kW) * hκ_eq
    have h1ac : 1 - a * c ≠ 0 := sub_ne_zero.mpr hac1.symm
    have hckW : c * (c - a) * K₀ + kW = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hK₀.ne' h1ac)
    have hfix0 := hARE0.2
    rw [dreStep_apply, zero_add] at hfix0
    have hsq0 : kW + c * K₀ * (c - a) = 0 := by linarith
    rw [hsq0, zero_pow (by norm_num), zero_div, sub_zero] at hfix0
    have hsub : (1 - a * c) * K₀ = 0 := by linarith
    exact mul_ne_zero h1ac hK₀.ne' hsub
  obtain ⟨B₀, hB₀_def⟩ : ∃ B₀, B₀ = (c ^ 2 - 1) * κ - (1 - a ^ 2) * kW := ⟨_, rfl⟩
  obtain ⟨m_K, hm_K, hm_K1, hm_K2⟩ : ∃ m_K : ℝ, 0 < m_K ∧ m_K ≤ 1 ∧
      m_K ≤ (kW * κ / 2) / ((c - a) ^ 2 + (|B₀| + 2 * |c - a|) + 1) :=
    ⟨min 1 ((kW * κ / 2) / ((c - a) ^ 2 + (|B₀| + 2 * |c - a|) + 1)),
      lt_min zero_lt_one (div_pos (by positivity) (by positivity)),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨u, hu_abs_pos, hu_le1, hu_le_δ₁, hu_lt_δ₂, hu_lt_δ₃, hu_le_δ₄, hSu⟩ :=
    exists_small_signed_step hS_ne
      (M₁ := (kW * κ / 2) / (2 * |a| * kW + c ^ 2 + 1))
      (M₂ := √(κ * m_K))
      (M₃ := |c - a| * m_K)
      (M₄ := |S| / (2 * (c ^ 2 * (c - a) ^ 2 * K₀ + 1)))
      (div_pos (by positivity) (by positivity))
      (Real.sqrt_pos.mpr (mul_pos hκ hm_K))
      (mul_pos (abs_pos.mpr hca) hm_K)
      (div_pos (abs_pos.mpr hS_ne) (by positivity))
  have hCu_ge : kW * κ / 2 ≤ kW * κ - 2 * a * kW * u - c ^ 2 * u ^ 2 := by
    have h1 : 2 * a * kW * u ≤ 2 * |a| * kW * |u| := by
      have hab : a * u ≤ |a| * |u| := by rw [← abs_mul]; exact le_abs_self _
      calc 2 * a * kW * u = (2 * kW) * (a * u) := by ring
        _ ≤ (2 * kW) * (|a| * |u|) := mul_le_mul_of_nonneg_left hab (by positivity)
        _ = 2 * |a| * kW * |u| := by ring
    have h2 : c ^ 2 * u ^ 2 ≤ c ^ 2 * |u| := by
      have hu2 : u ^ 2 ≤ |u| := by
        rw [← sq_abs, sq]
        exact mul_le_of_le_one_left (abs_nonneg _) hu_le1
      exact mul_le_mul_of_nonneg_left hu2 (sq_nonneg _)
    have hmul : |u| * (2 * |a| * kW + c ^ 2 + 1) ≤ kW * κ / 2 :=
      (le_div_iff₀ (by positivity)).mp hu_le_δ₁
    linarith
  obtain ⟨K_u, hKu_pos, hpoly_u⟩ :=
    exists_pos_quad_root hca2 (B := B₀ - 2 * (c - a) * u)
      (C := kW * κ - 2 * a * kW * u - c ^ 2 * u ^ 2)
      (lt_of_lt_of_le (by positivity) hCu_ge)
  have hKu_ge : m_K ≤ K_u := by
    by_cases h1 : 1 ≤ K_u
    · exact le_trans hm_K1 h1
    · push Not at h1
      have hBu_le : |B₀ - 2 * (c - a) * u| ≤ |B₀| + 2 * |c - a| := by
        have htri := abs_sub B₀ (2 * (c - a) * u)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        have hmul : 2 * |c - a| * |u| ≤ 2 * |c - a| :=
          mul_le_of_le_one_right (by positivity) hu_le1
        linarith
      have hneg_Bu : -(B₀ - 2 * (c - a) * u) ≤ |B₀| + 2 * |c - a| :=
        le_trans (neg_le_abs _) hBu_le
      have hK2 : (c - a) ^ 2 * K_u ^ 2 ≤ (c - a) ^ 2 * K_u :=
        calc (c - a) ^ 2 * K_u ^ 2 = ((c - a) ^ 2 * K_u) * K_u := by ring
          _ ≤ ((c - a) ^ 2 * K_u) * 1 := mul_le_mul_of_nonneg_left h1.le (by positivity)
          _ = (c - a) ^ 2 * K_u := mul_one _
      have hBK : -(B₀ - 2 * (c - a) * u) * K_u ≤ (|B₀| + 2 * |c - a|) * K_u :=
        mul_le_mul_of_nonneg_right hneg_Bu hKu_pos.le
      have hub : kW * κ / 2 ≤ K_u * ((c - a) ^ 2 + (|B₀| + 2 * |c - a|) + 1) := by linarith
      exact le_trans hm_K2 ((div_le_iff₀ (by positivity)).mpr hub)
  set lam_u := u / K_u
  set kZ_u := κ - u ^ 2 / K_u
  have hkZ_pos : 0 < kZ_u := by
    have hu2 : u ^ 2 < κ * m_K := by
      have hsq : |u| ^ 2 < √(κ * m_K) ^ 2 :=
        pow_lt_pow_left₀ hu_lt_δ₂ (abs_nonneg _) (by norm_num)
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at hsq
    have hu2_Ku : u ^ 2 < κ * K_u := lt_of_lt_of_le hu2 (mul_le_mul_of_nonneg_left hKu_ge hκ.le)
    have hdiv : u ^ 2 / K_u < κ := (div_lt_iff₀ hKu_pos).mpr hu2_Ku
    dsimp [kZ_u]
    linarith
  have hCu_ne : obsMatrixC a c lam_u ≠ 0 := by
    rw [obsMatrixC_apply]
    dsimp [lam_u]
    intro h0
    have hmul : u + (c - a) * K_u = 0 := by
      field_simp [hKu_pos.ne'] at h0
      linarith
    have habs_eq : |u| = |c - a| * K_u := by
      have hu_eq : u = -(c - a) * K_u := by linarith
      rw [hu_eq, neg_mul, abs_neg, abs_mul, abs_of_pos hKu_pos]
    have hge : |c - a| * m_K ≤ |u| := by
      rw [habs_eq]
      exact mul_le_mul_of_nonneg_left hKu_ge (abs_nonneg _)
    linarith
  have hARE_u : isARESol a c kW lam_u kZ_u K_u := by
    rw [isARESol_iff_poly hkW hkZ_pos.le]
    refine ⟨hKu_pos.le, ?_⟩
    rw [obsMatrixC_apply]
    dsimp [lam_u, kZ_u]
    field_simp [hKu_pos.ne']
    rw [hB₀_def] at hpoly_u
    linear_combination K_u * hpoly_u
  have hdet_u : IsDetectable a c lam_u := isDetectable_iff.mpr (Or.inl hCu_ne)
  have hstab_u : IsStabilizable a c kW lam_u kZ_u :=
    (isStabilizable_iff hkW hkZ_pos.le).mpr (Or.inl hkZ_pos)
  have hKeq_u : uniqueStabilizingARE a c kW lam_u kZ_u = K_u :=
    (uniqueStabilizingARE_unique hkW hkZ_pos.le hdet_u hstab_u hARE_u).symm
  have hpow_u : powerObj lam_u kZ_u K_u = κ := by
    rw [powerObj_apply]
    dsimp [lam_u, kZ_u]
    field_simp [hKu_pos.ne']
    ring
  have hmem_u : (lam_u, kZ_u) ∈ admissibleSetPower a c kW κ := by
    refine ⟨⟨hkZ_pos.le, hdet_u, hstab_u⟩, ?_⟩
    rw [hKeq_u, hpow_u]
  have hinnov_diff :
      ((c - a) ^ 2 * K₀ * K_u + kW * κ) *
          (innovVar a c kW K_u lam_u kZ_u - innovVar a c kW K₀ 0 κ) =
        u * S - c ^ 2 * (c - a) ^ 2 * K₀ * u ^ 2 := by
    have hrew_u : innovVar a c kW K_u lam_u kZ_u =
        κ + 2 * (c - a) * u + (c - a) ^ 2 * K_u + kW := by
      rw [innovVar_apply]
      dsimp [lam_u, kZ_u]
      field_simp [hKu_pos.ne']
      ring
    have hrew_0 : innovVar a c kW K₀ 0 κ = κ + (c - a) ^ 2 * K₀ + kW := by
      rw [innovVar_apply]
      ring
    rw [hrew_u, hrew_0, hS_def]
    rw [hB₀_def] at hpoly_u
    linear_combination (c - a) ^ 2 * K₀ * hpoly_u - (c - a) ^ 2 * K_u * hpoly0
  have hrhs_pos : 0 < u * S - c ^ 2 * (c - a) ^ 2 * K₀ * u ^ 2 := by
    have hmul : |u| * (2 * (c ^ 2 * (c - a) ^ 2 * K₀ + 1)) ≤ |S| :=
      (le_div_iff₀ (by positivity)).mp hu_le_δ₄
    have hlt : c ^ 2 * (c - a) ^ 2 * K₀ * |u| < |S| := by
      have hnn : 0 ≤ c ^ 2 * (c - a) ^ 2 * K₀ * |u| := by positivity
      linarith
    have hquad : c ^ 2 * (c - a) ^ 2 * K₀ * u ^ 2 < |u| * |S| := by
      calc c ^ 2 * (c - a) ^ 2 * K₀ * u ^ 2
          = |u| * (c ^ 2 * (c - a) ^ 2 * K₀ * |u|) := by rw [← sq_abs u]; ring
        _ < |u| * |S| := mul_lt_mul_of_pos_left hlt hu_abs_pos
    rw [hSu]
    linarith
  have hinnov_lt : innovVar a c kW K₀ 0 κ < innovVar a c kW K_u lam_u kZ_u := by
    have hpref : 0 < (c - a) ^ 2 * K₀ * K_u + kW * κ := by positivity
    have hsub : 0 < innovVar a c kW K_u lam_u kZ_u - innovVar a c kW K₀ 0 κ :=
      pos_of_mul_pos_right (hinnov_diff.symm ▸ hrhs_pos) hpref.le
    linarith
  have hrate_lt : tiRate a c kW (0, κ) < tiRate a c kW (lam_u, kZ_u) := by
    rw [tiRate_apply, tiRate_apply, infoObj_apply, infoObj_apply, hK₀_eq, hKeq_u]
    have hI0 : 0 < innovVar a c kW K₀ 0 κ := innovVar_pos hkW hK₀.le hκ.le
    exact mul_lt_mul_of_pos_left
      (Real.log_lt_log (div_pos hI0 hkW) ((div_lt_div_iff_of_pos_right hkW).mpr hinnov_lt))
      (by norm_num)
  exact lt_of_lt_of_le hrate_lt (le_tiFeedbackCapacity hkW hκ.le hmem_u)

/-- Concrete counterexample inside printed Regime A ($a = 0, c = 2, K_W = 1, \kappa = 1/6$)
showing that $\kappa > \kappa_{\min}^{\mathrm{printed}}$ holds while
$K_Z^{\infty,*} < 0 < \kappa_{\min}^*$. -/
theorem paperKappaMin_counterexample :
    InPaperRegimeA 0 2 ∧
      paperKappaMin 0 2 1 < (1 / 6 : ℝ) ∧
      (1 / 6 : ℝ) < trueKappaMin 0 2 1 ∧
      optKZ 0 2 1 (1 / 6) < 0 := by
  have hreg : InPaperRegimeA 0 2 := by
    rw [inPaperRegimeA_iff]
    refine ⟨⟨by norm_num, ?_⟩, by norm_num, by norm_num⟩
    intro h2
    have hsq : (2 : ℝ) ^ 2 = √2 ^ 2 := congrArg (· ^ 2) h2
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  have hrad_lt : √(208 : ℝ) < 16 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpmin : paperKappaMin 0 2 1 < (1 / 6 : ℝ) := by
    rw [paperKappaMin_apply]
    have h208 :
        (2 ^ 3 * (0 ^ 2 * 2 ^ 3 - 6 * 0 * 2 ^ 2 + 4 * 0 + 4 * 2 ^ 3 - 3 * 2) : ℝ) = 208 := by
      norm_num
    rw [h208]
    linarith
  have hrad_gt : 14 < √(evaRadicand 0 2) := by
    have hval : (14 : ℝ) ^ 2 < evaRadicand 0 2 := by
      rw [evaRadicand_apply]
      norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)]
    exact Real.sqrt_lt_sqrt (by norm_num) hval
  have htmin : (1 / 6 : ℝ) < trueKappaMin 0 2 1 := by
    rw [trueKappaMin_apply]
    have habs : |(1 : ℝ) - 0 * 2| = 1 := by norm_num
    rw [habs]
    linarith
  have hkZ_neg : optKZ 0 2 1 (1 / 6) < 0 := by
    rw [optKZ_apply, evaG_apply]
    norm_num
  exact ⟨hreg, hpmin, htmin, hkZ_neg⟩

end BoundaryAndGeneralRegimes

end Papers.arxiv_2106_04969
