module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caterina Balzotti, Mirko D'Ovidio, Anna
   Chiara Lai, Paola Loreti, "Effects of fractional derivatives in epidemic models",
   arXiv:2107.02877, https://arxiv.org/abs/2107.02877. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02877.CaputoFabrizioReduction

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Caputo–Fabrizio Fractional SIS Model: Equilibria, Monotonicity, and Inverse Problem

Characterization of equilibria, global monotone convergence, monotonicity and asymptotic behavior
of the total population $N(t) = S(t) + I(t)$, and the explicit inverse-problem reconstruction of
the fractional order $\alpha$ for the Caputo–Fabrizio SIS epidemic model in Caterina Balzotti,
Mirko D'Ovidio, Anna Chiara Lai, and Paola Loreti, *Effects of fractional derivatives in epidemic
models* (`arXiv:2107.02877`, 2021), formalized under standard Lean axioms.

## Main declarations

1. **Equilibria and sign of the reduced vector field**:
   - `cfEndemicE_den_pos`, `cfEndemicE_pos_iff`, `cfEndemicE_nonpos_iff`,
     `cfEndemicE_lt_Imax`: positivity of the endemic denominator, threshold
     $E_\alpha(S_0, I_0) > 0 \iff R > 1$, and strict upper bound $E_\alpha < I_{\max}$.
   - `cfMapG_cfEndemicE`, `cfMapG_cfEndemicE_eq_mul`, `cfMapG_cfEndemicE_add_self`:
     exact evaluation of $g_\alpha(E_\alpha)$ and $g_\alpha(E_\alpha) + E_\alpha = N_\alpha$
     for both $R > 1$ and $R \le 1$.
   - `cfReducedField_eq_zero_iff`, `cfReducedField_pos_of_Ioo_endemic`,
     `cfReducedField_neg_of_gt_endemic`, `cfReducedField_neg_of_subcritical`: exact equilibrium
     characterization and sign structure of $f_\alpha$.
2. **Global convergence to equilibria**:
   - `tendsto_equilibrium_of_autonomous_monotone`: convergence of any bounded monotone or antitone
     $C^1$ autonomous ODE solution on $[0, \infty)$ to an equilibrium.
   - `proposition1_endemic_convergence`, `proposition1_disease_free_convergence`: global
     convergence of $(S(t), I(t))$ to the endemic equilibrium when $R > 1$ and $I_0 > 0$, and to
     $(P_\alpha(S_0, I_0) / M(\alpha), 0)$ when $R \le 1$.
3. **Monotonicity and asymptotics of $N(t) = S(t) + I(t)$**:
   - `one_add_deriv_cfMapG_at_E_pos`, `one_add_deriv_cfMapG_pos_ge_E`,
     `one_add_deriv_cfMapG_pos_of_subcritical`: strict positivity of $1 + g_\alpha'$ on
     $[E_\alpha, \infty)$ when $R > 1$ and on $(0, \infty)$ when $R \le 1$.
   - `proposition2_N_strictMono`, `proposition2_N_strictAnti_endemic`,
     `proposition2_N_strictAnti_subcritical`: strict monotonicity (under the sharp initial-slope
     condition $1 + g_\alpha'(I_0) \ge 0$ when $I_0 \in (0, E_\alpha)$) and strict antitonicity of
     $N(t)$ together with its asymptotic limit.
4. **Inverse problem for the fractional order $\alpha$**:
   - `cfInverseAlpha`, `cfInverseAlpha_def`: explicit inversion formula for $\alpha$ from the
     asymptotic total population $N_\infty$ when $M \equiv 1$.
   - `cfAsymptoticN_unit_sub_init`, `cfAsymptoticN_unit_eq_init_iff`, `cfAsymptoticN_unit_eq_iff`,
     `cfAsymptoticN_unit_eq_cfInverseAlpha_of_ne`: exact factorization of $N_\alpha - N_0$ and
     equivalences characterizing $\alpha = \mathrm{cfInverseAlpha}$ and $N_\infty = N_0$.
5. **Non-vacuity benchmarks and sharpness witnesses**:
   - `proposition1_benchmark_witness`, `proposition2_N_not_strictMono_witness`,
     `proposition1_disease_free_limit_ne_P_witness`, `cfInverseAlpha_benchmark_witness`,
     `cfAsymptoticN_unit_eq_init_of_equilibrium_witness`: concrete numerical benchmarks and
     counterexamples illustrating sharpness of the repaired statements.

## Source correspondence

* `fract_SIS_BDLL.tex`:
  - Section `\label{s31}`, Proposition `\label{pequilibria}`: `cfEndemicE_den_pos`,
    `cfEndemicE_pos_iff`, `cfEndemicE_nonpos_iff`, `cfMapG_cfEndemicE`,
    `cfReducedField_eq_zero_iff`, `proposition1_endemic_convergence`,
    `proposition1_disease_free_convergence`.
  - Section `\label{s31}`, Proposition `\label{pN}`: `one_add_deriv_cfMapG_at_E_pos`,
    `one_add_deriv_cfMapG_pos_ge_E`, `one_add_deriv_cfMapG_pos_of_subcritical`,
    `proposition2_N_strictMono`, `proposition2_N_strictAnti_endemic`,
    `proposition2_N_strictAnti_subcritical`.
  - Section `\label{s31}`, inverse-problem formula: `cfInverseAlpha`, `cfAsymptoticN_unit_eq_iff`,
    `cfAsymptoticN_unit_eq_init_iff`.

## Formalization notes

* In `\label{pequilibria}`, the subcritical limit for $S(t)$ when $R \le 1$ is written as
  $P_\alpha(S_0, I_0)$ instead of $P_\alpha(S_0, I_0) / M(\alpha)$ (contrast `\label{pN}`, which
  gives $P_\alpha(S_0, I_0) / M(\alpha)$); `proposition1_disease_free_convergence` and
  `proposition1_disease_free_limit_ne_P_witness` record the exact limit with $M(\alpha)$.
* In `\label{pN}`, when $R > 1$ and $I_0 \in (0, E_\alpha(S_0, I_0))$, the claim that
  $N(t) = S(t) + I(t)$ is strictly increasing requires the initial-slope condition
  $1 + g_\alpha'(I_0) \ge 0$, i.e.
  $(M(\alpha) - \alpha) + (1 - \alpha)\gamma + (1 - \alpha)\beta \frac{I_0 - S_0}{I_0 + S_0} \ge 0$
  (the printed formula for $1 + g_\alpha'(I_0)$ in the proof of `\label{pN}` is inaccurate).
  `proposition2_N_not_strictMono_witness` exhibits a parameter choice satisfying all standing and
  local assumptions of `\label{pN}` where $N$ decreases strictly near $t = 0$. Moreover, the
  printed formula for $1 + g_\alpha'(E_\alpha(S_0, I_0))$ omits factors of $M(\alpha)$ when
  $M(\alpha) \ne 1$, and the evaluation of $1 + g_\alpha'(0)$ assumes $M(\alpha) = 1$.
* In the inverse-problem formula for $M \equiv 1$, the denominator prints $\beta I_0 S_0$ instead
  of $\beta^2 I_0 S_0$, and the equivalence $N_\infty = N_0 \iff \alpha = 1$ (and nonvanishing of
  the denominator) fails when the initial datum lies on the endemic equilibrium
  $(\beta - \gamma) S_0 = \gamma I_0$, where $N_\alpha = N_0$ for all $\alpha \in [0, 1]$.
  `cfInverseAlpha` and `cfAsymptoticN_unit_eq_iff` use the corrected $\beta^2 I_0 S_0$ term and
  the sharp non-equilibrium condition.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2107_02877

/-! ### 1. Equilibria and Sign Structure of the Reduced Field -/

/-- Strict positivity of the denominator $\alpha(\beta - \gamma) + M(\alpha)\gamma$ under the
standing Section 3 assumptions. -/
theorem cfEndemicE_den_pos {M : ℝ → ℝ} {α β γ : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) :
    0 < α * (β - γ) + M α * γ := by
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hid : α * (β - γ) + M α * γ = α * β + (M α - α) * γ := by ring
  rw [hid]
  have h1 : 0 < α * β := mul_pos hα_pos hβ
  have h2 : 0 ≤ (M α - α) * γ := mul_nonneg (sub_nonneg.mpr hM) hγ.le
  linarith

/-- Endemic threshold equivalence: $E_\alpha(S_0, I_0) > 0 \iff R > 1$. -/
theorem cfEndemicE_pos_iff {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) :
    0 < cfEndemicE M α β γ S₀ I₀ ↔ 1 < reproductionNumber β γ := by
  have hD : 0 < α * (β - γ) + M α * γ := cfEndemicE_den_pos hα hβ hγ hαγ hM
  have hP : 0 < cfInvariantP M α β γ S₀ I₀ := cfInvariantP_pos hα hβ hγ hαγ hM hS₀ hI₀ hsum
  rw [cfEndemicE_def, div_pos_iff_of_pos_right hD, mul_pos_iff_of_pos_right hP,
    one_lt_reproductionNumber_iff hγ]
  exact sub_pos

/-- Subcritical threshold equivalence: $E_\alpha(S_0, I_0) \le 0 \iff R \le 1$. -/
theorem cfEndemicE_nonpos_iff {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) :
    cfEndemicE M α β γ S₀ I₀ ≤ 0 ↔ reproductionNumber β γ ≤ 1 := by
  rw [← not_lt, cfEndemicE_pos_iff hα hβ hγ hαγ hM hS₀ hI₀ hsum, not_lt]

/-- When $R > 1$, the endemic equilibrium satisfies
$E_\alpha(S_0, I_0) < P_\alpha(S_0, I_0) / (\alpha - (1 - \alpha)\gamma)$. -/
theorem cfEndemicE_lt_Imax {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) (hR : 1 < reproductionNumber β γ) :
    cfEndemicE M α β γ S₀ I₀ < cfInvariantP M α β γ S₀ I₀ / (α - (1 - α) * γ) := by
  obtain ⟨hα_pos, hd_pos⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hD : 0 < α * (β - γ) + M α * γ := cfEndemicE_den_pos hα hβ hγ hαγ hM
  have hP : 0 < cfInvariantP M α β γ S₀ I₀ := cfInvariantP_pos hα hβ hγ hαγ hM hS₀ hI₀ hsum
  have hγβ : γ < β := (one_lt_reproductionNumber_iff hγ).mp hR
  have hdiff :
      (α * (β - γ) + M α * γ) - (β - γ) * (α - (1 - α) * γ) =
        γ * (M α + (1 - α) * (β - γ)) := by ring
  have hgap : 0 < γ * (M α + (1 - α) * (β - γ)) := by
    have hpos : 0 < M α + (1 - α) * (β - γ) := by linarith [mul_pos h1α (sub_pos.mpr hγβ)]
    exact mul_pos hγ hpos
  rw [cfEndemicE_def, div_lt_div_iff₀ hD hd_pos]
  nlinarith

/-- Exact evaluation of $g_\alpha$ at the endemic equilibrium $E_\alpha(S_0, I_0)$ (valid regardless
of the sign of $\beta - \gamma$). -/
theorem cfMapG_cfEndemicE {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) :
    cfMapG M α β γ S₀ I₀ (cfEndemicE M α β γ S₀ I₀) =
      γ * cfInvariantP M α β γ S₀ I₀ / (α * (β - γ) + M α * γ) := by
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hD : 0 < α * (β - γ) + M α * γ := cfEndemicE_den_pos hα hβ hγ hαγ hM
  have hP : 0 < cfInvariantP M α β γ S₀ I₀ := cfInvariantP_pos hα hβ hγ hαγ hM hS₀ hI₀ hsum
  let E := cfEndemicE M α β γ S₀ I₀
  let Sstar := γ * cfInvariantP M α β γ S₀ I₀ / (α * (β - γ) + M α * γ)
  have hsum_star : Sstar + E = β * cfInvariantP M α β γ S₀ I₀ / (α * (β - γ) + M α * γ) := by
    dsimp [Sstar, E]
    rw [cfEndemicE_def]
    field_simp [hD.ne']
    ring
  have hsum_pos : 0 < Sstar + E := by
    rw [hsum_star]
    positivity
  have hinv_star :
      M α * Sstar + α * E + (1 - α) * cfFlux β γ Sstar E = cfInvariantP M α β γ S₀ I₀ := by
    have hflux0 : cfFlux β γ Sstar E = 0 := by
      rw [cfFlux_def, hsum_star]
      dsimp [Sstar]
      have hdiv : β / (β * cfInvariantP M α β γ S₀ I₀ / (α * (β - γ) + M α * γ)) *
          (γ * cfInvariantP M α β γ S₀ I₀ / (α * (β - γ) + M α * γ)) = γ := by
        field_simp [hD.ne', hβ.ne', hP.ne']
        exact div_self (by linarith)
      rw [hdiv, sub_self, zero_mul]
    rw [hflux0, mul_zero, add_zero]
    dsimp [Sstar, E]
    rw [cfEndemicE_def]
    have hlhs :
        M α * (γ * cfInvariantP M α β γ S₀ I₀ / (α * (β - γ) + M α * γ)) +
            α * ((β - γ) * cfInvariantP M α β γ S₀ I₀ / (α * (β - γ) + M α * γ)) =
          (α * (β - γ) + M α * γ) * cfInvariantP M α β γ S₀ I₀ / (α * (β - γ) + M α * γ) := by
      ring
    rw [hlhs, mul_div_cancel_left₀ _ hD.ne']
  have hquad := (cfQuadEq M hM_pos.ne' hsum_pos.ne').mp hinv_star
  have hsq :
      (M α * Sstar + cfParamB M α β γ * E - cfInvariantP M α β γ S₀ I₀ / 2) ^ 2 =
        cfDiscPoly M α β γ S₀ I₀ E := by
    have hid :
        M α * (M α * Sstar ^ 2 + (2 * cfParamB M α β γ * E - cfInvariantP M α β γ S₀ I₀) * Sstar +
            (cfParamC M α γ / M α * E ^ 2 - cfInvariantP M α β γ S₀ I₀ * E)) =
          (M α * Sstar + cfParamB M α β γ * E - cfInvariantP M α β γ S₀ I₀ / 2) ^ 2 -
            cfDiscPoly M α β γ S₀ I₀ E := by
      rw [cfDiscPoly_def, cfParamC_def]
      field_simp [hM_pos.ne']
      ring
    rw [hquad, mul_zero] at hid
    linarith
  have hlin_eq :
      M α * Sstar + cfParamB M α β γ * E - cfInvariantP M α β γ S₀ I₀ / 2 =
        (M α * β + (1 - α) * (β - γ) ^ 2) * cfInvariantP M α β γ S₀ I₀ /
          (2 * (α * (β - γ) + M α * γ)) := by
    dsimp [Sstar, E]
    rw [cfEndemicE_def, cfParamB_def]
    field_simp [hD.ne']
    ring
  have hlin_nn : 0 ≤ M α * Sstar + cfParamB M α β γ * E - cfInvariantP M α β γ S₀ I₀ / 2 := by
    rw [hlin_eq]
    positivity
  have hsqrt :
      Real.sqrt (cfDiscPoly M α β γ S₀ I₀ E) =
        M α * Sstar + cfParamB M α β γ * E - cfInvariantP M α β γ S₀ I₀ / 2 :=
    (Real.sqrt_eq_iff_eq_sq (cfDiscPoly_nonneg hα.2.le hβ.le hM_pos.le) hlin_nn).mpr hsq.symm
  rw [cfMapG_def, hsqrt]
  dsimp [Sstar, E]
  field_simp [hM_pos.ne']
  ring

/-- When $\beta \ne \gamma$, $g_\alpha(E_\alpha(S_0, I_0)) = \frac{\gamma}{\beta - \gamma}
E_\alpha(S_0, I_0)$. -/
theorem cfMapG_cfEndemicE_eq_mul {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) (hβγ : β ≠ γ) :
    cfMapG M α β γ S₀ I₀ (cfEndemicE M α β γ S₀ I₀) =
      (γ / (β - γ)) * cfEndemicE M α β γ S₀ I₀ := by
  have hD : 0 < α * (β - γ) + M α * γ := cfEndemicE_den_pos hα hβ hγ hαγ hM
  rw [cfMapG_cfEndemicE hα hβ hγ hαγ hM hS₀ hI₀ hsum, cfEndemicE_def]
  have hsub : β - γ ≠ 0 := sub_ne_zero.mpr hβγ
  field_simp [hD.ne', hsub]

/-- Relation $g_\alpha(E_\alpha(S_0, I_0)) + E_\alpha(S_0, I_0) = N_\alpha(S_0, I_0)$. -/
theorem cfMapG_cfEndemicE_add_self {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β)
    (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀)
    (hsum : 0 < S₀ + I₀) :
    cfMapG M α β γ S₀ I₀ (cfEndemicE M α β γ S₀ I₀) + cfEndemicE M α β γ S₀ I₀ =
      cfAsymptoticN M α β γ S₀ I₀ := by
  have hD : 0 < α * (β - γ) + M α * γ := cfEndemicE_den_pos hα hβ hγ hαγ hM
  rw [cfMapG_cfEndemicE hα hβ hγ hαγ hM hS₀ hI₀ hsum, cfEndemicE_def, cfAsymptoticN_def]
  field_simp [hD.ne']
  ring

/-- Exact algebraic factorization linking $((\beta - \gamma) g_\alpha(x) - \gamma x)$ to
$E_\alpha(S_0, I_0) - x$. -/
private lemma cfReducedField_factor_identity {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1)
    (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀)
    (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀) (x : ℝ) :
    let g := cfMapG M α β γ S₀ I₀
    cfReducedField M α β γ S₀ I₀ x =
        (((β - γ) * g x - γ * x) * x) / (g x + x) ∧
      ((β - γ) * g x - γ * x) * (M α + (1 - α) * (β - γ) * x / (g x + x)) =
        (α * (β - γ) + M α * γ) * (cfEndemicE M α β γ S₀ I₀ - x) := by
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have hD : 0 < α * (β - γ) + M α * γ := cfEndemicE_den_pos hα hβ hγ hαγ hM
  have hden : cfMapG M α β γ S₀ I₀ x + x ≠ 0 :=
    (cfMapG_add_self_pos_all hα hβ hγ hαγ hM hS₀ hI₀ hsum x).ne'
  have himpl := cfMapG_implicit_eq hα.2.le hβ.le hM_pos hden
  refine ⟨?_, ?_⟩
  · rw [cfReducedField_def]
    field_simp [hden]
    ring
  · rw [cfFlux_def] at himpl
    have himpl' :
        M α * cfMapG M α β γ S₀ I₀ x * (cfMapG M α β γ S₀ I₀ x + x) +
            (1 - α) * (((β - γ) * cfMapG M α β γ S₀ I₀ x - γ * x) * x) =
          (cfInvariantP M α β γ S₀ I₀ - α * x) * (cfMapG M α β γ S₀ I₀ x + x) := by
      field_simp [hden] at himpl
      linear_combination himpl
    have hid_E :
        (α * (β - γ) + M α * γ) * (cfEndemicE M α β γ S₀ I₀ - x) =
          (β - γ) * cfInvariantP M α β γ S₀ I₀ - (α * (β - γ) + M α * γ) * x := by
      rw [cfEndemicE_def, mul_sub, mul_div_cancel₀ _ hD.ne']
    rw [hid_E]
    field_simp [hden]
    linear_combination (β - γ) * himpl'

/-- Exact equilibria of the reduced scalar ODE: $f_\alpha(x) = 0 \iff x = 0 \lor
x = E_\alpha(S_0, I_0)$. -/
theorem cfReducedField_eq_zero_iff {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1)
    (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀)
    (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀) (x : ℝ) :
    cfReducedField M α β γ S₀ I₀ x = 0 ↔ x = 0 ∨ x = cfEndemicE M α β γ S₀ I₀ := by
  obtain ⟨hrf, hfac⟩ := cfReducedField_factor_identity hα hβ hγ hαγ hM hS₀ hI₀ hsum x
  have hD : 0 < α * (β - γ) + M α * γ := cfEndemicE_den_pos hα hβ hγ hαγ hM
  have hden : cfMapG M α β γ S₀ I₀ x + x ≠ 0 :=
    (cfMapG_add_self_pos_all hα hβ hγ hαγ hM hS₀ hI₀ hsum x).ne'
  rw [hrf, div_eq_zero_iff, or_iff_left hden, mul_eq_zero]
  constructor
  · rintro (h | rfl)
    · right
      rw [h, zero_mul] at hfac
      have hsub : cfEndemicE M α β γ S₀ I₀ - x = 0 :=
        (mul_eq_zero.mp hfac.symm).resolve_left hD.ne'
      linarith
    · left; rfl
  · rintro (rfl | rfl)
    · right; rfl
    · left
      have hD_pos : 0 < α * (β - γ) + M α * γ := hD
      rw [cfMapG_cfEndemicE hα hβ hγ hαγ hM hS₀ hI₀ hsum, cfEndemicE_def]
      field_simp [hD_pos.ne']
      ring

/-- When $R > 1$, the reduced vector field satisfies $f_\alpha(x) > 0$ on
$(0, E_\alpha(S_0, I_0))$. -/
theorem cfReducedField_pos_of_Ioo_endemic {M : ℝ → ℝ} {α β γ S₀ I₀ x : ℝ} (hα : α ∈ Ico 0 1)
    (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀)
    (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀) (hR : 1 < reproductionNumber β γ)
    (hx : x ∈ Ioo 0 (cfEndemicE M α β γ S₀ I₀)) :
    0 < cfReducedField M α β γ S₀ I₀ x := by
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hD : 0 < α * (β - γ) + M α * γ := cfEndemicE_den_pos hα hβ hγ hαγ hM
  have hden : 0 < cfMapG M α β γ S₀ I₀ x + x :=
    cfMapG_add_self_pos_all hα hβ hγ hαγ hM hS₀ hI₀ hsum x
  have hγβ : γ < β := (one_lt_reproductionNumber_iff hγ).mp hR
  obtain ⟨hrf, hfac⟩ := cfReducedField_factor_identity hα hβ hγ hαγ hM hS₀ hI₀ hsum x
  have hcoeff : 0 < M α + (1 - α) * (β - γ) * x / (cfMapG M α β γ S₀ I₀ x + x) := by
    have hterm : 0 ≤ (1 - α) * (β - γ) * x / (cfMapG M α β γ S₀ I₀ x + x) :=
      div_nonneg (mul_nonneg (mul_nonneg h1α.le (sub_pos.mpr hγβ).le) hx.1.le) hden.le
    linarith
  have hrhs : 0 < (α * (β - γ) + M α * γ) * (cfEndemicE M α β γ S₀ I₀ - x) :=
    mul_pos hD (sub_pos.mpr hx.2)
  have hh : 0 < (β - γ) * cfMapG M α β γ S₀ I₀ x - γ * x := by
    nlinarith [hfac, hcoeff, hrhs]
  rw [hrf]
  exact div_pos (mul_pos hh hx.1) hden

/-- When $R > 1$, the reduced vector field satisfies $f_\alpha(x) < 0$ for all
$x > E_\alpha(S_0, I_0)$. -/
theorem cfReducedField_neg_of_gt_endemic {M : ℝ → ℝ} {α β γ S₀ I₀ x : ℝ} (hα : α ∈ Ico 0 1)
    (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀)
    (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀) (hR : 1 < reproductionNumber β γ)
    (hx : cfEndemicE M α β γ S₀ I₀ < x) :
    cfReducedField M α β γ S₀ I₀ x < 0 := by
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hD : 0 < α * (β - γ) + M α * γ := cfEndemicE_den_pos hα hβ hγ hαγ hM
  have hden : 0 < cfMapG M α β γ S₀ I₀ x + x :=
    cfMapG_add_self_pos_all hα hβ hγ hαγ hM hS₀ hI₀ hsum x
  have hγβ : γ < β := (one_lt_reproductionNumber_iff hγ).mp hR
  have hE_pos : 0 < cfEndemicE M α β γ S₀ I₀ :=
    (cfEndemicE_pos_iff hα hβ hγ hαγ hM hS₀ hI₀ hsum).mpr hR
  have hx_pos : 0 < x := hE_pos.trans hx
  obtain ⟨hrf, hfac⟩ := cfReducedField_factor_identity hα hβ hγ hαγ hM hS₀ hI₀ hsum x
  have hcoeff : 0 < M α + (1 - α) * (β - γ) * x / (cfMapG M α β γ S₀ I₀ x + x) := by
    have hterm : 0 ≤ (1 - α) * (β - γ) * x / (cfMapG M α β γ S₀ I₀ x + x) :=
      div_nonneg (mul_nonneg (mul_nonneg h1α.le (sub_pos.mpr hγβ).le) hx_pos.le) hden.le
    linarith
  have hrhs : (α * (β - γ) + M α * γ) * (cfEndemicE M α β γ S₀ I₀ - x) < 0 :=
    mul_neg_of_pos_of_neg hD (sub_neg.mpr hx)
  have hh : (β - γ) * cfMapG M α β γ S₀ I₀ x - γ * x < 0 := by
    nlinarith [hfac, hcoeff, hrhs]
  rw [hrf]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hh hx_pos) hden

/-- When $R \le 1$, the reduced vector field satisfies $f_\alpha(x) < 0$ for all $x > 0$. -/
theorem cfReducedField_neg_of_subcritical {M : ℝ → ℝ} {α β γ S₀ I₀ x : ℝ} (hα : α ∈ Ico 0 1)
    (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀)
    (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀) (hR : reproductionNumber β γ ≤ 1) (hx : 0 < x) :
    cfReducedField M α β γ S₀ I₀ x < 0 := by
  have hden : 0 < cfMapG M α β γ S₀ I₀ x + x :=
    cfMapG_add_self_pos_all hα hβ hγ hαγ hM hS₀ hI₀ hsum x
  have hβγ : β ≤ γ := (div_le_one hγ).mp (by rwa [← reproductionNumber_def])
  have hfrac : 0 < β * x / (cfMapG M α β γ S₀ I₀ x + x) :=
    div_pos (mul_pos hβ hx) hden
  rw [cfReducedField_def]
  exact mul_neg_of_neg_of_pos (by linarith) hx

/-! ### 2. Global Convergence to Equilibria (`\label{pequilibria}`) -/

/-- Any bounded monotone or antitone $C^1$ solution on $[0, \infty)$ of a continuous scalar
autonomous ODE $I'(t) = f(I(t))$ converges as $t \to \infty$ to an equilibrium $L \in [a, b]$ with
$f(L) = 0$. -/
theorem tendsto_equilibrium_of_autonomous_monotone {f I : ℝ → ℝ} {a b : ℝ}
    (hf_cont : Continuous f) (hI_cont : ContinuousOn I (Ici 0))
    (hI_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt I (f (I t)) t)
    (hI_bounds : ∀ t ∈ Ici (0 : ℝ), a ≤ I t ∧ I t ≤ b)
    (hI_mono : MonotoneOn I (Ici 0) ∨ AntitoneOn I (Ici 0)) :
    ∃ L ∈ Icc a b, Tendsto I atTop (𝓝 L) ∧ f L = 0 := by
  let Iext : ℝ → ℝ := fun t ↦ I (max 0 t)
  have hIext_eq : Iext =ᶠ[atTop] I :=
    eventually_atTop.mpr ⟨0, fun t ht ↦ by dsimp [Iext]; rw [max_eq_right ht]⟩
  have hI_lim : ∃ L : ℝ, Tendsto I atTop (𝓝 L) := by
    rcases hI_mono with hmono | hanti
    · have hmono_ext : Monotone Iext := fun s t hst ↦
        hmono (le_max_left 0 s) (le_max_left 0 t) (max_le_max le_rfl hst)
      have hbdd : BddAbove (range Iext) :=
        ⟨b, by rintro y ⟨t, rfl⟩; exact (hI_bounds (max 0 t) (le_max_left 0 t)).2⟩
      exact ⟨⨆ t, Iext t, (tendsto_atTop_ciSup hmono_ext hbdd).congr' hIext_eq⟩
    · have hanti_ext : Antitone Iext := fun s t hst ↦
        hanti (le_max_left 0 s) (le_max_left 0 t) (max_le_max le_rfl hst)
      have hbdd : BddBelow (range Iext) :=
        ⟨a, by rintro y ⟨t, rfl⟩; exact (hI_bounds (max 0 t) (le_max_left 0 t)).1⟩
      exact ⟨⨅ t, Iext t, (tendsto_atTop_ciInf hanti_ext hbdd).congr' hIext_eq⟩
  obtain ⟨L, hL⟩ := hI_lim
  have hLa : a ≤ L := ge_of_tendsto hL
    (eventually_atTop.mpr ⟨0, fun t ht ↦ (hI_bounds t ht).1⟩)
  have hLb : L ≤ b := le_of_tendsto hL
    (eventually_atTop.mpr ⟨0, fun t ht ↦ (hI_bounds t ht).2⟩)
  refine ⟨L, ⟨hLa, hLb⟩, hL, ?_⟩
  by_contra hfL
  have hε : 0 < |f L| / 2 := half_pos (abs_pos.mpr hfL)
  have hf_tend : Tendsto (fun t ↦ f (I t)) atTop (𝓝 (f L)) :=
    (hf_cont.continuousAt.tendsto).comp hL
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hf_tend (|f L| / 2) hε
  have hdiff_tend : Tendsto (fun n : ℕ ↦ I ((n : ℝ) + 1) - I (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ I ((n : ℝ) + 1)) atTop (𝓝 L) :=
      hL.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ ↦ I (n : ℝ)) atTop (𝓝 L) :=
      hL.comp tendsto_natCast_atTop_atTop
    simpa only [sub_self] using h1.sub h2
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hdiff_tend (|f L| / 2) hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (max T 1)
  let N : ℕ := max N₀ N₁
  have hN_ge_T : T ≤ (N : ℝ) :=
    (le_max_left T 1).trans (hN₁.trans (Nat.cast_le.mpr (le_max_right N₀ N₁)))
  have hN_ge_1 : (1 : ℝ) ≤ (N : ℝ) :=
    (le_max_right T 1).trans (hN₁.trans (Nat.cast_le.mpr (le_max_right N₀ N₁)))
  have hN_diff : |I ((N : ℝ) + 1) - I (N : ℝ)| < |f L| / 2 := by
    simpa [Real.dist_eq] using hN₀ N (le_max_left N₀ N₁)
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope I (fun s ↦ f (I s))
    (lt_add_one (N : ℝ))
    (hI_cont.mono fun s hs ↦ mem_Ici.mpr (by linarith [hs.1, hN_ge_1]))
    (fun s hs ↦ hI_deriv s (mem_Ioi.mpr (by linarith [hs.1, hN_ge_1])))
  have hfc_eq : f (I c) = I ((N : ℝ) + 1) - I (N : ℝ) := by
    rw [hceq, add_sub_cancel_left, div_one]
  have hcT : T ≤ c := hN_ge_T.trans hc.1.le
  have hf_close : |f (I c) - f L| < |f L| / 2 := by
    simpa [Real.dist_eq] using hT c hcT
  have hfc_ge : |f L| / 2 < |f (I c)| := by
    have htri : |f L| - |f (I c)| ≤ |f L - f (I c)| := abs_sub_abs_le_abs_sub (f L) (f (I c))
    rw [abs_sub_comm] at htri
    linarith
  rw [← hfc_eq] at hN_diff
  linarith

/-- Any solution of `IsReducedCFSystemSolIci` starting away from an equilibrium $c$
($f_\alpha(c) = 0$) never hits $c$ on $[0, \infty)$. -/
private lemma reducedCFSystemSol_ne_equilibrium {M : ℝ → ℝ} {α β γ S₀ I₀ c : ℝ} {I : ℝ → ℝ}
    (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀)
    (hred : IsReducedCFSystemSolIci M α β γ S₀ I₀ I)
    (hfc : cfReducedField M α β γ S₀ I₀ c = 0) (hne : I₀ ≠ c) :
    ∀ t ∈ Ici (0 : ℝ), I t ≠ c := by
  intro t ht hIt
  have ht_pos : 0 < t := lt_of_le_of_ne ht fun h ↦ hne (by rw [← hred.2.1, h, hIt])
  have hI_cont : ContinuousOn I (Ici 0) :=
    (contDiffOn_of_isReducedCFSystemSolIci hα hβ hγ hαγ hM hS₀ hI₀ hsum hred).continuousOn
  let f := cfReducedField M α β γ S₀ I₀
  have hf_neg_c1 : ContDiffOn ℝ 1 (fun x ↦ -f x) univ :=
    ((contDiff_cfReducedField hα hβ hγ hαγ hM hS₀ hI₀ hsum).neg.of_le le_top).contDiffOn
  let δrev : ℝ → ℝ := fun s ↦ I (t - s)
  have hδrev0 : δrev 0 = c := by dsimp [δrev]; rwa [sub_zero]
  have hδrev_sol :
      ∀ s ∈ Ico 0 t, δrev s ∈ univ ∧ HasDerivWithinAt δrev (-f (δrev s)) (Ici 0) s := by
    intro s hs
    refine ⟨mem_univ _, ?_⟩
    have hd_at : HasDerivAt I (f (I (t - s))) (t - s) := hred.2.2 (t - s) (sub_pos.mpr hs.2)
    have hcomp : HasDerivAt (fun r ↦ I (t - r)) (f (I (t - s)) * (-1)) s :=
      hd_at.comp s ((hasDerivAt_id' s).const_sub t)
    exact (hcomp.congr_deriv (by ring)).hasDerivWithinAt
  have hconst_sol :
      ∀ s ∈ Ico 0 t,
        c ∈ univ ∧ HasDerivWithinAt (fun _ : ℝ ↦ c) (-f c) (Ici 0) s := by
    intro s _
    have hfc' : -f c = 0 := by dsimp [f]; rw [hfc, neg_zero]
    rw [hfc']
    exact ⟨mem_univ _, (hasDerivAt_const s c).hasDerivWithinAt⟩
  obtain ⟨_, _, -, -, -, -, -, -, huniq_Ico, -⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hf_neg_c1 (mem_univ c)
  have h1 := (huniq_Ico t δrev ht_pos hδrev0 hδrev_sol).2
  have h2 := (huniq_Ico t (fun _ ↦ c) ht_pos rfl hconst_sol).2
  have heq_Ico : EqOn δrev (fun _ ↦ c) (Ico 0 t) := h1.trans h2.symm
  have htend : Tendsto δrev (𝓝[<] t) (𝓝 (I 0)) := by
    have h0_cont : ContinuousWithinAt I (Ici 0) 0 := hI_cont 0 self_mem_Ici
    have hsub_tend : Tendsto (fun s ↦ t - s) (𝓝[<] t) (𝓝[Ici 0] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
          Tendsto (fun s ↦ t - s) (𝓝[<] t) (𝓝 (t - t)))
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
        exact sub_nonneg.mpr hs.le
    exact h0_cont.tendsto.comp hsub_tend
  have hev_const : δrev =ᶠ[𝓝[<] t] fun _ ↦ c :=
    mem_of_superset (Ioo_mem_nhdsLT ht_pos) fun s hs ↦ heq_Ico ⟨hs.1.le, hs.2⟩
  have htend_c : Tendsto δrev (𝓝[<] t) (𝓝 c) := tendsto_const_nhds.congr' hev_const.symm
  have hI0_eq : I 0 = c := tendsto_nhds_unique htend htend_c
  exact hne (hred.2.1.symm.trans hI0_eq)

/-- When $R > 1$ and $I_0 \in (0, E_\alpha(S_0, I_0))$, every reduced solution stays in
$(0, E_\alpha(S_0, I_0))$ and is strictly increasing on $[0, \infty)$. -/
private lemma reducedCFSystemSol_strictMono_of_lt_E {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} {I : ℝ → ℝ}
    (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α)
    (hS₀ : 0 ≤ S₀) (hI₀E : I₀ ∈ Ioo 0 (cfEndemicE M α β γ S₀ I₀))
    (hred : IsReducedCFSystemSolIci M α β γ S₀ I₀ I) :
    (∀ t ∈ Ici (0 : ℝ), I t ∈ Ioo 0 (cfEndemicE M α β γ S₀ I₀)) ∧
      StrictMonoOn I (Ici 0) := by
  have hI₀ : 0 < I₀ := hI₀E.1
  have hsum : 0 < S₀ + I₀ := by linarith
  have hE_pos : 0 < cfEndemicE M α β γ S₀ I₀ := hI₀.trans hI₀E.2
  have hR : 1 < reproductionNumber β γ :=
    (cfEndemicE_pos_iff hα hβ hγ hαγ hM hS₀ hI₀.le hsum).mp hE_pos
  have hfE : cfReducedField M α β γ S₀ I₀ (cfEndemicE M α β γ S₀ I₀) = 0 :=
    (cfReducedField_eq_zero_iff hα hβ hγ hαγ hM hS₀ hI₀.le hsum _).mpr (Or.inr rfl)
  have hne : ∀ t ∈ Ici (0 : ℝ), I t ≠ cfEndemicE M α β γ S₀ I₀ :=
    reducedCFSystemSol_ne_equilibrium hα hβ hγ hαγ hM hS₀ hI₀.le hsum hred hfE hI₀E.2.ne
  have hI_cont : ContinuousOn I (Ici 0) :=
    (contDiffOn_of_isReducedCFSystemSolIci hα hβ hγ hαγ hM hS₀ hI₀.le hsum hred).continuousOn
  have hbounds := reducedCFSystemSol_bounds hα hβ hγ hαγ hM hS₀ hI₀.le hsum hred
  have hI_Ioo : ∀ t ∈ Ici (0 : ℝ), I t ∈ Ioo 0 (cfEndemicE M α β γ S₀ I₀) := by
    intro t ht
    refine ⟨hbounds.2.2.2.1 hI₀ t ht, ?_⟩
    by_contra hge
    push Not at hge
    obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc ht
      (hI_cont.mono Icc_subset_Ici_self) (by rw [hred.2.1]; exact ⟨hI₀E.2.le, hge⟩)
    exact hne s hs.1 hseq
  refine ⟨hI_Ioo, strictMonoOn_of_deriv_pos (convex_Ici 0) hI_cont fun t ht ↦ ?_⟩
  rw [interior_Ici] at ht
  rw [(hred.2.2 t ht).deriv]
  exact cfReducedField_pos_of_Ioo_endemic hα hβ hγ hαγ hM hS₀ hI₀.le hsum hR (hI_Ioo t ht.le)

/-- When $R > 1$ and $I_0 > E_\alpha(S_0, I_0)$, every reduced solution stays in
$(E_\alpha(S_0, I_0), \infty)$ and is strictly decreasing on $[0, \infty)$. -/
private lemma reducedCFSystemSol_strictAnti_of_gt_E {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} {I : ℝ → ℝ}
    (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 < I₀) (hR : 1 < reproductionNumber β γ)
    (hEI₀ : cfEndemicE M α β γ S₀ I₀ < I₀)
    (hred : IsReducedCFSystemSolIci M α β γ S₀ I₀ I) :
    (∀ t ∈ Ici (0 : ℝ), cfEndemicE M α β γ S₀ I₀ < I t) ∧ StrictAntiOn I (Ici 0) := by
  have hsum : 0 < S₀ + I₀ := by linarith
  have hfE : cfReducedField M α β γ S₀ I₀ (cfEndemicE M α β γ S₀ I₀) = 0 :=
    (cfReducedField_eq_zero_iff hα hβ hγ hαγ hM hS₀ hI₀.le hsum _).mpr (Or.inr rfl)
  have hne : ∀ t ∈ Ici (0 : ℝ), I t ≠ cfEndemicE M α β γ S₀ I₀ :=
    reducedCFSystemSol_ne_equilibrium hα hβ hγ hαγ hM hS₀ hI₀.le hsum hred hfE hEI₀.ne'
  have hI_cont : ContinuousOn I (Ici 0) :=
    (contDiffOn_of_isReducedCFSystemSolIci hα hβ hγ hαγ hM hS₀ hI₀.le hsum hred).continuousOn
  have hI_gt : ∀ t ∈ Ici (0 : ℝ), cfEndemicE M α β γ S₀ I₀ < I t := by
    intro t ht
    by_contra hle
    push Not at hle
    obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc' ht
      (hI_cont.mono Icc_subset_Ici_self) (by rw [hred.2.1]; exact ⟨hle, hEI₀.le⟩)
    exact hne s hs.1 hseq
  refine ⟨hI_gt, strictAntiOn_of_deriv_neg (convex_Ici 0) hI_cont fun t ht ↦ ?_⟩
  rw [interior_Ici] at ht
  rw [(hred.2.2 t ht).deriv]
  exact cfReducedField_neg_of_gt_endemic hα hβ hγ hαγ hM hS₀ hI₀.le hsum hR (hI_gt t ht.le)

/-- When $R \le 1$ and $I_0 > 0$, every reduced solution stays positive and is strictly decreasing
on $[0, \infty)$. -/
private lemma reducedCFSystemSol_strictAnti_of_subcritical {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ}
    {I : ℝ → ℝ} (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α))
    (hM : α ≤ M α) (hS₀ : 0 ≤ S₀) (hI₀ : 0 < I₀) (hR : reproductionNumber β γ ≤ 1)
    (hred : IsReducedCFSystemSolIci M α β γ S₀ I₀ I) :
    (∀ t ∈ Ici (0 : ℝ), 0 < I t) ∧ StrictAntiOn I (Ici 0) := by
  have hsum : 0 < S₀ + I₀ := by linarith
  have hI_cont : ContinuousOn I (Ici 0) :=
    (contDiffOn_of_isReducedCFSystemSolIci hα hβ hγ hαγ hM hS₀ hI₀.le hsum hred).continuousOn
  have hbounds := reducedCFSystemSol_bounds hα hβ hγ hαγ hM hS₀ hI₀.le hsum hred
  have hI_pos : ∀ t ∈ Ici (0 : ℝ), 0 < I t := hbounds.2.2.2.1 hI₀
  refine ⟨hI_pos, strictAntiOn_of_deriv_neg (convex_Ici 0) hI_cont fun t ht ↦ ?_⟩
  rw [interior_Ici] at ht
  rw [(hred.2.2 t ht).deriv]
  exact cfReducedField_neg_of_subcritical hα hβ hγ hαγ hM hS₀ hI₀.le hsum hR (hI_pos t ht.le)

/-- **Proposition 1 (Endemic convergence)**: when $R > 1$ and $I_0 > 0$, any reduced solution
$(S, I)$ with $S(t) = g_\alpha(I(t))$ on $[0, \infty)$ satisfies
$I(t) \to E_\alpha(S_0, I_0)$ and
$S(t) \to \frac{\gamma P_\alpha(S_0, I_0)}{\alpha(\beta - \gamma) + M(\alpha)\gamma}$ as
$t \to \infty$. -/
theorem proposition1_endemic_convergence {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} {S I : ℝ → ℝ}
    (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 < I₀) (hR : 1 < reproductionNumber β γ)
    (hS : ∀ t ∈ Ici (0 : ℝ), S t = cfMapG M α β γ S₀ I₀ (I t))
    (hred : IsReducedCFSystemSolIci M α β γ S₀ I₀ I) :
    Tendsto I atTop (𝓝 (cfEndemicE M α β γ S₀ I₀)) ∧
      Tendsto S atTop (𝓝 (γ * cfInvariantP M α β γ S₀ I₀ / (α * (β - γ) + M α * γ))) := by
  have hsum : 0 < S₀ + I₀ := by linarith
  have hf_cont : Continuous (cfReducedField M α β γ S₀ I₀) :=
    (contDiff_cfReducedField hα hβ hγ hαγ hM hS₀ hI₀.le hsum).continuous
  have hI_cont : ContinuousOn I (Ici 0) :=
    (contDiffOn_of_isReducedCFSystemSolIci hα hβ hγ hαγ hM hS₀ hI₀.le hsum hred).continuousOn
  have hI_tend : Tendsto I atTop (𝓝 (cfEndemicE M α β γ S₀ I₀)) := by
    rcases lt_trichotomy I₀ (cfEndemicE M α β γ S₀ I₀) with hlt | heq | hgt
    · obtain ⟨hI_Ioo, hmono⟩ :=
        reducedCFSystemSol_strictMono_of_lt_E hα hβ hγ hαγ hM hS₀ ⟨hI₀, hlt⟩ hred
      obtain ⟨L, hL_mem, hL_tend, hfL⟩ := tendsto_equilibrium_of_autonomous_monotone hf_cont hI_cont
        hred.2.2 (fun t ht ↦ ⟨(hI_Ioo t ht).1.le, (hI_Ioo t ht).2.le⟩) (Or.inl hmono.monotoneOn)
      have hL_ge : I₀ ≤ L := ge_of_tendsto hL_tend
        (eventually_atTop.mpr
          ⟨0, fun t ht ↦ by simpa [hred.2.1] using hmono.monotoneOn le_rfl ht ht⟩)
      have hL_pos : 0 < L := hI₀.trans_le hL_ge
      rcases (cfReducedField_eq_zero_iff hα hβ hγ hαγ hM hS₀ hI₀.le hsum L).mp hfL with
        rfl | rfl
      · exact absurd hL_pos (lt_irrefl 0)
      · exact hL_tend
    · have hfE : cfReducedField M α β γ S₀ I₀ (cfEndemicE M α β γ S₀ I₀) = 0 :=
        (cfReducedField_eq_zero_iff hα hβ hγ hαγ hM hS₀ hI₀.le hsum _).mpr (Or.inr rfl)
      have hconst_red :
          IsReducedCFSystemSolIci M α β γ S₀ I₀ (fun _ ↦ cfEndemicE M α β γ S₀ I₀) :=
        ⟨fun _ _ ↦
            (contDiffOn_const (c := cfEndemicE M α β γ S₀ I₀)).absolutelyContinuousOnInterval,
          heq.symm, fun t _ ↦ by rw [hfE]; exact hasDerivAt_const t _⟩
      have heq_I : EqOn I (fun _ ↦ cfEndemicE M α β γ S₀ I₀) (Ici 0) :=
        reducedCFSystemSol_unique hα hβ hγ hαγ hM hS₀ hI₀.le hsum hred hconst_red
      exact tendsto_const_nhds.congr'
        (eventually_atTop.mpr ⟨0, fun t ht ↦ (heq_I ht).symm⟩)
    · obtain ⟨hI_gt, hanti⟩ :=
        reducedCFSystemSol_strictAnti_of_gt_E hα hβ hγ hαγ hM hS₀ hI₀ hR hgt hred
      obtain ⟨L, hL_mem, hL_tend, hfL⟩ := tendsto_equilibrium_of_autonomous_monotone hf_cont hI_cont
        hred.2.2
        (fun t ht ↦ ⟨(hI_gt t ht).le, by simpa [hred.2.1] using hanti.antitoneOn le_rfl ht ht⟩)
        (Or.inr hanti.antitoneOn)
      have hE_pos : 0 < cfEndemicE M α β γ S₀ I₀ :=
        (cfEndemicE_pos_iff hα hβ hγ hαγ hM hS₀ hI₀.le hsum).mpr hR
      have hL_pos : 0 < L := hE_pos.trans_le hL_mem.1
      rcases (cfReducedField_eq_zero_iff hα hβ hγ hαγ hM hS₀ hI₀.le hsum L).mp hfL with
        rfl | rfl
      · exact absurd hL_pos (lt_irrefl 0)
      · exact hL_tend
  have hS_tend : Tendsto (fun t ↦ cfMapG M α β γ S₀ I₀ (I t)) atTop
      (𝓝 (cfMapG M α β γ S₀ I₀ (cfEndemicE M α β γ S₀ I₀))) :=
    ((continuous_cfMapG M α β γ S₀ I₀).continuousAt.tendsto).comp hI_tend
  rw [cfMapG_cfEndemicE hα hβ hγ hαγ hM hS₀ hI₀.le hsum] at hS_tend
  exact ⟨hI_tend, hS_tend.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hS t ht).symm⟩)⟩

/-- **Proposition 1 (Disease-free convergence)**: when $R \le 1$ (equivalently
$E_\alpha(S_0, I_0) \le 0$), any reduced solution $(S, I)$ with $S(t) = g_\alpha(I(t))$ on
$[0, \infty)$ satisfies $I(t) \to 0$ and $S(t) \to P_\alpha(S_0, I_0) / M(\alpha)$ as
$t \to \infty$. -/
theorem proposition1_disease_free_convergence {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} {S I : ℝ → ℝ}
    (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀)
    (hR : reproductionNumber β γ ≤ 1)
    (hS : ∀ t ∈ Ici (0 : ℝ), S t = cfMapG M α β γ S₀ I₀ (I t))
    (hred : IsReducedCFSystemSolIci M α β γ S₀ I₀ I) :
    Tendsto I atTop (𝓝 0) ∧
      Tendsto S atTop (𝓝 (cfInvariantP M α β γ S₀ I₀ / M α)) := by
  have hP_pos : 0 < cfInvariantP M α β γ S₀ I₀ := cfInvariantP_pos hα hβ hγ hαγ hM hS₀ hI₀ hsum
  have hI_tend : Tendsto I atTop (𝓝 0) := by
    rcases eq_or_lt_of_le hI₀ with rfl | hI₀_pos
    · have hzero := (reducedCFSystemSol_bounds hα hβ hγ hαγ hM hS₀ le_rfl hsum hred).2.2.2.2 rfl
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hzero t ht).symm⟩)
    · have hf_cont : Continuous (cfReducedField M α β γ S₀ I₀) :=
        (contDiff_cfReducedField hα hβ hγ hαγ hM hS₀ hI₀ hsum).continuous
      have hI_cont : ContinuousOn I (Ici 0) :=
        (contDiffOn_of_isReducedCFSystemSolIci hα hβ hγ hαγ hM hS₀ hI₀ hsum hred).continuousOn
      obtain ⟨hI_pos, hanti⟩ :=
        reducedCFSystemSol_strictAnti_of_subcritical hα hβ hγ hαγ hM hS₀ hI₀_pos hR hred
      obtain ⟨L, hL_mem, hL_tend, hfL⟩ := tendsto_equilibrium_of_autonomous_monotone hf_cont hI_cont
        hred.2.2
        (fun t ht ↦ ⟨(hI_pos t ht).le, by simpa [hred.2.1] using hanti.antitoneOn le_rfl ht ht⟩)
        (Or.inr hanti.antitoneOn)
      have hE_le : cfEndemicE M α β γ S₀ I₀ ≤ 0 :=
        (cfEndemicE_nonpos_iff hα hβ hγ hαγ hM hS₀ hI₀ hsum).mpr hR
      rcases (cfReducedField_eq_zero_iff hα hβ hγ hαγ hM hS₀ hI₀ hsum L).mp hfL with
        rfl | rfl
      · exact hL_tend
      · have hL0 : cfEndemicE M α β γ S₀ I₀ = 0 := le_antisymm hE_le hL_mem.1
        rwa [hL0] at hL_tend
  have hS_tend : Tendsto (fun t ↦ cfMapG M α β γ S₀ I₀ (I t)) atTop
      (𝓝 (cfMapG M α β γ S₀ I₀ 0)) :=
    ((continuous_cfMapG M α β γ S₀ I₀).continuousAt.tendsto).comp hI_tend
  rw [cfMapG_zero hP_pos.le] at hS_tend
  exact ⟨hI_tend, hS_tend.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hS t ht).symm⟩)⟩

/-! ### 3. Monotonicity and Asymptotics of $N(t) = S(t) + I(t)$ (`\label{pN}`) -/

/-- When $R > 1$, $1 + g_\alpha'(E_\alpha(S_0, I_0)) > 0$. -/
theorem one_add_deriv_cfMapG_at_E_pos {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} (hα : α ∈ Ico 0 1)
    (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀)
    (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀) (hR : 1 < reproductionNumber β γ) :
    0 < 1 + deriv (cfMapG M α β γ S₀ I₀) (cfEndemicE M α β γ S₀ I₀) := by
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hD : 0 < α * (β - γ) + M α * γ := cfEndemicE_den_pos hα hβ hγ hαγ hM
  have hP : 0 < cfInvariantP M α β γ S₀ I₀ := cfInvariantP_pos hα hβ hγ hαγ hM hS₀ hI₀ hsum
  have hγβ : γ < β := (one_lt_reproductionNumber_iff hγ).mp hR
  have hsumE : cfMapG M α β γ S₀ I₀ (cfEndemicE M α β γ S₀ I₀) + cfEndemicE M α β γ S₀ I₀ ≠ 0 := by
    rw [cfMapG_cfEndemicE_add_self hα hβ hγ hαγ hM hS₀ hI₀ hsum, cfAsymptoticN_def]
    positivity
  rw [one_add_deriv_cfMapG_eq hα hβ hγ hαγ hM hS₀ hI₀ hsum hsumE]
  have hnum :
      (M α - α) + (1 - α) * γ +
          (1 - α) * β *
            ((cfEndemicE M α β γ S₀ I₀ - cfMapG M α β γ S₀ I₀ (cfEndemicE M α β γ S₀ I₀)) /
              (cfEndemicE M α β γ S₀ I₀ +
                cfMapG M α β γ S₀ I₀ (cfEndemicE M α β γ S₀ I₀))) =
        (M α - α) + (1 - α) * (β - γ) := by
    rw [cfMapG_cfEndemicE hα hβ hγ hαγ hM hS₀ hI₀ hsum, cfEndemicE_def]
    field_simp [hD.ne', hβ.ne', hP.ne']
    ring
  rw [hnum]
  have hnum_pos : 0 < (M α - α) + (1 - α) * (β - γ) := by
    linarith [sub_nonneg.mpr hM, mul_pos h1α (sub_pos.mpr hγβ)]
  have hden_pos :
      0 < M α + (1 - α) * β *
        (cfEndemicE M α β γ S₀ I₀ /
          (cfMapG M α β γ S₀ I₀ (cfEndemicE M α β γ S₀ I₀) +
            cfEndemicE M α β γ S₀ I₀)) ^ 2 := by
    have hsq : 0 ≤ (1 - α) * β * (cfEndemicE M α β γ S₀ I₀ /
        (cfMapG M α β γ S₀ I₀ (cfEndemicE M α β γ S₀ I₀) +
          cfEndemicE M α β γ S₀ I₀)) ^ 2 := by positivity
    linarith
  exact div_pos hnum_pos hden_pos

/-- When $R > 1$, $1 + g_\alpha'(x) > 0$ for all $x \ge E_\alpha(S_0, I_0)$. -/
theorem one_add_deriv_cfMapG_pos_ge_E {M : ℝ → ℝ} {α β γ S₀ I₀ x : ℝ} (hα : α ∈ Ico 0 1)
    (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀)
    (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀) (hR : 1 < reproductionNumber β γ)
    (hx : cfEndemicE M α β γ S₀ I₀ ≤ x) :
    0 < 1 + deriv (cfMapG M α β γ S₀ I₀) x := by
  have hE := one_add_deriv_cfMapG_at_E_pos hα hβ hγ hαγ hM hS₀ hI₀ hsum hR
  have hmono := (strictMono_deriv_cfMapG hα hβ hγ hαγ hM hS₀ hI₀ hsum).monotone hx
  linarith

/-- When $R \le 1$, $1 + g_\alpha'(x) > 0$ for all $x > 0$. -/
theorem one_add_deriv_cfMapG_pos_of_subcritical {M : ℝ → ℝ} {α β γ S₀ I₀ x : ℝ} (hα : α ∈ Ico 0 1)
    (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α) (hS₀ : 0 ≤ S₀)
    (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀) (hR : reproductionNumber β γ ≤ 1) (hx : 0 < x) :
    0 < 1 + deriv (cfMapG M α β γ S₀ I₀) x := by
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hβγ : β ≤ γ := (div_le_one hγ).mp (by rwa [← reproductionNumber_def])
  have h0_nn : 0 ≤ 1 + deriv (cfMapG M α β γ S₀ I₀) 0 := by
    rw [one_add_deriv_cfMapG_zero hα hβ hγ hαγ hM hS₀ hI₀ hsum]
    refine div_nonneg ?_ hM_pos.le
    linarith [sub_nonneg.mpr hM, mul_nonneg h1α.le (sub_nonneg.mpr hβγ)]
  have hlt := strictMono_deriv_cfMapG hα hβ hγ hαγ hM hS₀ hI₀ hsum hx
  linarith

/-- Continuity on $[0, \infty)$ and interior derivative formula for $N(t) = S(t) + I(t)$ along
any reduced solution with $S = g_\alpha \circ I$. -/
private lemma totalPop_continuousOn_and_hasDerivAt {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} {S I : ℝ → ℝ}
    (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α)
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hsum : 0 < S₀ + I₀)
    (hS : ∀ t ∈ Ici (0 : ℝ), S t = cfMapG M α β γ S₀ I₀ (I t))
    (hred : IsReducedCFSystemSolIci M α β γ S₀ I₀ I) :
    ContinuousOn (fun t ↦ S t + I t) (Ici 0) ∧
      ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ S s + I s)
        ((1 + deriv (cfMapG M α β γ S₀ I₀) (I t)) * cfReducedField M α β γ S₀ I₀ (I t)) t := by
  have hg_cd := contDiff_cfMapG hα hβ hγ hαγ hM hS₀ hI₀ hsum
  have hI_cont : ContinuousOn I (Ici 0) :=
    (contDiffOn_of_isReducedCFSystemSolIci hα hβ hγ hαγ hM hS₀ hI₀ hsum hred).continuousOn
  have hgI_cont : ContinuousOn (fun t ↦ cfMapG M α β γ S₀ I₀ (I t) + I t) (Ici 0) :=
    ((continuous_cfMapG M α β γ S₀ I₀).continuousOn.comp hI_cont (mapsTo_univ _ _)).add hI_cont
  refine ⟨hgI_cont.congr fun t ht ↦ by rw [hS t ht], fun t ht ↦ ?_⟩
  have hI_d := hred.2.2 t ht
  have hg_d : HasDerivAt (cfMapG M α β γ S₀ I₀) (deriv (cfMapG M α β γ S₀ I₀) (I t)) (I t) :=
    (hg_cd.differentiable (by simp) _).hasDerivAt
  have hcomp : HasDerivAt (fun s ↦ cfMapG M α β γ S₀ I₀ (I s) + I s)
      (deriv (cfMapG M α β γ S₀ I₀) (I t) * cfReducedField M α β γ S₀ I₀ (I t) +
        cfReducedField M α β γ S₀ I₀ (I t)) t :=
    (hg_d.comp t hI_d).add hI_d
  have hev : (fun s ↦ S s + I s) =ᶠ[𝓝 t] fun s ↦ cfMapG M α β γ S₀ I₀ (I s) + I s :=
    eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by rw [hS s hs.le]
  exact (hcomp.congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- **Proposition 2 (Increasing total population)**: when $R > 1$,
$I_0 \in (0, E_\alpha(S_0, I_0))$, and the sharp initial-slope condition
$(M(\alpha) - \alpha) + (1 - \alpha)\gamma + (1 - \alpha)\beta \frac{I_0 - S_0}{I_0 + S_0} \ge 0$
holds, $N(t) = S(t) + I(t)$ is strictly increasing on $[0, \infty)$ and converges to
$N_\alpha(S_0, I_0)$. -/
theorem proposition2_N_strictMono {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} {S I : ℝ → ℝ}
    (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α)
    (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (hR : 1 < reproductionNumber β γ)
    (hI₀E : I₀ ∈ Ioo 0 (cfEndemicE M α β γ S₀ I₀))
    (hslope : 0 ≤ (M α - α) + (1 - α) * γ + (1 - α) * β * ((I₀ - S₀) / (I₀ + S₀)))
    (hS : ∀ t ∈ Ici (0 : ℝ), S t = cfMapG M α β γ S₀ I₀ (I t))
    (hred : IsReducedCFSystemSolIci M α β γ S₀ I₀ I) :
    StrictMonoOn (fun t ↦ S t + I t) (Ici 0) ∧
      Tendsto (fun t ↦ S t + I t) atTop (𝓝 (cfAsymptoticN M α β γ S₀ I₀)) := by
  obtain ⟨hα_pos, -⟩ := alpha_pos_of_lt_div hα hγ hαγ
  have hM_pos : 0 < M α := hα_pos.trans_le hM
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hsum : 0 < S₀ + I₀ := by linarith
  have hsum_I₀ : cfMapG M α β γ S₀ I₀ I₀ + I₀ ≠ 0 := by
    rw [cfMapG_initial hα hβ hM_pos hS₀.le hI₀.le hsum]
    exact hsum.ne'
  have h0_nn : 0 ≤ 1 + deriv (cfMapG M α β γ S₀ I₀) I₀ := by
    rw [one_add_deriv_cfMapG_eq hα hβ hγ hαγ hM hS₀.le hI₀.le hsum hsum_I₀,
      cfMapG_initial hα hβ hM_pos hS₀.le hI₀.le hsum]
    have hden_pos : 0 < M α + (1 - α) * β * (I₀ / (S₀ + I₀)) ^ 2 := by
      have hterm : 0 ≤ (1 - α) * β * (I₀ / (S₀ + I₀)) ^ 2 := by positivity
      linarith
    exact div_nonneg hslope hden_pos.le
  obtain ⟨hI_Ioo, hI_mono⟩ :=
    reducedCFSystemSol_strictMono_of_lt_E hα hβ hγ hαγ hM hS₀.le hI₀E hred
  obtain ⟨hN_cont, hN_deriv⟩ :=
    totalPop_continuousOn_and_hasDerivAt hα hβ hγ hαγ hM hS₀.le hI₀.le hsum hS hred
  have hN_mono : StrictMonoOn (fun t ↦ S t + I t) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hN_cont fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hN_deriv t ht).deriv]
    have hIt_gt : I₀ < I t := by simpa [hred.2.1] using hI_mono le_rfl ht.le ht
    have hslope_pos : 0 < 1 + deriv (cfMapG M α β γ S₀ I₀) (I t) := by
      have hlt := strictMono_deriv_cfMapG hα hβ hγ hαγ hM hS₀.le hI₀.le hsum hIt_gt
      linarith
    have hf_pos : 0 < cfReducedField M α β γ S₀ I₀ (I t) :=
      cfReducedField_pos_of_Ioo_endemic hα hβ hγ hαγ hM hS₀.le hI₀.le hsum hR (hI_Ioo t ht.le)
    exact mul_pos hslope_pos hf_pos
  obtain ⟨hI_tend, hS_tend⟩ :=
    proposition1_endemic_convergence hα hβ hγ hαγ hM hS₀.le hI₀ hR hS hred
  have hsum_eq :
      γ * cfInvariantP M α β γ S₀ I₀ / (α * (β - γ) + M α * γ) + cfEndemicE M α β γ S₀ I₀ =
        cfAsymptoticN M α β γ S₀ I₀ := by
    rw [cfEndemicE_def, cfAsymptoticN_def]
    ring
  exact ⟨hN_mono, hsum_eq ▸ hS_tend.add hI_tend⟩

/-- **Proposition 2 (Decreasing total population, supercritical $I_0 > E_\alpha$)**: when $R > 1$
and $I_0 > E_\alpha(S_0, I_0)$, $N(t) = S(t) + I(t)$ is strictly decreasing on $[0, \infty)$ and
converges to $N_\alpha(S_0, I_0)$. -/
theorem proposition2_N_strictAnti_endemic {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} {S I : ℝ → ℝ}
    (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α)
    (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (hR : 1 < reproductionNumber β γ)
    (hEI₀ : cfEndemicE M α β γ S₀ I₀ < I₀)
    (hS : ∀ t ∈ Ici (0 : ℝ), S t = cfMapG M α β γ S₀ I₀ (I t))
    (hred : IsReducedCFSystemSolIci M α β γ S₀ I₀ I) :
    StrictAntiOn (fun t ↦ S t + I t) (Ici 0) ∧
      Tendsto (fun t ↦ S t + I t) atTop (𝓝 (cfAsymptoticN M α β γ S₀ I₀)) := by
  have hsum : 0 < S₀ + I₀ := by linarith
  obtain ⟨hI_gt, -⟩ :=
    reducedCFSystemSol_strictAnti_of_gt_E hα hβ hγ hαγ hM hS₀.le hI₀ hR hEI₀ hred
  obtain ⟨hN_cont, hN_deriv⟩ :=
    totalPop_continuousOn_and_hasDerivAt hα hβ hγ hαγ hM hS₀.le hI₀.le hsum hS hred
  have hN_anti : StrictAntiOn (fun t ↦ S t + I t) (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hN_cont fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hN_deriv t ht).deriv]
    have hslope_pos : 0 < 1 + deriv (cfMapG M α β γ S₀ I₀) (I t) :=
      one_add_deriv_cfMapG_pos_ge_E hα hβ hγ hαγ hM hS₀.le hI₀.le hsum hR (hI_gt t ht.le).le
    have hf_neg : cfReducedField M α β γ S₀ I₀ (I t) < 0 :=
      cfReducedField_neg_of_gt_endemic hα hβ hγ hαγ hM hS₀.le hI₀.le hsum hR (hI_gt t ht.le)
    exact mul_neg_of_pos_of_neg hslope_pos hf_neg
  obtain ⟨hI_tend, hS_tend⟩ :=
    proposition1_endemic_convergence hα hβ hγ hαγ hM hS₀.le hI₀ hR hS hred
  have hsum_eq :
      γ * cfInvariantP M α β γ S₀ I₀ / (α * (β - γ) + M α * γ) + cfEndemicE M α β γ S₀ I₀ =
        cfAsymptoticN M α β γ S₀ I₀ := by
    rw [cfEndemicE_def, cfAsymptoticN_def]
    ring
  exact ⟨hN_anti, hsum_eq ▸ hS_tend.add hI_tend⟩

/-- **Proposition 2 (Decreasing total population, subcritical $R \le 1$)**: when $R \le 1$ and
$S_0, I_0 > 0$, $N(t) = S(t) + I(t)$ is strictly decreasing on $[0, \infty)$ and converges to
$P_\alpha(S_0, I_0) / M(\alpha)$. -/
theorem proposition2_N_strictAnti_subcritical {M : ℝ → ℝ} {α β γ S₀ I₀ : ℝ} {S I : ℝ → ℝ}
    (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α / (1 - α)) (hM : α ≤ M α)
    (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (hR : reproductionNumber β γ ≤ 1)
    (hS : ∀ t ∈ Ici (0 : ℝ), S t = cfMapG M α β γ S₀ I₀ (I t))
    (hred : IsReducedCFSystemSolIci M α β γ S₀ I₀ I) :
    StrictAntiOn (fun t ↦ S t + I t) (Ici 0) ∧
      Tendsto (fun t ↦ S t + I t) atTop (𝓝 (cfInvariantP M α β γ S₀ I₀ / M α)) := by
  have hsum : 0 < S₀ + I₀ := by linarith
  obtain ⟨hI_pos, -⟩ :=
    reducedCFSystemSol_strictAnti_of_subcritical hα hβ hγ hαγ hM hS₀.le hI₀ hR hred
  obtain ⟨hN_cont, hN_deriv⟩ :=
    totalPop_continuousOn_and_hasDerivAt hα hβ hγ hαγ hM hS₀.le hI₀.le hsum hS hred
  have hN_anti : StrictAntiOn (fun t ↦ S t + I t) (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hN_cont fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hN_deriv t ht).deriv]
    have hslope_pos : 0 < 1 + deriv (cfMapG M α β γ S₀ I₀) (I t) :=
      one_add_deriv_cfMapG_pos_of_subcritical hα hβ hγ hαγ hM hS₀.le hI₀.le hsum hR
        (hI_pos t ht.le)
    have hf_neg : cfReducedField M α β γ S₀ I₀ (I t) < 0 :=
      cfReducedField_neg_of_subcritical hα hβ hγ hαγ hM hS₀.le hI₀.le hsum hR (hI_pos t ht.le)
    exact mul_neg_of_pos_of_neg hslope_pos hf_neg
  obtain ⟨hI_tend, hS_tend⟩ :=
    proposition1_disease_free_convergence hα hβ hγ hαγ hM hS₀.le hI₀.le hsum hR hS hred
  exact ⟨hN_anti, by simpa only [add_zero] using hS_tend.add hI_tend⟩

/-! ### 4. Inverse Problem Explicit Formula -/

/-- Explicit inverse-problem formula reconstructing the fractional order $\alpha$ from the
asymptotic total population $N_\infty$ when $M(\alpha) \equiv 1$ and $R > 1$. -/
noncomputable def cfInverseAlpha (β γ S₀ I₀ Ninf : ℝ) : ℝ :=
  1 - (Ninf - (S₀ + I₀)) * (S₀ + I₀) * β /
    (β ^ 2 * I₀ * S₀ - β * (S₀ + I₀) * (I₀ + γ * I₀ - Ninf) - γ * (S₀ + I₀) * Ninf)

/-- Definitional unfolding of `cfInverseAlpha`. -/
lemma cfInverseAlpha_def (β γ S₀ I₀ Ninf : ℝ) :
    cfInverseAlpha β γ S₀ I₀ Ninf =
      1 - (Ninf - (S₀ + I₀)) * (S₀ + I₀) * β /
        (β ^ 2 * I₀ * S₀ - β * (S₀ + I₀) * (I₀ + γ * I₀ - Ninf) -
          γ * (S₀ + I₀) * Ninf) :=
  rfl

/-- Exact factored form of $N_\alpha(S_0, I_0) - (S_0 + I_0)$ for $M \equiv 1$. -/
theorem cfAsymptoticN_unit_sub_init {α β γ S₀ I₀ : ℝ} (hsum : S₀ + I₀ ≠ 0)
    (hD : α * (β - γ) + γ ≠ 0) :
    cfAsymptoticN (fun _ ↦ 1) α β γ S₀ I₀ - (S₀ + I₀) =
      (1 - α) * ((β - γ) * S₀ - γ * I₀) * (S₀ + (β + 1) * I₀) /
        ((S₀ + I₀) * (α * (β - γ) + γ)) := by
  rw [cfAsymptoticN_def, cfInvariantP_def]
  field_simp [hsum, hD]
  ring

/-- Characterization of $N_\alpha(S_0, I_0) = S_0 + I_0$ for $M \equiv 1$: it holds iff
$\alpha = 1$ or the initial state lies on the endemic equilibrium
$(\beta - \gamma)S_0 = \gamma I_0$. -/
theorem cfAsymptoticN_unit_eq_init_iff {α β γ S₀ I₀ : ℝ} (hα : α ∈ Icc 0 1) (hγ : 0 < γ)
    (hγβ : γ < β) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) :
    cfAsymptoticN (fun _ ↦ 1) α β γ S₀ I₀ = S₀ + I₀ ↔
      α = 1 ∨ (β - γ) * S₀ = γ * I₀ := by
  have hsum : 0 < S₀ + I₀ := add_pos hS₀ hI₀
  have hD : 0 < α * (β - γ) + γ := by
    have h1 : 0 ≤ α * (β - γ) := mul_nonneg hα.1 (sub_pos.mpr hγβ).le
    linarith
  have hpos3 : 0 < S₀ + (β + 1) * I₀ := by
    have hβ : 0 < β := hγ.trans hγβ
    positivity
  rw [← sub_eq_zero, cfAsymptoticN_unit_sub_init hsum.ne' hD.ne', div_eq_zero_iff,
    or_iff_left (mul_pos hsum hD).ne', mul_eq_zero, or_iff_left hpos3.ne', mul_eq_zero,
    sub_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-- Under the non-equilibrium condition $(\beta - \gamma) S_0 \ne \gamma I_0$,
$N_\alpha(S_0, I_0) = S_0 + I_0 \iff \alpha = 1$ for any $\alpha \in [0, 1]$. -/
theorem cfAsymptoticN_unit_eq_init_iff_of_ne {α β γ S₀ I₀ : ℝ} (hα : α ∈ Icc 0 1) (hγ : 0 < γ)
    (hγβ : γ < β) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (hneq : (β - γ) * S₀ ≠ γ * I₀) :
    cfAsymptoticN (fun _ ↦ 1) α β γ S₀ I₀ = S₀ + I₀ ↔ α = 1 := by
  rw [cfAsymptoticN_unit_eq_init_iff hα hγ hγβ hS₀ hI₀, or_iff_left hneq]

/-- Core algebraic identity linking $N_\alpha(S_0, I_0) = N_\infty$ to `cfInverseAlpha` when
$M \equiv 1$. -/
private lemma cfAsymptoticN_unit_inverse_rel (α β γ S₀ I₀ Ninf : ℝ) (hsum : S₀ + I₀ ≠ 0) :
    (S₀ + I₀) * ((α * (β - γ) + 1 * γ) * Ninf - β * cfInvariantP (fun _ ↦ 1) α β γ S₀ I₀) =
      (Ninf - (S₀ + I₀)) * (S₀ + I₀) * β -
        (1 - α) * (β ^ 2 * I₀ * S₀ - β * (S₀ + I₀) * (I₀ + γ * I₀ - Ninf) -
          γ * (S₀ + I₀) * Ninf) := by
  rw [cfInvariantP_def]
  field_simp [hsum]
  ring

/-- **Inverse problem explicit formula**: for $M \equiv 1$, $\alpha \in [0, 1)$,
$0 < \gamma < \beta$, $S_0, I_0 > 0$, and $N_\infty \ne S_0 + I_0$, one has
$N_\alpha(S_0, I_0) = N_\infty \iff \alpha = \mathrm{cfInverseAlpha}(\beta, \gamma, S_0, I_0,
N_\infty)$. -/
theorem cfAsymptoticN_unit_eq_iff {α β γ S₀ I₀ Ninf : ℝ} (hα : α ∈ Ico 0 1) (hγ : 0 < γ)
    (hγβ : γ < β) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (hNinf : Ninf ≠ S₀ + I₀) :
    cfAsymptoticN (fun _ ↦ 1) α β γ S₀ I₀ = Ninf ↔
      α = cfInverseAlpha β γ S₀ I₀ Ninf := by
  have hβ : 0 < β := hγ.trans hγβ
  have hsum : 0 < S₀ + I₀ := add_pos hS₀ hI₀
  have hD : 0 < α * (β - γ) + 1 * γ := by
    have h1 : 0 ≤ α * (β - γ) := mul_nonneg hα.1 (sub_pos.mpr hγβ).le
    linarith
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  let num : ℝ := (Ninf - (S₀ + I₀)) * (S₀ + I₀) * β
  let den : ℝ := β ^ 2 * I₀ * S₀ - β * (S₀ + I₀) * (I₀ + γ * I₀ - Ninf) - γ * (S₀ + I₀) * Ninf
  have hnum_ne : num ≠ 0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hNinf) hsum.ne') hβ.ne'
  have hrel := cfAsymptoticN_unit_inverse_rel α β γ S₀ I₀ Ninf hsum.ne'
  change (S₀ + I₀) * ((α * (β - γ) + 1 * γ) * Ninf - β * cfInvariantP (fun _ ↦ 1) α β γ S₀ I₀) =
    num - (1 - α) * den at hrel
  rw [cfAsymptoticN_def, div_eq_iff hD.ne']
  constructor
  · intro heq
    have hzero : num - (1 - α) * den = 0 := by
      rw [← hrel, heq, mul_comm Ninf _, sub_self, mul_zero]
    have hmul : (1 - α) * den = num := by linarith
    have hden_ne : den ≠ 0 := by
      intro hd0
      rw [hd0, mul_zero] at hmul
      exact hnum_ne hmul.symm
    rw [cfInverseAlpha_def]
    change α = 1 - num / den
    field_simp [hden_ne]
    linarith
  · intro heq
    rw [cfInverseAlpha_def] at heq
    change α = 1 - num / den at heq
    have hdiv : num / den = 1 - α := by linarith
    have hden_ne : den ≠ 0 := by
      intro hd0
      rw [hd0, div_zero] at hdiv
      exact h1α hdiv.symm
    have hmul : (1 - α) * den = num := by
      field_simp [hden_ne] at hdiv
      linarith
    have hzero :
        (S₀ + I₀) * ((α * (β - γ) + 1 * γ) * Ninf -
          β * cfInvariantP (fun _ ↦ 1) α β γ S₀ I₀) = 0 := by
      rw [hrel, hmul, sub_self]
    have hsub0 : (α * (β - γ) + 1 * γ) * Ninf - β * cfInvariantP (fun _ ↦ 1) α β γ S₀ I₀ = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hsum.ne'
    linarith

/-- Under the non-equilibrium condition $(\beta - \gamma) S_0 \ne \gamma I_0$,
$N_\alpha(S_0, I_0) = N_\infty \iff \alpha = \mathrm{cfInverseAlpha}(\beta, \gamma, S_0, I_0,
N_\infty)$ without needing an external hypothesis on $N_\infty \ne S_0 + I_0$. -/
theorem cfAsymptoticN_unit_eq_cfInverseAlpha_of_ne {α β γ S₀ I₀ Ninf : ℝ} (hα : α ∈ Ico 0 1)
    (hγ : 0 < γ) (hγβ : γ < β) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀)
    (hneq : (β - γ) * S₀ ≠ γ * I₀) :
    cfAsymptoticN (fun _ ↦ 1) α β γ S₀ I₀ = Ninf ↔
      α = cfInverseAlpha β γ S₀ I₀ Ninf := by
  constructor
  · intro heq
    have hNinf : Ninf ≠ S₀ + I₀ := by
      intro hinit
      have heq_init : cfAsymptoticN (fun _ ↦ 1) α β γ S₀ I₀ = S₀ + I₀ := heq.trans hinit
      have hα1 := (cfAsymptoticN_unit_eq_init_iff_of_ne ⟨hα.1, hα.2.le⟩ hγ hγβ hS₀ hI₀ hneq).mp
        heq_init
      exact hα.2.ne hα1
    exact (cfAsymptoticN_unit_eq_iff hα hγ hγβ hS₀ hI₀ hNinf).mp heq
  · intro heq
    have hβ : 0 < β := hγ.trans hγβ
    have hsum : 0 < S₀ + I₀ := add_pos hS₀ hI₀
    have hD : 0 < α * (β - γ) + 1 * γ := by
      have h1 : 0 ≤ α * (β - γ) := mul_nonneg hα.1 (sub_pos.mpr hγβ).le
      linarith
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
    let num : ℝ := (Ninf - (S₀ + I₀)) * (S₀ + I₀) * β
    let den : ℝ := β ^ 2 * I₀ * S₀ - β * (S₀ + I₀) * (I₀ + γ * I₀ - Ninf) - γ * (S₀ + I₀) * Ninf
    rw [cfInverseAlpha_def] at heq
    change α = 1 - num / den at heq
    have hdiv : num / den = 1 - α := by linarith
    have hden_ne : den ≠ 0 := fun hd0 ↦ by
      rw [hd0, div_zero] at hdiv
      exact h1α hdiv.symm
    have hmul : (1 - α) * den = num := by
      field_simp [hden_ne] at hdiv
      linarith
    have hNinf : Ninf ≠ S₀ + I₀ := by
      intro hinit
      have hnum0 : num = 0 := by dsimp [num]; rw [hinit, sub_self, zero_mul, zero_mul]
      rw [hnum0, mul_eq_zero] at hmul
      exact hmul.elim h1α hden_ne
    exact (cfAsymptoticN_unit_eq_iff hα hγ hγβ hS₀ hI₀ hNinf).mpr heq

/-! ### 5. Non-Vacuity Benchmarks and Source Discrepancy Witnesses -/

/-- Non-vacuity benchmark for Propositions 1 and 2 on the active parameter regime
$M \equiv 1$, $\alpha = 4/5$, $\beta = 7/10$, $\gamma = 1/5$, $S_0 = 6$, $I_0 = 4$:
there exists a unique global reduced solution $(S, I)$ with $S = g_\alpha \circ I$,
$I(t) \to E_\alpha(6, 4)$, $N(t) = S(t) + I(t)$ strictly increasing on $[0, \infty)$, and
$N(t) \to N_\alpha(6, 4)$. -/
theorem proposition1_benchmark_witness :
    ∃ (S I : ℝ → ℝ),
      (∀ t ∈ Ici (0 : ℝ), S t = cfMapG (fun _ ↦ 1) (4 / 5) (7 / 10) (1 / 5) 6 4 (I t)) ∧
      IsReducedCFSystemSolIci (fun _ ↦ 1) (4 / 5) (7 / 10) (1 / 5) 6 4 I ∧
      Tendsto I atTop (𝓝 (cfEndemicE (fun _ ↦ 1) (4 / 5) (7 / 10) (1 / 5) 6 4)) ∧
      StrictMonoOn (fun t ↦ S t + I t) (Ici 0) ∧
      Tendsto (fun t ↦ S t + I t) atTop
        (𝓝 (cfAsymptoticN (fun _ ↦ 1) (4 / 5) (7 / 10) (1 / 5) 6 4)) := by
  let M : ℝ → ℝ := fun _ ↦ 1
  have hα : (4 / 5 : ℝ) ∈ Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have hβ : (0 : ℝ) < 7 / 10 := by norm_num
  have hγ : (0 : ℝ) < 1 / 5 := by norm_num
  have hαγ : (1 / 5 : ℝ) < (4 / 5) / (1 - 4 / 5) := by norm_num
  have hM : (4 / 5 : ℝ) ≤ M (4 / 5) := by dsimp [M]; norm_num
  have hS₀ : (0 : ℝ) < 6 := by norm_num
  have hI₀ : (0 : ℝ) < 4 := by norm_num
  have hsum : (0 : ℝ) < 6 + 4 := by norm_num
  have hR : 1 < reproductionNumber (7 / 10 : ℝ) (1 / 5) := by
    rw [reproductionNumber_def]; norm_num
  have hI₀E : (4 : ℝ) ∈ Ioo 0 (cfEndemicE M (4 / 5) (7 / 10) (1 / 5) 6 4) := by
    refine ⟨hI₀, ?_⟩
    dsimp [M]
    rw [cfEndemicE_def, cfInvariantP_def]
    norm_num
  have hslope :
      (0 : ℝ) ≤ (M (4 / 5) - 4 / 5) + (1 - 4 / 5) * (1 / 5) +
        (1 - 4 / 5) * (7 / 10) * ((4 - 6) / (4 + 6)) := by
    dsimp [M]; norm_num
  obtain ⟨I, hred, -⟩ :=
    existsUnique_reducedCFSystemSolIci hα hβ hγ hαγ hM hS₀.le hI₀.le hsum
  let S : ℝ → ℝ := fun t ↦ cfMapG M (4 / 5) (7 / 10) (1 / 5) 6 4 (I t)
  have hS : ∀ t ∈ Ici (0 : ℝ), S t = cfMapG M (4 / 5) (7 / 10) (1 / 5) 6 4 (I t) :=
    fun _ _ ↦ rfl
  obtain ⟨hI_tend, -⟩ :=
    proposition1_endemic_convergence hα hβ hγ hαγ hM hS₀.le hI₀ hR hS hred
  obtain ⟨hN_mono, hN_tend⟩ :=
    proposition2_N_strictMono hα hβ hγ hαγ hM hS₀ hI₀ hR hI₀E hslope hS hred
  exact ⟨S, I, hS, hred, hI_tend, hN_mono, hN_tend⟩

/-- Sharpness witness for `proposition2_N_strictMono`: with $M \equiv 1$, $\alpha = 9/10$,
$\beta = 2$, $\gamma = 1/10$, $S_0 = 99$, $I_0 = 1$, all standing Section 3 assumptions and the
Proposition 2 conditions $R > 1$ and $I_0 \in (0, E_\alpha(S_0, I_0))$ hold, yet the initial-slope
condition fails and $N(t) = S(t) + I(t)$ is not strictly increasing on $[0, \infty)$. -/
theorem proposition2_N_not_strictMono_witness :
    (9 / 10 : ℝ) ∈ Ico 0 1 ∧ (1 / 10 : ℝ) < (9 / 10) / (1 - 9 / 10) ∧
      (9 / 10 : ℝ) ≤ (fun _ : ℝ ↦ (1 : ℝ)) (9 / 10) ∧
      1 < reproductionNumber (2 : ℝ) (1 / 10) ∧
      (1 : ℝ) ∈ Ioo 0 (cfEndemicE (fun _ ↦ 1) (9 / 10) 2 (1 / 10) 99 1) ∧
      ∃ (S I : ℝ → ℝ),
        (∀ t ∈ Ici (0 : ℝ), S t = cfMapG (fun _ ↦ 1) (9 / 10) 2 (1 / 10) 99 1 (I t)) ∧
        IsReducedCFSystemSolIci (fun _ ↦ 1) (9 / 10) 2 (1 / 10) 99 1 I ∧
        ¬ StrictMonoOn (fun t ↦ S t + I t) (Ici 0) := by
  let M : ℝ → ℝ := fun _ ↦ 1
  have hα : (9 / 10 : ℝ) ∈ Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have hβ : (0 : ℝ) < 2 := by norm_num
  have hγ : (0 : ℝ) < 1 / 10 := by norm_num
  have hαγ : (1 / 10 : ℝ) < (9 / 10) / (1 - 9 / 10) := by norm_num
  have hM : (9 / 10 : ℝ) ≤ M (9 / 10) := by dsimp [M]; norm_num
  have hS₀ : (0 : ℝ) ≤ 99 := by norm_num
  have hI₀ : (0 : ℝ) < 1 := by norm_num
  have hsum : (0 : ℝ) < 99 + 1 := by norm_num
  have hR : 1 < reproductionNumber (2 : ℝ) (1 / 10) := by
    rw [reproductionNumber_def]; norm_num
  have hI₀E : (1 : ℝ) ∈ Ioo 0 (cfEndemicE M (9 / 10) 2 (1 / 10) 99 1) := by
    refine ⟨hI₀, ?_⟩
    dsimp [M]
    rw [cfEndemicE_def, cfInvariantP_def]
    norm_num
  obtain ⟨I, hred, -⟩ :=
    existsUnique_reducedCFSystemSolIci hα hβ hγ hαγ hM hS₀ hI₀.le hsum
  let S : ℝ → ℝ := fun t ↦ cfMapG M (9 / 10) 2 (1 / 10) 99 1 (I t)
  have hS : ∀ t ∈ Ici (0 : ℝ), S t = cfMapG M (9 / 10) 2 (1 / 10) 99 1 (I t) :=
    fun _ _ ↦ rfl
  refine ⟨hα, hαγ, hM, hR, hI₀E, S, I, hS, hred, fun hmono ↦ ?_⟩
  let g := cfMapG M (9 / 10) 2 (1 / 10) 99 1
  let f := cfReducedField M (9 / 10) 2 (1 / 10) 99 1
  let N : ℝ → ℝ := fun t ↦ S t + I t
  let N' : ℝ → ℝ := fun t ↦ (1 + deriv g (I t)) * f (I t)
  have hM_pos : 0 < M (9 / 10) := by dsimp [M]; norm_num
  have hsum_1 : g 1 + 1 ≠ 0 := by
    dsimp [g]
    rw [cfMapG_initial hα hβ hM_pos hS₀ hI₀.le hsum]
    norm_num
  have h1_neg : 1 + deriv g 1 < 0 := by
    dsimp [g]
    rw [one_add_deriv_cfMapG_eq hα hβ hγ hαγ hM hS₀ hI₀.le hsum hsum_1,
      cfMapG_initial hα hβ hM_pos hS₀ hI₀.le hsum]
    dsimp [M]
    norm_num
  have hf_pos : 0 < f 1 :=
    cfReducedField_pos_of_Ioo_endemic hα hβ hγ hαγ hM hS₀ hI₀.le hsum hR hI₀E
  have hN'_0 : N' 0 < 0 := by
    dsimp [N']
    rw [hred.2.1]
    exact mul_neg_of_neg_of_pos h1_neg hf_pos
  have hg_cd := contDiff_cfMapG hα hβ hγ hαγ hM hS₀ hI₀.le hsum
  have hdg_cont : Continuous (deriv g) := hg_cd.continuous_deriv (by simp)
  have hf_cont : Continuous f :=
    (contDiff_cfReducedField hα hβ hγ hαγ hM hS₀ hI₀.le hsum).continuous
  have hI_cont : ContinuousOn I (Ici 0) :=
    (contDiffOn_of_isReducedCFSystemSolIci hα hβ hγ hαγ hM hS₀ hI₀.le hsum hred).continuousOn
  have hN'_cont : ContinuousWithinAt N' (Ici 0) 0 := by
    have hc : ContinuousOn N' (Ici 0) :=
      ((continuousOn_const.add (hdg_cont.continuousOn.comp hI_cont (mapsTo_univ _ _))).mul
        (hf_cont.continuousOn.comp hI_cont (mapsTo_univ _ _)))
    exact hc 0 self_mem_Ici
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousWithinAt_iff.mp hN'_cont (-(N' 0)) (neg_pos.mpr hN'_0)
  have hN_deriv : ∀ t ∈ Ioo 0 δ, HasDerivAt N (N' t) t := fun t ht ↦
    (totalPop_continuousOn_and_hasDerivAt hα hβ hγ hαγ hM hS₀ hI₀.le hsum hS hred).2 t ht.1
  have hN_cont : ContinuousOn N (Icc 0 δ) :=
    (totalPop_continuousOn_and_hasDerivAt hα hβ hγ hαγ hM hS₀ hI₀.le hsum hS hred).1.mono
      Icc_subset_Ici_self
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope N N' hδ_pos hN_cont hN_deriv
  have hc_neg : N' c < 0 := by
    have hdist : dist c 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
      exact hc.2
    have hlt := hδ_ball hc.1.le hdist
    rw [Real.dist_eq] at hlt
    linarith [le_abs_self (N' c - N' 0)]
  have hN_lt : N δ < N 0 := by
    have hdiv_neg : (N δ - N 0) / (δ - 0) < 0 := by rw [← hceq]; exact hc_neg
    rw [sub_zero, div_neg_iff] at hdiv_neg
    rcases hdiv_neg with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  exact absurd (hmono self_mem_Ici hδ_pos.le hδ_pos) (not_lt.mpr hN_lt.le)

/-- Source erratum witness for `\label{pequilibria}`: when $M(\alpha) \ne 1$ (e.g.
$M(t) = 1 + t(1 - t)$, satisfying $M(0) = M(1) = 1$ and $M(1/2) = 5/4 > 1/2$) and $R \le 1$,
$S(t)$ converges to $P_\alpha(S_0, I_0) / M(\alpha) \ne P_\alpha(S_0, I_0)$. -/
theorem proposition1_disease_free_limit_ne_P_witness :
    let M : ℝ → ℝ := fun t ↦ 1 + t * (1 - t)
    M 0 = 1 ∧ M 1 = 1 ∧ (1 / 2 : ℝ) ≤ M (1 / 2) ∧
      reproductionNumber (1 / 4 : ℝ) (1 / 2) ≤ 1 ∧
      ∃ (S I : ℝ → ℝ),
        (∀ t ∈ Ici (0 : ℝ), S t = cfMapG M (1 / 2) (1 / 4) (1 / 2) 1 1 (I t)) ∧
        IsReducedCFSystemSolIci M (1 / 2) (1 / 4) (1 / 2) 1 1 I ∧
        Tendsto S atTop (𝓝 (cfInvariantP M (1 / 2) (1 / 4) (1 / 2) 1 1 / M (1 / 2))) ∧
        cfInvariantP M (1 / 2) (1 / 4) (1 / 2) 1 1 / M (1 / 2) ≠
          cfInvariantP M (1 / 2) (1 / 4) (1 / 2) 1 1 := by
  let M : ℝ → ℝ := fun t ↦ 1 + t * (1 - t)
  have hM0 : M 0 = 1 := by dsimp [M]; norm_num
  have hM1 : M 1 = 1 := by dsimp [M]; norm_num
  have hα : (1 / 2 : ℝ) ∈ Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have hβ : (0 : ℝ) < 1 / 4 := by norm_num
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  have hαγ : (1 / 2 : ℝ) < (1 / 2) / (1 - 1 / 2) := by norm_num
  have hM : (1 / 2 : ℝ) ≤ M (1 / 2) := by dsimp [M]; norm_num
  have hS₀ : (0 : ℝ) ≤ 1 := by norm_num
  have hI₀ : (0 : ℝ) ≤ 1 := by norm_num
  have hsum : (0 : ℝ) < 1 + 1 := by norm_num
  have hR : reproductionNumber (1 / 4 : ℝ) (1 / 2) ≤ 1 := by
    rw [reproductionNumber_def]; norm_num
  obtain ⟨I, hred, -⟩ := existsUnique_reducedCFSystemSolIci hα hβ hγ hαγ hM hS₀ hI₀ hsum
  let S : ℝ → ℝ := fun t ↦ cfMapG M (1 / 2) (1 / 4) (1 / 2) 1 1 (I t)
  have hS : ∀ t ∈ Ici (0 : ℝ), S t = cfMapG M (1 / 2) (1 / 4) (1 / 2) 1 1 (I t) :=
    fun _ _ ↦ rfl
  obtain ⟨-, hS_tend⟩ :=
    proposition1_disease_free_convergence hα hβ hγ hαγ hM hS₀ hI₀ hsum hR hS hred
  have hne :
      cfInvariantP M (1 / 2) (1 / 4) (1 / 2) 1 1 / M (1 / 2) ≠
        cfInvariantP M (1 / 2) (1 / 4) (1 / 2) 1 1 := by
    dsimp [M]
    rw [cfInvariantP_def]
    norm_num
  exact ⟨hM0, hM1, hM, hR, S, I, hS, hred, hS_tend, hne⟩

/-- Non-trivial active benchmark for `cfInverseAlpha`: at $M \equiv 1$, $\alpha = 2/3$,
$\beta = 2$, $\gamma = 1$, $S_0 = 3$, $I_0 = 1$, we have $N_\alpha = 23/5 \ne 4$ and
$\mathrm{cfInverseAlpha}(2, 1, 3, 1, 23/5) = 2/3$. -/
theorem cfInverseAlpha_benchmark_witness :
    cfAsymptoticN (fun _ ↦ 1) (2 / 3) 2 1 3 1 = 23 / 5 ∧
      cfInverseAlpha 2 1 3 1 (23 / 5) = 2 / 3 := by
  refine ⟨?_, ?_⟩
  · rw [cfAsymptoticN_def, cfInvariantP_def]; norm_num
  · rw [cfInverseAlpha_def]; norm_num

/-- Equilibrium-degeneracy witness for the inverse-problem remarks: when
$(\beta - \gamma) S_0 = \gamma I_0$ (e.g. $M \equiv 1$, $\alpha = 2/3$, $\beta = 2$, $\gamma = 1$,
$S_0 = 1$, $I_0 = 1$), all standing Section 3 assumptions hold, yet
$N_\alpha(S_0, I_0) = S_0 + I_0$ even though $\alpha \ne 1$, and `cfInverseAlpha` returns $1 \ne
\alpha$ because the denominator vanishes. -/
theorem cfAsymptoticN_unit_eq_init_of_equilibrium_witness :
    cfAsymptoticN (fun _ ↦ 1) (2 / 3) 2 1 1 1 = 1 + 1 ∧
      (2 / 3 : ℝ) ≠ 1 ∧
      cfInverseAlpha 2 1 1 1 (1 + 1) = 1 := by
  refine ⟨?_, by norm_num, ?_⟩
  · rw [cfAsymptoticN_def, cfInvariantP_def]; norm_num
  · rw [cfInverseAlpha_def]; norm_num

end Papers.arxiv_2107_02877
