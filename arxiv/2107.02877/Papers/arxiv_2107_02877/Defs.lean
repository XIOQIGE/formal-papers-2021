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

public import PaperLib.Analysis.FractionalCalculus.CaputoFabrizio
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Fractional SIS Epidemic Models: Core Definitions and Basic Estimates

Core definitions, invariant boxes, solution predicates, and basic analytic estimates for the two
mixed-order fractional SIS epidemic models introduced in Caterina Balzotti, Mirko D'Ovidio,
Anna Chiara Lai, and Paola Loreti, *Effects of fractional derivatives in epidemic models*
(`arXiv:2107.02877`, 2021), formalized under standard Lean axioms.

## Main declarations

1. **Caputo SIS model**:
   - `sisField`, `sisField_def`, `sisField_pos`, `sisField_le_mul`, `sisField_lt_mul`,
     `abs_sisField_le`, `continuousOn_sisField`, `continuousOn_sisField_pos`,
     `abs_sisField_sub_sisField_le`, `lipschitz_sisField_on_box`: interaction vector field and its
     positivity, upper bounds, continuity, and Lipschitz regularity.
   - `caputoBoundG`, `caputoBoundG_def`, `caputoBoundG_zero`, `caputoBoundG_nonneg`,
     `caputoBoundG_pos`, `div_gamma_le_caputoBoundG_left`, `div_gamma_le_caputoBoundG_right`,
     `continuousOn_caputoBoundG`, `tendsto_caputoBoundG_zero`, `strictMonoOn_caputoBoundG`:
     kernel integral bound function $G(t; \alpha_1, \alpha_2)$.
   - `invBox`, `invBox_def`, `mem_invBox_iff`, `isCompact_invBox`, `invBox_pos_fst`,
     `invBox_pos_snd`, `init_mem_invBox`: global invariant rectangle ($\beta \le \gamma$).
   - `localBox`, `localBox_def`, `mem_localBox_iff`, `isCompact_localBox`, `localBox_pos_fst`,
     `localBox_pos_snd`, `init_mem_localBox`: local invariant rectangle ($\beta > \gamma$).
   - `caputoStepX`, `caputoStepX_def`, `caputoStepX_zero`, `caputoStepY`, `caputoStepY_def`,
     `caputoStepY_zero`, `IsCaputoSISVolterraSolOn`, `isCaputoSISVolterraSolOn_def`,
     `IsCaputoSISVolterraSolIci`, `isCaputoSISVolterraSolIci_def`, `fracOrderDeriv`,
     `fracOrderDeriv_def`, `fracOrderDeriv_one`, `fracOrderDeriv_of_ne_one`,
     `IsCaputoSISSolOn`, `isCaputoSISSolOn_def`, `IsCaputoSISSolIci`, `isCaputoSISSolIci_def`:
     Volterra integral operators, fractional-or-classical derivative dispatcher, and solution
     predicates.
2. **Caputo–Fabrizio SIS model**:
   - `cfParamB`, `cfParamB_def`, `cfParamC`, `cfParamC_def`, `cfInvariantP`, `cfInvariantP_def`,
     `cfDiscPoly`, `cfDiscPoly_def`, `cfDiscPoly_eq_sum_sq`, `cfDiscPoly_nonneg`, `cfDiscPoly_pos`,
     `cfMapG`, `cfMapG_def`, `continuous_cfMapG`: algebraic reduction parameters, conserved
     quantity, nonnegative discriminant polynomial, and explicit branch $g_\alpha$.
   - `cfEndemicE`, `cfEndemicE_def`, `cfAsymptoticN`, `cfAsymptoticN_def`,
     `cfAsymptoticN_eq_mul_cfEndemicE`, `reproductionNumber`, `reproductionNumber_def`,
     `one_lt_reproductionNumber_iff`: endemic equilibrium, asymptotic total population, and
     reproduction number.
   - `cfFlux`, `cfFlux_def`, `cfFlux_eq_neg_sisField`, `cfReducedField`, `cfReducedField_def`,
     `cfReducedField_eq_cfFlux`, `IsCaputoFabrizioSISSolIci`, `isCaputoFabrizioSISSolIci_def`,
     `IsDifferentiatedCFSystemSolIci`, `isDifferentiatedCFSystemSolIci_def`,
     `IsReducedCFSystemSolIci`, `isReducedCFSystemSolIci_def`: flux, reduced ODE field, and the
     three Caputo–Fabrizio SIS system predicates.

## Source correspondence

* `fract_SIS_BDLL.tex`:
  - Section `\label{s2}` (`\label{modello3}`, `\label{s21}`, `\label{soldef}`, `\label{l1}`,
    `\label{l2}`): Caputo SIS vector field, kernel bound $G$, invariant boxes, Volterra maps, and
    solution predicates.
  - Section `\label{s3}` (`\label{SIS}`, `\label{s31}`, `\label{charcf}`, `\label{SISordinary}`,
    `\label{sisI}`, `\label{pequilibria}`, `\label{pN}`): Caputo–Fabrizio parameters
    $B_\alpha, C_\alpha, P_\alpha, g_\alpha, E_\alpha, N_\alpha, R$ and system predicates.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2107_02877

/-! ### 1. Caputo SIS Model Definitions and Estimates -/

/-- Interaction vector field $f(x, y) = (\gamma - \beta \frac{x}{x + y}) y$ for the Caputo
fractional SIS system. -/
noncomputable def sisField (β γ x y : ℝ) : ℝ :=
  (γ - β * (x / (x + y))) * y

/-- Definitional unfolding of `sisField`. -/
lemma sisField_def (β γ x y : ℝ) :
    sisField β γ x y = (γ - β * (x / (x + y))) * y := rfl

/-- When $0 < \beta \le \gamma$ and $x, y > 0$, the SIS field satisfies $f(x, y) > 0$. -/
theorem sisField_pos {β γ x y : ℝ} (hβ : 0 < β) (hβγ : β ≤ γ) (hx : 0 < x) (hy : 0 < y) :
    0 < sisField β γ x y := by
  rw [sisField_def]
  have hxy : 0 < x + y := add_pos hx hy
  have hfrac : x / (x + y) < 1 := (div_lt_one hxy).mpr (lt_add_of_pos_right x hy)
  have hmul : β * (x / (x + y)) < γ :=
    lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_left hfrac hβ) hβγ
  exact mul_pos (sub_pos.mpr hmul) hy

/-- When $\beta, x, y \ge 0$, the SIS field satisfies $f(x, y) \le \gamma y$. -/
theorem sisField_le_mul {β γ x y : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sisField β γ x y ≤ γ * y := by
  rw [sisField_def]
  have hnonneg : 0 ≤ β * (x / (x + y)) := mul_nonneg hβ (div_nonneg hx (add_nonneg hx hy))
  exact mul_le_mul_of_nonneg_right (sub_le_self γ hnonneg) hy

/-- When $\beta, x, y > 0$, the SIS field satisfies $f(x, y) < \gamma y$. -/
theorem sisField_lt_mul {β γ x y : ℝ} (hβ : 0 < β) (hx : 0 < x) (hy : 0 < y) :
    sisField β γ x y < γ * y := by
  rw [sisField_def]
  have hpos : 0 < β * (x / (x + y)) := mul_pos hβ (div_pos hx (add_pos hx hy))
  exact mul_lt_mul_of_pos_right (sub_lt_self γ hpos) hy

/-- Upper magnitude bound $|f(x, y)| \le (\beta + \gamma) y$ for $\beta, \gamma, x, y \ge 0$. -/
theorem abs_sisField_le {β γ x y : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |sisField β γ x y| ≤ (β + γ) * y := by
  rw [sisField_def, abs_mul, abs_of_nonneg hy]
  have hdiv_nn : 0 ≤ x / (x + y) := div_nonneg hx (add_nonneg hx hy)
  have hdiv_le : x / (x + y) ≤ 1 := by
    rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
    · rw [← h0, div_zero]; exact zero_le_one
    · exact (div_le_one hpos).mpr (le_add_of_nonneg_right hy)
  have hmul_nn : 0 ≤ β * (x / (x + y)) := mul_nonneg hβ hdiv_nn
  have hmul_le : β * (x / (x + y)) ≤ β := by simpa using mul_le_mul_of_nonneg_left hdiv_le hβ
  have habs : |γ - β * (x / (x + y))| ≤ β + γ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_le_mul_of_nonneg_right habs hy

/-- `sisField β γ` is continuous on the open half-plane $\{ (x, y) \mid x + y > 0 \}$. -/
theorem continuousOn_sisField (β γ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ sisField β γ p.1 p.2) {p : ℝ × ℝ | 0 < p.1 + p.2} := by
  unfold sisField
  refine (continuousOn_const.sub (continuousOn_const.mul ?_)).mul continuousOn_snd
  exact continuousOn_fst.div (continuousOn_fst.add continuousOn_snd) fun p hp ↦ ne_of_gt hp

/-- `sisField β γ` is continuous on the positive quadrant $(0, \infty) \times (0, \infty)$. -/
theorem continuousOn_sisField_pos (β γ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ sisField β γ p.1 p.2) (Ioi 0 ×ˢ Ioi 0) :=
  (continuousOn_sisField β γ).mono fun _ hp ↦ add_pos hp.1 hp.2

/-- Global Lipschitz bound for `sisField` on the nonnegative quadrant excluding $(0, 0)$. -/
theorem abs_sisField_sub_sisField_le (β γ : ℝ) {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (h₁ : 0 < x₁ + y₁)
    (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂) (h₂ : 0 < x₂ + y₂) :
    |sisField β γ x₁ y₁ - sisField β γ x₂ y₂| ≤
      (|β| + |γ|) * (|x₁ - x₂| + |y₁ - y₂|) := by
  have hden : (x₁ + y₁) * (x₂ + y₂) > 0 := mul_pos h₁ h₂
  have hid :
      sisField β γ x₁ y₁ - sisField β γ x₂ y₂ =
        γ * (y₁ - y₂) -
          β * ((y₁ * y₂ / ((x₁ + y₁) * (x₂ + y₂))) * (x₁ - x₂) +
            (x₁ * x₂ / ((x₁ + y₁) * (x₂ + y₂))) * (y₁ - y₂)) := by
    unfold sisField
    field_simp [h₁.ne', h₂.ne']
    ring
  have hy_nn : 0 ≤ y₁ * y₂ / ((x₁ + y₁) * (x₂ + y₂)) :=
    div_nonneg (mul_nonneg hy₁ hy₂) hden.le
  have hy_le : y₁ * y₂ / ((x₁ + y₁) * (x₂ + y₂)) ≤ 1 :=
    (div_le_one hden).mpr (mul_le_mul (le_add_of_nonneg_left hx₁) (le_add_of_nonneg_left hx₂)
      hy₂ h₁.le)
  have hx_nn : 0 ≤ x₁ * x₂ / ((x₁ + y₁) * (x₂ + y₂)) :=
    div_nonneg (mul_nonneg hx₁ hx₂) hden.le
  have hx_le : x₁ * x₂ / ((x₁ + y₁) * (x₂ + y₂)) ≤ 1 :=
    (div_le_one hden).mpr (mul_le_mul (le_add_of_nonneg_right hy₁) (le_add_of_nonneg_right hy₂)
      hx₂ h₁.le)
  have hterm :
      |y₁ * y₂ / ((x₁ + y₁) * (x₂ + y₂)) * (x₁ - x₂) +
          x₁ * x₂ / ((x₁ + y₁) * (x₂ + y₂)) * (y₁ - y₂)| ≤
        |x₁ - x₂| + |y₁ - y₂| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hy_nn, abs_of_nonneg hx_nn]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hy_le (abs_nonneg _))
      (by simpa using mul_le_mul_of_nonneg_right hx_le (abs_nonneg _))
  rw [hid]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |γ| * |y₁ - y₂| ≤ |γ| * (|x₁ - x₂| + |y₁ - y₂|) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
  have h2 : |β| * |y₁ * y₂ / ((x₁ + y₁) * (x₂ + y₂)) * (x₁ - x₂) +
      x₁ * x₂ / ((x₁ + y₁) * (x₂ + y₂)) * (y₁ - y₂)| ≤ |β| * (|x₁ - x₂| + |y₁ - y₂|) :=
    mul_le_mul_of_nonneg_left hterm (abs_nonneg _)
  calc |γ| * |y₁ - y₂| + |β| * |y₁ * y₂ / ((x₁ + y₁) * (x₂ + y₂)) * (x₁ - x₂) +
          x₁ * x₂ / ((x₁ + y₁) * (x₂ + y₂)) * (y₁ - y₂)|
      ≤ |γ| * (|x₁ - x₂| + |y₁ - y₂|) + |β| * (|x₁ - x₂| + |y₁ - y₂|) := add_le_add h1 h2
    _ = (|β| + |γ|) * (|x₁ - x₂| + |y₁ - y₂|) := by ring

/-- Lipschitz continuity of `sisField` on any positive coordinate rectangle
$[a_x, b_x] \times [a_y, b_y]$ with $a_x, a_y > 0$. -/
theorem lipschitz_sisField_on_box (β γ : ℝ) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    ∃ L ≥ 0, ∀ x₁ ∈ Icc a₁ b₁, ∀ y₁ ∈ Icc a₂ b₂,
      ∀ x₂ ∈ Icc a₁ b₁, ∀ y₂ ∈ Icc a₂ b₂,
        |sisField β γ x₁ y₁ - sisField β γ x₂ y₂| ≤ L * (|x₁ - x₂| + |y₁ - y₂|) := by
  refine ⟨|β| + |γ|, add_nonneg (abs_nonneg β) (abs_nonneg γ), fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ ↦ ?_⟩
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le ha₁ hx₁.1
  have hy₁_pos : 0 < y₁ := lt_of_lt_of_le ha₂ hy₁.1
  have hx₂_pos : 0 < x₂ := lt_of_lt_of_le ha₁ hx₂.1
  have hy₂_pos : 0 < y₂ := lt_of_lt_of_le ha₂ hy₂.1
  exact abs_sisField_sub_sisField_le β γ hx₁_pos.le hy₁_pos.le (add_pos hx₁_pos hy₁_pos)
    hx₂_pos.le hy₂_pos.le (add_pos hx₂_pos hy₂_pos)

/-- Kernel integral bound $G(t; \alpha_1, \alpha_2) =
\max\bigl(\frac{t^{\alpha_1}}{\Gamma(\alpha_1 + 1)},
\frac{t^{\alpha_2}}{\Gamma(\alpha_2 + 1)}\bigr)$. -/
noncomputable def caputoBoundG (t α₁ α₂ : ℝ) : ℝ :=
  max (t ^ α₁ / Real.Gamma (α₁ + 1)) (t ^ α₂ / Real.Gamma (α₂ + 1))

/-- Definitional unfolding of `caputoBoundG`. -/
lemma caputoBoundG_def (t α₁ α₂ : ℝ) :
    caputoBoundG t α₁ α₂ =
      max (t ^ α₁ / Real.Gamma (α₁ + 1)) (t ^ α₂ / Real.Gamma (α₂ + 1)) := rfl

/-- Evaluation of `caputoBoundG` at $t = 0$ for $\alpha_1, \alpha_2 > 0$. -/
@[simp] theorem caputoBoundG_zero {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    caputoBoundG 0 α₁ α₂ = 0 := by
  simp [caputoBoundG_def, Real.zero_rpow hα₁.ne', Real.zero_rpow hα₂.ne']

/-- Nonnegativity of `caputoBoundG t α₁ α₂` for $t \ge 0$ and $\alpha_1 \ge 0$. -/
theorem caputoBoundG_nonneg {t α₁ α₂ : ℝ} (ht : 0 ≤ t) (hα₁ : 0 ≤ α₁) :
    0 ≤ caputoBoundG t α₁ α₂ := by
  have h1 : 0 ≤ t ^ α₁ / Real.Gamma (α₁ + 1) :=
    div_nonneg (Real.rpow_nonneg ht α₁) (Real.Gamma_pos_of_pos (by linarith)).le
  exact le_trans h1 (le_max_left _ _)

/-- Positivity of `caputoBoundG t α₁ α₂` for $t > 0$ and $\alpha_1 \ge 0$. -/
theorem caputoBoundG_pos {t α₁ α₂ : ℝ} (ht : 0 < t) (hα₁ : 0 ≤ α₁) :
    0 < caputoBoundG t α₁ α₂ := by
  have h1 : 0 < t ^ α₁ / Real.Gamma (α₁ + 1) :=
    div_pos (Real.rpow_pos_of_pos ht α₁) (Real.Gamma_pos_of_pos (by linarith))
  exact lt_of_lt_of_le h1 (le_max_left _ _)

/-- Left branch bound $t^{\alpha_1} / \Gamma(\alpha_1 + 1) \le G(t; \alpha_1, \alpha_2)$. -/
theorem div_gamma_le_caputoBoundG_left (t α₁ α₂ : ℝ) :
    t ^ α₁ / Real.Gamma (α₁ + 1) ≤ caputoBoundG t α₁ α₂ := le_max_left _ _

/-- Right branch bound $t^{\alpha_2} / \Gamma(\alpha_2 + 1) \le G(t; \alpha_1, \alpha_2)$. -/
theorem div_gamma_le_caputoBoundG_right (t α₁ α₂ : ℝ) :
    t ^ α₂ / Real.Gamma (α₂ + 1) ≤ caputoBoundG t α₁ α₂ := le_max_right _ _

/-- Continuity of $t \mapsto G(t; \alpha_1, \alpha_2)$ on $[0, \infty)$ for
$\alpha_1, \alpha_2 \ge 0$. -/
theorem continuousOn_caputoBoundG {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    ContinuousOn (fun t ↦ caputoBoundG t α₁ α₂) (Ici 0) := by
  unfold caputoBoundG
  have hc₁ : Continuous (fun t : ℝ ↦ t ^ α₁ / Real.Gamma (α₁ + 1)) :=
    (Real.continuous_rpow_const hα₁).div_const _
  have hc₂ : Continuous (fun t : ℝ ↦ t ^ α₂ / Real.Gamma (α₂ + 1)) :=
    (Real.continuous_rpow_const hα₂).div_const _
  exact (hc₁.max hc₂).continuousOn

/-- Right-hand limit $\lim_{t \to 0^+} G(t; \alpha_1, \alpha_2) = 0$ for
$\alpha_1, \alpha_2 > 0$. -/
theorem tendsto_caputoBoundG_zero {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    Tendsto (fun t ↦ caputoBoundG t α₁ α₂) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun t ↦ caputoBoundG t α₁ α₂) :=
    ((Real.continuous_rpow_const hα₁.le).div_const _).max
      ((Real.continuous_rpow_const hα₂.le).div_const _)
  have ht0 : Tendsto (fun t ↦ caputoBoundG t α₁ α₂) (𝓝 0) (𝓝 0) := by
    simpa [caputoBoundG_zero hα₁ hα₂] using (hc.continuousAt (x := 0)).tendsto
  exact ht0.mono_left nhdsWithin_le_nhds

/-- Strict monotonicity of $t \mapsto G(t; \alpha_1, \alpha_2)$ on $[0, \infty)$ for
$\alpha_1, \alpha_2 > 0$. -/
theorem strictMonoOn_caputoBoundG {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    StrictMonoOn (fun t ↦ caputoBoundG t α₁ α₂) (Ici 0) := by
  intro s hs t _ hst
  have h1 : s ^ α₁ / Real.Gamma (α₁ + 1) < t ^ α₁ / Real.Gamma (α₁ + 1) :=
    div_lt_div_of_pos_right (Real.rpow_lt_rpow hs hst hα₁)
      (Real.Gamma_pos_of_pos (by linarith))
  have h2 : s ^ α₂ / Real.Gamma (α₂ + 1) < t ^ α₂ / Real.Gamma (α₂ + 1) :=
    div_lt_div_of_pos_right (Real.rpow_lt_rpow hs hst hα₂)
      (Real.Gamma_pos_of_pos (by linarith))
  exact max_lt (lt_of_lt_of_le h1 (le_max_left _ _)) (lt_of_lt_of_le h2 (le_max_right _ _))

/-- Global invariant box $Q_{x_0, y_0} = [x_0, x_0 + \varepsilon y_0] \times
[(1 - \varepsilon) y_0, (1 + \varepsilon) y_0]$ used when $\beta \le \gamma$. -/
def invBox (x₀ y₀ ε : ℝ) : Set (ℝ × ℝ) :=
  Icc x₀ (x₀ + ε * y₀) ×ˢ Icc ((1 - ε) * y₀) ((1 + ε) * y₀)

/-- Definitional unfolding of `invBox`. -/
lemma invBox_def (x₀ y₀ ε : ℝ) :
    invBox x₀ y₀ ε = Icc x₀ (x₀ + ε * y₀) ×ˢ Icc ((1 - ε) * y₀) ((1 + ε) * y₀) := rfl

/-- Membership characterization for `invBox`. -/
theorem mem_invBox_iff {x₀ y₀ ε : ℝ} {p : ℝ × ℝ} :
    p ∈ invBox x₀ y₀ ε ↔
      x₀ ≤ p.1 ∧ p.1 ≤ x₀ + ε * y₀ ∧ (1 - ε) * y₀ ≤ p.2 ∧ p.2 ≤ (1 + ε) * y₀ := by
  rw [invBox_def, mem_prod, mem_Icc, mem_Icc, and_assoc]

/-- Every `invBox x₀ y₀ ε` is compact. -/
theorem isCompact_invBox (x₀ y₀ ε : ℝ) : IsCompact (invBox x₀ y₀ ε) :=
  isCompact_Icc.prod isCompact_Icc

/-- Positivity of the first coordinate on `invBox x₀ y₀ ε` when $x_0 > 0$. -/
theorem invBox_pos_fst {x₀ y₀ ε : ℝ} (hx₀ : 0 < x₀) {p : ℝ × ℝ}
    (hp : p ∈ invBox x₀ y₀ ε) : 0 < p.1 :=
  lt_of_lt_of_le hx₀ (mem_invBox_iff.mp hp).1

/-- Positivity of the second coordinate on `invBox x₀ y₀ ε` when $y_0 > 0$ and $\varepsilon < 1$. -/
theorem invBox_pos_snd {x₀ y₀ ε : ℝ} (hy₀ : 0 < y₀) (hε : ε < 1) {p : ℝ × ℝ}
    (hp : p ∈ invBox x₀ y₀ ε) : 0 < p.2 :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr hε) hy₀) (mem_invBox_iff.mp hp).2.2.1

/-- The initial state $(x_0, y_0)$ belongs to `invBox x₀ y₀ ε` when $\varepsilon \ge 0$ and
$y_0 \ge 0$. -/
theorem init_mem_invBox {x₀ y₀ ε : ℝ} (hε : 0 ≤ ε) (hy₀ : 0 ≤ y₀) :
    (x₀, y₀) ∈ invBox x₀ y₀ ε :=
  mem_invBox_iff.mpr ⟨le_rfl, le_add_of_nonneg_right (mul_nonneg hε hy₀),
    by nlinarith, by nlinarith⟩

/-- Local invariant box $Q_{x_0, y_0} = [x_0 - \varepsilon y_0, x_0 + \varepsilon y_0] \times
[(1 - \varepsilon) y_0, (1 + \varepsilon) y_0]$ used when $\beta > \gamma$. -/
def localBox (x₀ y₀ ε : ℝ) : Set (ℝ × ℝ) :=
  Icc (x₀ - ε * y₀) (x₀ + ε * y₀) ×ˢ Icc ((1 - ε) * y₀) ((1 + ε) * y₀)

/-- Definitional unfolding of `localBox`. -/
lemma localBox_def (x₀ y₀ ε : ℝ) :
    localBox x₀ y₀ ε =
      Icc (x₀ - ε * y₀) (x₀ + ε * y₀) ×ˢ Icc ((1 - ε) * y₀) ((1 + ε) * y₀) := rfl

/-- Membership characterization for `localBox`. -/
theorem mem_localBox_iff {x₀ y₀ ε : ℝ} {p : ℝ × ℝ} :
    p ∈ localBox x₀ y₀ ε ↔
      x₀ - ε * y₀ ≤ p.1 ∧ p.1 ≤ x₀ + ε * y₀ ∧ (1 - ε) * y₀ ≤ p.2 ∧ p.2 ≤ (1 + ε) * y₀ := by
  rw [localBox_def, mem_prod, mem_Icc, mem_Icc, and_assoc]

/-- Every `localBox x₀ y₀ ε` is compact. -/
theorem isCompact_localBox (x₀ y₀ ε : ℝ) : IsCompact (localBox x₀ y₀ ε) :=
  isCompact_Icc.prod isCompact_Icc

/-- Positivity of the first coordinate on `localBox x₀ y₀ ε` when $\varepsilon y_0 < x_0$. -/
theorem localBox_pos_fst {x₀ y₀ ε : ℝ} (hε : ε * y₀ < x₀) {p : ℝ × ℝ}
    (hp : p ∈ localBox x₀ y₀ ε) : 0 < p.1 :=
  lt_of_lt_of_le (sub_pos.mpr hε) (mem_localBox_iff.mp hp).1

/-- Positivity of the second coordinate on `localBox x₀ y₀ ε` when $y_0 > 0$ and
$\varepsilon < 1$. -/
theorem localBox_pos_snd {x₀ y₀ ε : ℝ} (hy₀ : 0 < y₀) (hε : ε < 1) {p : ℝ × ℝ}
    (hp : p ∈ localBox x₀ y₀ ε) : 0 < p.2 :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr hε) hy₀) (mem_localBox_iff.mp hp).2.2.1

/-- The initial state $(x_0, y_0)$ belongs to `localBox x₀ y₀ ε` when $\varepsilon \ge 0$ and
$y_0 \ge 0$. -/
theorem init_mem_localBox {x₀ y₀ ε : ℝ} (hε : 0 ≤ ε) (hy₀ : 0 ≤ y₀) :
    (x₀, y₀) ∈ localBox x₀ y₀ ε :=
  mem_localBox_iff.mpr ⟨sub_le_self _ (mul_nonneg hε hy₀),
    le_add_of_nonneg_right (mul_nonneg hε hy₀), by nlinarith, by nlinarith⟩

/-- Volterra integral operator $\tilde x(t) = x_0 + I_{0^+}^{\alpha_1} (s \mapsto f(x(s), y(s)))(t)$
for the susceptible compartment. -/
noncomputable def caputoStepX (α₁ β γ x₀ : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  x₀ + riemannLiouvilleIntegral α₁ 0 (fun s ↦ sisField β γ (x s) (y s)) t

/-- Definitional unfolding of `caputoStepX`. -/
lemma caputoStepX_def (α₁ β γ x₀ : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    caputoStepX α₁ β γ x₀ x y t =
      x₀ + riemannLiouvilleIntegral α₁ 0 (fun s ↦ sisField β γ (x s) (y s)) t := rfl

/-- At $t = 0$, `caputoStepX` returns the initial value $x_0$. -/
@[simp] theorem caputoStepX_zero (α₁ β γ x₀ : ℝ) (x y : ℝ → ℝ) :
    caputoStepX α₁ β γ x₀ x y 0 = x₀ := by
  simp [caputoStepX_def]

/-- Volterra integral operator $\tilde y(t) = y_0 - I_{0^+}^{\alpha_2} (s \mapsto f(x(s), y(s)))(t)$
for the infected compartment. -/
noncomputable def caputoStepY (α₂ β γ y₀ : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  y₀ - riemannLiouvilleIntegral α₂ 0 (fun s ↦ sisField β γ (x s) (y s)) t

/-- Definitional unfolding of `caputoStepY`. -/
lemma caputoStepY_def (α₂ β γ y₀ : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    caputoStepY α₂ β γ y₀ x y t =
      y₀ - riemannLiouvilleIntegral α₂ 0 (fun s ↦ sisField β γ (x s) (y s)) t := rfl

/-- At $t = 0$, `caputoStepY` returns the initial value $y_0$. -/
@[simp] theorem caputoStepY_zero (α₂ β γ y₀ : ℝ) (x y : ℝ → ℝ) :
    caputoStepY α₂ β γ y₀ x y 0 = y₀ := by
  simp [caputoStepY_def]

/-- Volterra fractional integral solution predicate on $[0, T]$ for the Caputo SIS system:
$(S, I)$ are absolutely continuous on $[0, T]$, satisfy $S(0) = S_0, I(0) = I_0$, and solve the
Riemann–Liouville Volterra fixed-point equations on $[0, T]$. -/
def IsCaputoSISVolterraSolOn (α₁ α₂ β γ S₀ I₀ T : ℝ) (S I : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval S 0 T ∧
  AbsolutelyContinuousOnInterval I 0 T ∧
  S 0 = S₀ ∧ I 0 = I₀ ∧
  ∀ t ∈ Icc 0 T, S t = caputoStepX α₁ β γ S₀ S I t ∧ I t = caputoStepY α₂ β γ I₀ S I t

/-- Definitional unfolding of `IsCaputoSISVolterraSolOn`. -/
lemma isCaputoSISVolterraSolOn_def (α₁ α₂ β γ S₀ I₀ T : ℝ) (S I : ℝ → ℝ) :
    IsCaputoSISVolterraSolOn α₁ α₂ β γ S₀ I₀ T S I ↔
      AbsolutelyContinuousOnInterval S 0 T ∧
      AbsolutelyContinuousOnInterval I 0 T ∧
      S 0 = S₀ ∧ I 0 = I₀ ∧
      ∀ t ∈ Icc 0 T,
        S t = caputoStepX α₁ β γ S₀ S I t ∧ I t = caputoStepY α₂ β γ I₀ S I t :=
  Iff.rfl

/-- Global Volterra fractional integral solution predicate on $[0, \infty)$ for the Caputo SIS
system. -/
def IsCaputoSISVolterraSolIci (α₁ α₂ β γ S₀ I₀ : ℝ) (S I : ℝ → ℝ) : Prop :=
  (∀ T ≥ 0, AbsolutelyContinuousOnInterval S 0 T ∧ AbsolutelyContinuousOnInterval I 0 T) ∧
  S 0 = S₀ ∧ I 0 = I₀ ∧
  ∀ t ∈ Ici 0, S t = caputoStepX α₁ β γ S₀ S I t ∧ I t = caputoStepY α₂ β γ I₀ S I t

/-- Definitional unfolding of `IsCaputoSISVolterraSolIci`. -/
lemma isCaputoSISVolterraSolIci_def (α₁ α₂ β γ S₀ I₀ : ℝ) (S I : ℝ → ℝ) :
    IsCaputoSISVolterraSolIci α₁ α₂ β γ S₀ I₀ S I ↔
      (∀ T ≥ 0, AbsolutelyContinuousOnInterval S 0 T ∧ AbsolutelyContinuousOnInterval I 0 T) ∧
      S 0 = S₀ ∧ I 0 = I₀ ∧
      ∀ t ∈ Ici 0,
        S t = caputoStepX α₁ β γ S₀ S I t ∧ I t = caputoStepY α₂ β γ I₀ S I t :=
  Iff.rfl

/-- A pair $(S, I)$ is a global Volterra SIS solution on $[0, \infty)$ iff it is a Volterra SIS
solution on $[0, T]$ for every $T \ge 0$. -/
theorem isCaputoSISVolterraSolIci_iff_forall {α₁ α₂ β γ S₀ I₀ : ℝ} {S I : ℝ → ℝ} :
    IsCaputoSISVolterraSolIci α₁ α₂ β γ S₀ I₀ S I ↔
      ∀ T ≥ 0, IsCaputoSISVolterraSolOn α₁ α₂ β γ S₀ I₀ T S I := by
  constructor
  · rintro ⟨hac, hS0, hI0, heq⟩ T hT
    exact ⟨(hac T hT).1, (hac T hT).2, hS0, hI0, fun t ht ↦ heq t ht.1⟩
  · intro h
    obtain ⟨_, _, hS0, hI0, _⟩ := h 0 le_rfl
    refine ⟨fun T hT ↦ ⟨(h T hT).1, (h T hT).2.1⟩, hS0, hI0, fun t ht ↦ ?_⟩
    exact (h t ht).2.2.2.2 t ⟨ht, le_rfl⟩

/-- Fractional-or-classical derivative operator of order $\alpha$ anchored at $a$: equals
$u'(t)$ when $\alpha = 1$ and the left-sided Caputo fractional derivative ${}^C D_{a^+}^\alpha u(t)$
otherwise. -/
noncomputable def fracOrderDeriv (α a : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  if α = 1 then deriv u t else caputoDeriv α a u t

/-- Definitional unfolding of `fracOrderDeriv`. -/
lemma fracOrderDeriv_def (α a : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    fracOrderDeriv α a u t = if α = 1 then deriv u t else caputoDeriv α a u t := rfl

/-- At order $\alpha = 1$, `fracOrderDeriv` reduces to `deriv u t`. -/
@[simp] theorem fracOrderDeriv_one (a : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    fracOrderDeriv 1 a u t = deriv u t := by
  simp [fracOrderDeriv_def]

/-- For $\alpha \ne 1$, `fracOrderDeriv` reduces to `MeasureTheory.caputoDeriv`. -/
theorem fracOrderDeriv_of_ne_one {α : ℝ} (hα : α ≠ 1) (a : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    fracOrderDeriv α a u t = caputoDeriv α a u t := by
  simp [fracOrderDeriv_def, hα]

/-- Differential Caputo SIS solution predicate on $[0, T]$: $(S, I)$ are absolutely continuous on
$[0, T]$, satisfy $S(0) = S_0, I(0) = I_0$, satisfy the kernel integrability (or pointwise
differentiability at order $1$) guard on $(0, T)$, and solve the mixed-order Caputo SIS equations on
$(0, T)$. -/
def IsCaputoSISSolOn (α₁ α₂ β γ S₀ I₀ T : ℝ) (S I : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval S 0 T ∧
  AbsolutelyContinuousOnInterval I 0 T ∧
  S 0 = S₀ ∧ I 0 = I₀ ∧
  (∀ t ∈ Ioo 0 T,
    if α₁ = 1 then DifferentiableAt ℝ S t
    else RiemannLiouvilleIntegrable (1 - α₁) 0 (deriv S) t) ∧
  (∀ t ∈ Ioo 0 T,
    if α₂ = 1 then DifferentiableAt ℝ I t
    else RiemannLiouvilleIntegrable (1 - α₂) 0 (deriv I) t) ∧
  ∀ t ∈ Ioo 0 T,
    fracOrderDeriv α₁ 0 S t = sisField β γ (S t) (I t) ∧
    fracOrderDeriv α₂ 0 I t = -sisField β γ (S t) (I t)

/-- Definitional unfolding of `IsCaputoSISSolOn`. -/
lemma isCaputoSISSolOn_def (α₁ α₂ β γ S₀ I₀ T : ℝ) (S I : ℝ → ℝ) :
    IsCaputoSISSolOn α₁ α₂ β γ S₀ I₀ T S I ↔
      AbsolutelyContinuousOnInterval S 0 T ∧
      AbsolutelyContinuousOnInterval I 0 T ∧
      S 0 = S₀ ∧ I 0 = I₀ ∧
      (∀ t ∈ Ioo 0 T,
        if α₁ = 1 then DifferentiableAt ℝ S t
        else RiemannLiouvilleIntegrable (1 - α₁) 0 (deriv S) t) ∧
      (∀ t ∈ Ioo 0 T,
        if α₂ = 1 then DifferentiableAt ℝ I t
        else RiemannLiouvilleIntegrable (1 - α₂) 0 (deriv I) t) ∧
      ∀ t ∈ Ioo 0 T,
        fracOrderDeriv α₁ 0 S t = sisField β γ (S t) (I t) ∧
        fracOrderDeriv α₂ 0 I t = -sisField β γ (S t) (I t) :=
  Iff.rfl

/-- Global differential Caputo SIS solution predicate on $[0, \infty)$. -/
def IsCaputoSISSolIci (α₁ α₂ β γ S₀ I₀ : ℝ) (S I : ℝ → ℝ) : Prop :=
  (∀ T ≥ 0, AbsolutelyContinuousOnInterval S 0 T ∧ AbsolutelyContinuousOnInterval I 0 T) ∧
  S 0 = S₀ ∧ I 0 = I₀ ∧
  (∀ t ∈ Ioi 0,
    if α₁ = 1 then DifferentiableAt ℝ S t
    else RiemannLiouvilleIntegrable (1 - α₁) 0 (deriv S) t) ∧
  (∀ t ∈ Ioi 0,
    if α₂ = 1 then DifferentiableAt ℝ I t
    else RiemannLiouvilleIntegrable (1 - α₂) 0 (deriv I) t) ∧
  ∀ t ∈ Ioi 0,
    fracOrderDeriv α₁ 0 S t = sisField β γ (S t) (I t) ∧
    fracOrderDeriv α₂ 0 I t = -sisField β γ (S t) (I t)

/-- Definitional unfolding of `IsCaputoSISSolIci`. -/
lemma isCaputoSISSolIci_def (α₁ α₂ β γ S₀ I₀ : ℝ) (S I : ℝ → ℝ) :
    IsCaputoSISSolIci α₁ α₂ β γ S₀ I₀ S I ↔
      (∀ T ≥ 0, AbsolutelyContinuousOnInterval S 0 T ∧ AbsolutelyContinuousOnInterval I 0 T) ∧
      S 0 = S₀ ∧ I 0 = I₀ ∧
      (∀ t ∈ Ioi 0,
        if α₁ = 1 then DifferentiableAt ℝ S t
        else RiemannLiouvilleIntegrable (1 - α₁) 0 (deriv S) t) ∧
      (∀ t ∈ Ioi 0,
        if α₂ = 1 then DifferentiableAt ℝ I t
        else RiemannLiouvilleIntegrable (1 - α₂) 0 (deriv I) t) ∧
      ∀ t ∈ Ioi 0,
        fracOrderDeriv α₁ 0 S t = sisField β γ (S t) (I t) ∧
        fracOrderDeriv α₂ 0 I t = -sisField β γ (S t) (I t) :=
  Iff.rfl

/-- A pair $(S, I)$ is a global Caputo SIS solution on $[0, \infty)$ iff it is a Caputo SIS
solution on $[0, T]$ for every $T \ge 0$. -/
theorem isCaputoSISSolIci_iff_forall {α₁ α₂ β γ S₀ I₀ : ℝ} {S I : ℝ → ℝ} :
    IsCaputoSISSolIci α₁ α₂ β γ S₀ I₀ S I ↔
      ∀ T ≥ 0, IsCaputoSISSolOn α₁ α₂ β γ S₀ I₀ T S I := by
  constructor
  · rintro ⟨hac, hS0, hI0, hg₁, hg₂, heq⟩ T hT
    exact ⟨(hac T hT).1, (hac T hT).2, hS0, hI0,
      fun t ht ↦ hg₁ t ht.1, fun t ht ↦ hg₂ t ht.1, fun t ht ↦ heq t ht.1⟩
  · intro h
    obtain ⟨_, _, hS0, hI0, _⟩ := h 0 le_rfl
    refine ⟨fun T hT ↦ ⟨(h T hT).1, (h T hT).2.1⟩, hS0, hI0, ?_, ?_, ?_⟩
    · intro t ht
      exact (h (t + 1) (by linarith [mem_Ioi.mp ht])).2.2.2.2.1 t ⟨ht, lt_add_one t⟩
    · intro t ht
      exact (h (t + 1) (by linarith [mem_Ioi.mp ht])).2.2.2.2.2.1 t ⟨ht, lt_add_one t⟩
    · intro t ht
      exact (h (t + 1) (by linarith [mem_Ioi.mp ht])).2.2.2.2.2.2 t ⟨ht, lt_add_one t⟩

/-! ### 2. Caputo–Fabrizio SIS Model Definitions and Algebraic Identities -/

/-- Parameter $B_\alpha = \frac{1}{2}(\alpha + M(\alpha) + (1 - \alpha)(\beta - \gamma))$ in the
algebraic reduction of the Caputo–Fabrizio SIS model. -/
noncomputable def cfParamB (M : ℝ → ℝ) (α β γ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (α + M α + (1 - α) * (β - γ))

/-- Definitional unfolding of `cfParamB`. -/
lemma cfParamB_def (M : ℝ → ℝ) (α β γ : ℝ) :
    cfParamB M α β γ = (1 / 2 : ℝ) * (α + M α + (1 - α) * (β - γ)) := rfl

/-- Parameter $C_\alpha = M(\alpha)(\alpha - (1 - \alpha)\gamma)$ in the algebraic reduction of the
Caputo–Fabrizio SIS model. -/
def cfParamC (M : ℝ → ℝ) (α γ : ℝ) : ℝ :=
  M α * (α - (1 - α) * γ)

/-- Definitional unfolding of `cfParamC`. -/
lemma cfParamC_def (M : ℝ → ℝ) (α γ : ℝ) :
    cfParamC M α γ = M α * (α - (1 - α) * γ) := rfl

/-- Conserved quantity
$P_\alpha(S_0, I_0) = M(\alpha) S_0 + \alpha I_0 +
(1 - \alpha)(\beta - \gamma - \frac{\beta}{S_0 + I_0} I_0) I_0$. -/
noncomputable def cfInvariantP (M : ℝ → ℝ) (α β γ S₀ I₀ : ℝ) : ℝ :=
  M α * S₀ + α * I₀ + (1 - α) * (β - γ - β / (S₀ + I₀) * I₀) * I₀

/-- Definitional unfolding of `cfInvariantP`. -/
lemma cfInvariantP_def (M : ℝ → ℝ) (α β γ S₀ I₀ : ℝ) :
    cfInvariantP M α β γ S₀ I₀ =
      M α * S₀ + α * I₀ + (1 - α) * (β - γ - β / (S₀ + I₀) * I₀) * I₀ := rfl

/-- Discriminant polynomial
$(B_\alpha x - P_\alpha(S_0, I_0)/2)^2 - C_\alpha x^2 + M(\alpha) P_\alpha(S_0, I_0) x$
appearing inside the square root in $g_\alpha(x)$. -/
noncomputable def cfDiscPoly (M : ℝ → ℝ) (α β γ S₀ I₀ x : ℝ) : ℝ :=
  (cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2) ^ 2 -
    cfParamC M α γ * x ^ 2 + M α * cfInvariantP M α β γ S₀ I₀ * x

/-- Definitional unfolding of `cfDiscPoly`. -/
lemma cfDiscPoly_def (M : ℝ → ℝ) (α β γ S₀ I₀ x : ℝ) :
    cfDiscPoly M α β γ S₀ I₀ x =
      (cfParamB M α β γ * x - cfInvariantP M α β γ S₀ I₀ / 2) ^ 2 -
        cfParamC M α γ * x ^ 2 + M α * cfInvariantP M α β γ S₀ I₀ * x := rfl

/-- Sum-of-squares decomposition of `cfDiscPoly`. -/
theorem cfDiscPoly_eq_sum_sq (M : ℝ → ℝ) (α β γ S₀ I₀ x : ℝ) :
    cfDiscPoly M α β γ S₀ I₀ x =
      ((cfParamB M α β γ - M α) * x - cfInvariantP M α β γ S₀ I₀ / 2) ^ 2 +
        (1 - α) * β * M α * x ^ 2 := by
  unfold cfDiscPoly cfParamB cfParamC
  ring

/-- Nonnegativity of `cfDiscPoly` for $\alpha \le 1$, $\beta \ge 0$, and $M(\alpha) \ge 0$. -/
theorem cfDiscPoly_nonneg {M : ℝ → ℝ} {α β γ S₀ I₀ x : ℝ}
    (hα : α ≤ 1) (hβ : 0 ≤ β) (hM : 0 ≤ M α) :
    0 ≤ cfDiscPoly M α β γ S₀ I₀ x := by
  rw [cfDiscPoly_eq_sum_sq]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
  positivity

/-- Strict positivity of `cfDiscPoly` for all $x \in \mathbb{R}$ when $\alpha < 1$, $\beta > 0$,
$M(\alpha) > 0$, and $P_\alpha(S_0, I_0) \ne 0$. -/
theorem cfDiscPoly_pos {M : ℝ → ℝ} {α β γ S₀ I₀ x : ℝ}
    (hα : α < 1) (hβ : 0 < β) (hM : 0 < M α) (hP : cfInvariantP M α β γ S₀ I₀ ≠ 0) :
    0 < cfDiscPoly M α β γ S₀ I₀ x := by
  rw [cfDiscPoly_eq_sum_sq]
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [mul_zero, zero_sub, zero_pow two_ne_zero, add_zero, neg_sq]
    exact sq_pos_of_ne_zero (div_ne_zero hP two_ne_zero)
  · have hpos : 0 < (1 - α) * β * M α * x ^ 2 := by positivity
    linarith [sq_nonneg ((cfParamB M α β γ - M α) * x - cfInvariantP M α β γ S₀ I₀ / 2)]

/-- Explicit algebraic solution branch $g_\alpha(x)$ expressing $S(t) = g_\alpha(I(t))$ in the
Caputo–Fabrizio SIS reduction. -/
noncomputable def cfMapG (M : ℝ → ℝ) (α β γ S₀ I₀ x : ℝ) : ℝ :=
  (-cfParamB M α β γ * x + cfInvariantP M α β γ S₀ I₀ / 2 +
    Real.sqrt (cfDiscPoly M α β γ S₀ I₀ x)) / M α

/-- Definitional unfolding of `cfMapG`. -/
lemma cfMapG_def (M : ℝ → ℝ) (α β γ S₀ I₀ x : ℝ) :
    cfMapG M α β γ S₀ I₀ x =
      (-cfParamB M α β γ * x + cfInvariantP M α β γ S₀ I₀ / 2 +
        Real.sqrt (cfDiscPoly M α β γ S₀ I₀ x)) / M α := rfl

/-- Continuity of $x \mapsto g_\alpha(x)$ on $\mathbb{R}$. -/
theorem continuous_cfMapG (M : ℝ → ℝ) (α β γ S₀ I₀ : ℝ) :
    Continuous (cfMapG M α β γ S₀ I₀) := by
  unfold cfMapG cfDiscPoly
  refine ((continuous_const.mul continuous_id |>.add continuous_const).add
    (Real.continuous_sqrt.comp ?_)).div_const _
  exact (((continuous_const.mul continuous_id |>.sub continuous_const).pow 2).sub
    (continuous_const.mul (continuous_id.pow 2))).add (continuous_const.mul continuous_id)

/-- Endemic equilibrium value
$E_\alpha(S_0, I_0) = \frac{(\beta - \gamma) P_\alpha(S_0, I_0)}{\alpha(\beta - \gamma) +
M(\alpha)\gamma}$. -/
noncomputable def cfEndemicE (M : ℝ → ℝ) (α β γ S₀ I₀ : ℝ) : ℝ :=
  (β - γ) * cfInvariantP M α β γ S₀ I₀ / (α * (β - γ) + M α * γ)

/-- Definitional unfolding of `cfEndemicE`. -/
lemma cfEndemicE_def (M : ℝ → ℝ) (α β γ S₀ I₀ : ℝ) :
    cfEndemicE M α β γ S₀ I₀ =
      (β - γ) * cfInvariantP M α β γ S₀ I₀ / (α * (β - γ) + M α * γ) := rfl

/-- Asymptotic total population value
$N_\alpha(S_0, I_0) = \frac{\beta P_\alpha(S_0, I_0)}{\alpha(\beta - \gamma) + M(\alpha)\gamma}$
when $R > 1$. -/
noncomputable def cfAsymptoticN (M : ℝ → ℝ) (α β γ S₀ I₀ : ℝ) : ℝ :=
  β * cfInvariantP M α β γ S₀ I₀ / (α * (β - γ) + M α * γ)

/-- Definitional unfolding of `cfAsymptoticN`. -/
lemma cfAsymptoticN_def (M : ℝ → ℝ) (α β γ S₀ I₀ : ℝ) :
    cfAsymptoticN M α β γ S₀ I₀ =
      β * cfInvariantP M α β γ S₀ I₀ / (α * (β - γ) + M α * γ) := rfl

/-- Relation $N_\alpha(S_0, I_0) = \frac{\beta}{\beta - \gamma} E_\alpha(S_0, I_0)$ for
$\beta \ne \gamma$. -/
theorem cfAsymptoticN_eq_mul_cfEndemicE (M : ℝ → ℝ) (α β γ S₀ I₀ : ℝ) (hβγ : β ≠ γ) :
    cfAsymptoticN M α β γ S₀ I₀ = (β / (β - γ)) * cfEndemicE M α β γ S₀ I₀ := by
  have hsub : β - γ ≠ 0 := sub_ne_zero.mpr hβγ
  rw [cfAsymptoticN_def, cfEndemicE_def]
  field_simp [hsub]

/-- Basic reproduction number $R = \beta / \gamma$. -/
noncomputable def reproductionNumber (β γ : ℝ) : ℝ := β / γ

/-- Definitional unfolding of `reproductionNumber`. -/
lemma reproductionNumber_def (β γ : ℝ) : reproductionNumber β γ = β / γ := rfl

/-- For $\gamma > 0$, $R > 1$ holds iff $\gamma < \beta$. -/
theorem one_lt_reproductionNumber_iff {β γ : ℝ} (hγ : 0 < γ) :
    1 < reproductionNumber β γ ↔ γ < β := by
  rw [reproductionNumber_def, one_lt_div hγ]

/-- Infection flux $(\frac{\beta}{S + I} S - \gamma) I$ appearing in the Caputo–Fabrizio SIS
system. -/
noncomputable def cfFlux (β γ S I : ℝ) : ℝ :=
  (β / (S + I) * S - γ) * I

/-- Definitional unfolding of `cfFlux`. -/
lemma cfFlux_def (β γ S I : ℝ) :
    cfFlux β γ S I = (β / (S + I) * S - γ) * I := rfl

/-- The Caputo–Fabrizio flux `cfFlux β γ S I` is identically `-sisField β γ S I`. -/
theorem cfFlux_eq_neg_sisField (β γ S I : ℝ) :
    cfFlux β γ S I = -sisField β γ S I := by
  rw [cfFlux_def, sisField_def]
  ring

/-- When $S_0 + I_0 \ne 0$, the invariant $P_\alpha(S_0, I_0)$ equals
$M(\alpha) S_0 + \alpha I_0 + (1 - \alpha)\,\mathrm{cfFlux}(\beta, \gamma, S_0, I_0)$. -/
theorem cfInvariantP_eq_flux (M : ℝ → ℝ) (α β γ S₀ I₀ : ℝ) (hsum : S₀ + I₀ ≠ 0) :
    cfInvariantP M α β γ S₀ I₀ =
      M α * S₀ + α * I₀ + (1 - α) * cfFlux β γ S₀ I₀ := by
  rw [cfInvariantP_def, cfFlux_def]
  field_simp [hsum]
  ring

/-- Reduced one-dimensional vector field
$f_\alpha(x) = (\beta - \gamma - \frac{\beta x}{g_\alpha(x) + x}) x$ for the decoupled infected
population ODE. -/
noncomputable def cfReducedField (M : ℝ → ℝ) (α β γ S₀ I₀ x : ℝ) : ℝ :=
  (β - γ - β * x / (cfMapG M α β γ S₀ I₀ x + x)) * x

/-- Definitional unfolding of `cfReducedField`. -/
lemma cfReducedField_def (M : ℝ → ℝ) (α β γ S₀ I₀ x : ℝ) :
    cfReducedField M α β γ S₀ I₀ x =
      (β - γ - β * x / (cfMapG M α β γ S₀ I₀ x + x)) * x := rfl

/-- Whenever $g_\alpha(x) + x \ne 0$, the reduced field equals
$\mathrm{cfFlux}(\beta, \gamma, g_\alpha(x), x)$. -/
theorem cfReducedField_eq_cfFlux (M : ℝ → ℝ) (α β γ S₀ I₀ x : ℝ)
    (hsum : cfMapG M α β γ S₀ I₀ x + x ≠ 0) :
    cfReducedField M α β γ S₀ I₀ x = cfFlux β γ (cfMapG M α β γ S₀ I₀ x) x := by
  rw [cfReducedField_def, cfFlux_def]
  field_simp [hsum]
  ring

/-- Solution predicate on $[0, \infty)$ for the Caputo–Fabrizio SIS fractional system:
$(S, I)$ are locally absolutely continuous on $[0, \infty)$, satisfy $S(0) = S_0, I(0) = I_0$,
solve ${}^{\mathrm{CF}} D_0^\alpha S(t) = -\mathrm{cfFlux}(\beta, \gamma, S(t), I(t))$ on
$[0, \infty)$, and satisfy $I'(t) = \mathrm{cfFlux}(\beta, \gamma, S(t), I(t))$ on $(0, \infty)$. -/
def IsCaputoFabrizioSISSolIci (M : ℝ → ℝ) (α β γ S₀ I₀ : ℝ) (S I : ℝ → ℝ) : Prop :=
  (∀ T ≥ 0, AbsolutelyContinuousOnInterval S 0 T ∧ AbsolutelyContinuousOnInterval I 0 T) ∧
  S 0 = S₀ ∧ I 0 = I₀ ∧
  (∀ t ∈ Ici 0, caputoFabrizioDeriv M α 0 S t = -cfFlux β γ (S t) (I t)) ∧
  ∀ t ∈ Ioi 0, HasDerivAt I (cfFlux β γ (S t) (I t)) t

/-- Definitional unfolding of `IsCaputoFabrizioSISSolIci`. -/
lemma isCaputoFabrizioSISSolIci_def (M : ℝ → ℝ) (α β γ S₀ I₀ : ℝ) (S I : ℝ → ℝ) :
    IsCaputoFabrizioSISSolIci M α β γ S₀ I₀ S I ↔
      (∀ T ≥ 0, AbsolutelyContinuousOnInterval S 0 T ∧ AbsolutelyContinuousOnInterval I 0 T) ∧
      S 0 = S₀ ∧ I 0 = I₀ ∧
      (∀ t ∈ Ici 0, caputoFabrizioDeriv M α 0 S t = -cfFlux β γ (S t) (I t)) ∧
      ∀ t ∈ Ioi 0, HasDerivAt I (cfFlux β γ (S t) (I t)) t :=
  Iff.rfl

/-- Solution predicate on $[0, \infty)$ for the differentiated Caputo–Fabrizio ODE system. -/
def IsDifferentiatedCFSystemSolIci (M : ℝ → ℝ) (α β γ S₀ I₀ : ℝ) (S I : ℝ → ℝ) : Prop :=
  (∀ T ≥ 0, AbsolutelyContinuousOnInterval S 0 T ∧ AbsolutelyContinuousOnInterval I 0 T) ∧
  S 0 = S₀ ∧ I 0 = I₀ ∧
  ∀ t ∈ Ioi 0,
    DifferentiableAt ℝ S t ∧
    HasDerivAt I (cfFlux β γ (S t) (I t)) t ∧
    HasDerivAt (fun s ↦ cfFlux β γ (S s) (I s))
      (-((M α / (1 - α)) * deriv S t + (α / (1 - α)) * cfFlux β γ (S t) (I t))) t

/-- Definitional unfolding of `IsDifferentiatedCFSystemSolIci`. -/
lemma isDifferentiatedCFSystemSolIci_def (M : ℝ → ℝ) (α β γ S₀ I₀ : ℝ) (S I : ℝ → ℝ) :
    IsDifferentiatedCFSystemSolIci M α β γ S₀ I₀ S I ↔
      (∀ T ≥ 0, AbsolutelyContinuousOnInterval S 0 T ∧ AbsolutelyContinuousOnInterval I 0 T) ∧
      S 0 = S₀ ∧ I 0 = I₀ ∧
      ∀ t ∈ Ioi 0,
        DifferentiableAt ℝ S t ∧
        HasDerivAt I (cfFlux β γ (S t) (I t)) t ∧
        HasDerivAt (fun s ↦ cfFlux β γ (S s) (I s))
          (-((M α / (1 - α)) * deriv S t + (α / (1 - α)) * cfFlux β γ (S t) (I t))) t :=
  Iff.rfl

/-- Solution predicate on $[0, \infty)$ for the reduced one-dimensional Caputo–Fabrizio SIS ODE
$I'(t) = f_\alpha(I(t))$, $I(0) = I_0$. -/
def IsReducedCFSystemSolIci (M : ℝ → ℝ) (α β γ S₀ I₀ : ℝ) (I : ℝ → ℝ) : Prop :=
  (∀ T ≥ 0, AbsolutelyContinuousOnInterval I 0 T) ∧
  I 0 = I₀ ∧
  ∀ t ∈ Ioi 0, HasDerivAt I (cfReducedField M α β γ S₀ I₀ (I t)) t

/-- Definitional unfolding of `IsReducedCFSystemSolIci`. -/
lemma isReducedCFSystemSolIci_def (M : ℝ → ℝ) (α β γ S₀ I₀ : ℝ) (I : ℝ → ℝ) :
    IsReducedCFSystemSolIci M α β γ S₀ I₀ I ↔
      (∀ T ≥ 0, AbsolutelyContinuousOnInterval I 0 T) ∧
      I 0 = I₀ ∧
      ∀ t ∈ Ioi 0, HasDerivAt I (cfReducedField M α β γ S₀ I₀ (I t)) t :=
  Iff.rfl

end Papers.arxiv_2107_02877
