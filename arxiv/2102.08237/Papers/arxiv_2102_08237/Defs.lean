module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Alberto Fernández and Lucía Fernández, "Analytical solution to the radiotherapy fractionation
problem including dose bound constraints", arXiv:2102.08237 (v1),
https://arxiv.org/abs/2102.08237. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.Positivity

/-!
# Linear-Quadratic Radiotherapy Fractionation Definitions

This module defines the linear-quadratic (LQ) radiotherapy fractionation model parameters,
biological effect functions, survival probability, fraction-count thresholds, and closed-form
quadratic root and uniform-dose formulas.

## Main declarations

- `Papers.«arxiv-2102.08237».LQParams`, `Papers.«arxiv-2102.08237».LQParams.WellPosed`:
  radiosensitivity, sparing, and dose-bound parameters together with positivity conditions.
- `Papers.«arxiv-2102.08237».LQParams.φT`, `Papers.«arxiv-2102.08237».LQParams.φ0`,
  `Papers.«arxiv-2102.08237».LQParams.effectT`, `Papers.«arxiv-2102.08237».LQParams.effectOAR`,
  `Papers.«arxiv-2102.08237».LQParams.survivalProb`, `Papers.«arxiv-2102.08237».LQParams.ωδ`,
  `Papers.«arxiv-2102.08237».LQParams.λ0`, `Papers.«arxiv-2102.08237».LQParams.ρ0`,
  `Papers.«arxiv-2102.08237».LQParams.λT`, `Papers.«arxiv-2102.08237».LQParams.ρT`:
  per-fraction and cumulative biological effects, survival probability, and fraction-count bounds.
- `Papers.«arxiv-2102.08237».LQParams.quadRootOAR`,
  `Papers.«arxiv-2102.08237».LQParams.equalDoseOAR`,
  `Papers.«arxiv-2102.08237».LQParams.quadRootT`,
  `Papers.«arxiv-2102.08237».LQParams.equalDoseT`:
  canonical quadratic roots and uniform-dose formulas.

## Source correspondence

- `arXiv:2102.08237v1`, `RadioterapiaFdez3.tex`:
  equations `ec1`, `ET`, `EOAR`, `var0`, `lam0`, `rho0`, `Ew`, `E5`, `varT`, `lamT`, `rhoT`, `E700`.

## Formalization notes

None in the definitions.
-/

@[expose] public section

namespace Papers.arxiv_2102_08237

open scoped BigOperators
/-! ### Parameters and well-posedness -/

/-- Parameters of the linear-quadratic (LQ) radiotherapy fractionation model with dose fraction
bounds. -/
@[ext]
structure LQParams where
  /-- Linear tumor radiosensitivity parameter `\alpha_T`. -/
  αT : ℝ
  /-- Quadratic tumor radiosensitivity parameter `\beta_T`. -/
  βT : ℝ
  /-- Linear OAR radiosensitivity parameter `\alpha_0`. -/
  α0 : ℝ
  /-- Quadratic OAR radiosensitivity parameter `\beta_0`. -/
  β0 : ℝ
  /-- Sparing factor `\delta \in (0, 1]`. -/
  δ : ℝ
  /-- Minimum dose per fraction `d_{\min}`. -/
  dMin : ℝ
  /-- Maximum dose per fraction `d_{\max}`. -/
  dMax : ℝ

/-- Standing parameter positivity and ordering conditions for the LQ model, allowing
`0 \le d_{\min}` so boundary examples with `d_{\min} = 0` are also covered. -/
def LQParams.WellPosed (p : LQParams) : Prop :=
  0 < p.αT ∧ 0 < p.βT ∧ 0 < p.α0 ∧ 0 < p.β0 ∧ 0 < p.δ ∧ p.δ ≤ 1 ∧ 0 ≤ p.dMin ∧ p.dMin < p.dMax

namespace LQParams.WellPosed

section WellPosedAccessors

variable {p : LQParams}

/-- Linear tumor radiosensitivity `\alpha_T` is positive for well-posed parameters. -/
theorem αT_pos (hp : p.WellPosed) : 0 < p.αT := hp.1

/-- Quadratic tumor radiosensitivity `\beta_T` is positive for well-posed parameters. -/
theorem βT_pos (hp : p.WellPosed) : 0 < p.βT := hp.2.1

/-- Linear OAR radiosensitivity `\alpha_0` is positive for well-posed parameters. -/
theorem α0_pos (hp : p.WellPosed) : 0 < p.α0 := hp.2.2.1

/-- Quadratic OAR radiosensitivity `\beta_0` is positive for well-posed parameters. -/
theorem β0_pos (hp : p.WellPosed) : 0 < p.β0 := hp.2.2.2.1

/-- Sparing factor `\delta` is positive for well-posed parameters. -/
theorem δ_pos (hp : p.WellPosed) : 0 < p.δ := hp.2.2.2.2.1

/-- Sparing factor `\delta` is at most `1` for well-posed parameters. -/
theorem δ_le_one (hp : p.WellPosed) : p.δ ≤ 1 := hp.2.2.2.2.2.1

/-- Minimum dose `d_{\min}` is nonnegative for well-posed parameters. -/
theorem dMin_nonneg (hp : p.WellPosed) : 0 ≤ p.dMin := hp.2.2.2.2.2.2.1

/-- Minimum dose is strictly less than maximum dose for well-posed parameters. -/
theorem dMin_lt_dMax (hp : p.WellPosed) : p.dMin < p.dMax := hp.2.2.2.2.2.2.2

/-- Minimum dose is at most maximum dose for well-posed parameters. -/
theorem dMin_le_dMax (hp : p.WellPosed) : p.dMin ≤ p.dMax := hp.dMin_lt_dMax.le

/-- Maximum dose `d_{\max}` is strictly positive for well-posed parameters. -/
theorem dMax_pos (hp : p.WellPosed) : 0 < p.dMax := lt_of_le_of_lt hp.dMin_nonneg hp.dMin_lt_dMax

end WellPosedAccessors

end LQParams.WellPosed

namespace LQParams

theorem wellPosed_iff (p : LQParams) :
    p.WellPosed ↔
      0 < p.αT ∧ 0 < p.βT ∧ 0 < p.α0 ∧ 0 < p.β0 ∧ 0 < p.δ ∧ p.δ ≤ 1 ∧ 0 ≤ p.dMin ∧
        p.dMin < p.dMax :=
  Iff.rfl

/-! ### Core biological effect functions and thresholds -/

/-- Per-fraction biological effect on the tumor, `\varphi_T(r) = \alpha_T r + \beta_T r^2`. -/
def φT (p : LQParams) (r : ℝ) : ℝ :=
  p.αT * r + p.βT * r ^ 2

/-- Per-fraction biological effect on the OAR,
`\varphi_0(r) = \alpha_0 \delta r + \beta_0 \delta^2 r^2`. -/
def φ0 (p : LQParams) (r : ℝ) : ℝ :=
  p.α0 * p.δ * r + p.β0 * p.δ ^ 2 * r ^ 2

/-- Cumulative biological effect on the tumor for an `N`-fraction dose schedule. -/
def effectT (p : LQParams) {N : ℕ} (d : Fin N → ℝ) : ℝ :=
  p.αT * (∑ i, d i) + p.βT * (∑ i, (d i) ^ 2)

/-- Cumulative biological effect on the OAR for an `N`-fraction dose schedule. -/
def effectOAR (p : LQParams) {N : ℕ} (d : Fin N → ℝ) : ℝ :=
  p.α0 * p.δ * (∑ i, d i) + p.β0 * p.δ ^ 2 * (∑ i, (d i) ^ 2)

/-- Accumulated tumor cell survival probability `\exp(-E_T(N, d))`. -/
noncomputable def survivalProb (p : LQParams) {N : ℕ} (d : Fin N → ℝ) : ℝ :=
  Real.exp (-p.effectT d)

/-- Fractionation regime parameter
`\omega_\delta = \alpha_T / \beta_T - \alpha_0 / (\beta_0 \delta)`. -/
noncomputable def ωδ (p : LQParams) : ℝ :=
  p.αT / p.βT - p.α0 / (p.β0 * p.δ)

/-- Lower fraction-count threshold
`\lambda_0 = \max(1, \gamma_{\mathrm{OAR}} / \varphi_0(d_{\max}))`. -/
noncomputable def «λ0» (p : LQParams) (γOAR : ℝ) : ℝ :=
  max 1 (γOAR / p.φ0 p.dMax)

/-- Upper fraction-count threshold `\rho_0 = \gamma_{\mathrm{OAR}} / \varphi_0(d_{\min})`. -/
noncomputable def ρ0 (p : LQParams) (γOAR : ℝ) : ℝ :=
  γOAR / p.φ0 p.dMin

/-- Lower fraction-count threshold `\lambda_T = \max(1, \gamma_T / \varphi_T(d_{\max}))`. -/
noncomputable def «λT» (p : LQParams) (γT : ℝ) : ℝ :=
  max 1 (γT / p.φT p.dMax)

/-- Upper fraction-count threshold `\rho_T = \max(1, \gamma_T / \varphi_T(d_{\min}))`. -/
noncomputable def ρT (p : LQParams) (γT : ℝ) : ℝ :=
  max 1 (γT / p.φT p.dMin)

theorem φT_def (p : LQParams) (r : ℝ) : p.φT r = p.αT * r + p.βT * r ^ 2 := rfl

theorem φ0_def (p : LQParams) (r : ℝ) : p.φ0 r = p.α0 * p.δ * r + p.β0 * p.δ ^ 2 * r ^ 2 := rfl

theorem effectT_def (p : LQParams) {N : ℕ} (d : Fin N → ℝ) :
    p.effectT d = p.αT * (∑ i, d i) + p.βT * (∑ i, (d i) ^ 2) := rfl

theorem effectOAR_def (p : LQParams) {N : ℕ} (d : Fin N → ℝ) :
    p.effectOAR d = p.α0 * p.δ * (∑ i, d i) + p.β0 * p.δ ^ 2 * (∑ i, (d i) ^ 2) := rfl

theorem survivalProb_def (p : LQParams) {N : ℕ} (d : Fin N → ℝ) :
    p.survivalProb d = Real.exp (-p.effectT d) := rfl

theorem ωδ_def (p : LQParams) : p.ωδ = p.αT / p.βT - p.α0 / (p.β0 * p.δ) := rfl

theorem «λ0_def» (p : LQParams) (γOAR : ℝ) : p.«λ0» γOAR = max 1 (γOAR / p.φ0 p.dMax) := rfl

theorem ρ0_def (p : LQParams) (γOAR : ℝ) : p.ρ0 γOAR = γOAR / p.φ0 p.dMin := rfl

theorem «λT_def» (p : LQParams) (γT : ℝ) : p.«λT» γT = max 1 (γT / p.φT p.dMax) := rfl

theorem ρT_def (p : LQParams) (γT : ℝ) : p.ρT γT = max 1 (γT / p.φT p.dMin) := rfl

@[simp]
theorem φT_zero (p : LQParams) : p.φT 0 = 0 := by
  simp [φT_def]

@[simp]
theorem φ0_zero (p : LQParams) : p.φ0 0 = 0 := by
  simp [φ0_def]

/-- Cumulative tumor effect equals the sum of per-fraction tumor effects. -/
theorem effectT_eq_sum_φT (p : LQParams) {N : ℕ} (d : Fin N → ℝ) :
    p.effectT d = ∑ i, p.φT (d i) := by
  simp [effectT_def, φT_def, Finset.sum_add_distrib, Finset.mul_sum]

/-- Cumulative OAR effect equals the sum of per-fraction OAR effects. -/
theorem effectOAR_eq_sum_φ0 (p : LQParams) {N : ℕ} (d : Fin N → ℝ) :
    p.effectOAR d = ∑ i, p.φ0 (d i) := by
  simp [effectOAR_def, φ0_def, Finset.sum_add_distrib, Finset.mul_sum]

@[simp]
theorem effectT_const (p : LQParams) (N : ℕ) (r : ℝ) :
    p.effectT (fun _ : Fin N ↦ r) = N * p.φT r := by
  rw [effectT_eq_sum_φT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

@[simp]
theorem effectOAR_const (p : LQParams) (N : ℕ) (r : ℝ) :
    p.effectOAR (fun _ : Fin N ↦ r) = N * p.φ0 r := by
  rw [effectOAR_eq_sum_φ0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Cumulative tumor effect is invariant under permutation of dose fractions. -/
theorem effectT_comp_equiv (p : LQParams) {N : ℕ} (e : Fin N ≃ Fin N) (d : Fin N → ℝ) :
    p.effectT (d ∘ e) = p.effectT d := by
  simp only [effectT_eq_sum_φT, Function.comp_apply]
  exact Equiv.sum_comp e (fun i ↦ p.φT (d i))

/-- Cumulative OAR effect is invariant under permutation of dose fractions. -/
theorem effectOAR_comp_equiv (p : LQParams) {N : ℕ} (e : Fin N ≃ Fin N) (d : Fin N → ℝ) :
    p.effectOAR (d ∘ e) = p.effectOAR d := by
  simp only [effectOAR_eq_sum_φ0, Function.comp_apply]
  exact Equiv.sum_comp e (fun i ↦ p.φ0 (d i))

/-- Continuity of the per-fraction tumor effect function. -/
theorem continuous_φT (p : LQParams) : Continuous p.φT := by
  unfold φT
  fun_prop

/-- Continuity of the per-fraction OAR effect function. -/
theorem continuous_φ0 (p : LQParams) : Continuous p.φ0 := by
  unfold φ0
  fun_prop

/-- Continuity of the cumulative tumor effect function on `Fin N → ℝ`. -/
theorem continuous_effectT (p : LQParams) (N : ℕ) :
    Continuous (fun d : Fin N → ℝ ↦ p.effectT d) := by
  have h : (fun d : Fin N → ℝ ↦ p.effectT d) = fun d ↦ ∑ i, p.φT (d i) :=
    funext fun d ↦ p.effectT_eq_sum_φT d
  rw [h]
  have hφ := p.continuous_φT
  fun_prop

/-- Continuity of the cumulative OAR effect function on `Fin N → ℝ`. -/
theorem continuous_effectOAR (p : LQParams) (N : ℕ) :
    Continuous (fun d : Fin N → ℝ ↦ p.effectOAR d) := by
  have h : (fun d : Fin N → ℝ ↦ p.effectOAR d) = fun d ↦ ∑ i, p.φ0 (d i) :=
    funext fun d ↦ p.effectOAR_eq_sum_φ0 d
  rw [h]
  have hφ := p.continuous_φ0
  fun_prop

section EffectMonotonicity

variable {p : LQParams}

/-- Per-fraction tumor effect is positive for positive doses. -/
theorem φT_pos (hp : p.WellPosed) {r : ℝ} (hr : 0 < r) : 0 < p.φT r := by
  rw [φT_def]
  have hα := hp.αT_pos
  have hβ := hp.βT_pos
  positivity

/-- Per-fraction OAR effect is positive for positive doses. -/
theorem φ0_pos (hp : p.WellPosed) {r : ℝ} (hr : 0 < r) : 0 < p.φ0 r := by
  rw [φ0_def]
  have hα := hp.α0_pos
  have hβ := hp.β0_pos
  have hδ := hp.δ_pos
  positivity

/-- Per-fraction tumor effect is nonnegative for nonnegative doses. -/
theorem φT_nonneg (hp : p.WellPosed) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ p.φT r := by
  rw [φT_def]
  have hα := hp.αT_pos
  have hβ := hp.βT_pos
  positivity

/-- Per-fraction OAR effect is nonnegative for nonnegative doses. -/
theorem φ0_nonneg (hp : p.WellPosed) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ p.φ0 r := by
  rw [φ0_def]
  have hα := hp.α0_pos
  have hβ := hp.β0_pos
  have hδ := hp.δ_pos
  positivity

/-- Per-fraction tumor effect is strictly increasing on `[0, \infty)`. -/
theorem φT_strictMonoOn (hp : p.WellPosed) : StrictMonoOn p.φT (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [φT_def, φT_def]
  have hα := hp.αT_pos
  have hβ := hp.βT_pos
  have hsq : x ^ 2 < y ^ 2 := by nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]
  nlinarith

/-- Per-fraction OAR effect is strictly increasing on `[0, \infty)`. -/
theorem φ0_strictMonoOn (hp : p.WellPosed) : StrictMonoOn p.φ0 (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [φ0_def, φ0_def]
  have hαδ : 0 < p.α0 * p.δ := mul_pos hp.α0_pos hp.δ_pos
  have hβδ : 0 < p.β0 * p.δ ^ 2 := mul_pos hp.β0_pos (sq_pos_of_pos hp.δ_pos)
  have hsq : x ^ 2 < y ^ 2 := by nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]
  nlinarith

/-- Strict monotonicity equivalence for `\varphi_T` on nonnegative doses. -/
theorem φT_lt_φT (hp : p.WellPosed) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p.φT x < p.φT y ↔ x < y :=
  (φT_strictMonoOn hp).lt_iff_lt hx hy

/-- Strict monotonicity equivalence for `\varphi_0` on nonnegative doses. -/
theorem φ0_lt_φ0 (hp : p.WellPosed) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p.φ0 x < p.φ0 y ↔ x < y :=
  (φ0_strictMonoOn hp).lt_iff_lt hx hy

/-- Monotonicity equivalence for `\varphi_T` on nonnegative doses. -/
theorem φT_le_φT (hp : p.WellPosed) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p.φT x ≤ p.φT y ↔ x ≤ y :=
  (φT_strictMonoOn hp).le_iff_le hx hy

/-- Monotonicity equivalence for `\varphi_0` on nonnegative doses. -/
theorem φ0_le_φ0 (hp : p.WellPosed) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p.φ0 x ≤ p.φ0 y ↔ x ≤ y :=
  (φ0_strictMonoOn hp).le_iff_le hx hy

/-- Per-fraction tumor effect at `d_{\min}` is strictly smaller than at `d_{\max}`. -/
theorem φT_dMin_lt_φT_dMax (hp : p.WellPosed) : p.φT p.dMin < p.φT p.dMax :=
  φT_strictMonoOn hp hp.dMin_nonneg hp.dMax_pos.le hp.dMin_lt_dMax

/-- Per-fraction OAR effect at `d_{\min}` is strictly smaller than at `d_{\max}`. -/
theorem φ0_dMin_lt_φ0_dMax (hp : p.WellPosed) : p.φ0 p.dMin < p.φ0 p.dMax :=
  φ0_strictMonoOn hp hp.dMin_nonneg hp.dMax_pos.le hp.dMin_lt_dMax

/-- Per-fraction tumor effect at `d_{\max}` is positive. -/
theorem φT_dMax_pos (hp : p.WellPosed) : 0 < p.φT p.dMax := φT_pos hp hp.dMax_pos

/-- Per-fraction OAR effect at `d_{\max}` is positive. -/
theorem φ0_dMax_pos (hp : p.WellPosed) : 0 < p.φ0 p.dMax := φ0_pos hp hp.dMax_pos

/-- Per-fraction tumor effect at `d_{\min}` is positive when `d_{\min} > 0`. -/
theorem φT_dMin_pos (hp : p.WellPosed) (hdMin : 0 < p.dMin) : 0 < p.φT p.dMin := φT_pos hp hdMin

/-- Per-fraction OAR effect at `d_{\min}` is positive when `d_{\min} > 0`. -/
theorem φ0_dMin_pos (hp : p.WellPosed) (hdMin : 0 < p.dMin) : 0 < p.φ0 p.dMin := φ0_pos hp hdMin

theorem «one_le_λ0» (p : LQParams) (γOAR : ℝ) : 1 ≤ p.«λ0» γOAR := le_max_left _ _

theorem «div_le_λ0» (p : LQParams) (γOAR : ℝ) : γOAR / p.φ0 p.dMax ≤ p.«λ0» γOAR := le_max_right _ _

theorem «one_le_λT» (p : LQParams) (γT : ℝ) : 1 ≤ p.«λT» γT := le_max_left _ _

theorem «div_le_λT» (p : LQParams) (γT : ℝ) : γT / p.φT p.dMax ≤ p.«λT» γT := le_max_right _ _

theorem one_le_ρT (p : LQParams) (γT : ℝ) : 1 ≤ p.ρT γT := le_max_left _ _

theorem div_le_ρT (p : LQParams) (γT : ℝ) : γT / p.φT p.dMin ≤ p.ρT γT := le_max_right _ _

/-- When `d_{\min} > 0` and `\rho_0 \ge 1`, we have `\lambda_0 \le \rho_0`. -/
theorem «λ0_le_ρ0» (hp : p.WellPosed) (hdMin : 0 < p.dMin) {γOAR : ℝ} (hρ : 1 ≤ p.ρ0 γOAR) :
    p.«λ0» γOAR ≤ p.ρ0 γOAR := by
  rw [«λ0_def»]
  apply max_le hρ
  rw [ρ0_def] at hρ ⊢
  have hmin : 0 < p.φ0 p.dMin := φ0_dMin_pos hp hdMin
  have hlt : p.φ0 p.dMin < p.φ0 p.dMax := φ0_dMin_lt_φ0_dMax hp
  have hγ : 0 ≤ γOAR := by
    have := (le_div_iff₀ hmin).mp hρ
    linarith
  exact div_le_div_of_nonneg_left hγ hmin hlt.le

/-- When `d_{\min} > 0`, we always have `\lambda_T \le \rho_T`. -/
theorem «λT_le_ρT» (hp : p.WellPosed) (hdMin : 0 < p.dMin) (γT : ℝ) : p.«λT» γT ≤ p.ρT γT := by
  rw [«λT_def», ρT_def]
  have hmin : 0 < p.φT p.dMin := φT_dMin_pos hp hdMin
  have hlt : p.φT p.dMin < p.φT p.dMax := φT_dMin_lt_φT_dMax hp
  by_cases hγ : 0 ≤ γT
  · exact max_le_max_left 1 (div_le_div_of_nonneg_left hγ hmin hlt.le)
  · push Not at hγ
    have h1 : γT / p.φT p.dMax ≤ 1 := by
      have : γT / p.φT p.dMax ≤ 0 := div_nonpos_of_nonpos_of_nonneg hγ.le (φT_dMax_pos hp).le
      linarith
    exact max_le (le_max_left _ _) (h1.trans (le_max_left _ _))

end EffectMonotonicity

/-! ### Quadratic root formulas and uniform doses -/

/-- Positive root of `\varphi_0(r) = c` for `c \ge 0`. -/
noncomputable def quadRootOAR (p : LQParams) (c : ℝ) : ℝ :=
  (-p.α0 + Real.sqrt (p.α0 ^ 2 + 4 * p.β0 * c)) / (2 * p.β0 * p.δ)

/-- Uniform dose per fraction achieving OAR effect `\gamma_{\mathrm{OAR}}` over `N` fractions. -/
noncomputable def equalDoseOAR (p : LQParams) (γOAR : ℝ) (N : ℕ) : ℝ :=
  (-p.α0 * N + Real.sqrt ((p.α0 * N) ^ 2 + 4 * p.β0 * N * γOAR)) / (2 * p.β0 * p.δ * N)

/-- Positive root of `\varphi_T(r) = c` for `c \ge 0`. -/
noncomputable def quadRootT (p : LQParams) (c : ℝ) : ℝ :=
  (-p.αT + Real.sqrt (p.αT ^ 2 + 4 * p.βT * c)) / (2 * p.βT)

/-- Uniform dose per fraction achieving tumor effect `\gamma_T` over `N` fractions. -/
noncomputable def equalDoseT (p : LQParams) (γT : ℝ) (N : ℕ) : ℝ :=
  (-p.αT * N + Real.sqrt ((p.αT * N) ^ 2 + 4 * p.βT * N * γT)) / (2 * p.βT * N)

theorem quadRootOAR_def (p : LQParams) (c : ℝ) :
    p.quadRootOAR c = (-p.α0 + Real.sqrt (p.α0 ^ 2 + 4 * p.β0 * c)) / (2 * p.β0 * p.δ) := rfl

theorem equalDoseOAR_def (p : LQParams) (γOAR : ℝ) (N : ℕ) :
    p.equalDoseOAR γOAR N =
      (-p.α0 * N + Real.sqrt ((p.α0 * N) ^ 2 + 4 * p.β0 * N * γOAR)) / (2 * p.β0 * p.δ * N) := rfl

theorem quadRootT_def (p : LQParams) (c : ℝ) :
    p.quadRootT c = (-p.αT + Real.sqrt (p.αT ^ 2 + 4 * p.βT * c)) / (2 * p.βT) := rfl

theorem equalDoseT_def (p : LQParams) (γT : ℝ) (N : ℕ) :
    p.equalDoseT γT N =
      (-p.αT * N + Real.sqrt ((p.αT * N) ^ 2 + 4 * p.βT * N * γT)) / (2 * p.βT * N) := rfl

section QuadRoots

variable {p : LQParams}

/-- For `N \ne 0`, `equalDoseOAR` equals `quadRootOAR (\gamma_{\mathrm{OAR}} / N)`. -/
theorem equalDoseOAR_eq_quadRootOAR (γOAR : ℝ) {N : ℕ} (hN : N ≠ 0) :
    p.equalDoseOAR γOAR N = p.quadRootOAR (γOAR / N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [equalDoseOAR_def, quadRootOAR_def]
  have hrad :
      (p.α0 * N) ^ 2 + 4 * p.β0 * N * γOAR =
        (N : ℝ) ^ 2 * (p.α0 ^ 2 + 4 * p.β0 * (γOAR / N)) := by
    field_simp
  rw [hrad, Real.sqrt_mul (sq_nonneg (N : ℝ)), Real.sqrt_sq hNpos.le]
  have hnum : -p.α0 * N + N * Real.sqrt (p.α0 ^ 2 + 4 * p.β0 * (γOAR / N)) =
      N * (-p.α0 + Real.sqrt (p.α0 ^ 2 + 4 * p.β0 * (γOAR / N))) := by ring
  rw [hnum, show 2 * p.β0 * p.δ * N = N * (2 * p.β0 * p.δ) by ring, mul_div_mul_left _ _ hNne]

/-- For `N \ne 0`, `equalDoseT` equals `quadRootT (\gamma_T / N)`. -/
theorem equalDoseT_eq_quadRootT (γT : ℝ) {N : ℕ} (hN : N ≠ 0) :
    p.equalDoseT γT N = p.quadRootT (γT / N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [equalDoseT_def, quadRootT_def]
  have hrad :
      (p.αT * N) ^ 2 + 4 * p.βT * N * γT =
        (N : ℝ) ^ 2 * (p.αT ^ 2 + 4 * p.βT * (γT / N)) := by
    field_simp
  rw [hrad, Real.sqrt_mul (sq_nonneg (N : ℝ)), Real.sqrt_sq hNpos.le]
  have hnum : -p.αT * N + N * Real.sqrt (p.αT ^ 2 + 4 * p.βT * (γT / N)) =
      N * (-p.αT + Real.sqrt (p.αT ^ 2 + 4 * p.βT * (γT / N))) := by ring
  rw [hnum, show 2 * p.βT * N = N * (2 * p.βT) by ring, mul_div_mul_left _ _ hNne]

/-- `\varphi_0(\mathrm{quadRootOAR}(c)) = c` for `c \ge 0`. -/
theorem φ0_quadRootOAR (hp : p.WellPosed) {c : ℝ} (hc : 0 ≤ c) :
    p.φ0 (p.quadRootOAR c) = c := by
  have hβ : p.β0 ≠ 0 := hp.β0_pos.ne'
  have hδ : p.δ ≠ 0 := hp.δ_pos.ne'
  have hdisc : 0 ≤ p.α0 ^ 2 + 4 * p.β0 * c := by
    have := hp.β0_pos
    positivity
  rw [φ0_def, quadRootOAR_def]
  have hsq : Real.sqrt (p.α0 ^ 2 + 4 * p.β0 * c) ^ 2 = p.α0 ^ 2 + 4 * p.β0 * c :=
    Real.sq_sqrt hdisc
  field_simp
  linear_combination hsq

/-- `\varphi_T(\mathrm{quadRootT}(c)) = c` for `c \ge 0`. -/
theorem φT_quadRootT (hp : p.WellPosed) {c : ℝ} (hc : 0 ≤ c) :
    p.φT (p.quadRootT c) = c := by
  have hβ : p.βT ≠ 0 := hp.βT_pos.ne'
  have hdisc : 0 ≤ p.αT ^ 2 + 4 * p.βT * c := by
    have := hp.βT_pos
    positivity
  rw [φT_def, quadRootT_def]
  have hsq : Real.sqrt (p.αT ^ 2 + 4 * p.βT * c) ^ 2 = p.αT ^ 2 + 4 * p.βT * c :=
    Real.sq_sqrt hdisc
  field_simp
  linear_combination hsq

/-- `quadRootOAR c \ge 0` for `c \ge 0`. -/
theorem quadRootOAR_nonneg (hp : p.WellPosed) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ p.quadRootOAR c := by
  rw [quadRootOAR_def]
  have hden : 0 < 2 * p.β0 * p.δ := by
    have := hp.β0_pos
    have := hp.δ_pos
    positivity
  refine div_nonneg ?_ hden.le
  have hle : p.α0 ^ 2 ≤ p.α0 ^ 2 + 4 * p.β0 * c := by nlinarith [hp.β0_pos]
  have hsqrt : p.α0 ≤ Real.sqrt (p.α0 ^ 2 + 4 * p.β0 * c) :=
    Real.le_sqrt_of_sq_le hle
  linarith

/-- `quadRootOAR c > 0` for `c > 0`. -/
theorem quadRootOAR_pos (hp : p.WellPosed) {c : ℝ} (hc : 0 < c) :
    0 < p.quadRootOAR c := by
  rw [quadRootOAR_def]
  have hden : 0 < 2 * p.β0 * p.δ := by
    have := hp.β0_pos
    have := hp.δ_pos
    positivity
  refine div_pos ?_ hden
  have hlt : p.α0 ^ 2 < p.α0 ^ 2 + 4 * p.β0 * c := by nlinarith [hp.β0_pos]
  have hsqrt : p.α0 < Real.sqrt (p.α0 ^ 2 + 4 * p.β0 * c) :=
    Real.lt_sqrt_of_sq_lt hlt
  linarith

/-- `quadRootT c \ge 0` for `c \ge 0`. -/
theorem quadRootT_nonneg (hp : p.WellPosed) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ p.quadRootT c := by
  rw [quadRootT_def]
  have hden : 0 < 2 * p.βT := by linarith [hp.βT_pos]
  refine div_nonneg ?_ hden.le
  have hle : p.αT ^ 2 ≤ p.αT ^ 2 + 4 * p.βT * c := by nlinarith [hp.βT_pos]
  have hsqrt : p.αT ≤ Real.sqrt (p.αT ^ 2 + 4 * p.βT * c) :=
    Real.le_sqrt_of_sq_le hle
  linarith

/-- `quadRootT c > 0` for `c > 0`. -/
theorem quadRootT_pos (hp : p.WellPosed) {c : ℝ} (hc : 0 < c) :
    0 < p.quadRootT c := by
  rw [quadRootT_def]
  have hden : 0 < 2 * p.βT := by linarith [hp.βT_pos]
  refine div_pos ?_ hden
  have hlt : p.αT ^ 2 < p.αT ^ 2 + 4 * p.βT * c := by nlinarith [hp.βT_pos]
  have hsqrt : p.αT < Real.sqrt (p.αT ^ 2 + 4 * p.βT * c) :=
    Real.lt_sqrt_of_sq_lt hlt
  linarith

/-- Uniqueness of the nonnegative root of `\varphi_0(r) = c`. -/
theorem quadRootOAR_eq_of_φ0_eq (hp : p.WellPosed) {r c : ℝ} (hr : 0 ≤ r) (h : p.φ0 r = c) :
    r = p.quadRootOAR c := by
  have hc : 0 ≤ c := h ▸ φ0_nonneg hp hr
  exact (φ0_strictMonoOn hp).injOn hr (quadRootOAR_nonneg hp hc)
    (h.trans (φ0_quadRootOAR hp hc).symm)

/-- Uniqueness of the nonnegative root of `\varphi_T(r) = c`. -/
theorem quadRootT_eq_of_φT_eq (hp : p.WellPosed) {r c : ℝ} (hr : 0 ≤ r) (h : p.φT r = c) :
    r = p.quadRootT c := by
  have hc : 0 ≤ c := h ▸ φT_nonneg hp hr
  exact (φT_strictMonoOn hp).injOn hr (quadRootT_nonneg hp hc)
    (h.trans (φT_quadRootT hp hc).symm)

/-- `quadRootOAR` is strictly increasing on `[0, \infty)`. -/
theorem quadRootOAR_strictMonoOn (hp : p.WellPosed) :
    StrictMonoOn p.quadRootOAR (Set.Ici 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have h1 := quadRootOAR_nonneg hp (Set.mem_Ici.mp hc₁)
  have h2 := quadRootOAR_nonneg hp (Set.mem_Ici.mp hc₂)
  rw [← φ0_lt_φ0 hp h1 h2, φ0_quadRootOAR hp hc₁, φ0_quadRootOAR hp hc₂]
  exact hlt

/-- `quadRootT` is strictly increasing on `[0, \infty)`. -/
theorem quadRootT_strictMonoOn (hp : p.WellPosed) :
    StrictMonoOn p.quadRootT (Set.Ici 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have h1 := quadRootT_nonneg hp (Set.mem_Ici.mp hc₁)
  have h2 := quadRootT_nonneg hp (Set.mem_Ici.mp hc₂)
  rw [← φT_lt_φT hp h1 h2, φT_quadRootT hp hc₁, φT_quadRootT hp hc₂]
  exact hlt

theorem le_quadRootOAR_iff (hp : p.WellPosed) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    r ≤ p.quadRootOAR c ↔ p.φ0 r ≤ c := by
  rw [← φ0_le_φ0 hp hr (quadRootOAR_nonneg hp hc), φ0_quadRootOAR hp hc]

theorem quadRootOAR_le_iff (hp : p.WellPosed) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    p.quadRootOAR c ≤ r ↔ c ≤ p.φ0 r := by
  rw [← φ0_le_φ0 hp (quadRootOAR_nonneg hp hc) hr, φ0_quadRootOAR hp hc]

theorem lt_quadRootOAR_iff (hp : p.WellPosed) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    r < p.quadRootOAR c ↔ p.φ0 r < c := by
  rw [← φ0_lt_φ0 hp hr (quadRootOAR_nonneg hp hc), φ0_quadRootOAR hp hc]

theorem quadRootOAR_lt_iff (hp : p.WellPosed) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    p.quadRootOAR c < r ↔ c < p.φ0 r := by
  rw [← φ0_lt_φ0 hp (quadRootOAR_nonneg hp hc) hr, φ0_quadRootOAR hp hc]

theorem le_quadRootT_iff (hp : p.WellPosed) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    r ≤ p.quadRootT c ↔ p.φT r ≤ c := by
  rw [← φT_le_φT hp hr (quadRootT_nonneg hp hc), φT_quadRootT hp hc]

theorem quadRootT_le_iff (hp : p.WellPosed) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    p.quadRootT c ≤ r ↔ c ≤ p.φT r := by
  rw [← φT_le_φT hp (quadRootT_nonneg hp hc) hr, φT_quadRootT hp hc]

theorem lt_quadRootT_iff (hp : p.WellPosed) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    r < p.quadRootT c ↔ p.φT r < c := by
  rw [← φT_lt_φT hp hr (quadRootT_nonneg hp hc), φT_quadRootT hp hc]

theorem quadRootT_lt_iff (hp : p.WellPosed) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    p.quadRootT c < r ↔ c < p.φT r := by
  rw [← φT_lt_φT hp (quadRootT_nonneg hp hc) hr, φT_quadRootT hp hc]

/-- Evaluating `effectOAR` at the uniform `N`-fraction dose `equalDoseOAR` yields
`\gamma_{\mathrm{OAR}}`. -/
theorem effectOAR_const_equalDoseOAR (hp : p.WellPosed) {γOAR : ℝ} (hγ : 0 ≤ γOAR) {N : ℕ}
    (hN : N ≠ 0) :
    p.effectOAR (fun _ : Fin N ↦ p.equalDoseOAR γOAR N) = γOAR := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [effectOAR_const, equalDoseOAR_eq_quadRootOAR γOAR hN,
    φ0_quadRootOAR hp (div_nonneg hγ hNpos.le), mul_div_cancel₀ _ hNpos.ne']

/-- Evaluating `effectT` at the uniform `N`-fraction dose `equalDoseT` yields `\gamma_T`. -/
theorem effectT_const_equalDoseT (hp : p.WellPosed) {γT : ℝ} (hγ : 0 ≤ γT) {N : ℕ} (hN : N ≠ 0) :
    p.effectT (fun _ : Fin N ↦ p.equalDoseT γT N) = γT := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [effectT_const, equalDoseT_eq_quadRootT γT hN,
    φT_quadRootT hp (div_nonneg hγ hNpos.le), mul_div_cancel₀ _ hNpos.ne']

/-- The uniform OAR dose lies in `[d_{\min}, d_{\max}]` whenever
`N \varphi_0(d_{\min}) \le \gamma_{\mathrm{OAR}} \le N \varphi_0(d_{\max})`. -/
theorem equalDoseOAR_mem_Icc (hp : p.WellPosed) {γOAR : ℝ} {N : ℕ} (hN : 0 < N)
    (hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR) (hmax : γOAR ≤ (N : ℝ) * p.φ0 p.dMax) :
    p.equalDoseOAR γOAR N ∈ Set.Icc p.dMin p.dMax := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hγ : 0 ≤ γOAR := le_trans (mul_nonneg hNpos.le (φ0_nonneg hp hp.dMin_nonneg)) hmin
  have hdiv_nonneg : 0 ≤ γOAR / N := div_nonneg hγ hNpos.le
  rw [equalDoseOAR_eq_quadRootOAR γOAR hN.ne', Set.mem_Icc,
    le_quadRootOAR_iff hp hp.dMin_nonneg hdiv_nonneg,
    quadRootOAR_le_iff hp hp.dMax_pos.le hdiv_nonneg, le_div_iff₀ hNpos, div_le_iff₀ hNpos]
  exact ⟨by linarith, by linarith⟩

/-- The uniform tumor dose lies in `[d_{\min}, d_{\max}]` whenever
`N \varphi_T(d_{\min}) \le \gamma_T \le N \varphi_T(d_{\max})`. -/
theorem equalDoseT_mem_Icc (hp : p.WellPosed) {γT : ℝ} {N : ℕ} (hN : 0 < N)
    (hmin : (N : ℝ) * p.φT p.dMin ≤ γT) (hmax : γT ≤ (N : ℝ) * p.φT p.dMax) :
    p.equalDoseT γT N ∈ Set.Icc p.dMin p.dMax := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hγ : 0 ≤ γT := le_trans (mul_nonneg hNpos.le (φT_nonneg hp hp.dMin_nonneg)) hmin
  have hdiv_nonneg : 0 ≤ γT / N := div_nonneg hγ hNpos.le
  rw [equalDoseT_eq_quadRootT γT hN.ne', Set.mem_Icc,
    le_quadRootT_iff hp hp.dMin_nonneg hdiv_nonneg,
    quadRootT_le_iff hp hp.dMax_pos.le hdiv_nonneg, le_div_iff₀ hNpos, div_le_iff₀ hNpos]
  exact ⟨by linarith, by linarith⟩

end QuadRoots

end LQParams

end Papers.arxiv_2102_08237
