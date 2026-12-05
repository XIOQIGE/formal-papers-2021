module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Alberto Fernández and Lucía Fernández, "Analytical solution to the radiotherapy fractionation
problem including dose bound constraints", arXiv:2102.08237 (v1),
https://arxiv.org/abs/2102.08237. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2102_08237.TumorMax
public import Papers.arxiv_2102_08237.OARMin
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Parameter Sensitivity of Optimal Fraction Counts for `(P_1)` and `(P_2)`

This module establishes the comparative-statics and parameter-sensitivity properties of the optimal
number of fractions `\overline{N}` for the tumor-effect maximization problem `(P_1)` and the
organ-at-risk (OAR) effect minimization problem `(P_2)` with respect to the clinical tolerance and
target budgets (`\gamma_{\mathrm{OAR}}`, `\gamma_T`), radiosensitivity and sparing parameters
(`\alpha_T`, `\beta_T`, `\alpha_0`, `\beta_0`, `\delta`), and per-fraction dose bounds
(`d_{\min}`, `d_{\max}`).

## Main declarations

- `Papers.«arxiv-2102.08237».LQParams.solP1_N_mono_γOAR_of_ωδ_pos`,
  `Papers.«arxiv-2102.08237».LQParams.solP1_N_anti_OAR_dMin_of_ωδ_pos`,
  `Papers.«arxiv-2102.08237».LQParams.solP1_N_indep_tumor_dMax_of_ωδ_pos`:
  monotonicity in `\gamma_{\mathrm{OAR}}`, antitonicity in `(\alpha_0, \beta_0, \delta, d_{\min})`,
  and independence from `(\alpha_T, \beta_T, d_{\max})` for `(P_1)` when `\omega_\delta > 0`.
- `Papers.«arxiv-2102.08237».LQParams.λ0_eq_of_eq_OAR_dMax`,
  `Papers.«arxiv-2102.08237».LQParams.solP1_N_le_of_lt_γOAR_of_ωδ_neg`,
  `Papers.«arxiv-2102.08237».LQParams.solveP1_N_mono_γOAR_of_ωδ_neg`,
  `Papers.«arxiv-2102.08237».LQParams.solveP1_N_anti_OAR_of_ωδ_neg`,
  `Papers.«arxiv-2102.08237».LQParams.solP1_N_le_of_lt_OAR_of_ωδ_neg`,
  `Papers.«arxiv-2102.08237».LQParams.solP1_N_le_of_lt_dMax_of_ωδ_neg`,
  `Papers.«arxiv-2102.08237».LQParams.solveP1_N_anti_dMax_of_ωδ_neg`:
  candidate-pair invariance and monotonicity/antitonicity of `\overline{N}` in
  `\gamma_{\mathrm{OAR}}`, `(\alpha_0, \beta_0, \delta)`, and `d_{\max}` for `(P_1)` when
  `\omega_\delta < 0`.
- `Papers.«arxiv-2102.08237».LQParams.solP2_N_mono_γT_of_ωδ_neg`,
  `Papers.«arxiv-2102.08237».LQParams.solP2_N_anti_tumor_dMax_of_ωδ_neg`,
  `Papers.«arxiv-2102.08237».LQParams.solP2_N_indep_OAR_dMin_of_ωδ_neg`:
  monotonicity in `\gamma_T`, antitonicity in `(\alpha_T, \beta_T, d_{\max})`, and independence from
  `(\alpha_0, \beta_0, \delta, d_{\min})` for `(P_2)` when `\omega_\delta < 0`.
- `Papers.«arxiv-2102.08237».LQParams.ρT_eq_of_eq_tumor_dMin`,
  `Papers.«arxiv-2102.08237».LQParams.solP2_N_indep_dMax_of_ωδ_pos`,
  `Papers.«arxiv-2102.08237».LQParams.solP2_N_le_of_lt_γT_of_ωδ_pos`,
  `Papers.«arxiv-2102.08237».LQParams.solveP2_N_mono_γT_of_ωδ_pos`,
  `Papers.«arxiv-2102.08237».LQParams.solveP2_N_anti_tumor_of_ωδ_pos`,
  `Papers.«arxiv-2102.08237».LQParams.solP2_N_le_of_lt_tumor_of_ωδ_pos`,
  `Papers.«arxiv-2102.08237».LQParams.solP2_N_le_of_lt_dMin_of_ωδ_pos`,
  `Papers.«arxiv-2102.08237».LQParams.solveP2_N_anti_dMin_of_ωδ_pos`:
  candidate-pair invariance, non-boundary independence from `d_{\max}`, and
  monotonicity/antitonicity of `\overline{N}` in `\gamma_T`, `(\alpha_T, \beta_T)`, and `d_{\min}`
  for `(P_2)` when `\omega_\delta > 0`.

## Source correspondence

- `arXiv:2102.08237v1`, `RadioterapiaFdez3.tex`:
  Corollary `CO16` (parameter sensitivity of `\overline{N}` for problem `(P_1)`) and
  Corollary `CO18` (parameter sensitivity of `\overline{N}` for problem `(P_2)`).

## Formalization notes

- In Corollary `CO16`, when `\omega_\delta < 0` and `\lambda_0 \notin \mathbb{N}`, the candidate
  pair `\{\lfloor \lambda_0 \rfloor, \lceil \lambda_0 \rceil\}` is independent of `\alpha_T`,
  `\beta_T`, and `d_{\min}` (`λ0_eq_of_eq_OAR_dMax`), whereas the objective comparison selecting
  between `\lfloor \lambda_0 \rfloor` and `\lceil \lambda_0 \rceil` depends on `\alpha_T / \beta_T`
  and `d_{\min}` through `E_T`. Within `\omega_\delta < 0`, all stated monotonicity and antitonicity
  relations with respect to `\gamma_{\mathrm{OAR}}`, `\alpha_0`, `\beta_0`, `\delta`, and `d_{\max}`
  hold unconditionally.
- In Corollary `CO18`, the hypothesis `\rho_0 \ge 2` is a typographical carry-over from `CO16`
  (`\gamma_{\mathrm{OAR}}` is not a parameter of `(P_2)` and is omitted here). Moreover, when
  `\omega_\delta > 0` with `\rho_T \notin \mathbb{N}` and
  `\lceil \lambda_T \rceil < \lceil \rho_T \rceil`,
  the candidate pair `\{\lfloor \rho_T \rfloor, \lceil \rho_T \rceil\}` is independent of
  `\alpha_0`, `\beta_0`, `\delta`, and `d_{\max}` (`ρT_eq_of_eq_tumor_dMin`), whereas the OAR
  comparison between `\lfloor \rho_T \rfloor` and `\lceil \rho_T \rceil` depends on
  `\alpha_0 / (\beta_0 \delta)` (and shrinking `d_{\max}` into the boundary regime
  `\lceil \lambda_T \rceil = \lceil \rho_T \rceil` excludes `\lfloor \rho_T \rfloor`). Within the
  non-boundary regime `\lceil \lambda_T \rceil < \lceil \rho_T \rceil`, `\overline{N}` is strictly
  independent of `d_{\max}` (`solP2_N_indep_dMax_of_ωδ_pos`), and all stated monotonicity and
  antitonicity relations in `\gamma_T`, `\alpha_T`, `\beta_T`, and `d_{\min}` hold unconditionally
  within `\omega_\delta > 0`.
-/

@[expose] public section

namespace Papers.arxiv_2102_08237.LQParams

open scoped BigOperators

/-! ### Private comparative-statics helpers -/

section PrivateHelpers

private lemma φ0_le_of_OAR_le {p₁ p₂ : LQParams} (hp₁ : p₁.WellPosed)
    (hα0 : p₁.α0 ≤ p₂.α0) (hβ0 : p₁.β0 ≤ p₂.β0) (hδ : p₁.δ ≤ p₂.δ)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    p₁.φ0 r₁ ≤ p₂.φ0 r₂ := by
  have hr₂ : 0 ≤ r₂ := le_trans hr₁ hr
  have h1 : p₁.φ0 r₁ ≤ p₁.φ0 r₂ := (φ0_le_φ0 hp₁ hr₁ hr₂).mpr hr
  have h2 : p₁.φ0 r₂ ≤ p₂.φ0 r₂ := by
    rw [φ0_def, φ0_def]
    have hδ_nn : 0 ≤ p₁.δ := hp₁.δ_pos.le
    have hαδ : p₁.α0 * p₁.δ ≤ p₂.α0 * p₂.δ :=
      mul_le_mul hα0 hδ hδ_nn (le_trans hp₁.α0_pos.le hα0)
    have hδ2 : p₁.δ ^ 2 ≤ p₂.δ ^ 2 := by nlinarith
    have hβδ : p₁.β0 * p₁.δ ^ 2 ≤ p₂.β0 * p₂.δ ^ 2 :=
      mul_le_mul hβ0 hδ2 (sq_nonneg p₁.δ) (le_trans hp₁.β0_pos.le hβ0)
    exact add_le_add (mul_le_mul_of_nonneg_right hαδ hr₂)
      (mul_le_mul_of_nonneg_right hβδ (sq_nonneg r₂))
  exact le_trans h1 h2

private lemma φ0_lt_of_OAR_lt {p₁ p₂ : LQParams} (hp₁ : p₁.WellPosed)
    (hα0 : p₁.α0 ≤ p₂.α0) (hβ0 : p₁.β0 ≤ p₂.β0) (hδ : p₁.δ ≤ p₂.δ)
    (hlt : p₁.α0 < p₂.α0 ∨ p₁.β0 < p₂.β0 ∨ p₁.δ < p₂.δ)
    {r : ℝ} (hr : 0 < r) :
    p₁.φ0 r < p₂.φ0 r := by
  rw [φ0_def, φ0_def]
  have hα₁ := hp₁.α0_pos
  have hβ₁ := hp₁.β0_pos
  have hδ₁ := hp₁.δ_pos
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hα₂ : 0 < p₂.α0 := lt_of_lt_of_le hα₁ hα0
  have hβ₂ : 0 < p₂.β0 := lt_of_lt_of_le hβ₁ hβ0
  have hδ₂ : 0 < p₂.δ := lt_of_lt_of_le hδ₁ hδ
  have hδ_sq_le : p₁.δ ^ 2 ≤ p₂.δ ^ 2 := by nlinarith
  have hαδ_le : p₁.α0 * p₁.δ ≤ p₂.α0 * p₂.δ := mul_le_mul hα0 hδ hδ₁.le hα₂.le
  have hβδ_le : p₁.β0 * p₁.δ ^ 2 ≤ p₂.β0 * p₂.δ ^ 2 :=
    mul_le_mul hβ0 hδ_sq_le (sq_nonneg _) hβ₂.le
  rcases hlt with hα_lt | hβ_lt | hδ_lt
  · have h1 : p₁.α0 * p₁.δ < p₂.α0 * p₂.δ := mul_lt_mul_of_pos_right hα_lt hδ₁ |>
      fun h ↦ lt_of_lt_of_le h (mul_le_mul_of_nonneg_left hδ hα₂.le)
    nlinarith [mul_lt_mul_of_pos_right h1 hr, mul_le_mul_of_nonneg_right hβδ_le hr2.le]
  · have h2 : p₁.β0 * p₁.δ ^ 2 < p₂.β0 * p₂.δ ^ 2 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hβ_lt (sq_pos_of_pos hδ₁))
        (mul_le_mul_of_nonneg_left hδ_sq_le hβ₂.le)
    nlinarith [mul_le_mul_of_nonneg_right hαδ_le hr.le, mul_lt_mul_of_pos_right h2 hr2]
  · have h1 : p₁.α0 * p₁.δ < p₂.α0 * p₂.δ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hα0 hδ₁.le) (mul_lt_mul_of_pos_left hδ_lt hα₂)
    nlinarith [mul_lt_mul_of_pos_right h1 hr, mul_le_mul_of_nonneg_right hβδ_le hr2.le]

private lemma φT_le_of_tumor_le {p₁ p₂ : LQParams} (hp₁ : p₁.WellPosed)
    (hαT : p₁.αT ≤ p₂.αT) (hβT : p₁.βT ≤ p₂.βT)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    p₁.φT r₁ ≤ p₂.φT r₂ := by
  have hr₂ : 0 ≤ r₂ := le_trans hr₁ hr
  have h1 : p₁.φT r₁ ≤ p₁.φT r₂ := (φT_le_φT hp₁ hr₁ hr₂).mpr hr
  have h2 : p₁.φT r₂ ≤ p₂.φT r₂ := by
    rw [φT_def, φT_def]
    exact add_le_add (mul_le_mul_of_nonneg_right hαT hr₂)
      (mul_le_mul_of_nonneg_right hβT (sq_nonneg r₂))
  exact le_trans h1 h2

private lemma φT_lt_of_tumor_lt {p₁ p₂ : LQParams}
    (hαT : p₁.αT ≤ p₂.αT) (hβT : p₁.βT ≤ p₂.βT)
    (hlt : p₁.αT < p₂.αT ∨ p₁.βT < p₂.βT) {r : ℝ} (hr : 0 < r) :
    p₁.φT r < p₂.φT r := by
  rw [φT_def, φT_def]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  rcases hlt with hα_lt | hβ_lt
  · nlinarith [mul_lt_mul_of_pos_right hα_lt hr, mul_le_mul_of_nonneg_right hβT hr2.le]
  · nlinarith [mul_le_mul_of_nonneg_right hαT hr.le, mul_lt_mul_of_pos_right hβ_lt hr2]

private lemma φ0_eq_of_eq_OAR {p₁ p₂ : LQParams}
    (hα0 : p₁.α0 = p₂.α0) (hβ0 : p₁.β0 = p₂.β0) (hδ : p₁.δ = p₂.δ) (r : ℝ) :
    p₁.φ0 r = p₂.φ0 r := by
  rw [φ0_def, φ0_def, hα0, hβ0, hδ]

private lemma φT_eq_of_eq_tumor {p₁ p₂ : LQParams}
    (hαT : p₁.αT = p₂.αT) (hβT : p₁.βT = p₂.βT) (r : ℝ) :
    p₁.φT r = p₂.φT r := by
  rw [φT_def, φT_def, hαT, hβT]

private lemma effectOAR_eq_of_eq_OAR {p₁ p₂ : LQParams}
    (hα0 : p₁.α0 = p₂.α0) (hβ0 : p₁.β0 = p₂.β0) (hδ : p₁.δ = p₂.δ)
    {N : ℕ} (d : Fin N → ℝ) :
    p₁.effectOAR d = p₂.effectOAR d := by
  rw [effectOAR_def, effectOAR_def, hα0, hβ0, hδ]

private lemma effectT_eq_of_eq_tumor {p₁ p₂ : LQParams}
    (hαT : p₁.αT = p₂.αT) (hβT : p₁.βT = p₂.βT) {N : ℕ} (d : Fin N → ℝ) :
    p₁.effectT d = p₂.effectT d := by
  rw [effectT_def, effectT_def, hαT, hβT]

private lemma equalDoseT_eq_of_eq_tumor {p₁ p₂ : LQParams}
    (hαT : p₁.αT = p₂.αT) (hβT : p₁.βT = p₂.βT) (γT : ℝ) (N : ℕ) :
    p₁.equalDoseT γT N = p₂.equalDoseT γT N := by
  rw [equalDoseT_def, equalDoseT_def, hαT, hβT]

private lemma max_one_div_anti {γ a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    max 1 (γ / b) ≤ max 1 (γ / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rcases le_or_gt 0 γ with hγ | hγ
  · exact max_le_max_left 1 (div_le_div_of_nonneg_left hγ ha hab)
  · have h1 : γ / b ≤ 1 := le_trans (div_nonpos_of_nonpos_of_nonneg hγ.le hb.le) zero_le_one
    exact max_le (le_max_left _ _) (le_trans h1 (le_max_left _ _))

private lemma max_one_div_mono {γ₁ γ₂ a : ℝ} (ha : 0 < a) (hγ : γ₁ ≤ γ₂) :
    max 1 (γ₁ / a) ≤ max 1 (γ₂ / a) :=
  max_le_max_left 1 (div_le_div_of_nonneg_right hγ ha.le)

private lemma ceil_le_floor_add_one (r : ℝ) :
    ⌈r⌉₊ ≤ ⌊r⌋₊ + 1 := by
  have hlt : r < ((⌊r⌋₊ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one r
  exact Nat.ceil_le.mpr hlt.le

private lemma γOAR_pos_of_two_le_ρ0 {p : LQParams} (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γOAR : ℝ} (hρ : 2 ≤ p.ρ0 γOAR) :
    0 < γOAR := by
  have hφ : 0 < p.φ0 p.dMin := φ0_dMin_pos hp hdMin
  rw [ρ0_def, le_div_iff₀ hφ] at hρ
  linarith

private lemma «φ0_dMax_le_of_one_lt_λ0» {p : LQParams} (hp : p.WellPosed) {γOAR : ℝ}
    (h : 1 < p.«λ0» γOAR) :
    p.φ0 p.dMax ≤ γOAR := by
  by_contra hlt
  push Not at hlt
  rw [«λ0_def», max_eq_left ((div_lt_one (φ0_dMax_pos hp)).mpr hlt).le] at h
  exact lt_irrefl 1 h

private lemma «lt_mul_φ0_dMax_of_floor_λ0_le» {p : LQParams} (hp : p.WellPosed) {γOAR : ℝ} {m : ℕ}
    (hm : ⌊p.«λ0» γOAR⌋₊ ≤ m) :
    γOAR < ((m + 1 : ℕ) : ℝ) * p.φ0 p.dMax := by
  refine (div_lt_iff₀ (φ0_dMax_pos hp)).mp (lt_of_le_of_lt (p.«div_le_λ0» γOAR) ?_)
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Nat.add_le_add_right hm 1))
  rw [Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

private lemma not_exists_nat_of_mem_Ioo {r : ℝ} {m : ℕ} (hlo : (m : ℝ) < r)
    (hhi : r < ((m + 1 : ℕ) : ℝ)) :
    ¬ ∃ k : ℕ, r = k := by
  rintro ⟨k, rfl⟩
  have h1 : m < k := Nat.cast_lt.mp hlo
  have h2 : k < m + 1 := Nat.cast_lt.mp hhi
  omega

private lemma γT_pos_of_one_lt_ρT {p : LQParams} (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    {γT : ℝ} (h1 : 1 < p.ρT γT) :
    0 < γT := by
  rw [ρT_def] at h1
  have hdiv : 1 < γT / p.φT p.dMin := (lt_max_iff.mp h1).resolve_left (lt_irrefl 1)
  exact lt_trans (φT_dMin_pos hp hdMin) ((one_lt_div (φT_dMin_pos hp hdMin)).mp hdiv)

end PrivateHelpers

/-! ### Problem `(P_1)` in the hyperfractionated regime (`\omega_\delta > 0`) -/

section P1PosOmega

/-- In the hyperfractionated regime `\omega_\delta > 0` with `d_{\min} > 0` and `\rho_0 \ge 2`,
the optimal fraction count of `(P_1)` is nondecreasing with respect to `\gamma_{\mathrm{OAR}}`. -/
theorem solP1_N_mono_γOAR_of_ωδ_pos {p : LQParams} (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    (hω : 0 < p.ωδ) {γ₁ γ₂ : ℝ} (hρ₁ : 2 ≤ p.ρ0 γ₁) (hγ : γ₁ ≤ γ₂)
    {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℝ} {d₂ : Fin N₂ → ℝ}
    (hsol₁ : p.IsSolP1 γ₁ N₁ d₁) (hsol₂ : p.IsSolP1 γ₂ N₂ d₂) :
    N₁ ≤ N₂ := by
  have hρ_le : p.ρ0 γ₁ ≤ p.ρ0 γ₂ := by
    rw [ρ0_def, ρ0_def]
    exact div_le_div_of_nonneg_right hγ (φ0_dMin_pos hp hdMin).le
  rw [eq_floor_ρ0_of_isSolP1_of_ωδ_pos hp hdMin hρ₁ hω hsol₁,
    eq_floor_ρ0_of_isSolP1_of_ωδ_pos hp hdMin (le_trans hρ₁ hρ_le) hω hsol₂]
  exact Nat.floor_mono hρ_le

/-- In the hyperfractionated regime `\omega_\delta > 0` with `d_{\min} > 0` and `\rho_0 \ge 2`,
the optimal fraction count of `(P_1)` is nonincreasing with respect to `\alpha_0`, `\beta_0`,
`\delta`, and `d_{\min}`. -/
theorem solP1_N_anti_OAR_dMin_of_ωδ_pos {p₁ p₂ : LQParams}
    (hp₁ : p₁.WellPosed) (hp₂ : p₂.WellPosed) (hdMin₁ : 0 < p₁.dMin)
    (hω₁ : 0 < p₁.ωδ) (hω₂ : 0 < p₂.ωδ) {γOAR : ℝ} (hρ₂ : 2 ≤ p₂.ρ0 γOAR)
    (hα0 : p₁.α0 ≤ p₂.α0) (hβ0 : p₁.β0 ≤ p₂.β0) (hδ : p₁.δ ≤ p₂.δ)
    (hdMin : p₁.dMin ≤ p₂.dMin)
    {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℝ} {d₂ : Fin N₂ → ℝ}
    (hsol₁ : p₁.IsSolP1 γOAR N₁ d₁) (hsol₂ : p₂.IsSolP1 γOAR N₂ d₂) :
    N₂ ≤ N₁ := by
  have hdMin₂ : 0 < p₂.dMin := lt_of_lt_of_le hdMin₁ hdMin
  have hφ₁_pos : 0 < p₁.φ0 p₁.dMin := φ0_dMin_pos hp₁ hdMin₁
  have hφ₂_pos : 0 < p₂.φ0 p₂.dMin := φ0_dMin_pos hp₂ hdMin₂
  have hφ_le : p₁.φ0 p₁.dMin ≤ p₂.φ0 p₂.dMin :=
    φ0_le_of_OAR_le hp₁ hα0 hβ0 hδ hdMin₁.le hdMin
  have hγ_pos : 0 < γOAR := by
    have h := hρ₂
    rw [ρ0_def, le_div_iff₀ hφ₂_pos] at h
    linarith
  have hρ_le : p₂.ρ0 γOAR ≤ p₁.ρ0 γOAR := by
    rw [ρ0_def, ρ0_def]
    exact div_le_div_of_nonneg_left hγ_pos.le hφ₁_pos hφ_le
  rw [eq_floor_ρ0_of_isSolP1_of_ωδ_pos hp₂ hdMin₂ hρ₂ hω₂ hsol₂,
    eq_floor_ρ0_of_isSolP1_of_ωδ_pos hp₁ hdMin₁ (le_trans hρ₂ hρ_le) hω₁ hsol₁]
  exact Nat.floor_mono hρ_le

/-- In the hyperfractionated regime `\omega_\delta > 0` with `d_{\min} > 0` and `\rho_0 \ge 2`,
the optimal fraction count of `(P_1)` is independent of `\alpha_T`, `\beta_T`, and `d_{\max}`. -/
theorem solP1_N_indep_tumor_dMax_of_ωδ_pos {p₁ p₂ : LQParams}
    (hp₁ : p₁.WellPosed) (hp₂ : p₂.WellPosed) (hdMin₁ : 0 < p₁.dMin)
    (hω₁ : 0 < p₁.ωδ) (hω₂ : 0 < p₂.ωδ) {γOAR : ℝ} (hρ₁ : 2 ≤ p₁.ρ0 γOAR)
    (hα0 : p₁.α0 = p₂.α0) (hβ0 : p₁.β0 = p₂.β0) (hδ : p₁.δ = p₂.δ)
    (hdMin : p₁.dMin = p₂.dMin)
    {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℝ} {d₂ : Fin N₂ → ℝ}
    (hsol₁ : p₁.IsSolP1 γOAR N₁ d₁) (hsol₂ : p₂.IsSolP1 γOAR N₂ d₂) :
    N₁ = N₂ := by
  have hρ_eq : p₁.ρ0 γOAR = p₂.ρ0 γOAR := by
    rw [ρ0_def, ρ0_def, ← hdMin, φ0_eq_of_eq_OAR hα0 hβ0 hδ]
  have hdMin₂ : 0 < p₂.dMin := hdMin ▸ hdMin₁
  rw [eq_floor_ρ0_of_isSolP1_of_ωδ_pos hp₁ hdMin₁ hρ₁ hω₁ hsol₁,
    eq_floor_ρ0_of_isSolP1_of_ωδ_pos hp₂ hdMin₂ (hρ_eq ▸ hρ₁) hω₂ hsol₂, hρ_eq]

end P1PosOmega

/-! ### Candidate-pair thresholds and Problem `(P_2)` when `\omega_\delta < 0` -/

section ExactThresholdsAndP2NegOmega

/-- The lower fraction-count threshold `\lambda_0` of `(P_1)` depends only on `\alpha_0`,
`\beta_0`, `\delta`, `d_{\max}`, and `\gamma_{\mathrm{OAR}}`, and is independent of `\alpha_T`,
`\beta_T`, and `d_{\min}`. -/
theorem «λ0_eq_of_eq_OAR_dMax» {p₁ p₂ : LQParams}
    (hα0 : p₁.α0 = p₂.α0) (hβ0 : p₁.β0 = p₂.β0) (hδ : p₁.δ = p₂.δ)
    (hdMax : p₁.dMax = p₂.dMax) (γOAR : ℝ) :
    p₁.«λ0» γOAR = p₂.«λ0» γOAR := by
  rw [«λ0_def», «λ0_def», ← hdMax, φ0_eq_of_eq_OAR hα0 hβ0 hδ]

/-- The upper fraction-count threshold `\rho_T` of `(P_2)` depends only on `\alpha_T`, `\beta_T`,
`d_{\min}`, and `\gamma_T`, and is independent of `\alpha_0`, `\beta_0`, `\delta`, and
`d_{\max}`. -/
theorem ρT_eq_of_eq_tumor_dMin {p₁ p₂ : LQParams}
    (hαT : p₁.αT = p₂.αT) (hβT : p₁.βT = p₂.βT) (hdMin : p₁.dMin = p₂.dMin) (γT : ℝ) :
    p₁.ρT γT = p₂.ρT γT := by
  rw [ρT_def, ρT_def, ← hdMin, φT_eq_of_eq_tumor hαT hβT]

/-- In the hypofractionated regime `\omega_\delta < 0` with `d_{\min} > 0`, the optimal fraction
count of `(P_2)` is nondecreasing with respect to `\gamma_T`. -/
theorem solP2_N_mono_γT_of_ωδ_neg {p : LQParams} (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    (hω : p.ωδ < 0) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℝ} {d₂ : Fin N₂ → ℝ}
    (hsol₁ : p.IsSolP2 γ₁ N₁ d₁) (hsol₂ : p.IsSolP2 γ₂ N₂ d₂) :
    N₁ ≤ N₂ := by
  rw [«eq_ceil_λT_of_isSolP2_of_ωδ_neg» hp hdMin hω hsol₁,
    «eq_ceil_λT_of_isSolP2_of_ωδ_neg» hp hdMin hω hsol₂]
  apply Nat.ceil_mono
  rw [«λT_def», «λT_def»]
  exact max_one_div_mono (φT_dMax_pos hp) hγ

/-- In the hypofractionated regime `\omega_\delta < 0` with `d_{\min} > 0`, the optimal fraction
count of `(P_2)` is nonincreasing with respect to `\alpha_T`, `\beta_T`, and `d_{\max}`. -/
theorem solP2_N_anti_tumor_dMax_of_ωδ_neg {p₁ p₂ : LQParams}
    (hp₁ : p₁.WellPosed) (hp₂ : p₂.WellPosed) (hdMin₁ : 0 < p₁.dMin) (hdMin₂ : 0 < p₂.dMin)
    (hω₁ : p₁.ωδ < 0) (hω₂ : p₂.ωδ < 0)
    (hαT : p₁.αT ≤ p₂.αT) (hβT : p₁.βT ≤ p₂.βT) (hdMax : p₁.dMax ≤ p₂.dMax)
    {γT : ℝ} {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℝ} {d₂ : Fin N₂ → ℝ}
    (hsol₁ : p₁.IsSolP2 γT N₁ d₁) (hsol₂ : p₂.IsSolP2 γT N₂ d₂) :
    N₂ ≤ N₁ := by
  rw [«eq_ceil_λT_of_isSolP2_of_ωδ_neg» hp₂ hdMin₂ hω₂ hsol₂,
    «eq_ceil_λT_of_isSolP2_of_ωδ_neg» hp₁ hdMin₁ hω₁ hsol₁]
  apply Nat.ceil_mono
  rw [«λT_def», «λT_def»]
  exact max_one_div_anti (φT_dMax_pos hp₁)
    (φT_le_of_tumor_le hp₁ hαT hβT hp₁.dMax_pos.le hdMax)

/-- In the hypofractionated regime `\omega_\delta < 0` with `d_{\min} > 0`, the optimal fraction
count of `(P_2)` is independent of `\alpha_0`, `\beta_0`, `\delta`, and `d_{\min}`. -/
theorem solP2_N_indep_OAR_dMin_of_ωδ_neg {p₁ p₂ : LQParams}
    (hp₁ : p₁.WellPosed) (hp₂ : p₂.WellPosed) (hdMin₁ : 0 < p₁.dMin) (hdMin₂ : 0 < p₂.dMin)
    (hω₁ : p₁.ωδ < 0) (hω₂ : p₂.ωδ < 0)
    (hαT : p₁.αT = p₂.αT) (hβT : p₁.βT = p₂.βT) (hdMax : p₁.dMax = p₂.dMax)
    {γT : ℝ} {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℝ} {d₂ : Fin N₂ → ℝ}
    (hsol₁ : p₁.IsSolP2 γT N₁ d₁) (hsol₂ : p₂.IsSolP2 γT N₂ d₂) :
    N₁ = N₂ := by
  rw [«eq_ceil_λT_of_isSolP2_of_ωδ_neg» hp₁ hdMin₁ hω₁ hsol₁,
    «eq_ceil_λT_of_isSolP2_of_ωδ_neg» hp₂ hdMin₂ hω₂ hsol₂]
  congr 1
  rw [«λT_def», «λT_def», ← hdMax, φT_eq_of_eq_tumor hαT hβT]

end ExactThresholdsAndP2NegOmega

/-! ### Problem `(P_1)` in the hypofractionated regime (`\omega_\delta < 0`) -/

section P1NegOmega

/-- Strict fixed-`N` tumor-effect gain when a feasible schedule has strictly inactive OAR budget
below `N \varphi_0(d_{\max})` in the `\omega_\delta < 0` regime. -/
private lemma effectT_lt_hypoDoseOAR_of_effectOAR_lt {p : LQParams} (hp : p.WellPosed)
    {γOAR : ℝ} {N : ℕ} (hmin : (N : ℝ) * p.φ0 p.dMin ≤ γOAR)
    (hmax : γOAR < (N : ℝ) * p.φ0 p.dMax) (hω : p.ωδ < 0)
    {d : Fin N → ℝ} (hdOAR : p.effectOAR d < γOAR) (hdBox : p.IsBoxFeasible d) :
    p.effectT d < p.effectT (p.hypoDoseOAR γOAR N) := by
  have hsol : p.IsSolP1N γOAR (p.hypoDoseOAR γOAR N) :=
    (isSolP1N_iff_isSolP1NMinus hp hmax hω _).mpr (isSolP1NMinus_hypoDoseOAR hp hmin hmax.le)
  have hfeas : p.IsFeasibleP1N γOAR d := (p.isFeasibleP1N_iff γOAR d).mpr ⟨hdOAR.le, hdBox⟩
  have hle : p.effectT d ≤ p.effectT (p.hypoDoseOAR γOAR N) :=
    ((p.isSolP1N_iff γOAR _).mp hsol).2 d hfeas
  refine lt_of_le_of_ne hle fun heq ↦ hdOAR.ne ?_
  have hd_sol : p.IsSolP1N γOAR d := (p.isSolP1N_iff γOAR d).mpr ⟨hfeas, fun d' hd' ↦
    heq ▸ ((p.isSolP1N_iff γOAR _).mp hsol).2 d' hd'⟩
  exact effectOAR_eq_of_isSolP1N hp hmax hd_sol

/-- Master comparison lemma for optimal fraction counts of `(P_1)` when `\omega_\delta < 0` and a
parameter shift strictly breaks ties in favor of `\lceil \lambda_0 \rceil = m + 1`. -/
private lemma solP1_N_le_of_strict_tie_of_ωδ_neg {p₁ p₂ : LQParams}
    (hp₁ : p₁.WellPosed) (hp₂ : p₂.WellPosed) (hdMin₁ : 0 < p₁.dMin) (hdMin₂ : 0 < p₂.dMin)
    (hω₁ : p₁.ωδ < 0) (hω₂ : p₂.ωδ < 0) {γ₁ γ₂ : ℝ}
    (hρ₁ : 2 ≤ p₁.ρ0 γ₁) (hρ₂ : 2 ≤ p₂.ρ0 γ₂)
    (hlam : p₁.«λ0» γ₁ ≤ p₂.«λ0» γ₂) (hfl_ρ : ⌊p₁.ρ0 γ₁⌋₊ ≤ ⌊p₂.ρ0 γ₂⌋₊)
    (htie : ∀ m : ℕ, 1 ≤ m → ⌊p₁.«λ0» γ₁⌋₊ = m → ⌊p₂.«λ0» γ₂⌋₊ = m →
      p₁.φ0 p₁.dMax ≤ γ₁ → p₂.φ0 p₂.dMax ≤ γ₂ →
      ((m + 1 : ℕ) : ℝ) * p₁.φ0 p₁.dMin ≤ γ₁ → γ₁ < ((m + 1 : ℕ) : ℝ) * p₁.φ0 p₁.dMax →
      ((m + 1 : ℕ) : ℝ) * p₂.φ0 p₂.dMin ≤ γ₂ → γ₂ < ((m + 1 : ℕ) : ℝ) * p₂.φ0 p₂.dMax →
      (m : ℝ) * p₁.φT p₁.dMax ≤ p₁.effectT (p₁.hypoDoseOAR γ₁ (m + 1)) →
      (m : ℝ) * p₂.φT p₂.dMax < p₂.effectT (p₂.hypoDoseOAR γ₂ (m + 1)))
    {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℝ} {d₂ : Fin N₂ → ℝ}
    (hsol₁ : p₁.IsSolP1 γ₁ N₁ d₁) (hsol₂ : p₂.IsSolP1 γ₂ N₂ d₂) :
    N₁ ≤ N₂ := by
  have hmem₁ := «mem_floor_or_ceil_λ0_of_isSolP1_of_ωδ_neg» hp₁ hdMin₁ hρ₁ hω₁ hsol₁
  have hmem₂ := «mem_floor_or_ceil_λ0_of_isSolP1_of_ωδ_neg» hp₂ hdMin₂ hρ₂ hω₂ hsol₂
  set m₁ : ℕ := ⌊p₁.«λ0» γ₁⌋₊
  set m₂ : ℕ := ⌊p₂.«λ0» γ₂⌋₊
  have hm_le : m₁ ≤ m₂ := Nat.floor_mono hlam
  have hN₁_hi : N₁ ≤ m₁ + 1 := by
    rcases hmem₁ with rfl | rfl
    · exact Nat.le_succ m₁
    · exact ceil_le_floor_add_one _
  have hN₂_lo : m₂ ≤ N₂ := by
    rcases hmem₂ with rfl | rfl
    · exact le_rfl
    · exact Nat.cast_le.mp ((Nat.floor_le (le_trans zero_le_one (p₂.«one_le_λ0» γ₂))).trans
        (Nat.le_ceil _))
  rcases lt_or_eq_of_le hm_le with hlt_m | heq_m
  · omega
  · rcases le_or_gt N₁ m₁ with hle₁ | hgt₁
    · omega
    · have hN₁_eq : N₁ = m₁ + 1 := by omega
      have hceil₁ : ⌈p₁.«λ0» γ₁⌉₊ = m₁ + 1 := by
        rcases hmem₁ with h | h <;> omega
      have hm₁_pos : 1 ≤ m₁ := Nat.le_floor (by exact_mod_cast p₁.«one_le_λ0» γ₁)
      have hlam₁_gt : (m₁ : ℝ) < p₁.«λ0» γ₁ := by
        by_contra hle; push Not at hle
        have : ⌈p₁.«λ0» γ₁⌉₊ ≤ m₁ := Nat.ceil_le.mpr hle
        omega
      have h1_lt₁ : 1 < p₁.«λ0» γ₁ := lt_of_le_of_lt (by exact_mod_cast hm₁_pos) hlam₁_gt
      have hγ₁_ge : p₁.φ0 p₁.dMax ≤ γ₁ := «φ0_dMax_le_of_one_lt_λ0» hp₁ h1_lt₁
      have hγ₂_ge : p₂.φ0 p₂.dMax ≤ γ₂ :=
        «φ0_dMax_le_of_one_lt_λ0» hp₂ (lt_of_lt_of_le h1_lt₁ hlam)
      have hceil₂ : ⌈p₂.«λ0» γ₂⌉₊ = m₁ + 1 := by
        have hlo : m₁ < ⌈p₂.«λ0» γ₂⌉₊ :=
          Nat.cast_lt.mp (lt_of_lt_of_le (lt_of_lt_of_le hlam₁_gt hlam) (Nat.le_ceil _))
        have hhi : ⌈p₂.«λ0» γ₂⌉₊ ≤ m₂ + 1 := ceil_le_floor_add_one _
        omega
      have hN₁_le_ρ₁ : ((m₁ + 1 : ℕ) : ℝ) ≤ p₁.ρ0 γ₁ :=
        hN₁_eq ▸ le_ρ0_of_isFeasibleP1 hp₁ hdMin₁ ((p₁.isSolP1_iff γ₁ N₁ d₁).mp hsol₁).1
      have hfl_lt₁ : m₁ < ⌊p₁.ρ0 γ₁⌋₊ := Nat.lt_of_succ_le (Nat.le_floor hN₁_le_ρ₁)
      have hfl_lt₂ : m₂ < ⌊p₂.ρ0 γ₂⌋₊ := by omega
      have hmin₁ : ((m₁ + 1 : ℕ) : ℝ) * p₁.φ0 p₁.dMin ≤ γ₁ :=
        (le_div_iff₀ (φ0_dMin_pos hp₁ hdMin₁)).mp (p₁.ρ0_def γ₁ ▸ hN₁_le_ρ₁)
      have hmin₂ : ((m₁ + 1 : ℕ) : ℝ) * p₂.φ0 p₂.dMin ≤ γ₂ := by
        have hle : ((m₁ + 1 : ℕ) : ℝ) ≤ p₂.ρ0 γ₂ :=
          le_trans (Nat.cast_le.mpr (by omega : m₁ + 1 ≤ ⌊p₂.ρ0 γ₂⌋₊)) (Nat.floor_le (by linarith))
        rwa [ρ0_def, le_div_iff₀ (φ0_dMin_pos hp₂ hdMin₂)] at hle
      have hmax₁ : γ₁ < ((m₁ + 1 : ℕ) : ℝ) * p₁.φ0 p₁.dMax :=
        «lt_mul_φ0_dMax_of_floor_λ0_le» hp₁ le_rfl
      have hmax₂ : γ₂ < ((m₁ + 1 : ℕ) : ℝ) * p₂.φ0 p₂.dMax :=
        «lt_mul_φ0_dMax_of_floor_λ0_le» hp₂ heq_m.symm.le
      have hcmp₁ : (m₁ : ℝ) * p₁.φT p₁.dMax ≤ p₁.effectT (p₁.hypoDoseOAR γ₁ (m₁ + 1)) := by
        have hex : ∃ d : Fin ⌈p₁.«λ0» γ₁⌉₊ → ℝ, p₁.IsSolP1 γ₁ ⌈p₁.«λ0» γ₁⌉₊ d := by
          rw [hceil₁, ← hN₁_eq]; exact ⟨d₁, hsol₁⟩
        have h := («isSolP1_iff_ceil_λ0_of_ωδ_neg» hp₁ hdMin₁ hρ₁ hfl_lt₁ hω₁ hγ₁_ge).mp hex
        rwa [hceil₁] at h
      have hcmp₂ := htie m₁ hm₁_pos rfl heq_m.symm hγ₁_ge hγ₂_ge hmin₁ hmax₁ hmin₂ hmax₂ hcmp₁
      have hnot_fl₂ : ¬ ∃ d : Fin m₂ → ℝ, p₂.IsSolP1 γ₂ m₂ d := fun hex ↦ by
        have h := («isSolP1_iff_floor_λ0_of_ωδ_neg» hp₂ hdMin₂ hρ₂ hfl_lt₂ hω₂ hγ₂_ge).mp hex
        change p₂.effectT (p₂.hypoDoseOAR γ₂ ⌈p₂.«λ0» γ₂⌉₊) ≤ (m₂ : ℝ) * p₂.φT p₂.dMax at h
        rw [hceil₂, ← heq_m] at h; linarith
      rcases hmem₂ with rfl | hN₂_cl
      · exact False.elim (hnot_fl₂ ⟨d₂, hsol₂⟩)
      · omega

/-- In the hypofractionated regime `\omega_\delta < 0` with `d_{\min} > 0` and `\rho_0 \ge 2`,
strictly increasing `\gamma_{\mathrm{OAR}}` guarantees `N_1 \le N_2` across all optimal schedules
`(N_1, d_1)` at `\gamma_1` and `(N_2, d_2)` at `\gamma_2`. -/
theorem solP1_N_le_of_lt_γOAR_of_ωδ_neg {p : LQParams} (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    (hω : p.ωδ < 0) {γ₁ γ₂ : ℝ} (hρ₁ : 2 ≤ p.ρ0 γ₁) (hγ : γ₁ < γ₂)
    {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℝ} {d₂ : Fin N₂ → ℝ}
    (hsol₁ : p.IsSolP1 γ₁ N₁ d₁) (hsol₂ : p.IsSolP1 γ₂ N₂ d₂) :
    N₁ ≤ N₂ := by
  have hρ_le : p.ρ0 γ₁ ≤ p.ρ0 γ₂ := by
    rw [ρ0_def, ρ0_def]
    exact div_le_div_of_nonneg_right hγ.le (φ0_dMin_pos hp hdMin).le
  have hlam : p.«λ0» γ₁ ≤ p.«λ0» γ₂ := by
    rw [«λ0_def», «λ0_def»]
    exact max_one_div_mono (φ0_dMax_pos hp) hγ.le
  refine solP1_N_le_of_strict_tie_of_ωδ_neg hp hp hdMin hdMin hω hω hρ₁
    (le_trans hρ₁ hρ_le) hlam (Nat.floor_mono hρ_le) ?_ hsol₁ hsol₂
  intro m _ _ _ _ _ hmin₁ hmax₁ hmin₂ hmax₂ hcmp₁
  have hlt : p.effectT (p.hypoDoseOAR γ₁ (m + 1)) < p.effectT (p.hypoDoseOAR γ₂ (m + 1)) :=
    effectT_lt_hypoDoseOAR_of_effectOAR_lt hp hmin₂ hmax₂ hω
      (by rw [effectOAR_hypoDoseOAR hp hmin₁ hmax₁.le]; exact hγ)
      (isBoxFeasible_hypoDoseOAR hp hmin₁ hmax₁.le)
  exact lt_of_le_of_lt hcmp₁ hlt

/-- In the hypofractionated regime `\omega_\delta < 0` with `d_{\min} > 0` and `\rho_0 \ge 2`,
the fraction count returned by `solveP1` is nondecreasing in `\gamma_{\mathrm{OAR}}`. -/
theorem solveP1_N_mono_γOAR_of_ωδ_neg {p : LQParams} (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    (hω : p.ωδ < 0) {γ₁ γ₂ : ℝ} (hρ₁ : 2 ≤ p.ρ0 γ₁) (hγ : γ₁ ≤ γ₂) :
    (p.solveP1 γ₁).1 ≤ (p.solveP1 γ₂).1 := by
  rcases eq_or_lt_of_le hγ with rfl | hlt
  · exact le_rfl
  · have hρ₂ : 2 ≤ p.ρ0 γ₂ := by
      refine le_trans hρ₁ ?_
      rw [ρ0_def, ρ0_def]
      exact div_le_div_of_nonneg_right hlt.le (φ0_dMin_pos hp hdMin).le
    exact solP1_N_le_of_lt_γOAR_of_ωδ_neg hp hdMin hω hρ₁ hlt
      (isSolP1_solveP1 hp hdMin (by linarith)) (isSolP1_solveP1 hp hdMin (by linarith))

/-- In the hypofractionated regime `\omega_\delta < 0` with `d_{\min} > 0` and `\rho_0 \ge 2`,
any nondecreasing shift in `(\alpha_0, \beta_0, \delta)` that is strict in at least one OAR
parameter guarantees `N_2 \le N_1` across all optimal schedules of `(P_1)`. -/
theorem solP1_N_le_of_lt_OAR_of_ωδ_neg {p₁ p₂ : LQParams}
    (hp₁ : p₁.WellPosed) (hp₂ : p₂.WellPosed)
    (hαT : p₁.αT = p₂.αT) (hβT : p₁.βT = p₂.βT)
    (hdMin_eq : p₁.dMin = p₂.dMin) (hdMax_eq : p₁.dMax = p₂.dMax)
    (hdMin₁ : 0 < p₁.dMin) (hω₁ : p₁.ωδ < 0) (hω₂ : p₂.ωδ < 0)
    {γOAR : ℝ} (hρ₂ : 2 ≤ p₂.ρ0 γOAR)
    (hα0 : p₁.α0 ≤ p₂.α0) (hβ0 : p₁.β0 ≤ p₂.β0) (hδ : p₁.δ ≤ p₂.δ)
    (hlt : p₁.α0 < p₂.α0 ∨ p₁.β0 < p₂.β0 ∨ p₁.δ < p₂.δ)
    {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℝ} {d₂ : Fin N₂ → ℝ}
    (hsol₁ : p₁.IsSolP1 γOAR N₁ d₁) (hsol₂ : p₂.IsSolP1 γOAR N₂ d₂) :
    N₂ ≤ N₁ := by
  have hdMin₂ : 0 < p₂.dMin := hdMin_eq ▸ hdMin₁
  have hγ_pos : 0 < γOAR := γOAR_pos_of_two_le_ρ0 hp₂ hdMin₂ hρ₂
  have hρ_le : p₂.ρ0 γOAR ≤ p₁.ρ0 γOAR := by
    rw [ρ0_def, ρ0_def]
    exact div_le_div_of_nonneg_left hγ_pos.le (φ0_dMin_pos hp₁ hdMin₁)
      (φ0_le_of_OAR_le hp₁ hα0 hβ0 hδ hdMin₁.le hdMin_eq.le)
  have hlam : p₂.«λ0» γOAR ≤ p₁.«λ0» γOAR := by
    rw [«λ0_def», «λ0_def»]
    exact max_one_div_anti (φ0_dMax_pos hp₁)
      (φ0_le_of_OAR_le hp₁ hα0 hβ0 hδ hp₁.dMax_pos.le hdMax_eq.le)
  refine solP1_N_le_of_strict_tie_of_ωδ_neg hp₂ hp₁ hdMin₂ hdMin₁ hω₂ hω₁ hρ₂
    (le_trans hρ₂ hρ_le) hlam (Nat.floor_mono hρ_le) ?_ hsol₂ hsol₁
  intro m _ _ _ _ _ hmin₂ hmax₂ hmin₁ hmax₁ hcmp₂
  set d2 : Fin (m + 1) → ℝ := p₂.hypoDoseOAR γOAR (m + 1)
  have hd2_box₂ : p₂.IsBoxFeasible d2 := isBoxFeasible_hypoDoseOAR hp₂ hmin₂ hmax₂.le
  have hd2_box₁ : p₁.IsBoxFeasible d2 := by
    rw [isBoxFeasible_iff] at hd2_box₂ ⊢
    simpa [hdMin_eq, hdMax_eq] using hd2_box₂
  have hd2_oar_lt : p₁.effectOAR d2 < γOAR := by
    have heq₂ : p₂.effectOAR d2 = γOAR := effectOAR_hypoDoseOAR hp₂ hmin₂ hmax₂.le
    rw [← heq₂, effectOAR_eq_sum_φ0, effectOAR_eq_sum_φ0]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _, ?_⟩
    · have hi := (p₁.isBoxFeasible_iff d2).mp hd2_box₁ i
      exact φ0_le_of_OAR_le hp₁ hα0 hβ0 hδ (le_trans hdMin₁.le hi.1) le_rfl
    · have h0 := (p₁.isBoxFeasible_iff d2).mp hd2_box₁ ⟨0, Nat.succ_pos m⟩
      exact φ0_lt_of_OAR_lt hp₁ hα0 hβ0 hδ hlt (lt_of_lt_of_le hdMin₁ h0.1)
  have hT_lt : p₁.effectT d2 < p₁.effectT (p₁.hypoDoseOAR γOAR (m + 1)) :=
    effectT_lt_hypoDoseOAR_of_effectOAR_lt hp₁ hmin₁ hmax₁ hω₁ hd2_oar_lt hd2_box₁
  rw [← hdMax_eq, ← φT_eq_of_eq_tumor hαT hβT, ← effectT_eq_of_eq_tumor hαT hβT] at hcmp₂
  exact lt_of_le_of_lt hcmp₂ hT_lt

/-- In the hypofractionated regime `\omega_\delta < 0` with `d_{\min} > 0` and `\rho_0 \ge 2`,
the fraction count returned by `solveP1` is nonincreasing in `\alpha_0`, `\beta_0`, and `\delta`. -/
theorem solveP1_N_anti_OAR_of_ωδ_neg {p₁ p₂ : LQParams}
    (hp₁ : p₁.WellPosed) (hp₂ : p₂.WellPosed)
    (hαT : p₁.αT = p₂.αT) (hβT : p₁.βT = p₂.βT)
    (hdMin_eq : p₁.dMin = p₂.dMin) (hdMax_eq : p₁.dMax = p₂.dMax)
    (hdMin₁ : 0 < p₁.dMin) (hω₁ : p₁.ωδ < 0) (hω₂ : p₂.ωδ < 0)
    {γOAR : ℝ} (hρ₂ : 2 ≤ p₂.ρ0 γOAR)
    (hα0 : p₁.α0 ≤ p₂.α0) (hβ0 : p₁.β0 ≤ p₂.β0) (hδ : p₁.δ ≤ p₂.δ) :
    (p₂.solveP1 γOAR).1 ≤ (p₁.solveP1 γOAR).1 := by
  by_cases heq : p₁.α0 = p₂.α0 ∧ p₁.β0 = p₂.β0 ∧ p₁.δ = p₂.δ
  · have hp_eq : p₁ = p₂ := by
      ext <;> simp [hαT, hβT, heq.1, heq.2.1, heq.2.2, hdMin_eq, hdMax_eq]
    rw [hp_eq]
  · have hlt : p₁.α0 < p₂.α0 ∨ p₁.β0 < p₂.β0 ∨ p₁.δ < p₂.δ := by
      rcases eq_or_lt_of_le hα0 with h1 | h1
      · rcases eq_or_lt_of_le hβ0 with h2 | h2
        · rcases eq_or_lt_of_le hδ with h3 | h3
          · exact False.elim (heq ⟨h1, h2, h3⟩)
          · exact Or.inr (Or.inr h3)
        · exact Or.inr (Or.inl h2)
      · exact Or.inl h1
    have hdMin₂ : 0 < p₂.dMin := hdMin_eq ▸ hdMin₁
    have hγ_pos : 0 < γOAR := γOAR_pos_of_two_le_ρ0 hp₂ hdMin₂ hρ₂
    have hρ₁ : 2 ≤ p₁.ρ0 γOAR := by
      refine le_trans hρ₂ ?_
      rw [ρ0_def, ρ0_def]
      exact div_le_div_of_nonneg_left hγ_pos.le (φ0_dMin_pos hp₁ hdMin₁)
        (φ0_le_of_OAR_le hp₁ hα0 hβ0 hδ hdMin₁.le hdMin_eq.le)
    exact solP1_N_le_of_lt_OAR_of_ωδ_neg hp₁ hp₂ hαT hβT hdMin_eq hdMax_eq hdMin₁ hω₁ hω₂ hρ₂
      hα0 hβ0 hδ hlt (isSolP1_solveP1 hp₁ hdMin₁ (by linarith))
      (isSolP1_solveP1 hp₂ hdMin₂ (by linarith))

private lemma neg_ωδ_mul_bound {p : LQParams} (hp : p.WellPosed) (hω : p.ωδ < 0)
    {D₁ D₂ X : ℝ} {m : ℕ} (hm : 1 ≤ m) (hD₁ : 0 < D₁) (hdMax_lt : D₁ < D₂)
    (hX : p.α0 * p.δ * X ≤ (m : ℝ) * (p.β0 * p.δ ^ 2 * (D₂ ^ 2 - D₁ ^ 2))) :
    (-p.βT * p.ωδ) * X < (m : ℝ) * (p.φT D₂ - p.φT D₁) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hαδ_pos : 0 < p.α0 * p.δ := mul_pos hp.α0_pos hp.δ_pos
  have hc_pos : 0 < -p.βT * p.ωδ := by nlinarith [hp.βT_pos]
  have hc_eq : -p.βT * p.ωδ = p.βT * p.α0 / (p.β0 * p.δ) - p.αT := by
    rw [ωδ_def]
    have hβT : p.βT ≠ 0 := hp.βT_pos.ne'
    have hβ0δ : p.β0 * p.δ ≠ 0 := (mul_pos hp.β0_pos hp.δ_pos).ne'
    field_simp
    ring
  have hφT_diff : p.φT D₂ - p.φT D₁ = p.αT * (D₂ - D₁) + p.βT * (D₂ ^ 2 - D₁ ^ 2) := by
    rw [φT_def, φT_def]; ring
  have hφT_diff_pos : 0 < p.φT D₂ - p.φT D₁ :=
    sub_pos.mpr ((φT_lt_φT hp hD₁.le (lt_trans hD₁ hdMax_lt).le).mpr hdMax_lt)
  rcases le_or_gt X 0 with hX_np | hX_pos
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hX_np)
      (mul_pos hm_pos hφT_diff_pos)
  · have hc_lt : -p.βT * p.ωδ < p.βT * p.α0 / (p.β0 * p.δ) := by linarith [hc_eq, hp.αT_pos]
    have hX_le : X ≤ (m : ℝ) * (p.β0 * p.δ ^ 2 * (D₂ ^ 2 - D₁ ^ 2)) / (p.α0 * p.δ) :=
      (le_div_iff₀ hαδ_pos).mpr (by linarith)
    have h1 : (-p.βT * p.ωδ) * X < (p.βT * p.α0 / (p.β0 * p.δ)) * X :=
      mul_lt_mul_of_pos_right hc_lt hX_pos
    have h2 : (p.βT * p.α0 / (p.β0 * p.δ)) * X ≤
        (p.βT * p.α0 / (p.β0 * p.δ)) *
          ((m : ℝ) * (p.β0 * p.δ ^ 2 * (D₂ ^ 2 - D₁ ^ 2)) / (p.α0 * p.δ)) :=
      mul_le_mul_of_nonneg_left hX_le (lt_trans hc_pos hc_lt).le
    have hsimp : (p.βT * p.α0 / (p.β0 * p.δ)) *
        ((m : ℝ) * (p.β0 * p.δ ^ 2 * (D₂ ^ 2 - D₁ ^ 2)) / (p.α0 * p.δ)) =
        (m : ℝ) * (p.βT * (D₂ ^ 2 - D₁ ^ 2)) := by
      have hα0_ne : p.α0 ≠ 0 := hp.α0_pos.ne'
      have hβ0_ne : p.β0 ≠ 0 := hp.β0_pos.ne'
      have hδ_ne : p.δ ≠ 0 := hp.δ_pos.ne'
      field_simp
    have hprod_lt := (lt_of_lt_of_le h1 h2).trans_eq hsimp
    have hα_pos : 0 < (m : ℝ) * (p.αT * (D₂ - D₁)) :=
      mul_pos hm_pos (mul_pos hp.αT_pos (sub_pos.mpr hdMax_lt))
    rw [hφT_diff]
    linarith

/-- Derivative-free strict comparison of the `(P_1)` hypofractionated tie-break gap when
`d_{\max}` increases strictly within `\omega_\delta < 0`. -/
private lemma hypo_gap_lt_of_lt_dMax {p₁ p₂ : LQParams}
    (hp₁ : p₁.WellPosed) (hp₂ : p₂.WellPosed)
    (hαT : p₁.αT = p₂.αT) (hβT : p₁.βT = p₂.βT)
    (hα0 : p₁.α0 = p₂.α0) (hβ0 : p₁.β0 = p₂.β0) (hδ : p₁.δ = p₂.δ)
    (hdMin_eq : p₁.dMin = p₂.dMin) (hdMax_lt : p₁.dMax < p₂.dMax) (hω₁ : p₁.ωδ < 0)
    {γOAR : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hmin₁ : ((m + 1 : ℕ) : ℝ) * p₁.φ0 p₁.dMin ≤ γOAR)
    (hmax₁ : γOAR < ((m + 1 : ℕ) : ℝ) * p₁.φ0 p₁.dMax)
    (hmin₂ : ((m + 1 : ℕ) : ℝ) * p₂.φ0 p₂.dMin ≤ γOAR)
    (hmax₂ : γOAR < ((m + 1 : ℕ) : ℝ) * p₂.φ0 p₂.dMax) :
    p₂.effectT (p₂.hypoDoseOAR γOAR (m + 1)) - (m : ℝ) * p₂.φT p₂.dMax <
      p₁.effectT (p₁.hypoDoseOAR γOAR (m + 1)) - (m : ℝ) * p₁.φT p₁.dMax := by
  have hd1_oar : p₁.effectOAR (p₁.hypoDoseOAR γOAR (m + 1)) = γOAR :=
    effectOAR_hypoDoseOAR hp₁ hmin₁ hmax₁.le
  have hsum_v1 : ∀ v : Fin (m + 1) → ℝ, γOAR ≤ p₁.effectOAR v → p₁.IsBoxFeasible v →
      ∑ j, p₁.hypoDoseOAR γOAR (m + 1) j ≤ ∑ j, v j :=
    fun _ hv_ge hv_box ↦ sum_hypoDoseOAR_le_of_effectOAR_ge hp₁ hmin₁ hmax₁.le hv_ge hv_box
  have hd2_box : ∀ j, p₁.dMin ≤ p₂.hypoDoseOAR γOAR (m + 1) j ∧
      p₂.hypoDoseOAR γOAR (m + 1) j ≤ p₂.dMax := by
    have hb := (p₂.isBoxFeasible_iff _).mp (isBoxFeasible_hypoDoseOAR hp₂ hmin₂ hmax₂.le)
    intro j; simpa [hdMin_eq] using hb j
  have hd2_oar : p₁.effectOAR (p₂.hypoDoseOAR γOAR (m + 1)) = γOAR := by
    rw [effectOAR_eq_of_eq_OAR hα0 hβ0 hδ]
    exact effectOAR_hypoDoseOAR hp₂ hmin₂ hmax₂.le
  generalize p₁.hypoDoseOAR γOAR (m + 1) = d1 at hd1_oar hsum_v1 ⊢
  generalize p₂.hypoDoseOAR γOAR (m + 1) = d2 at hd2_box hd2_oar ⊢
  set D₁ : ℝ := p₁.dMax
  set D₂ : ℝ := p₂.dMax
  let u : Fin (m + 1) → ℝ := fun j ↦ min (d2 j) D₁
  have hu_bounds : ∀ j, 0 ≤ u j ∧ p₁.dMin ≤ u j ∧ u j ≤ D₁ ∧ u j ≤ d2 j := by
    intro j
    have hmin_le : p₁.dMin ≤ u j := le_min (hd2_box j).1 hp₁.dMin_le_dMax
    exact ⟨le_trans hp₁.dMin_nonneg hmin_le, hmin_le, min_le_right _ _, min_le_left _ _⟩
  let w : ℝ → Fin (m + 1) → ℝ := fun t j ↦ u j + t * (D₁ - u j)
  have hw0_le : p₁.effectOAR (w 0) ≤ γOAR := by
    rw [← hd2_oar, effectOAR_eq_sum_φ0, effectOAR_eq_sum_φ0]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hw0 : w 0 j = u j := by dsimp [w]; ring
    rw [hw0]
    exact (φ0_le_φ0 hp₁ (hu_bounds j).1 (le_trans (hu_bounds j).1 (hu_bounds j).2.2.2)).mpr
      (hu_bounds j).2.2.2
  have hw1_ge : γOAR ≤ p₁.effectOAR (w 1) := by
    have hw1 : w 1 = fun _ ↦ D₁ := funext fun j ↦ by dsimp [w]; ring
    rw [hw1, effectOAR_const]
    exact hmax₁.le
  have hcont : Continuous (fun t : ℝ ↦ p₁.effectOAR (w t)) := by
    refine (p₁.continuous_effectOAR (m + 1)).comp (continuous_pi fun j ↦ ?_)
    dsimp [w]
    fun_prop
  rcases intermediate_value_Icc zero_le_one hcont.continuousOn ⟨hw0_le, hw1_ge⟩ with
    ⟨t, ht_mem, hwt_oar⟩
  dsimp only at hwt_oar
  rcases Set.mem_Icc.mp ht_mem with ⟨ht0, ht1⟩
  have hwt_box : p₁.IsBoxFeasible (w t) := by
    rw [isBoxFeasible_iff]
    intro j
    have hsub : 0 ≤ D₁ - u j := sub_nonneg.mpr (hu_bounds j).2.2.1
    refine ⟨?_, ?_⟩
    · have : 0 ≤ t * (D₁ - u j) := mul_nonneg ht0 hsub
      dsimp [w]; linarith [(hu_bounds j).2.1]
    · have : t * (D₁ - u j) ≤ 1 * (D₁ - u j) := mul_le_mul_of_nonneg_right ht1 hsub
      dsimp [w]; linarith
  have hsum_d1_le : ∑ j, d1 j ≤ ∑ j, w t j := hsum_v1 (w t) hwt_oar.ge hwt_box
  have hαδ_pos : 0 < p₁.α0 * p₁.δ := mul_pos hp₁.α0_pos hp₁.δ_pos
  have hβδ_pos : 0 < p₁.β0 * p₁.δ ^ 2 := mul_pos hp₁.β0_pos (sq_pos_of_pos hp₁.δ_pos)
  have hwt_u_ineq : p₁.α0 * p₁.δ * ((∑ j, w t j) - ∑ j, u j) ≤
      ∑ j, (p₁.φ0 (d2 j) - p₁.φ0 (u j)) := by
    have hpt : ∀ j, p₁.α0 * p₁.δ * (w t j - u j) ≤ p₁.φ0 (w t j) - p₁.φ0 (u j) := by
      intro j
      have hu_le_w : u j ≤ w t j := by
        have hsub : 0 ≤ D₁ - u j := sub_nonneg.mpr (hu_bounds j).2.2.1
        have : 0 ≤ t * (D₁ - u j) := mul_nonneg ht0 hsub
        dsimp [w]; linarith
      have hsq : (u j) ^ 2 ≤ (w t j) ^ 2 := by nlinarith [(hu_bounds j).1]
      rw [φ0_def, φ0_def]
      nlinarith
    have h1 : p₁.α0 * p₁.δ * ((∑ j, w t j) - ∑ j, u j) =
        ∑ j, p₁.α0 * p₁.δ * (w t j - u j) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    have h2 : ∑ j, (p₁.φ0 (w t j) - p₁.φ0 (u j)) = ∑ j, (p₁.φ0 (d2 j) - p₁.φ0 (u j)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← p₁.effectOAR_eq_sum_φ0 (w t),
        ← p₁.effectOAR_eq_sum_φ0 d2, hwt_oar, hd2_oar]
    exact h1.trans_le ((Finset.sum_le_sum fun j _ ↦ hpt j).trans_eq h2)
  let g : Fin (m + 1) → ℝ := fun j ↦ p₁.β0 * p₁.δ ^ 2 * ((d2 j) ^ 2 - (u j) ^ 2)
  have hdiff_le_g : p₁.α0 * p₁.δ * ((∑ j, d1 j) - ∑ j, d2 j) ≤ ∑ j, g j := by
    have hmono : p₁.α0 * p₁.δ * ((∑ j, d1 j) - ∑ j, d2 j) ≤
        p₁.α0 * p₁.δ * ((∑ j, w t j) - ∑ j, d2 j) :=
      mul_le_mul_of_nonneg_left (by linarith) hαδ_pos.le
    have hrew : ∑ j, g j = (∑ j, (p₁.φ0 (d2 j) - p₁.φ0 (u j))) -
        p₁.α0 * p₁.δ * ((∑ j, d2 j) - ∑ j, u j) := by
      have hpt : ∀ j, g j = (p₁.φ0 (d2 j) - p₁.φ0 (u j)) - p₁.α0 * p₁.δ * (d2 j - u j) := by
        intro j; dsimp [g]; rw [φ0_def, φ0_def]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    linarith
  have hex_j0 : ∃ j₀ : Fin (m + 1), d2 j₀ ≤ D₁ := by
    by_contra hall
    push Not at hall
    have hgt : ((m + 1 : ℕ) : ℝ) * p₁.φ0 D₁ < p₁.effectOAR d2 := by
      have hconst : ((m + 1 : ℕ) : ℝ) * p₁.φ0 D₁ = ∑ _ : Fin (m + 1), p₁.φ0 D₁ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hconst, effectOAR_eq_sum_φ0]
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _, ?_⟩
      · exact ((φ0_lt_φ0 hp₁ hp₁.dMax_pos.le (lt_trans hp₁.dMax_pos (hall j)).le).mpr (hall j)).le
      · exact (φ0_lt_φ0 hp₁ hp₁.dMax_pos.le
          (lt_trans hp₁.dMax_pos (hall ⟨0, Nat.succ_pos m⟩)).le).mpr (hall ⟨0, Nat.succ_pos m⟩)
    linarith
  rcases hex_j0 with ⟨j₀, hj₀⟩
  have hg_j0 : g j₀ = 0 := by
    have hu0 : u j₀ = d2 j₀ := min_eq_left hj₀
    dsimp [g]; rw [hu0]; ring
  have hg_bound : ∀ j : Fin (m + 1), g j ≤ p₁.β0 * p₁.δ ^ 2 * (D₂ ^ 2 - D₁ ^ 2) := by
    intro j
    rcases le_or_gt (d2 j) D₁ with hle | hgt
    · have huj : u j = d2 j := min_eq_left hle
      have hgj : g j = 0 := by dsimp [g]; rw [huj]; ring
      rw [hgj]
      have hD_sq : D₁ ^ 2 < D₂ ^ 2 := by nlinarith [hp₁.dMax_pos]
      exact mul_nonneg hβδ_pos.le (by linarith)
    · have huj : u j = D₁ := min_eq_right hgt.le
      have hd2_sq : (d2 j) ^ 2 ≤ D₂ ^ 2 := by nlinarith [hp₁.dMax_pos, (hd2_box j).2]
      dsimp [g]; rw [huj]
      exact mul_le_mul_of_nonneg_left (by linarith) hβδ_pos.le
  have hsum_g_le : ∑ j, g j ≤ (m : ℝ) * (p₁.β0 * p₁.δ ^ 2 * (D₂ ^ 2 - D₁ ^ 2)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hg_j0, zero_add]
    have hle := Finset.sum_le_card_nsmul (Finset.univ.erase j₀) g
      (p₁.β0 * p₁.δ ^ 2 * (D₂ ^ 2 - D₁ ^ 2)) fun j _ ↦ hg_bound j
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, nsmul_eq_mul] at hle
    exact hle
  have hcX_lt := neg_ωδ_mul_bound hp₁ hω₁ hm hp₁.dMax_pos hdMax_lt (hdiff_le_g.trans hsum_g_le)
  have hT₁ := effectT_eq_of_effectOAR_eq hp₁ hd1_oar
  have hT₂ := effectT_eq_of_effectOAR_eq hp₁ hd2_oar
  have heff₂_eq : p₂.effectT d2 = p₁.effectT d2 := (effectT_eq_of_eq_tumor hαT hβT d2).symm
  have hφT₂_eq : p₂.φT D₂ = p₁.φT D₂ := (φT_eq_of_eq_tumor hαT hβT D₂).symm
  rw [heff₂_eq, hφT₂_eq]
  linarith

/-- In the hypofractionated regime `\omega_\delta < 0` with `d_{\min} > 0` and `\rho_0 \ge 2`,
strictly increasing `d_{\max}` guarantees `N_2 \le N_1` across all optimal schedules `(N_1, d_1)`
at `p_1.dMax` and `(N_2, d_2)` at `p_2.dMax`. -/
theorem solP1_N_le_of_lt_dMax_of_ωδ_neg {p₁ p₂ : LQParams}
    (hp₁ : p₁.WellPosed) (hp₂ : p₂.WellPosed)
    (hαT : p₁.αT = p₂.αT) (hβT : p₁.βT = p₂.βT)
    (hα0 : p₁.α0 = p₂.α0) (hβ0 : p₁.β0 = p₂.β0) (hδ : p₁.δ = p₂.δ)
    (hdMin_eq : p₁.dMin = p₂.dMin) (hdMin₁ : 0 < p₁.dMin) (hω₁ : p₁.ωδ < 0)
    {γOAR : ℝ} (hρ₁ : 2 ≤ p₁.ρ0 γOAR) (hdMax_lt : p₁.dMax < p₂.dMax)
    {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℝ} {d₂ : Fin N₂ → ℝ}
    (hsol₁ : p₁.IsSolP1 γOAR N₁ d₁) (hsol₂ : p₂.IsSolP1 γOAR N₂ d₂) :
    N₂ ≤ N₁ := by
  have hdMin₂ : 0 < p₂.dMin := hdMin_eq ▸ hdMin₁
  have hω₂ : p₂.ωδ < 0 := by rwa [ωδ_def, ← hαT, ← hβT, ← hα0, ← hβ0, ← hδ, ← ωδ_def]
  have hρ_eq : p₁.ρ0 γOAR = p₂.ρ0 γOAR := by
    rw [ρ0_def, ρ0_def, ← hdMin_eq, φ0_eq_of_eq_OAR hα0 hβ0 hδ]
  have hlam : p₂.«λ0» γOAR ≤ p₁.«λ0» γOAR := by
    rw [«λ0_def», «λ0_def»]
    exact max_one_div_anti (φ0_dMax_pos hp₁)
      (φ0_le_of_OAR_le hp₁ hα0.le hβ0.le hδ.le hp₁.dMax_pos.le hdMax_lt.le)
  refine solP1_N_le_of_strict_tie_of_ωδ_neg hp₂ hp₁ hdMin₂ hdMin₁ hω₂ hω₁ (hρ_eq ▸ hρ₁) hρ₁
    hlam (by rw [hρ_eq]) ?_ hsol₂ hsol₁
  intro m hm _ _ _ _ hmin₂ hmax₂ hmin₁ hmax₁ hcmp₂
  have hgap := hypo_gap_lt_of_lt_dMax hp₁ hp₂ hαT hβT hα0 hβ0 hδ hdMin_eq hdMax_lt hω₁ hm
    hmin₁ hmax₁ hmin₂ hmax₂
  linarith

/-- In the hypofractionated regime `\omega_\delta < 0` with `d_{\min} > 0` and `\rho_0 \ge 2`,
the fraction count returned by `solveP1` is nonincreasing in `d_{\max}`. -/
theorem solveP1_N_anti_dMax_of_ωδ_neg {p₁ p₂ : LQParams}
    (hp₁ : p₁.WellPosed) (hp₂ : p₂.WellPosed)
    (hαT : p₁.αT = p₂.αT) (hβT : p₁.βT = p₂.βT)
    (hα0 : p₁.α0 = p₂.α0) (hβ0 : p₁.β0 = p₂.β0) (hδ : p₁.δ = p₂.δ)
    (hdMin_eq : p₁.dMin = p₂.dMin) (hdMin₁ : 0 < p₁.dMin) (hω₁ : p₁.ωδ < 0)
    {γOAR : ℝ} (hρ₁ : 2 ≤ p₁.ρ0 γOAR) (hdMax : p₁.dMax ≤ p₂.dMax) :
    (p₂.solveP1 γOAR).1 ≤ (p₁.solveP1 γOAR).1 := by
  rcases eq_or_lt_of_le hdMax with hdMax_eq | hdMax_lt
  · have hp_eq : p₁ = p₂ := by
      ext <;> simp [hαT, hβT, hα0, hβ0, hδ, hdMin_eq, hdMax_eq]
    rw [hp_eq]
  · have hdMin₂ : 0 < p₂.dMin := hdMin_eq ▸ hdMin₁
    have hρ₂ : 2 ≤ p₂.ρ0 γOAR := by
      rwa [ρ0_def, ← hdMin_eq, ← φ0_eq_of_eq_OAR hα0 hβ0 hδ, ← ρ0_def]
    exact solP1_N_le_of_lt_dMax_of_ωδ_neg hp₁ hp₂ hαT hβT hα0 hβ0 hδ hdMin_eq hdMin₁ hω₁ hρ₁
      hdMax_lt (isSolP1_solveP1 hp₁ hdMin₁ (by linarith))
      (isSolP1_solveP1 hp₂ hdMin₂ (by linarith))

end P1NegOmega

/-! ### Problem `(P_2)` in the hyperfractionated regime (`\omega_\delta > 0`) -/

section P2PosOmega

/-- One-way transfer of optimal fraction counts for `(P_2)` under changes in `d_{\max}` within the
non-boundary hyperfractionated regime `\lceil \lambda_T \rceil < \lceil \rho_T \rceil`,
`\omega_\delta > 0`. -/
private lemma solP2_N_exists_imp_dMax_of_ωδ_pos {p₁ p₂ : LQParams}
    (hp₁ : p₁.WellPosed) (hp₂ : p₂.WellPosed) (hdMin₁ : 0 < p₁.dMin) (hω₁ : 0 < p₁.ωδ)
    (hαT : p₁.αT = p₂.αT) (hβT : p₁.βT = p₂.βT)
    (hα0 : p₁.α0 = p₂.α0) (hβ0 : p₁.β0 = p₂.β0) (hδ : p₁.δ = p₂.δ)
    (hdMin : p₁.dMin = p₂.dMin) {γT : ℝ}
    (hceil₁ : ⌈p₁.«λT» γT⌉₊ < ⌈p₁.ρT γT⌉₊) (hceil₂ : ⌈p₂.«λT» γT⌉₊ < ⌈p₂.ρT γT⌉₊)
    {N : ℕ} :
    (∃ d : Fin N → ℝ, p₁.IsSolP2 γT N d) → (∃ d : Fin N → ℝ, p₂.IsSolP2 γT N d) := by
  rintro ⟨d, hsol₁⟩
  have hdMin₂ : 0 < p₂.dMin := hdMin ▸ hdMin₁
  have hω₂ : 0 < p₂.ωδ := by rwa [ωδ_def, ← hαT, ← hβT, ← hα0, ← hβ0, ← hδ, ← ωδ_def]
  have hρ_eq : p₁.ρT γT = p₂.ρT γT := ρT_eq_of_eq_tumor_dMin hαT hβT hdMin γT
  by_cases hnat₁ : ∃ m : ℕ, p₁.ρT γT = m
  · rcases hnat₁ with ⟨m, hm₁⟩
    have hm₂ : p₂.ρT γT = m := hρ_eq ▸ hm₁
    have hfl₁ : ⌈p₁.«λT» γT⌉₊ < ⌊p₁.ρT γT⌋₊ := by
      have hceil_m : ⌈p₁.ρT γT⌉₊ = m := by rw [hm₁, Nat.ceil_natCast]
      have hfl_m : ⌊p₁.ρT γT⌋₊ = m := by rw [hm₁, Nat.floor_natCast]
      omega
    have hfl₂ : ⌈p₂.«λT» γT⌉₊ < ⌊p₂.ρT γT⌋₊ := by
      have hceil_m : ⌈p₂.ρT γT⌉₊ = m := by rw [hm₂, Nat.ceil_natCast]
      have hfl_m : ⌊p₂.ρT γT⌋₊ = m := by rw [hm₂, Nat.floor_natCast]
      omega
    have hm_ge2 : 2 ≤ m := by
      have hpos : 0 < ⌈p₁.«λT» γT⌉₊ :=
        Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (p₁.«one_le_λT» γT))
      have hceil_m : ⌈p₁.ρT γT⌉₊ = m := by rw [hm₁, Nat.ceil_natCast]
      omega
    have huniq₁ := isUniqueSolP2_of_ωδ_pos_of_ρT_nat hp₁ hdMin₁ hfl₁ hω₁ hm_ge2 hm₁
    have hN_eq : N = m :=
      (Sigma.mk.inj (((p₁.isUniqueSolP2_iff γT _ _).mp huniq₁).2 N d hsol₁)).1
    subst hN_eq
    exact ⟨fun _ ↦ p₂.dMin,
      ((p₂.isUniqueSolP2_iff γT _ _).mp
        (isUniqueSolP2_of_ωδ_pos_of_ρT_nat hp₂ hdMin₂ hfl₂ hω₂ hm_ge2 hm₂)).1⟩
  · have hnat₂ : ¬ ∃ m : ℕ, p₂.ρT γT = m := by rwa [← hρ_eq]
    rcases eq_candidates_of_isSolP2_of_ωδ_pos hp₁ hdMin₁ hceil₁ hω₁ hnat₁ hsol₁ with hcand | hcand
    · obtain ⟨rfl, hd_eq⟩ := Sigma.mk.inj hcand
      rw [eq_of_heq hd_eq] at hsol₁
      have hcmp := (isSolP2_ceil_ρT_iff_of_ωδ_pos hp₁ hdMin₁ hceil₁ hω₁ hnat₁).mp hsol₁
      rw [hρ_eq, hdMin, φ0_eq_of_eq_OAR hα0 hβ0 hδ, φ0_eq_of_eq_OAR hα0 hβ0 hδ,
        equalDoseT_eq_of_eq_tumor hαT hβT] at hcmp
      have hsol₂ := (isSolP2_ceil_ρT_iff_of_ωδ_pos hp₂ hdMin₂ hceil₂ hω₂ hnat₂).mpr hcmp
      rw [← hρ_eq] at hsol₂
      exact ⟨_, hsol₂⟩
    · obtain ⟨rfl, hd_eq⟩ := Sigma.mk.inj hcand
      rw [eq_of_heq hd_eq] at hsol₁
      have hcmp := (isSolP2_floor_ρT_iff_of_ωδ_pos hp₁ hdMin₁ hceil₁ hω₁ hnat₁).mp hsol₁
      rw [hρ_eq, hdMin, φ0_eq_of_eq_OAR hα0 hβ0 hδ, φ0_eq_of_eq_OAR hα0 hβ0 hδ,
        equalDoseT_eq_of_eq_tumor hαT hβT] at hcmp
      have hsol₂ := (isSolP2_floor_ρT_iff_of_ωδ_pos hp₂ hdMin₂ hceil₂ hω₂ hnat₂).mpr hcmp
      rw [← hρ_eq] at hsol₂
      exact ⟨_, hsol₂⟩

/-- In the non-boundary hyperfractionated regime `\lceil \lambda_T \rceil < \lceil \rho_T \rceil`
with `\omega_\delta > 0` and `d_{\min} > 0`, both the fraction count selected by `solveP2` and the
set of optimal fraction counts of `(P_2)` are independent of `d_{\max}`. -/
theorem solP2_N_indep_dMax_of_ωδ_pos {p₁ p₂ : LQParams}
    (hp₁ : p₁.WellPosed) (hp₂ : p₂.WellPosed) (hdMin₁ : 0 < p₁.dMin) (hω₁ : 0 < p₁.ωδ)
    (hαT : p₁.αT = p₂.αT) (hβT : p₁.βT = p₂.βT)
    (hα0 : p₁.α0 = p₂.α0) (hβ0 : p₁.β0 = p₂.β0) (hδ : p₁.δ = p₂.δ)
    (hdMin : p₁.dMin = p₂.dMin) {γT : ℝ}
    (hceil₁ : ⌈p₁.«λT» γT⌉₊ < ⌈p₁.ρT γT⌉₊) (hceil₂ : ⌈p₂.«λT» γT⌉₊ < ⌈p₂.ρT γT⌉₊) :
    (p₁.solveP2 γT).1 = (p₂.solveP2 γT).1 ∧
      ∀ N : ℕ, (∃ d : Fin N → ℝ, p₁.IsSolP2 γT N d) ↔ (∃ d : Fin N → ℝ, p₂.IsSolP2 γT N d) := by
  have hdMin₂ : 0 < p₂.dMin := hdMin ▸ hdMin₁
  have hω₂ : 0 < p₂.ωδ := by rwa [ωδ_def, ← hαT, ← hβT, ← hα0, ← hβ0, ← hδ, ← ωδ_def]
  have hρ_eq : p₁.ρT γT = p₂.ρT γT := ρT_eq_of_eq_tumor_dMin hαT hβT hdMin γT
  refine ⟨?_, fun N ↦ ⟨solP2_N_exists_imp_dMax_of_ωδ_pos hp₁ hp₂ hdMin₁ hω₁ hαT hβT hα0 hβ0 hδ
    hdMin hceil₁ hceil₂, solP2_N_exists_imp_dMax_of_ωδ_pos hp₂ hp₁ hdMin₂ hω₂ hαT.symm hβT.symm
    hα0.symm hβ0.symm hδ.symm hdMin.symm hceil₂ hceil₁⟩⟩
  classical
  have hs₁ := congrArg Sigma.fst (p₁.solveP2_def γT)
  have hs₂ := congrArg Sigma.fst (p₂.solveP2_def γT)
  rw [hs₁, hs₂]
  simp only [hceil₁.ne, hceil₂.ne, hω₁, hω₂, ↓reduceIte]
  have hcmp_iff : ((⌈p₁.ρT γT⌉₊ : ℝ) * p₁.φ0 p₁.dMin ≤
      (⌊p₁.ρT γT⌋₊ : ℝ) * p₁.φ0 (p₁.equalDoseT γT ⌊p₁.ρT γT⌋₊)) ↔
      ((⌈p₂.ρT γT⌉₊ : ℝ) * p₂.φ0 p₂.dMin ≤
      (⌊p₂.ρT γT⌋₊ : ℝ) * p₂.φ0 (p₂.equalDoseT γT ⌊p₂.ρT γT⌋₊)) := by
    rw [hρ_eq, hdMin, φ0_eq_of_eq_OAR hα0 hβ0 hδ, φ0_eq_of_eq_OAR hα0 hβ0 hδ,
      equalDoseT_eq_of_eq_tumor hαT hβT]
  have hnat_iff : (∃ m : ℕ, p₁.ρT γT = m) ↔ (∃ m : ℕ, p₂.ρT γT = m) := by rw [hρ_eq]
  by_cases hnat : ∃ m : ℕ, p₁.ρT γT = m
  · have hnat' := hnat_iff.mp hnat
    simp only [hnat, ↓reduceIte]
    simp only [hnat', ↓reduceIte, hρ_eq]
  · have hnat' := mt hnat_iff.mpr hnat
    simp only [hnat, hnat', ↓reduceIte]
    by_cases hcmp : (⌈p₁.ρT γT⌉₊ : ℝ) * p₁.φ0 p₁.dMin ≤
        (⌊p₁.ρT γT⌋₊ : ℝ) * p₁.φ0 (p₁.equalDoseT γT ⌊p₁.ρT γT⌋₊)
    · have hcmp' := hcmp_iff.mp hcmp
      simp only [hcmp, ↓reduceIte]
      simp only [hcmp', ↓reduceIte, hρ_eq]
    · have hcmp' := mt hcmp_iff.mpr hcmp
      simp only [hcmp, ↓reduceIte]
      simp only [hcmp', ↓reduceIte, hρ_eq]

/-- Master comparison lemma for optimal fraction counts of `(P_2)` when `\omega_\delta > 0` and a
parameter shift strictly breaks ties in favor of `\lceil \rho_T \rceil = m + 1`. -/
private lemma solP2_N_le_of_strict_tie_of_ωδ_pos {p₁ p₂ : LQParams}
    (hp₁ : p₁.WellPosed) (hp₂ : p₂.WellPosed) (hdMin₁ : 0 < p₁.dMin) (hdMin₂ : 0 < p₂.dMin)
    (hω₁ : 0 < p₁.ωδ) (hω₂ : 0 < p₂.ωδ) {γ₁ γ₂ : ℝ}
    (hρ : p₁.ρT γ₁ ≤ p₂.ρT γ₂) (hceil_lam : ⌈p₁.«λT» γ₁⌉₊ ≤ ⌈p₂.«λT» γ₂⌉₊)
    (htie : ∀ m : ℕ, 1 ≤ m → (m : ℝ) < p₁.ρT γ₁ → p₂.ρT γ₂ < ((m + 1 : ℕ) : ℝ) →
      ((m + 1 : ℕ) : ℝ) * p₁.φ0 p₁.dMin ≤ (m : ℝ) * p₁.φ0 (p₁.equalDoseT γ₁ m) →
      ((m + 1 : ℕ) : ℝ) * p₂.φ0 p₂.dMin < (m : ℝ) * p₂.φ0 (p₂.equalDoseT γ₂ m))
    {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℝ} {d₂ : Fin N₂ → ℝ}
    (hsol₁ : p₁.IsSolP2 γ₁ N₁ d₁) (hsol₂ : p₂.IsSolP2 γ₂ N₂ d₂) :
    N₁ ≤ N₂ := by
  have hmem₁ := mem_floor_or_ceil_ρT_of_isSolP2_of_ωδ_pos hp₁ hdMin₁ hω₁ hsol₁
  have hmem₂ := mem_floor_or_ceil_ρT_of_isSolP2_of_ωδ_pos hp₂ hdMin₂ hω₂ hsol₂
  set m₁ : ℕ := ⌊p₁.ρT γ₁⌋₊
  set m₂ : ℕ := ⌊p₂.ρT γ₂⌋₊
  have hm_le : m₁ ≤ m₂ := Nat.floor_mono hρ
  have hN₁_hi : N₁ ≤ m₁ + 1 := by
    rcases hmem₁ with rfl | rfl
    · exact Nat.le_succ m₁
    · exact ceil_le_floor_add_one _
  have hN₂_lo : m₂ ≤ N₂ := by
    rcases hmem₂ with rfl | rfl
    · exact le_rfl
    · exact Nat.cast_le.mp ((Nat.floor_le (le_trans zero_le_one (p₂.one_le_ρT γ₂))).trans
        (Nat.le_ceil _))
  rcases lt_or_eq_of_le hm_le with hlt_m | heq_m
  · omega
  · rcases le_or_gt N₁ m₁ with hle₁ | hgt₁
    · omega
    · rcases lt_or_eq_of_le hN₂_lo with hgt₂ | hN₂_eq
      · omega
      · exfalso
        have hN₁_eq : N₁ = m₁ + 1 := by omega
        have hceil_ρ₁ : ⌈p₁.ρT γ₁⌉₊ = m₁ + 1 := by
          rcases hmem₁ with h | h <;> omega
        have hm₁_pos : 1 ≤ m₁ := Nat.le_floor (by exact_mod_cast p₁.one_le_ρT γ₁)
        have hρ₁_gt : (m₁ : ℝ) < p₁.ρT γ₁ := by
          by_contra hle
          push Not at hle
          have : ⌈p₁.ρT γ₁⌉₊ ≤ m₁ := Nat.ceil_le.mpr hle
          omega
        have hρ₂_lt : p₂.ρT γ₂ < ((m₁ + 1 : ℕ) : ℝ) := by
          rw [heq_m, Nat.cast_add, Nat.cast_one]
          exact Nat.lt_floor_add_one _
        have hceil_ρ₂ : ⌈p₂.ρT γ₂⌉₊ = m₁ + 1 := by
          have hlo : m₁ < ⌈p₂.ρT γ₂⌉₊ :=
            Nat.cast_lt.mp (lt_of_lt_of_le (lt_of_lt_of_le hρ₁_gt hρ) (Nat.le_ceil _))
          have hhi : ⌈p₂.ρT γ₂⌉₊ ≤ m₂ + 1 := ceil_le_floor_add_one _
          omega
        have hnotNat₁ : ¬ ∃ k : ℕ, p₁.ρT γ₁ = k :=
          not_exists_nat_of_mem_Ioo hρ₁_gt (lt_of_le_of_lt hρ hρ₂_lt)
        have hnotNat₂ : ¬ ∃ k : ℕ, p₂.ρT γ₂ = k :=
          not_exists_nat_of_mem_Ioo (lt_of_lt_of_le hρ₁_gt hρ) hρ₂_lt
        have hceil_lt₂ : ⌈p₂.«λT» γ₂⌉₊ < ⌈p₂.ρT γ₂⌉₊ := by
          refine lt_of_le_of_ne (Nat.ceil_mono (p₂.«λT_le_ρT» hp₂ hdMin₂ γ₂)) fun heq_cl ↦ ?_
          have huniq₂ := «isUniqueSolP2_of_ceil_λT_eq_ceil_ρT» hp₂ hdMin₂ heq_cl
          have hN₂_cl : N₂ = ⌈p₂.ρT γ₂⌉₊ :=
            (Sigma.mk.inj (((p₂.isUniqueSolP2_iff γ₂ _ _).mp huniq₂).2 N₂ d₂ hsol₂)).1
          omega
        have hceil_lt₁ : ⌈p₁.«λT» γ₁⌉₊ < ⌈p₁.ρT γ₁⌉₊ := by omega
        have hsol_cl₁ : p₁.IsSolP2 γ₁ ⌈p₁.ρT γ₁⌉₊ (fun _ ↦ p₁.dMin) := by
          rcases eq_candidates_of_isSolP2_of_ωδ_pos hp₁ hdMin₁ hceil_lt₁ hω₁ hnotNat₁ hsol₁ with
            hcand | hcand
          · obtain ⟨hN_c, hd_c⟩ := Sigma.mk.inj hcand
            subst hN_c
            rwa [← eq_of_heq hd_c]
          · have hN_c := (Sigma.mk.inj hcand).1
            change N₁ = m₁ at hN_c
            omega
        have hsol_fl₂ : p₂.IsSolP2 γ₂ ⌊p₂.ρT γ₂⌋₊ (fun _ ↦ p₂.equalDoseT γ₂ ⌊p₂.ρT γ₂⌋₊) := by
          rcases eq_candidates_of_isSolP2_of_ωδ_pos hp₂ hdMin₂ hceil_lt₂ hω₂ hnotNat₂ hsol₂ with
            hcand | hcand
          · have hN_c := (Sigma.mk.inj hcand).1
            omega
          · obtain ⟨hN_c, hd_c⟩ := Sigma.mk.inj hcand
            subst hN_c
            rwa [← eq_of_heq hd_c]
        have hcmp₁ :=
          (isSolP2_ceil_ρT_iff_of_ωδ_pos hp₁ hdMin₁ hceil_lt₁ hω₁ hnotNat₁).mp hsol_cl₁
        change (⌈p₁.ρT γ₁⌉₊ : ℝ) * p₁.φ0 p₁.dMin ≤
          (m₁ : ℝ) * p₁.φ0 (p₁.equalDoseT γ₁ m₁) at hcmp₁
        rw [hceil_ρ₁] at hcmp₁
        have hcmp₂_strict := htie m₁ hm₁_pos hρ₁_gt hρ₂_lt hcmp₁
        have hcmp₂_le :=
          (isSolP2_floor_ρT_iff_of_ωδ_pos hp₂ hdMin₂ hceil_lt₂ hω₂ hnotNat₂).mp hsol_fl₂
        change (m₂ : ℝ) * p₂.φ0 (p₂.equalDoseT γ₂ m₂) ≤
          (⌈p₂.ρT γ₂⌉₊ : ℝ) * p₂.φ0 p₂.dMin at hcmp₂_le
        rw [← heq_m, hceil_ρ₂] at hcmp₂_le
        linarith

/-- In the hyperfractionated regime `\omega_\delta > 0` with `d_{\min} > 0`, strictly increasing
`\gamma_T` guarantees `N_1 \le N_2` across all optimal schedules `(N_1, d_1)` at `\gamma_1` and
`(N_2, d_2)` at `\gamma_2`. -/
theorem solP2_N_le_of_lt_γT_of_ωδ_pos {p : LQParams} (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    (hω : 0 < p.ωδ) {γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂)
    {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℝ} {d₂ : Fin N₂ → ℝ}
    (hsol₁ : p.IsSolP2 γ₁ N₁ d₁) (hsol₂ : p.IsSolP2 γ₂ N₂ d₂) :
    N₁ ≤ N₂ := by
  have hρ : p.ρT γ₁ ≤ p.ρT γ₂ := by
    rw [ρT_def, ρT_def]
    exact max_one_div_mono (φT_dMin_pos hp hdMin) hγ.le
  have hceil_lam : ⌈p.«λT» γ₁⌉₊ ≤ ⌈p.«λT» γ₂⌉₊ := by
    apply Nat.ceil_mono
    rw [«λT_def», «λT_def»]
    exact max_one_div_mono (φT_dMax_pos hp) hγ.le
  refine solP2_N_le_of_strict_tie_of_ωδ_pos hp hp hdMin hdMin hω hω hρ hceil_lam ?_ hsol₁ hsol₂
  intro m hm hρ₁_gt _ hcmp₁
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hγ₁_pos : 0 < γ₁ :=
    γT_pos_of_one_lt_ρT hp hdMin (lt_of_le_of_lt (by exact_mod_cast hm) hρ₁_gt)
  have hd_lt : p.equalDoseT γ₁ m < p.equalDoseT γ₂ m := by
    rw [equalDoseT_eq_quadRootT γ₁ (by omega), equalDoseT_eq_quadRootT γ₂ (by omega)]
    exact quadRootT_strictMonoOn hp (div_nonneg hγ₁_pos.le hm_pos.le)
      (div_nonneg (lt_trans hγ₁_pos hγ).le hm_pos.le) (div_lt_div_of_pos_right hγ hm_pos)
  have hd₁_nn : 0 ≤ p.equalDoseT γ₁ m := by
    rw [equalDoseT_eq_quadRootT γ₁ (by omega)]
    exact quadRootT_nonneg hp (div_nonneg hγ₁_pos.le hm_pos.le)
  have hφ0_lt : p.φ0 (p.equalDoseT γ₁ m) < p.φ0 (p.equalDoseT γ₂ m) :=
    (φ0_lt_φ0 hp hd₁_nn (le_trans hd₁_nn hd_lt.le)).mpr hd_lt
  exact lt_of_le_of_lt hcmp₁ (mul_lt_mul_of_pos_left hφ0_lt hm_pos)

/-- In the hyperfractionated regime `\omega_\delta > 0` with `d_{\min} > 0`, the fraction count
returned by `solveP2` is nondecreasing in `\gamma_T`. -/
theorem solveP2_N_mono_γT_of_ωδ_pos {p : LQParams} (hp : p.WellPosed) (hdMin : 0 < p.dMin)
    (hω : 0 < p.ωδ) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    (p.solveP2 γ₁).1 ≤ (p.solveP2 γ₂).1 := by
  rcases eq_or_lt_of_le hγ with rfl | hlt
  · exact le_rfl
  · exact solP2_N_le_of_lt_γT_of_ωδ_pos hp hdMin hω hlt
      (isSolP2_solveP2 hp hdMin γ₁) (isSolP2_solveP2 hp hdMin γ₂)

/-- In the hyperfractionated regime `\omega_\delta > 0` with `d_{\min} > 0`, any nondecreasing
shift in `(\alpha_T, \beta_T)` that is strict in at least one tumor parameter guarantees
`N_2 \le N_1` across all optimal schedules of `(P_2)`. -/
theorem solP2_N_le_of_lt_tumor_of_ωδ_pos {p₁ p₂ : LQParams}
    (hp₁ : p₁.WellPosed) (hp₂ : p₂.WellPosed)
    (hα0 : p₁.α0 = p₂.α0) (hβ0 : p₁.β0 = p₂.β0) (hδ : p₁.δ = p₂.δ)
    (hdMin_eq : p₁.dMin = p₂.dMin) (hdMax_eq : p₁.dMax = p₂.dMax)
    (hdMin₁ : 0 < p₁.dMin) (hω₁ : 0 < p₁.ωδ) (hω₂ : 0 < p₂.ωδ)
    (hαT : p₁.αT ≤ p₂.αT) (hβT : p₁.βT ≤ p₂.βT)
    (hlt : p₁.αT < p₂.αT ∨ p₁.βT < p₂.βT)
    {γT : ℝ} {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℝ} {d₂ : Fin N₂ → ℝ}
    (hsol₁ : p₁.IsSolP2 γT N₁ d₁) (hsol₂ : p₂.IsSolP2 γT N₂ d₂) :
    N₂ ≤ N₁ := by
  have hdMin₂ : 0 < p₂.dMin := hdMin_eq ▸ hdMin₁
  have hρ : p₂.ρT γT ≤ p₁.ρT γT := by
    rw [ρT_def, ρT_def]
    exact max_one_div_anti (φT_dMin_pos hp₁ hdMin₁)
      (φT_le_of_tumor_le hp₁ hαT hβT hdMin₁.le hdMin_eq.le)
  have hceil_lam : ⌈p₂.«λT» γT⌉₊ ≤ ⌈p₁.«λT» γT⌉₊ := by
    apply Nat.ceil_mono
    rw [«λT_def», «λT_def»]
    exact max_one_div_anti (φT_dMax_pos hp₁)
      (φT_le_of_tumor_le hp₁ hαT hβT hp₁.dMax_pos.le hdMax_eq.le)
  refine solP2_N_le_of_strict_tie_of_ωδ_pos hp₂ hp₁ hdMin₂ hdMin₁ hω₂ hω₁ hρ hceil_lam ?_
    hsol₂ hsol₁
  intro m hm hρ₂_gt _ hcmp₂
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hγ_pos : 0 < γT :=
    γT_pos_of_one_lt_ρT hp₂ hdMin₂ (lt_of_le_of_lt (by exact_mod_cast hm) hρ₂_gt)
  have hc_pos : 0 < γT / m := div_pos hγ_pos hm_pos
  have hr₂_pos : 0 < p₂.equalDoseT γT m := by
    rw [equalDoseT_eq_quadRootT γT (by omega)]
    exact quadRootT_pos hp₂ hc_pos
  have hr₁_pos : 0 < p₁.equalDoseT γT m := by
    rw [equalDoseT_eq_quadRootT γT (by omega)]
    exact quadRootT_pos hp₁ hc_pos
  have hφT_eq₂ : p₂.φT (p₂.equalDoseT γT m) = γT / m := by
    rw [equalDoseT_eq_quadRootT γT (by omega)]
    exact φT_quadRootT hp₂ hc_pos.le
  have hφT_eq₁ : p₁.φT (p₁.equalDoseT γT m) = γT / m := by
    rw [equalDoseT_eq_quadRootT γT (by omega)]
    exact φT_quadRootT hp₁ hc_pos.le
  have hφT_lt : p₁.φT (p₂.equalDoseT γT m) < p₁.φT (p₁.equalDoseT γT m) := by
    rw [hφT_eq₁, ← hφT_eq₂]
    exact φT_lt_of_tumor_lt hαT hβT hlt hr₂_pos
  have hr_lt : p₂.equalDoseT γT m < p₁.equalDoseT γT m :=
    (φT_lt_φT hp₁ hr₂_pos.le hr₁_pos.le).mp hφT_lt
  have hφ0_lt : p₂.φ0 (p₂.equalDoseT γT m) < p₁.φ0 (p₁.equalDoseT γT m) := by
    rw [← φ0_eq_of_eq_OAR hα0 hβ0 hδ]
    exact (φ0_lt_φ0 hp₁ hr₂_pos.le hr₁_pos.le).mpr hr_lt
  rw [← hdMin_eq, ← φ0_eq_of_eq_OAR hα0 hβ0 hδ] at hcmp₂
  exact lt_of_le_of_lt hcmp₂ (mul_lt_mul_of_pos_left hφ0_lt hm_pos)

/-- In the hyperfractionated regime `\omega_\delta > 0` with `d_{\min} > 0`, the fraction count
returned by `solveP2` is nonincreasing in `\alpha_T` and `\beta_T`. -/
theorem solveP2_N_anti_tumor_of_ωδ_pos {p₁ p₂ : LQParams}
    (hp₁ : p₁.WellPosed) (hp₂ : p₂.WellPosed)
    (hα0 : p₁.α0 = p₂.α0) (hβ0 : p₁.β0 = p₂.β0) (hδ : p₁.δ = p₂.δ)
    (hdMin_eq : p₁.dMin = p₂.dMin) (hdMax_eq : p₁.dMax = p₂.dMax)
    (hdMin₁ : 0 < p₁.dMin) (hω₁ : 0 < p₁.ωδ) (hω₂ : 0 < p₂.ωδ)
    (hαT : p₁.αT ≤ p₂.αT) (hβT : p₁.βT ≤ p₂.βT) (γT : ℝ) :
    (p₂.solveP2 γT).1 ≤ (p₁.solveP2 γT).1 := by
  by_cases heq : p₁.αT = p₂.αT ∧ p₁.βT = p₂.βT
  · have hp_eq : p₁ = p₂ := by
      ext <;> simp [heq.1, heq.2, hα0, hβ0, hδ, hdMin_eq, hdMax_eq]
    rw [hp_eq]
  · have hlt : p₁.αT < p₂.αT ∨ p₁.βT < p₂.βT := by
      rcases eq_or_lt_of_le hαT with h1 | h1
      · rcases eq_or_lt_of_le hβT with h2 | h2
          <;> [exact False.elim (heq ⟨h1, h2⟩); exact Or.inr h2]
      · exact Or.inl h1
    exact solP2_N_le_of_lt_tumor_of_ωδ_pos hp₁ hp₂ hα0 hβ0 hδ hdMin_eq hdMax_eq hdMin₁ hω₁ hω₂
      hαT hβT hlt (isSolP2_solveP2 hp₁ hdMin₁ γT) (isSolP2_solveP2 hp₂ (hdMin_eq ▸ hdMin₁) γT)

/-- In the hyperfractionated regime `\omega_\delta > 0` with `d_{\min} > 0`, strictly increasing
`d_{\min}` guarantees `N_2 \le N_1` across all optimal schedules `(N_1, d_1)` at `p_1.dMin` and
`(N_2, d_2)` at `p_2.dMin`. -/
theorem solP2_N_le_of_lt_dMin_of_ωδ_pos {p₁ p₂ : LQParams}
    (hp₁ : p₁.WellPosed) (hp₂ : p₂.WellPosed)
    (hαT : p₁.αT = p₂.αT) (hβT : p₁.βT = p₂.βT)
    (hα0 : p₁.α0 = p₂.α0) (hβ0 : p₁.β0 = p₂.β0) (hδ : p₁.δ = p₂.δ)
    (hdMax_eq : p₁.dMax = p₂.dMax) (hdMin₁ : 0 < p₁.dMin) (hω₁ : 0 < p₁.ωδ)
    (hdMin_lt : p₁.dMin < p₂.dMin)
    {γT : ℝ} {N₁ N₂ : ℕ} {d₁ : Fin N₁ → ℝ} {d₂ : Fin N₂ → ℝ}
    (hsol₁ : p₁.IsSolP2 γT N₁ d₁) (hsol₂ : p₂.IsSolP2 γT N₂ d₂) :
    N₂ ≤ N₁ := by
  have hdMin₂ : 0 < p₂.dMin := lt_trans hdMin₁ hdMin_lt
  have hω₂ : 0 < p₂.ωδ := by rwa [ωδ_def, ← hαT, ← hβT, ← hα0, ← hβ0, ← hδ, ← ωδ_def]
  have hρ : p₂.ρT γT ≤ p₁.ρT γT := by
    rw [ρT_def, ρT_def]
    exact max_one_div_anti (φT_dMin_pos hp₁ hdMin₁)
      (φT_le_of_tumor_le hp₁ hαT.le hβT.le hdMin₁.le hdMin_lt.le)
  have hlam_eq : p₂.«λT» γT = p₁.«λT» γT := by
    rw [«λT_def», «λT_def», ← hdMax_eq, φT_eq_of_eq_tumor hαT hβT]
  refine solP2_N_le_of_strict_tie_of_ωδ_pos hp₂ hp₁ hdMin₂ hdMin₁ hω₂ hω₁ hρ (by rw [hlam_eq]) ?_
    hsol₂ hsol₁
  intro m _ _ _ hcmp₂
  have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hφ0_min_lt : p₁.φ0 p₁.dMin < p₂.φ0 p₂.dMin := by
    rw [← φ0_eq_of_eq_OAR hα0 hβ0 hδ]
    exact (φ0_lt_φ0 hp₁ hdMin₁.le hdMin₂.le).mpr hdMin_lt
  have hlt_lhs : ((m + 1 : ℕ) : ℝ) * p₁.φ0 p₁.dMin < ((m + 1 : ℕ) : ℝ) * p₂.φ0 p₂.dMin :=
    mul_lt_mul_of_pos_left hφ0_min_lt hm1_pos
  have heq_rhs : (m : ℝ) * p₂.φ0 (p₂.equalDoseT γT m) = (m : ℝ) * p₁.φ0 (p₁.equalDoseT γT m) := by
    rw [← φ0_eq_of_eq_OAR hα0 hβ0 hδ, equalDoseT_eq_of_eq_tumor hαT hβT]
  linarith

/-- In the hyperfractionated regime `\omega_\delta > 0` with `d_{\min} > 0`, the fraction count
returned by `solveP2` is nonincreasing in `d_{\min}`. -/
theorem solveP2_N_anti_dMin_of_ωδ_pos {p₁ p₂ : LQParams}
    (hp₁ : p₁.WellPosed) (hp₂ : p₂.WellPosed)
    (hαT : p₁.αT = p₂.αT) (hβT : p₁.βT = p₂.βT)
    (hα0 : p₁.α0 = p₂.α0) (hβ0 : p₁.β0 = p₂.β0) (hδ : p₁.δ = p₂.δ)
    (hdMax_eq : p₁.dMax = p₂.dMax) (hdMin₁ : 0 < p₁.dMin) (hω₁ : 0 < p₁.ωδ)
    (hdMin : p₁.dMin ≤ p₂.dMin) (γT : ℝ) :
    (p₂.solveP2 γT).1 ≤ (p₁.solveP2 γT).1 := by
  rcases eq_or_lt_of_le hdMin with hdMin_eq | hdMin_lt
  · have hp_eq : p₁ = p₂ := by
      ext <;> simp [hαT, hβT, hα0, hβ0, hδ, hdMin_eq, hdMax_eq]
    rw [hp_eq]
  · exact solP2_N_le_of_lt_dMin_of_ωδ_pos hp₁ hp₂ hαT hβT hα0 hβ0 hδ hdMax_eq hdMin₁ hω₁ hdMin_lt
      (isSolP2_solveP2 hp₁ hdMin₁ γT) (isSolP2_solveP2 hp₂ (lt_trans hdMin₁ hdMin_lt) γT)

end P2PosOmega

end Papers.arxiv_2102_08237.LQParams
