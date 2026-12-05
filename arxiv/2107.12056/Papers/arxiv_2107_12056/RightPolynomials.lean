module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Guo, Mahir Hadžić, Juhi Jang, Matthew
   Schrecker, "Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions",
   arXiv:2107.12056v1, https://arxiv.org/abs/2107.12056v1, DOI:
   https://doi.org/10.1007/s00205-022-01827-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Analysis.Polynomial.MultivariateBernstein
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Right-Continuation Auxiliary Polynomials for Self-Similar Euler-Poisson Flow

Algebraic and derivative identities (`\label{L:PMQM}`) together with certified multivariate
Bernstein positivity and negativity bounds (`\label{lemma:Qmintervalarithmetic}`,
`\label{app:Qm}`) for the auxiliary quantities $P_m(y, \rho, \omega)$ and
$Q_m(\omega, \mathcal{R})$ governing supersonic continuation to the right of a sonic point in the
self-similar polytropic Euler-Poisson system (`arxiv-2107.12056`).

## Main declarations

- `rightAuxP`: weighted auxiliary quantity $P_m(y, \rho, \omega)$ (`\label{def:Pm}`).
- `rightAuxQ`: reduced cubic polynomial $Q_m(\omega, \mathcal{R})$ in $\omega$ and
  linear function of $\mathcal{R}$ (`\label{def:Qm}`).
- `rightAuxQPlus`, `rightAuxQMinus`: sonic-envelope specializations
  $Q_m^+(\omega) = Q_m(\omega, 0)$ and $Q_m^-(\omega) = Q_m(\omega, \omega^2)$
  (`\label{def:Qmpm}`).
- `rho_deriv_identity_rightAuxP`, `hasDerivAt_rightAuxP_eq_rightAuxQ`,
  `lemma_pm_qm`: exact representation of $\frac{\rho' y}{\rho} + \frac{m}{2 - \gamma}$
  and evaluation of $P_m'(y_1)$ at roots $P_m(y_1) = 0$ along non-sonic Euler-Poisson trajectories
  (`\label{L:PMQM}`, `\label{eq:rho'identitym}`, `\label{eq:Pm'}`).
- `rightAuxQPlus_neg`, `rightAuxQMinus_strictAntiOn`,
  `rightAuxQMinus_left_endpoint`, `rightAuxQMinus_neg_of_lt_crit`,
  `rightAuxQMinus_neg_of_gt_ten_ninths`, `qm_pm_neg`,
  `not_rightAuxQMinus_neg_all`: negativity of $Q_m^+$ on the full parameter range
  $\gamma \in (1, \frac{4}{3})$, exact endpoint factorization and sharp negativity of $Q_m^-$
  (including the repaired uniform bound on $\gamma \in (\frac{10}{9}, \frac{4}{3})$ and the
  counterexample on $\gamma \in (1, \frac{10}{9}]$) (`\label{ineq:Qmmax}`).
- `rightAuxQPlus_critical_pos`, `rightAuxQMinus_critical_pos`,
  `qm_critical_pos`: strict positivity of $Q_{4/(4 - 3\gamma)}^\pm(\omega)$ on
  $[\frac{4 - 3\gamma}{3}, 2 - \gamma]$ for all $\gamma \in (1, \frac{4}{3})$
  (`\label{ineq:Qmmin}`).

## Source correspondence

All labels below refer to `Arxiv_v1.tex`:

- `\label{def:Pm}`: `rightAuxP`.
- `\label{def:Qm}`: `rightAuxQ`.
- `\label{def:Qmpm}`: `rightAuxQPlus`, `rightAuxQMinus`.
- `\label{L:PMQM}`, `\label{eq:rho'identitym}`, `\label{eq:Pm'}`:
  `rho_deriv_identity_rightAuxP`, `hasDerivAt_rightAuxP_eq_rightAuxQ`,
  `lemma_pm_qm`.
- `\label{lemma:Qmintervalarithmetic}`, `\label{ineq:Qmmax}`, `\label{ineq:Qmmin}`,
  `\label{app:Qm}`: `rightAuxQPlus_neg`,
  `rightAuxQMinus_neg_of_lt_crit`,
  `rightAuxQMinus_neg_of_gt_ten_ninths`, `qm_pm_neg`,
  `rightAuxQPlus_critical_pos`, `rightAuxQMinus_critical_pos`,
  `qm_critical_pos`.

## Formalization notes

- **`\label{lemma:Qmintervalarithmetic}` / `\label{ineq:Qmmax}` (`Arxiv_v1.tex` lines 1474–1476,
  3728–3750)**: Equation `(3.16)` asserts that for every $\gamma \in (1, \frac{4}{3})$ there exists
  $\delta_0 > 0$ such that both $Q_m^+(\omega) < 0$ and $Q_m^-(\omega) < 0$ for all
  $\omega \in [\frac{4 - 3\gamma}{3}, 2 - \gamma]$ and $m \in [1, \frac{2\gamma}{\gamma + 1} +
  \delta_0]$. While $Q_m^+(\omega) < 0$ holds for all $\gamma \in (1, \frac{4}{3})$ and
  $\partial_\omega Q_m^-(\omega) < 0$ holds on $[\frac{4 - 3\gamma}{3}, 2 - \gamma] \times
  [1, \frac{2\gamma}{\gamma + 1}]$, Appendix C.3 (`Step 2` for $Q_6 = Q_m^-$, lines 3728–3750)
  omits checking the left endpoint $\omega = \frac{4 - 3\gamma}{3}$ for $m > 1$. Exact evaluation
  gives $27(2 - \gamma)^2 Q_m^-(\frac{4 - 3\gamma}{3}) = (4 - 3\gamma)^2 m (((\gamma + 1)
  (4 - 3\gamma)) m - (5 - 3\gamma)(2 - \gamma))$, whose root $m_{\mathrm{crit}}(\gamma) =
  \frac{(5 - 3\gamma)(2 - \gamma)}{(\gamma + 1)(4 - 3\gamma)}$ satisfies
  $m_{\mathrm{crit}}(\gamma) - \frac{2\gamma}{\gamma + 1} =
  \frac{(\gamma - 1)(9\gamma - 10)}{(\gamma + 1)(4 - 3\gamma)}$. Consequently, for every
  $\gamma \in (1, \frac{10}{9}]$ the inequality $Q_m^-(\frac{4 - 3\gamma}{3}) < 0$ fails at
  $m = \frac{2\gamma}{\gamma + 1}$ (for example at $\gamma = \frac{21}{20}$,
  $\omega = \frac{17}{60}$, $m = \frac{42}{41}$, where $Q_m^-(\omega) = \frac{22253}{26641800} > 0$;
  see `not_rightAuxQMinus_neg_all`). We prove the unrestricted $Q_m^+ < 0$ theorem on
  $(1, \frac{4}{3})$ (`rightAuxQPlus_neg`), the sharp $Q_m^- < 0$ criterion for all
  $\gamma \in (1, \frac{4}{3})$ whenever $m < m_{\mathrm{crit}}(\gamma)$ or $Q_m^-(\omega_0) \le 0$
  with $\omega > \omega_0$ (`rightAuxQMinus_neg_of_lt_crit`,
  `rightAuxQMinus_neg_of_le_at_left`), and the repaired uniform $(3.16)$ bound on
  $\gamma \in (\frac{10}{9}, \frac{4}{3})$ (`rightAuxQMinus_neg_of_gt_ten_ninths`,
  `qm_pm_neg`).
- **Appendix C.3 minor display/listing slips (`Arxiv_v1.tex` lines 3628–3630, 3678, 3760–3768,
  3783)**: In the printed Julia listings, `dQ1plus` writes `w^3`/`w^2` instead of `w^2`/`w`,
  `m(k,g)` writes `(g-1)` instead of `(g+1)` in the numerator constant term, and `G` is printed as
  `(4/3)..2` instead of `1..(4/3)`; in lines 3760–3768, the $\omega^2$ term of $Q_3$ and $Q_4$
  writes coefficient $2$ instead of $m = 4$ in $-\frac{m(\gamma - 1)}{2 - \gamma}\omega^2$. None of
  these affect the mathematical truth of `(3.17)`: all four Taylor coefficients at
  $\omega = \frac{4 - 3\gamma}{3}$ of the exact functions $Q_{4/(4 - 3\gamma)}^\pm$ are strictly
  positive on $[1, \frac{4}{3}]$.
-/

@[expose] public section

namespace Papers.arxiv_2107_12056

section Definitions

/-- Weighted auxiliary quantity $P_m(y, \rho, \omega)$ used to propagate upper and lower bounds on
$\frac{\rho' y}{\rho}$ to the right of a sonic point. -/
noncomputable def rightAuxP (γ m y ρ ω : ℝ) : ℝ :=
  -((4 - m - 2 * γ) / (2 - γ)) * y ^ (2 / (2 - γ)) * ω ^ 2 -
    (γ - 1) * y ^ (2 / (2 - γ)) * (ω + (2 - γ)) -
    (m / (2 - γ)) * γ * (y ^ (2 / (2 - γ)) * ρ) ^ (γ - 1) +
    4 * Real.pi * y ^ (2 / (2 - γ)) * ω * ρ / (4 - 3 * γ)

theorem rightAuxP_def (γ m y ρ ω : ℝ) :
    rightAuxP γ m y ρ ω =
      -((4 - m - 2 * γ) / (2 - γ)) * y ^ (2 / (2 - γ)) * ω ^ 2 -
        (γ - 1) * y ^ (2 / (2 - γ)) * (ω + (2 - γ)) -
        (m / (2 - γ)) * γ * (y ^ (2 / (2 - γ)) * ρ) ^ (γ - 1) +
        4 * Real.pi * y ^ (2 / (2 - γ)) * ω * ρ / (4 - 3 * γ) := rfl

/-- Reduced polynomial $Q_m(\omega, \mathcal{R})$ governing $P_m'(y_1)$ at roots $P_m(y_1) = 0$
along non-sonic trajectories of the self-similar Euler-Poisson system. -/
noncomputable def rightAuxQ (γ m ω R : ℝ) : ℝ :=
  (1 - ω / (2 - γ)) *
      (-((4 - m - 2 * γ) / (2 - γ)) * (4 - 3 * γ) * ω ^ 2 +
        (γ - 1) * (4 - 3 * γ) * (2 - γ)) -
    2 * (4 - m - 2 * γ) * (m - 1) * ω ^ 3 / (2 - γ) ^ 2 -
    m * (γ - 1) / (2 - γ) * ω ^ 2 - 2 * (γ - 1) * ω +
    R * (m / (2 - γ) ^ 2) *
      ((4 - 3 * γ) * (2 - γ) - ω * (4 - 3 * γ + (γ - 1) * (2 - m)))

theorem rightAuxQ_def (γ m ω R : ℝ) :
    rightAuxQ γ m ω R =
      (1 - ω / (2 - γ)) *
          (-((4 - m - 2 * γ) / (2 - γ)) * (4 - 3 * γ) * ω ^ 2 +
            (γ - 1) * (4 - 3 * γ) * (2 - γ)) -
        2 * (4 - m - 2 * γ) * (m - 1) * ω ^ 3 / (2 - γ) ^ 2 -
        m * (γ - 1) / (2 - γ) * ω ^ 2 - 2 * (γ - 1) * ω +
        R * (m / (2 - γ) ^ 2) *
          ((4 - 3 * γ) * (2 - γ) - ω * (4 - 3 * γ + (γ - 1) * (2 - m))) := rfl

/-- Upper-envelope specialization $Q_m^+(\omega) = Q_m(\omega, 0)$ at $\mathcal{R} = 0$. -/
noncomputable def rightAuxQPlus (γ m ω : ℝ) : ℝ :=
  rightAuxQ γ m ω 0

theorem rightAuxQPlus_def (γ m ω : ℝ) :
    rightAuxQPlus γ m ω = rightAuxQ γ m ω 0 := rfl

/-- Sonic-envelope specialization $Q_m^-(\omega) = Q_m(\omega, \omega^2)$ at
$\mathcal{R} = \omega^2$. -/
noncomputable def rightAuxQMinus (γ m ω : ℝ) : ℝ :=
  rightAuxQ γ m ω (ω ^ 2)

theorem rightAuxQMinus_def (γ m ω : ℝ) :
    rightAuxQMinus γ m ω = rightAuxQ γ m ω (ω ^ 2) := rfl

@[simp, grind =]
theorem rightAuxQPlus_zero_omega (γ m : ℝ) :
    rightAuxQPlus γ m 0 = (γ - 1) * (4 - 3 * γ) * (2 - γ) := by
  simp only [rightAuxQPlus, rightAuxQ, zero_div, sub_zero, one_mul, sq, mul_zero, zero_add,
    zero_mul, add_zero]
  ring

@[simp, grind =]
theorem rightAuxQMinus_zero_omega (γ m : ℝ) :
    rightAuxQMinus γ m 0 = (γ - 1) * (4 - 3 * γ) * (2 - γ) := by
  simp only [rightAuxQMinus, rightAuxQ, zero_div, sub_zero, one_mul, sq, mul_zero, zero_add,
    zero_mul, add_zero]
  ring

/-- Because $\mathcal{R} \mapsto Q_m(\omega, \mathcal{R})$ is affine on $[0, \omega^2]$, its value
for $\mathcal{R} \in [0, \omega^2]$ lies above $\min(Q_m^+(\omega), Q_m^-(\omega))$. -/
theorem min_le_rightAuxQ {γ m ω R : ℝ} (hR0 : 0 ≤ R) (hRω : R ≤ ω ^ 2) :
    min (rightAuxQPlus γ m ω) (rightAuxQMinus γ m ω) ≤ rightAuxQ γ m ω R := by
  by_cases hω : ω = 0
  · subst hω
    have hR : R = 0 := le_antisymm (by simpa using hRω) hR0
    subst hR
    simp [rightAuxQPlus, rightAuxQMinus]
  · have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
    set t : ℝ := R / ω ^ 2
    have ht0 : 0 ≤ t := div_nonneg hR0 hω2.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hω2).mpr hRω)
    have hconv : rightAuxQ γ m ω R =
        (1 - t) * rightAuxQPlus γ m ω + t * rightAuxQMinus γ m ω := by
      simp only [t, rightAuxQPlus, rightAuxQMinus, rightAuxQ]
      field_simp [hω2.ne']
      ring
    rw [hconv]
    calc min (rightAuxQPlus γ m ω) (rightAuxQMinus γ m ω)
        = (1 - t) * min (rightAuxQPlus γ m ω) (rightAuxQMinus γ m ω) +
            t * min (rightAuxQPlus γ m ω) (rightAuxQMinus γ m ω) := by ring
      _ ≤ (1 - t) * rightAuxQPlus γ m ω + t * rightAuxQMinus γ m ω :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ht1)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) ht0)

/-- Because $\mathcal{R} \mapsto Q_m(\omega, \mathcal{R})$ is affine on $[0, \omega^2]$, its value
for $\mathcal{R} \in [0, \omega^2]$ lies below $\max(Q_m^+(\omega), Q_m^-(\omega))$. -/
theorem rightAuxQ_le_max {γ m ω R : ℝ} (hR0 : 0 ≤ R) (hRω : R ≤ ω ^ 2) :
    rightAuxQ γ m ω R ≤ max (rightAuxQPlus γ m ω) (rightAuxQMinus γ m ω) := by
  by_cases hω : ω = 0
  · subst hω
    have hR : R = 0 := le_antisymm (by simpa using hRω) hR0
    subst hR
    simp [rightAuxQPlus, rightAuxQMinus]
  · have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
    set t : ℝ := R / ω ^ 2
    have ht0 : 0 ≤ t := div_nonneg hR0 hω2.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hω2).mpr hRω)
    have hconv : rightAuxQ γ m ω R =
        (1 - t) * rightAuxQPlus γ m ω + t * rightAuxQMinus γ m ω := by
      simp only [t, rightAuxQPlus, rightAuxQMinus, rightAuxQ]
      field_simp [hω2.ne']
      ring
    rw [hconv]
    calc (1 - t) * rightAuxQPlus γ m ω + t * rightAuxQMinus γ m ω
        ≤ (1 - t) * max (rightAuxQPlus γ m ω) (rightAuxQMinus γ m ω) +
            t * max (rightAuxQPlus γ m ω) (rightAuxQMinus γ m ω) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
      _ = max (rightAuxQPlus γ m ω) (rightAuxQMinus γ m ω) := by ring

end Definitions

section ODEIdentities

private lemma rpow_scale_mul {γ y : ℝ} (hγ2 : γ < 2) (hy : 0 < y) :
    y ^ (-2 * (γ - 1) / (2 - γ)) * y ^ (2 / (2 - γ)) = y ^ 2 := by
  have h2γ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ2.ne'
  rw [← Real.rpow_add hy]
  have hexp : -2 * (γ - 1) / (2 - γ) + 2 / (2 - γ) = (2 : ℝ) := by
    field_simp [h2γ]
    ring
  rw [hexp, Real.rpow_two]

private lemma weighted_rpow_eq {γ y ρ : ℝ} (hγ2 : γ < 2) (hy : 0 < y) (hρ : 0 ≤ ρ) :
    (y ^ (2 / (2 - γ)) * ρ) ^ (γ - 1) = y ^ (2 / (2 - γ)) * (ρ ^ (γ - 1) / y ^ 2) := by
  have hy_pos : 0 < y ^ (2 / (2 - γ)) := Real.rpow_pos_of_pos hy _
  rw [Real.mul_rpow hy_pos.le hρ, ← Real.rpow_mul hy.le]
  have h2γ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ2.ne'
  have hexp : 2 / (2 - γ) * (γ - 1) + 2 = 2 / (2 - γ) := by
    field_simp [h2γ]
    ring
  have hy2 : y ^ (2 / (2 - γ) * (γ - 1)) * y ^ 2 = y ^ (2 / (2 - γ)) := by
    rw [← Real.rpow_two, ← Real.rpow_add hy, hexp]
  have hy2_ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
  rw [← hy2]
  field_simp [hy2_ne]

/-- At any non-sonic point $y > 0$ with $\rho > 0$ where $\rho'$ satisfies the first self-similar
Euler-Poisson equation, $\frac{\rho' y}{\rho} + \frac{m}{2 - \gamma}$ equals
$y^{-2(\gamma - 1)/(2 - \gamma)} \frac{P_m(y, \rho, \omega)}{y^2 \omega^2 -
\gamma \rho^{\gamma - 1}}$. -/
theorem rho_deriv_identity_rightAuxP {γ m y ρ ω ρ' : ℝ}
    (hγ2 : γ < 2) (hγ43 : γ < 4 / 3) (hy : 0 < y) (hρ : 0 < ρ)
    (hsonic : y ^ 2 * ω ^ 2 - γ * ρ ^ (γ - 1) ≠ 0)
    (hρ' : ρ' = y * ρ *
        (2 * ω ^ 2 + (γ - 1) * ω - 4 * Real.pi * ρ * ω / (4 - 3 * γ) + (γ - 1) * (2 - γ)) /
        (γ * ρ ^ (γ - 1) - y ^ 2 * ω ^ 2)) :
    ρ' * y / ρ + m / (2 - γ) =
      y ^ (-2 * (γ - 1) / (2 - γ)) * rightAuxP γ m y ρ ω /
        (y ^ 2 * ω ^ 2 - γ * ρ ^ (γ - 1)) := by
  have h2γ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ2.ne'
  have h43 : 4 - 3 * γ ≠ 0 := by linarith
  have hsonic' : γ * ρ ^ (γ - 1) - y ^ 2 * ω ^ 2 ≠ 0 := by
    intro h
    exact hsonic (by linarith)
  have hscale := rpow_scale_mul hγ2 hy
  have hw := weighted_rpow_eq hγ2 hy hρ.le
  rw [hρ', rightAuxP, hw]
  have hmul : y ^ (-2 * (γ - 1) / (2 - γ)) *
      (-((4 - m - 2 * γ) / (2 - γ)) * y ^ (2 / (2 - γ)) * ω ^ 2 -
        (γ - 1) * y ^ (2 / (2 - γ)) * (ω + (2 - γ)) -
        m / (2 - γ) * γ * (y ^ (2 / (2 - γ)) * (ρ ^ (γ - 1) / y ^ 2)) +
        4 * Real.pi * y ^ (2 / (2 - γ)) * ω * ρ / (4 - 3 * γ)) =
      -((4 - m - 2 * γ) / (2 - γ)) * y ^ 2 * ω ^ 2 -
        (γ - 1) * y ^ 2 * (ω + (2 - γ)) -
        m / (2 - γ) * γ * ρ ^ (γ - 1) +
        4 * Real.pi * y ^ 2 * ω * ρ / (4 - 3 * γ) := by
    have hy2_ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
    calc y ^ (-2 * (γ - 1) / (2 - γ)) *
          (-((4 - m - 2 * γ) / (2 - γ)) * y ^ (2 / (2 - γ)) * ω ^ 2 -
            (γ - 1) * y ^ (2 / (2 - γ)) * (ω + (2 - γ)) -
            m / (2 - γ) * γ * (y ^ (2 / (2 - γ)) * (ρ ^ (γ - 1) / y ^ 2)) +
            4 * Real.pi * y ^ (2 / (2 - γ)) * ω * ρ / (4 - 3 * γ))
        = (y ^ (-2 * (γ - 1) / (2 - γ)) * y ^ (2 / (2 - γ))) *
          (-((4 - m - 2 * γ) / (2 - γ)) * ω ^ 2 -
            (γ - 1) * (ω + (2 - γ)) -
            m / (2 - γ) * γ * (ρ ^ (γ - 1) / y ^ 2) +
            4 * Real.pi * ω * ρ / (4 - 3 * γ)) := by ring
      _ = y ^ 2 *
          (-((4 - m - 2 * γ) / (2 - γ)) * ω ^ 2 -
            (γ - 1) * (ω + (2 - γ)) -
            m / (2 - γ) * γ * (ρ ^ (γ - 1) / y ^ 2) +
            4 * Real.pi * ω * ρ / (4 - 3 * γ)) := by rw [hscale]
      _ = -((4 - m - 2 * γ) / (2 - γ)) * y ^ 2 * ω ^ 2 -
            (γ - 1) * y ^ 2 * (ω + (2 - γ)) -
            m / (2 - γ) * γ * ρ ^ (γ - 1) +
            4 * Real.pi * y ^ 2 * ω * ρ / (4 - 3 * γ) := by
          field_simp [hy2_ne]
  rw [hmul]
  have hden : γ * ρ ^ (γ - 1) - y ^ 2 * ω ^ 2 = -(y ^ 2 * ω ^ 2 - γ * ρ ^ (γ - 1)) := by ring
  rw [hden]
  field_simp [hρ.ne', h2γ, h43, hsonic]
  ring

/-- At any non-sonic point $y_1 > 0$ with $\rho(y_1) > 0$ and $\omega(y_1) \ne 0$ where $(\rho,
\omega)$ is differentiable, satisfies the self-similar Euler-Poisson ODEs at $y_1$, and vanishes at
$P_m(y_1, \rho(y_1), \omega(y_1)) = 0$, the composite function $y \mapsto P_m(y, \rho(y),
\omega(y))$ has derivative $\frac{y_1^{2/(2 - \gamma)}}{y_1 \omega(y_1)} Q_m(\omega(y_1),
\frac{\gamma \rho(y_1)^{\gamma - 1}}{y_1^2})$ at $y_1$. -/
theorem hasDerivAt_rightAuxP_eq_rightAuxQ {γ m y₁ ρ' ω' : ℝ} {ρ ω : ℝ → ℝ}
    (hγ2 : γ < 2) (hγ43 : γ < 4 / 3) (hy₁ : 0 < y₁) (hρ : 0 < ρ y₁) (hω : ω y₁ ≠ 0)
    (hsonic : y₁ ^ 2 * (ω y₁) ^ 2 - γ * (ρ y₁) ^ (γ - 1) ≠ 0)
    (hdρ : HasDerivAt ρ ρ' y₁) (hdω : HasDerivAt ω ω' y₁)
    (hρ' : ρ' = y₁ * ρ y₁ *
        (2 * (ω y₁) ^ 2 + (γ - 1) * ω y₁ - 4 * Real.pi * ρ y₁ * ω y₁ / (4 - 3 * γ) +
          (γ - 1) * (2 - γ)) /
        (γ * (ρ y₁) ^ (γ - 1) - y₁ ^ 2 * (ω y₁) ^ 2))
    (hω' : ω' = (4 - 3 * γ - 3 * ω y₁) / y₁ -
        y₁ * ω y₁ *
          (2 * (ω y₁) ^ 2 + (γ - 1) * ω y₁ - 4 * Real.pi * ρ y₁ * ω y₁ / (4 - 3 * γ) +
            (γ - 1) * (2 - γ)) /
          (γ * (ρ y₁) ^ (γ - 1) - y₁ ^ 2 * (ω y₁) ^ 2))
    (hPm0 : rightAuxP γ m y₁ (ρ y₁) (ω y₁) = 0) :
    HasDerivAt (fun y ↦ rightAuxP γ m y (ρ y) (ω y))
      (y₁ ^ (2 / (2 - γ)) / (y₁ * ω y₁) *
        rightAuxQ γ m (ω y₁) (γ * (ρ y₁) ^ (γ - 1) / y₁ ^ 2)) y₁ := by
  have h2γ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ2.ne'
  have h43 : 4 - 3 * γ ≠ 0 := by linarith
  set Y : ℝ := y₁ ^ (2 / (2 - γ))
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hy₁ _
  have hdY : HasDerivAt (fun y : ℝ ↦ y ^ (2 / (2 - γ))) (2 / (2 - γ) * (Y / y₁)) y₁ := by
    have h := Real.hasDerivAt_rpow_const (p := 2 / (2 - γ)) (x := y₁) (Or.inl hy₁.ne')
    rw [Real.rpow_sub_one hy₁.ne'] at h
    simpa only [one_mul, mul_comm (Y / y₁) (2 / (2 - γ))] using h
  set u : ℝ → ℝ := fun y ↦ y ^ (2 / (2 - γ)) * ρ y
  have hu_pos : 0 < u y₁ := mul_pos hY_pos hρ
  have hdu : HasDerivAt u (2 / (2 - γ) * (Y / y₁) * ρ y₁ + Y * ρ') y₁ := hdY.mul hdρ
  have hdu_pow : HasDerivAt (fun y ↦ (u y) ^ (γ - 1))
      ((γ - 1) * ((u y₁) ^ (γ - 1) / u y₁) *
        (2 / (2 - γ) * (Y / y₁) * ρ y₁ + Y * ρ')) y₁ := by
    have h := hdu.rpow_const (p := γ - 1) (Or.inl hu_pos.ne')
    rw [Real.rpow_sub_one hu_pos.ne'] at h
    exact h.congr_deriv (by ring)
  have hdω2 : HasDerivAt (fun y ↦ (ω y) ^ 2) (2 * ω y₁ * ω') y₁ :=
    (hdω.fun_pow 2).congr_deriv (by ring)
  have hd_t1 : HasDerivAt
      (fun y ↦ -((4 - m - 2 * γ) / (2 - γ)) * y ^ (2 / (2 - γ)) * (ω y) ^ 2)
      ((-((4 - m - 2 * γ) / (2 - γ)) * (2 / (2 - γ) * (Y / y₁))) * (ω y₁) ^ 2 +
        (-((4 - m - 2 * γ) / (2 - γ)) * Y) * (2 * ω y₁ * ω')) y₁ :=
    (hdY.const_mul (-((4 - m - 2 * γ) / (2 - γ)))).mul hdω2
  have hd_t2 : HasDerivAt
      (fun y ↦ (γ - 1) * y ^ (2 / (2 - γ)) * (ω y + (2 - γ)))
      (((γ - 1) * (2 / (2 - γ) * (Y / y₁))) * (ω y₁ + (2 - γ)) +
        ((γ - 1) * Y) * ω') y₁ :=
    (hdY.const_mul (γ - 1)).mul (hdω.add_const (2 - γ))
  have hd_t3 : HasDerivAt
      (fun y ↦ m / (2 - γ) * γ * (u y) ^ (γ - 1))
      (m / (2 - γ) * γ *
        ((γ - 1) * ((u y₁) ^ (γ - 1) / u y₁) *
          (2 / (2 - γ) * (Y / y₁) * ρ y₁ + Y * ρ'))) y₁ :=
    hdu_pow.const_mul (m / (2 - γ) * γ)
  have hd_t4 : HasDerivAt
      (fun y ↦ 4 * Real.pi * y ^ (2 / (2 - γ)) * ω y * ρ y / (4 - 3 * γ))
      ((((4 * Real.pi * (2 / (2 - γ) * (Y / y₁))) * ω y₁ +
          (4 * Real.pi * Y) * ω') * ρ y₁ +
        (4 * Real.pi * Y * ω y₁) * ρ') / (4 - 3 * γ)) y₁ :=
    (((hdY.const_mul (4 * Real.pi)).mul hdω).mul hdρ).div_const (4 - 3 * γ)
  have hd_all : HasDerivAt (fun y ↦ rightAuxP γ m y (ρ y) (ω y))
      (((-((4 - m - 2 * γ) / (2 - γ)) * (2 / (2 - γ) * (Y / y₁))) * (ω y₁) ^ 2 +
          (-((4 - m - 2 * γ) / (2 - γ)) * Y) * (2 * ω y₁ * ω')) -
        (((γ - 1) * (2 / (2 - γ) * (Y / y₁))) * (ω y₁ + (2 - γ)) +
          ((γ - 1) * Y) * ω') -
        (m / (2 - γ) * γ *
          ((γ - 1) * ((u y₁) ^ (γ - 1) / u y₁) *
            (2 / (2 - γ) * (Y / y₁) * ρ y₁ + Y * ρ'))) +
        ((((4 * Real.pi * (2 / (2 - γ) * (Y / y₁))) * ω y₁ +
            (4 * Real.pi * Y) * ω') * ρ y₁ +
          (4 * Real.pi * Y * ω y₁) * ρ') / (4 - 3 * γ))) y₁ := by
    simpa only [rightAuxP, u] using ((hd_t1.fun_sub hd_t2).fun_sub hd_t3).fun_add hd_t4
  refine hd_all.congr_deriv ?_
  have hρ_rel : ρ' * y₁ / ρ y₁ + m / (2 - γ) = 0 := by
    have hid := rho_deriv_identity_rightAuxP (m := m) hγ2 hγ43 hy₁ hρ hsonic hρ'
    rw [hPm0, mul_zero, zero_div] at hid
    exact hid
  have hρ'_eq : ρ' = -(m / (2 - γ)) * ρ y₁ / y₁ := by
    have h1 : ρ' * y₁ / ρ y₁ = -(m / (2 - γ)) := by linarith
    field_simp [hy₁.ne', hρ.ne'] at h1 ⊢
    linarith
  have hω'_eq : ω' = (4 - 3 * γ - 3 * ω y₁) / y₁ - ω y₁ / ρ y₁ * ρ' := by
    rw [hω', hρ']
    have hsonic' : γ * (ρ y₁) ^ (γ - 1) - y₁ ^ 2 * (ω y₁) ^ 2 ≠ 0 := by
      intro h; exact hsonic (by linarith)
    field_simp [hy₁.ne', hρ.ne', hsonic']
  set R_val : ℝ := γ * (ρ y₁) ^ (γ - 1) / y₁ ^ 2
  have hu_eq : γ * (u y₁) ^ (γ - 1) = Y * R_val := by
    simp only [u, Y, R_val]
    rw [weighted_rpow_eq hγ2 hy₁ hρ.le]
    ring
  have hPm_scaled : 4 * Real.pi * ω y₁ * ρ y₁ / (4 - 3 * γ) =
      (4 - m - 2 * γ) / (2 - γ) * (ω y₁) ^ 2 + (γ - 1) * (ω y₁ + (2 - γ)) +
        m / (2 - γ) * R_val := by
    have hp := hPm0
    rw [rightAuxP] at hp
    change -((4 - m - 2 * γ) / (2 - γ)) * Y * (ω y₁) ^ 2 -
        (γ - 1) * Y * (ω y₁ + (2 - γ)) -
        m / (2 - γ) * γ * (u y₁) ^ (γ - 1) +
        4 * Real.pi * Y * ω y₁ * ρ y₁ / (4 - 3 * γ) = 0 at hp
    have hu_sub : m / (2 - γ) * γ * (u y₁) ^ (γ - 1) = m / (2 - γ) * (Y * R_val) := by
      rw [show m / (2 - γ) * γ * (u y₁) ^ (γ - 1) = m / (2 - γ) * (γ * (u y₁) ^ (γ - 1)) by ring,
        hu_eq]
    rw [hu_sub] at hp
    have hp2 : Y * (-((4 - m - 2 * γ) / (2 - γ)) * (ω y₁) ^ 2 -
        (γ - 1) * (ω y₁ + (2 - γ)) - m / (2 - γ) * R_val +
        4 * Real.pi * ω y₁ * ρ y₁ / (4 - 3 * γ)) = 0 := by
      calc Y * (-((4 - m - 2 * γ) / (2 - γ)) * (ω y₁) ^ 2 -
            (γ - 1) * (ω y₁ + (2 - γ)) - m / (2 - γ) * R_val +
            4 * Real.pi * ω y₁ * ρ y₁ / (4 - 3 * γ))
          = -((4 - m - 2 * γ) / (2 - γ)) * Y * (ω y₁) ^ 2 -
            (γ - 1) * Y * (ω y₁ + (2 - γ)) - m / (2 - γ) * (Y * R_val) +
            4 * Real.pi * Y * ω y₁ * ρ y₁ / (4 - 3 * γ) := by ring
        _ = 0 := hp
    rcases mul_eq_zero.mp hp2 with hY0 | hinner
    · exact absurd hY0 hY_pos.ne'
    · linarith
  have hu_simp_term : m / (2 - γ) * γ *
      ((γ - 1) * ((u y₁) ^ (γ - 1) / u y₁) *
        (2 / (2 - γ) * (Y / y₁) * ρ y₁ + Y * ρ')) =
      m / (2 - γ) * (γ - 1) * Y * R_val * (2 / (2 - γ) / y₁ + ρ' / ρ y₁) := by
    have h1 : γ * ((u y₁) ^ (γ - 1) / u y₁) = Y * R_val / (Y * ρ y₁) := by
      change γ * ((u y₁) ^ (γ - 1) / (Y * ρ y₁)) = _
      rw [← mul_div_assoc, hu_eq]
    calc m / (2 - γ) * γ *
          ((γ - 1) * ((u y₁) ^ (γ - 1) / u y₁) *
            (2 / (2 - γ) * (Y / y₁) * ρ y₁ + Y * ρ'))
        = m / (2 - γ) * (γ - 1) * (γ * ((u y₁) ^ (γ - 1) / u y₁)) *
            (2 / (2 - γ) * (Y / y₁) * ρ y₁ + Y * ρ') := by ring
      _ = m / (2 - γ) * (γ - 1) * (Y * R_val / (Y * ρ y₁)) *
            (2 / (2 - γ) * (Y / y₁) * ρ y₁ + Y * ρ') := by rw [h1]
      _ = m / (2 - γ) * (γ - 1) * Y * R_val * (2 / (2 - γ) / y₁ + ρ' / ρ y₁) := by
          field_simp [hY_pos.ne', hρ.ne', hy₁.ne']
  rw [hu_simp_term, rightAuxQ]
  change _ = Y / (y₁ * ω y₁) *
    ((1 - ω y₁ / (2 - γ)) *
        (-((4 - m - 2 * γ) / (2 - γ)) * (4 - 3 * γ) * (ω y₁) ^ 2 +
          (γ - 1) * (4 - 3 * γ) * (2 - γ)) -
      2 * (4 - m - 2 * γ) * (m - 1) * (ω y₁) ^ 3 / (2 - γ) ^ 2 -
      m * (γ - 1) / (2 - γ) * (ω y₁) ^ 2 - 2 * (γ - 1) * ω y₁ +
      R_val * (m / (2 - γ) ^ 2) *
        ((4 - 3 * γ) * (2 - γ) - ω y₁ * (4 - 3 * γ + (γ - 1) * (2 - m))))
  have hpi3 : 4 * Real.pi * Y * ω y₁ * ρ' =
      (4 * Real.pi * ω y₁ * ρ y₁) * (Y * (ρ' / ρ y₁)) := by
    field_simp [hρ.ne']
  have hsplit : ((4 * Real.pi * (2 / (2 - γ) * (Y / y₁)) * ω y₁ +
      4 * Real.pi * Y * ω') * ρ y₁ + 4 * Real.pi * Y * ω y₁ * ρ') / (4 - 3 * γ) =
      (4 * Real.pi * ω y₁ * ρ y₁ / (4 - 3 * γ)) *
        (2 / (2 - γ) * (Y / y₁) + Y * (ω' / ω y₁) + Y * (ρ' / ρ y₁)) := by
    have hω_div : 4 * Real.pi * Y * ω' * ρ y₁ =
        (4 * Real.pi * ω y₁ * ρ y₁) * (Y * (ω' / ω y₁)) := by
      field_simp [hω]
    rw [add_mul, hω_div, hpi3]
    ring
  rw [hsplit, hPm_scaled, hω'_eq, hρ'_eq]
  field_simp [h2γ, hy₁.ne', hρ.ne', hω]
  ring

/-- Combined algebraic and derivative representation for $P_m$ and $Q_m$ along non-sonic
self-similar Euler-Poisson trajectories (`\label{L:PMQM}`). -/
theorem lemma_pm_qm {γ m y₁ ρ' ω' : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ43 : γ < 4 / 3) (hy₁ : 0 < y₁) (hρ : 0 < ρ y₁) (hω : ω y₁ ≠ 0)
    (hsonic : y₁ ^ 2 * (ω y₁) ^ 2 - γ * (ρ y₁) ^ (γ - 1) ≠ 0)
    (hdρ : HasDerivAt ρ ρ' y₁) (hdω : HasDerivAt ω ω' y₁)
    (hρ' : ρ' = y₁ * ρ y₁ *
        (2 * (ω y₁) ^ 2 + (γ - 1) * ω y₁ - 4 * Real.pi * ρ y₁ * ω y₁ / (4 - 3 * γ) +
          (γ - 1) * (2 - γ)) /
        (γ * (ρ y₁) ^ (γ - 1) - y₁ ^ 2 * (ω y₁) ^ 2))
    (hω' : ω' = (4 - 3 * γ - 3 * ω y₁) / y₁ -
        y₁ * ω y₁ *
          (2 * (ω y₁) ^ 2 + (γ - 1) * ω y₁ - 4 * Real.pi * ρ y₁ * ω y₁ / (4 - 3 * γ) +
            (γ - 1) * (2 - γ)) /
          (γ * (ρ y₁) ^ (γ - 1) - y₁ ^ 2 * (ω y₁) ^ 2)) :
    (ρ' * y₁ / ρ y₁ + m / (2 - γ) =
      y₁ ^ (-2 * (γ - 1) / (2 - γ)) * rightAuxP γ m y₁ (ρ y₁) (ω y₁) /
        (y₁ ^ 2 * (ω y₁) ^ 2 - γ * (ρ y₁) ^ (γ - 1))) ∧
    (rightAuxP γ m y₁ (ρ y₁) (ω y₁) = 0 →
      HasDerivAt (fun y ↦ rightAuxP γ m y (ρ y) (ω y))
        (y₁ ^ (2 / (2 - γ)) / (y₁ * ω y₁) *
          rightAuxQ γ m (ω y₁) (γ * (ρ y₁) ^ (γ - 1) / y₁ ^ 2)) y₁) := by
  have hγ2 : γ < 2 := by linarith [hγ1, hγ43]
  exact ⟨rho_deriv_identity_rightAuxP hγ2 hγ43 hy₁ hρ hsonic hρ',
    hasDerivAt_rightAuxP_eq_rightAuxQ hγ2 hγ43 hy₁ hρ hω hsonic hdρ hdω hρ' hω'⟩

end ODEIdentities

section BernsteinCertificates

open Polynomial

private lemma hasDerivAt_cubic (a₀ a₁ a₂ a₃ x : ℝ) :
    HasDerivAt (fun w ↦ a₀ + a₁ * w + a₂ * w ^ 2 + a₃ * w ^ 3)
      (a₁ + 2 * a₂ * x + 3 * a₃ * x ^ 2) x := by
  have h1 : HasDerivAt (fun w : ℝ ↦ a₀ + a₁ * w) a₁ x := by
    simpa using (hasDerivAt_id x).const_mul a₁ |>.const_add a₀
  have h2 : HasDerivAt (fun w : ℝ ↦ a₂ * w ^ 2) (2 * a₂ * x) x :=
    (((hasDerivAt_id x).fun_pow 2).const_mul a₂).congr_deriv (by dsimp; ring)
  have h3 : HasDerivAt (fun w : ℝ ↦ a₃ * w ^ 3) (3 * a₃ * x ^ 2) x :=
    (((hasDerivAt_id x).fun_pow 3).const_mul a₃).congr_deriv (by dsimp; ring)
  exact (h1.fun_add h2).fun_add h3

private lemma lt_of_hasDerivAt_neg_on_Icc {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hab : a < b) (hneg : ∀ x ∈ Set.Icc a b, f' x < 0) :
    f b < f a := by
  have hcont : ContinuousOn f (Set.Icc a b) := fun x _ ↦ (hd x).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab hcont (fun x _ ↦ hd x)
  have hc_neg : f' c < 0 := hneg c (Set.Ioo_subset_Icc_self hc)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiv : (f b - f a) / (b - a) < 0 := hslope ▸ hc_neg
  have hsub : f b - f a < 0 := by
    rw [div_lt_iff₀ hba, zero_mul] at hdiv
    exact hdiv
  linarith

private lemma lt_of_hasDerivAt_pos_on_Icc {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hab : a < b) (hpos : ∀ x ∈ Set.Icc a b, 0 < f' x) :
    f a < f b := by
  have := lt_of_hasDerivAt_neg_on_Icc (f := fun x ↦ -f x) (f' := fun x ↦ -f' x)
    (fun x ↦ (hd x).fun_neg) hab (fun x hx ↦ neg_lt_zero.mpr (hpos x hx))
  linarith

private def certNegQ1Plus : List (List ℤ) :=
  [[32, -80, 94, -59, 15], [-24, 16, -4, 16, -9], [22, -7, -23, 12], [-12, 17, -6]]

private def certDerivQ1Plus : List (List ℤ) :=
  [[24, -16, 4, -16, 9], [-44, 14, 46, -24], [36, -51, 18]]

private def certNegDerivQ1Plus : List (List ℤ) :=
  [[-24, 16, -4, 16, -9], [44, -14, -46, 24], [-36, 51, -18]]

private def certQ1PlusEnd : List ℤ :=
  [18, -25, 9]

private def certNegW3Coeff : List (List ℤ) :=
  [[10, 4], [3, -4], [-7]]

private def certDmQ5Right : List (List ℤ) :=
  [[130, 172], [-81, -292], [-121, 120], [90]]

private def certDmwQ5Left : List (List ℤ) :=
  [[20, 16], [-12, -28], [-19, 12], [13]]

private def certQ5EndFactor : List (List ℤ) :=
  [[18, 8], [-7, -14], [-16, 6], [9]]

private def certNegP6Diff : List (List (List ℤ)) :=
  [[[24], [16, 36], [-1, -4, 3], [-2, -16, -3], [-9]],
   [[-28, -36], [-44, -38, -6], [8, 46, 6], [24]],
   [[27, 42, 3], [9, -30, -3], [-18]]]

private def certQ3T0 : List ℤ := [-72, 124, -36]
private def certQ3T1 : List ℤ := [264, -972, 1218, -549, 81]
private def certQ3T2 : List ℤ := [312, -1236, 1572, -720, 108]
private def certQ3T3 : List ℤ := [192, -680, 804, -360, 54]

private def certQ4T0 : List ℤ := [-24, 60, -12]
private def certQ4T1 : List ℤ := [312, -1044, 1254, -549, 81]
private def certQ4T2 : List ℤ := [264, -1188, 1572, -720, 108]
private def certQ4T3 : List ℤ := [144, -624, 792, -360, 54]

private lemma eval_certNegQ1Plus (γ ω : ℝ) (hγ2 : γ ≠ 2) :
    evalPoly2Int certNegQ1Plus (ω + γ) γ = -(2 - γ) ^ 2 * rightAuxQPlus γ 1 ω := by
  have h2γ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ2.symm
  simp only [certNegQ1Plus, evalPoly2Int_cons, evalPoly2Int_nil, evalPoly1Int_cons,
    evalPoly1Int_nil, rightAuxQPlus, rightAuxQ]
  field_simp [h2γ]
  ring

private lemma eval_certDerivQ1Plus (γ ω : ℝ) :
    evalPoly2Int certDerivQ1Plus (ω + γ) γ =
      -3 * (2 - γ) ^ 3 * (γ - 1) +
        2 * (-((γ - 1) * (2 - γ)) + (4 - 3 * γ) * (2 * γ - 3) * (2 - γ)) * ω +
        3 * (2 * γ - 3) * (3 * γ - 4) * ω ^ 2 := by
  simp only [certDerivQ1Plus, evalPoly2Int_cons, evalPoly2Int_nil, evalPoly1Int_cons,
    evalPoly1Int_nil]
  ring

private lemma eval_certNegDerivQ1Plus (γ ω : ℝ) :
    evalPoly2Int certNegDerivQ1Plus (ω + γ) γ = -evalPoly2Int certDerivQ1Plus (ω + γ) γ := by
  simp only [certNegDerivQ1Plus, certDerivQ1Plus, evalPoly2Int_cons, evalPoly2Int_nil,
    evalPoly1Int_cons, evalPoly1Int_nil]
  ring

private lemma q1Plus_scaled_eq (γ ω : ℝ) (hγ2 : γ ≠ 2) :
    (2 - γ) ^ 2 * rightAuxQPlus γ 1 ω =
      (4 - 3 * γ) * (2 - γ) ^ 3 * (γ - 1) + (-3 * (2 - γ) ^ 3 * (γ - 1)) * ω +
        (-((γ - 1) * (2 - γ)) + (4 - 3 * γ) * (2 * γ - 3) * (2 - γ)) * ω ^ 2 +
        (2 * γ - 3) * (3 * γ - 4) * ω ^ 3 := by
  have h2γ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ2.symm
  simp only [rightAuxQPlus, rightAuxQ]
  field_simp [h2γ]
  ring

private lemma hasDerivAt_q1Plus_scaled (γ x : ℝ) (hγ2 : γ ≠ 2) :
    HasDerivAt (fun ω ↦ (2 - γ) ^ 2 * rightAuxQPlus γ 1 ω)
      (evalPoly2Int certDerivQ1Plus (x + γ) γ) x := by
  have hfun : (fun ω ↦ (2 - γ) ^ 2 * rightAuxQPlus γ 1 ω) =
      fun ω ↦ (4 - 3 * γ) * (2 - γ) ^ 3 * (γ - 1) + (-3 * (2 - γ) ^ 3 * (γ - 1)) * ω +
        (-((γ - 1) * (2 - γ)) + (4 - 3 * γ) * (2 * γ - 3) * (2 - γ)) * ω ^ 2 +
        (2 * γ - 3) * (3 * γ - 4) * ω ^ 3 := funext (q1Plus_scaled_eq γ · hγ2)
  rw [hfun, eval_certDerivQ1Plus]
  exact (hasDerivAt_cubic _ _ _ _ x).congr_deriv (by ring)

private lemma rightAuxQPlus_one_neg {γ ω : ℝ}
    (hγ1 : 1 < γ) (hγ43 : γ < 4 / 3)
    (hω_lo : (4 - 3 * γ) / 3 ≤ ω) (hω_hi : ω ≤ 2 - γ) :
    rightAuxQPlus γ 1 ω < 0 := by
  have hγ2 : γ ≠ 2 := by linarith
  have h2γ_sq : 0 < (2 - γ) ^ 2 := sq_pos_of_pos (by linarith)
  suffices hscaled : (2 - γ) ^ 2 * rightAuxQPlus γ 1 ω < 0 by
    nlinarith
  have hv_lo : (4 : ℝ) / 3 ≤ ω + γ := by linarith
  have hv_hi : ω + γ ≤ 2 := by linarith
  by_cases hg1 : γ ≤ 51 / 50
  · by_cases hv : ω + γ ≤ 9 / 5
    · have hpos := evalPoly2Int_pos_of_checkBoxPos2Int (by decide) (by decide)
        (by decide) (by decide) (cs := certNegQ1Plus) (Dx := 15) (Lx := 20) (Hx := 27)
        (Dy := 50) (Ly := 50) (Hy := 51) (by decide)
        (x := ω + γ) (y := γ) (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
      rw [eval_certNegQ1Plus γ ω hγ2] at hpos
      linarith
    · push Not at hv
      have hend : (2 - γ) ^ 2 * rightAuxQPlus γ 1 (2 - γ) < 0 := by
        rw [q1Plus_scaled_eq γ (2 - γ) hγ2]
        have : (4 - 3 * γ) * (2 - γ) ^ 3 * (γ - 1) +
            (-3 * (2 - γ) ^ 3 * (γ - 1)) * (2 - γ) +
            (-((γ - 1) * (2 - γ)) + (4 - 3 * γ) * (2 * γ - 3) * (2 - γ)) * (2 - γ) ^ 2 +
            (2 * γ - 3) * (3 * γ - 4) * (2 - γ) ^ 3 =
            -3 * (γ - 1) * (2 - γ) ^ 3 := by ring
        rw [this]
        have h1 : 0 < γ - 1 := by linarith
        have h2 : 0 < (2 - γ) ^ 3 := pow_pos (by linarith) 3
        nlinarith
      rcases eq_or_lt_of_le hω_hi with rfl | hω_lt
      · exact hend
      · have hmono := lt_of_hasDerivAt_pos_on_Icc
          (fun x ↦ hasDerivAt_q1Plus_scaled γ x hγ2) hω_lt
          (fun x hx ↦ evalPoly2Int_pos_of_checkBoxPos2Int (by decide) (by decide)
            (by decide) (by decide) (cs := certDerivQ1Plus) (Dx := 5) (Lx := 9) (Hx := 10)
            (Dy := 50) (Ly := 50) (Hy := 51) (by decide)
            (x := x + γ) (y := γ) (by norm_num; linarith [hx.1]) (by norm_num; linarith [hx.2])
            (by norm_num; linarith) (by norm_num; linarith))
        linarith
  · push Not at hg1
    by_cases hg2 : γ ≤ 23 / 20
    · have hpos := evalPoly2Int_pos_of_checkBoxPos2Int (by decide) (by decide)
        (by decide) (by decide) (cs := certNegQ1Plus) (Dx := 3) (Lx := 4) (Hx := 6)
        (Dy := 100) (Ly := 102) (Hy := 115) (by decide)
        (x := ω + γ) (y := γ) (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
      rw [eval_certNegQ1Plus γ ω hγ2] at hpos
      linarith
    · push Not at hg2
      have hend : (2 - γ) ^ 2 * rightAuxQPlus γ 1 ((4 - 3 * γ) / 3) < 0 := by
        rw [q1Plus_scaled_eq γ ((4 - 3 * γ) / 3) hγ2]
        have hident : (4 - 3 * γ) * (2 - γ) ^ 3 * (γ - 1) +
            (-3 * (2 - γ) ^ 3 * (γ - 1)) * ((4 - 3 * γ) / 3) +
            (-((γ - 1) * (2 - γ)) + (4 - 3 * γ) * (2 * γ - 3) * (2 - γ)) *
              ((4 - 3 * γ) / 3) ^ 2 +
            (2 * γ - 3) * (3 * γ - 4) * ((4 - 3 * γ) / 3) ^ 3 =
            -((4 - 3 * γ) ^ 2 / 27) * evalPoly1Int certQ1PlusEnd γ := by
          simp only [certQ1PlusEnd, evalPoly1Int_cons, evalPoly1Int_nil]
          ring
        rw [hident]
        have hq := evalPoly1Int_pos_of_checkBoxPos1Int (by decide) (by decide)
          (cs := certQ1PlusEnd) (D := 60) (L := 69) (H := 80) (by decide)
          (x := γ) (by norm_num; linarith) (by norm_num; linarith)
        have h43_sq : 0 < (4 - 3 * γ) ^ 2 := sq_pos_of_pos (by linarith)
        nlinarith
      rcases eq_or_lt_of_le hω_lo with h_eq | hω_gt
      · rw [← h_eq]; exact hend
      · have hanti := lt_of_hasDerivAt_neg_on_Icc
          (fun x ↦ hasDerivAt_q1Plus_scaled γ x hγ2) hω_gt
          (fun x hx ↦ by
            have hp := evalPoly2Int_pos_of_checkBoxPos2Int (by decide) (by decide)
              (by decide) (by decide) (cs := certNegDerivQ1Plus) (Dx := 3) (Lx := 4) (Hx := 6)
              (Dy := 60) (Ly := 69) (Hy := 80) (by decide)
              (x := x + γ) (y := γ) (by norm_num; linarith [hx.1]) (by norm_num; linarith [hx.2])
              (by norm_num; linarith) (by norm_num; linarith)
            rw [eval_certNegDerivQ1Plus] at hp
            linarith)
        linarith

private lemma qmPlus_sub_q1Plus_scaled (γ m ω : ℝ) (hγ2 : γ ≠ 2) :
    (2 - γ) ^ 2 * rightAuxQPlus γ m ω - (2 - γ) ^ 2 * rightAuxQPlus γ 1 ω =
      (m - 1) * ω ^ 2 * ((2 * m + 7 * γ - 12) * ω + (5 - 4 * γ) * (2 - γ)) := by
  have h2γ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ2.symm
  simp only [rightAuxQPlus, rightAuxQ]
  field_simp [h2γ]
  ring

private lemma eval_certNegW3Coeff (γ k : ℝ) (hγ1 : -1 < γ) :
    evalPoly2Int certNegW3Coeff γ k =
      -(4 * (1 + (γ - 1) / (γ + 1) * k) + 7 * γ - 14) * (γ + 1) := by
  have hgp1 : γ + 1 ≠ 0 := by linarith
  simp only [certNegW3Coeff, evalPoly2Int_cons, evalPoly2Int_nil, evalPoly1Int_cons,
    evalPoly1Int_nil]
  field_simp [hgp1]
  ring

private lemma eval_certDmQ5Right (γ k : ℝ) (hγ1 : -1 < γ) :
    evalPoly2Int certDmQ5Right γ k =
      -30 * ((4 * (1 + (γ - 1) / (γ + 1) * k) + 7 * γ - 14) * (43 / 30 - γ) +
        (5 - 4 * γ) * (2 - γ)) * (γ + 1) := by
  have hgp1 : γ + 1 ≠ 0 := by linarith
  simp only [certDmQ5Right, evalPoly2Int_cons, evalPoly2Int_nil, evalPoly1Int_cons,
    evalPoly1Int_nil]
  field_simp [hgp1]
  ring

private lemma eval_certDmwQ5Left (γ k : ℝ) (hγ1 : -1 < γ) :
    evalPoly2Int certDmwQ5Left γ k =
      -(3 * (4 * (1 + (γ - 1) / (γ + 1) * k) + 7 * γ - 14) * (4 / 3 - γ) +
        2 * (5 - 4 * γ) * (2 - γ)) * (γ + 1) := by
  have hgp1 : γ + 1 ≠ 0 := by linarith
  simp only [certDmwQ5Left, evalPoly2Int_cons, evalPoly2Int_nil, evalPoly1Int_cons,
    evalPoly1Int_nil]
  field_simp [hgp1]
  ring

private lemma eval_certQ5EndFactor (γ k : ℝ) (hγ1 : -1 < γ) :
    evalPoly2Int certQ5EndFactor γ k =
      (26 + 9 * γ ^ 2 - 8 * (1 + (γ - 1) / (γ + 1) * k) +
        γ * (-31 + 6 * (1 + (γ - 1) / (γ + 1) * k))) * (γ + 1) := by
  have hgp1 : γ + 1 ≠ 0 := by linarith
  simp only [certQ5EndFactor, evalPoly2Int_cons, evalPoly2Int_nil, evalPoly1Int_cons,
    evalPoly1Int_nil]
  field_simp [hgp1]
  ring

private lemma rightAuxQPlus_neg_on_interval {γ m ω : ℝ}
    (hγ1 : 1 < γ) (hγ43 : γ < 4 / 3)
    (hm1 : 1 ≤ m) (hm_hi : m ≤ 2 * γ / (γ + 1))
    (hω_lo : (4 - 3 * γ) / 3 ≤ ω) (hω_hi : ω ≤ 2 - γ) :
    rightAuxQPlus γ m ω < 0 := by
  have hγ2 : γ ≠ 2 := by linarith
  have hgp1 : 0 < γ + 1 := by linarith
  have hgm1 : 0 < γ - 1 := by linarith
  have h2γ_sq : 0 < (2 - γ) ^ 2 := sq_pos_of_pos (by linarith)
  set k : ℝ := (m - 1) * (γ + 1) / (γ - 1)
  have hk0 : 0 ≤ k := div_nonneg (mul_nonneg (sub_nonneg.mpr hm1) hgp1.le) hgm1.le
  have hk1 : k ≤ 1 := by
    rw [div_le_one hgm1]
    have hm_sub : m - 1 ≤ (γ - 1) / (γ + 1) := by
      have : 2 * γ / (γ + 1) - 1 = (γ - 1) / (γ + 1) := by
        field_simp [hgp1.ne']
        ring
      linarith
    exact (le_div_iff₀ hgp1).mp hm_sub
  have hmk : 1 + (γ - 1) / (γ + 1) * (k / 2) = (m + 1) / 2 := by
    simp only [k]
    field_simp [hgp1.ne', hgm1.ne']
    ring
  have hmk_full : 1 + (γ - 1) / (γ + 1) * k = m := by
    simp only [k]
    field_simp [hgp1.ne', hgm1.ne']
    ring
  have hk2_0 : 0 ≤ k / 2 := by linarith
  have hk2_1 : k / 2 ≤ 1 := by linarith
  have hw3_neg : 2 * m + 7 * γ - 12 < 0 := by
    have hp := evalPoly2Int_pos_of_checkBoxPos2Int (by decide) (by decide)
      (by decide) (by decide) (cs := certNegW3Coeff) (Dx := 3) (Lx := 3) (Hx := 4)
      (Dy := 1) (Ly := 0) (Hy := 1) (by decide)
      (x := γ) (y := k / 2) (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
    rw [eval_certNegW3Coeff γ (k / 2) (by linarith), hmk] at hp
    have : -(4 * ((m + 1) / 2) + 7 * γ - 14) = -(2 * m + 7 * γ - 12) := by ring
    rw [this] at hp
    exact neg_pos.mp (pos_of_mul_pos_left hp hgp1.le)
  by_cases hω_split : 43 / 30 - γ ≤ ω
  · have hq1 := rightAuxQPlus_one_neg hγ1 hγ43 hω_lo hω_hi
    have hlin_neg : (2 * m + 7 * γ - 12) * ω + (5 - 4 * γ) * (2 - γ) < 0 := by
      have hp := evalPoly2Int_pos_of_checkBoxPos2Int (by decide) (by decide)
        (by decide) (by decide) (cs := certDmQ5Right) (Dx := 3) (Lx := 3) (Hx := 4)
        (Dy := 1) (Ly := 0) (Hy := 1) (by decide)
        (x := γ) (y := k / 2) (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
      rw [eval_certDmQ5Right γ (k / 2) (by linarith), hmk] at hp
      have h_at : (2 * m + 7 * γ - 12) * (43 / 30 - γ) + (5 - 4 * γ) * (2 - γ) < 0 := by
        have hpos_inner : 0 < -30 * ((4 * ((m + 1) / 2) + 7 * γ - 14) * (43 / 30 - γ) +
            (5 - 4 * γ) * (2 - γ)) := pos_of_mul_pos_left hp hgp1.le
        linarith
      nlinarith
    have hdiff_le : (2 - γ) ^ 2 * rightAuxQPlus γ m ω ≤ (2 - γ) ^ 2 * rightAuxQPlus γ 1 ω := by
      have hid := qmPlus_sub_q1Plus_scaled γ m ω hγ2
      have hm1_nn : 0 ≤ (m - 1) * ω ^ 2 := mul_nonneg (sub_nonneg.mpr hm1) (sq_nonneg ω)
      have hprod_le : (m - 1) * ω ^ 2 * ((2 * m + 7 * γ - 12) * ω + (5 - 4 * γ) * (2 - γ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hm1_nn hlin_neg.le
      linarith
    have hq1_sc : (2 - γ) ^ 2 * rightAuxQPlus γ 1 ω < 0 := mul_neg_of_pos_of_neg h2γ_sq hq1
    nlinarith
  · push Not at hω_split
    suffices hsc : (2 - γ) ^ 2 * rightAuxQPlus γ m ω < 0 by nlinarith
    have hend : (2 - γ) ^ 2 * rightAuxQPlus γ m ((4 - 3 * γ) / 3) < 0 := by
      have h2γ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ2.symm
      have hident : (2 - γ) ^ 2 * rightAuxQPlus γ m ((4 - 3 * γ) / 3) =
          -((4 - 3 * γ) ^ 2 * m / 27) *
            (26 + 9 * γ ^ 2 - 8 * m + γ * (-31 + 6 * m)) := by
        simp only [rightAuxQPlus, rightAuxQ]
        field_simp [h2γ]
        ring
      rw [hident]
      have hp := evalPoly2Int_pos_of_checkBoxPos2Int (by decide) (by decide)
        (by decide) (by decide) (cs := certQ5EndFactor) (Dx := 3) (Lx := 3) (Hx := 4)
        (Dy := 1) (Ly := 0) (Hy := 1) (by decide)
        (x := γ) (y := k) (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
      rw [eval_certQ5EndFactor γ k (by linarith), hmk_full] at hp
      have hfac : 0 < 26 + 9 * γ ^ 2 - 8 * m + γ * (-31 + 6 * m) :=
        pos_of_mul_pos_left hp hgp1.le
      have h43_pos : 0 < (4 - 3 * γ) ^ 2 * m / 27 := by
        have : 0 < (4 - 3 * γ) ^ 2 := sq_pos_of_pos (by linarith)
        positivity
      nlinarith
    rcases eq_or_lt_of_le hω_lo with h_eq | hω_gt
    · rw [← h_eq]; exact hend
    · set dQm : ℝ → ℝ := fun x ↦ evalPoly2Int certDerivQ1Plus (x + γ) γ +
          (m - 1) * x * (3 * (2 * m + 7 * γ - 12) * x + 2 * (5 - 4 * γ) * (2 - γ))
      have hd_qm : ∀ x, HasDerivAt (fun w ↦ (2 - γ) ^ 2 * rightAuxQPlus γ m w) (dQm x) x := by
        intro x
        have hfun : (fun w ↦ (2 - γ) ^ 2 * rightAuxQPlus γ m w) =
            fun w ↦ (2 - γ) ^ 2 * rightAuxQPlus γ 1 w +
              (0 + 0 * w + ((m - 1) * (5 - 4 * γ) * (2 - γ)) * w ^ 2 +
                ((m - 1) * (2 * m + 7 * γ - 12)) * w ^ 3) := by
          ext w
          have := qmPlus_sub_q1Plus_scaled γ m w hγ2
          linarith [show (m - 1) * w ^ 2 * ((2 * m + 7 * γ - 12) * w + (5 - 4 * γ) * (2 - γ)) =
            0 + 0 * w + ((m - 1) * (5 - 4 * γ) * (2 - γ)) * w ^ 2 +
              ((m - 1) * (2 * m + 7 * γ - 12)) * w ^ 3 by ring]
        rw [hfun]
        have hc := hasDerivAt_cubic 0 0 ((m - 1) * (5 - 4 * γ) * (2 - γ))
          ((m - 1) * (2 * m + 7 * γ - 12)) x
        refine ((hasDerivAt_q1Plus_scaled γ x hγ2).fun_add hc).congr_deriv ?_
        simp only [dQm]
        ring
      have hdmw_at_left : 3 * (2 * m + 7 * γ - 12) * (4 / 3 - γ) + 2 * (5 - 4 * γ) * (2 - γ) < 0 :=
        by
        have hp : 0 < evalPoly2Int certDmwQ5Left γ (k / 2) := by
          by_cases hg_mid : γ ≤ 7 / 6
          · exact evalPoly2Int_pos_of_checkBoxPos2Int (by decide) (by decide)
              (by decide) (by decide) (cs := certDmwQ5Left) (Dx := 6) (Lx := 6) (Hx := 7)
              (Dy := 1) (Ly := 0) (Hy := 1) (by decide)
              (x := γ) (y := k / 2) (by norm_num; linarith) (by norm_num; linarith)
              (by norm_num; linarith) (by norm_num; linarith)
          · push Not at hg_mid
            exact evalPoly2Int_pos_of_checkBoxPos2Int (by decide) (by decide)
              (by decide) (by decide) (cs := certDmwQ5Left) (Dx := 6) (Lx := 7) (Hx := 8)
              (Dy := 1) (Ly := 0) (Hy := 1) (by decide)
              (x := γ) (y := k / 2) (by norm_num; linarith) (by norm_num; linarith)
              (by norm_num; linarith) (by norm_num; linarith)
        rw [eval_certDmwQ5Left γ (k / 2) (by linarith), hmk] at hp
        have hpos_in := pos_of_mul_pos_left hp hgp1.le
        linarith
      have hanti := lt_of_hasDerivAt_neg_on_Icc hd_qm hω_gt (fun x hx ↦ by
        have hx_lo : 4 / 3 - γ ≤ x := by linarith [hx.1]
        have hx_pos : 0 < x := by linarith
        have hdq1_neg : evalPoly2Int certDerivQ1Plus (x + γ) γ < 0 := by
          have hp := evalPoly2Int_pos_of_checkBoxPos2Int (by decide) (by decide)
            (by decide) (by decide) (cs := certNegDerivQ1Plus) (Dx := 30) (Lx := 40) (Hx := 43)
            (Dy := 3) (Ly := 3) (Hy := 4) (by decide)
            (x := x + γ) (y := γ) (by norm_num; linarith [hx.1])
            (by norm_num; linarith [hx.2, hω_split])
            (by norm_num; linarith) (by norm_num; linarith)
          rw [eval_certNegDerivQ1Plus] at hp
          linarith
        have hextra_le : (m - 1) * x *
            (3 * (2 * m + 7 * γ - 12) * x + 2 * (5 - 4 * γ) * (2 - γ)) ≤ 0 := by
          have hlin_x : 3 * (2 * m + 7 * γ - 12) * x + 2 * (5 - 4 * γ) * (2 - γ) < 0 := by
            nlinarith
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (sub_nonneg.mpr hm1) hx_pos.le) hlin_x.le
        simp only [dQm]
        linarith)
      linarith

private lemma two_mul_div_gt_one {γ : ℝ} (hγ1 : 1 < γ) : 1 < 2 * γ / (γ + 1) := by
  have hgp1 : 0 < γ + 1 := by linarith
  rw [lt_div_iff₀ hgp1]
  linarith

/-- Strict negativity of $Q_m^+(\omega)$ across the full parameter interval
$m \in [1, \frac{2\gamma}{\gamma + 1} + \delta_0]$ and $\omega \in [\frac{4 - 3\gamma}{3},
2 - \gamma]$ for every $\gamma \in (1, \frac{4}{3})$ (`\label{ineq:Qmmax}` for $Q_m^+$). -/
theorem rightAuxQPlus_neg {γ : ℝ} (hγ1 : 1 < γ) (hγ43 : γ < 4 / 3) :
    ∃ δ₀ > 0, ∀ ω ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ),
      ∀ m ∈ Set.Icc 1 (2 * γ / (γ + 1) + δ₀), rightAuxQPlus γ m ω < 0 := by
  have hγ2 : γ ≠ 2 := by linarith
  have h2γ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ2.symm
  have h2γ_pos : 0 < 2 - γ := by linarith
  set m₀ : ℝ := 2 * γ / (γ + 1)
  have hm₀_gt : 1 < m₀ := two_mul_div_gt_one hγ1
  have hab : (4 - 3 * γ) / 3 ≤ 2 - γ := by linarith
  have hcont : Continuous (fun w ↦ rightAuxQPlus γ m₀ w) := by
    simp only [rightAuxQPlus, rightAuxQ]
    fun_prop
  set C : ℝ := 4 / (2 - γ) ^ 2 * ((8 * m₀ + 32) + 5 * (2 - γ))
  have hC : 0 ≤ C := by
    have : 0 < m₀ := by linarith
    positivity
  have hlip : ∀ m w, (4 - 3 * γ) / 3 ≤ w → w ≤ 2 - γ → m₀ ≤ m → m ≤ m₀ + 1 →
      |rightAuxQPlus γ m w - rightAuxQPlus γ m₀ w| ≤ C * (m - m₀) := by
    intro m w hw_lo hw_hi hm_lo hm_hi
    have hw0 : 0 ≤ w := by linarith
    have hw2 : w ≤ 2 := by linarith
    have hdiff : rightAuxQPlus γ m w - rightAuxQPlus γ m₀ w =
        (m - m₀) * (w ^ 2 / (2 - γ) ^ 2 *
          ((2 * (m + m₀) + 7 * γ - 14) * w + (5 - 4 * γ) * (2 - γ))) := by
      simp only [rightAuxQPlus, rightAuxQ]
      field_simp [h2γ]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hm_lo), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hm_lo)
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg w), abs_of_pos (sq_pos_of_pos h2γ_pos)]
    have hw_sq : w ^ 2 ≤ 4 := by nlinarith
    have h1 : w ^ 2 / (2 - γ) ^ 2 ≤ 4 / (2 - γ) ^ 2 :=
      div_le_div_of_nonneg_right hw_sq (sq_pos_of_pos h2γ_pos).le
    have h2 : |(2 * (m + m₀) + 7 * γ - 14) * w + (5 - 4 * γ) * (2 - γ)| ≤
        (8 * m₀ + 32) + 5 * (2 - γ) := by
      have habs1 : |(2 * (m + m₀) + 7 * γ - 14) * w| ≤ 8 * m₀ + 32 := by
        rw [abs_mul, abs_of_nonneg hw0]
        have h_in : |2 * (m + m₀) + 7 * γ - 14| ≤ 4 * m₀ + 16 := by
          rw [abs_le]
          constructor <;> linarith
        nlinarith
      have habs2 : |(5 - 4 * γ) * (2 - γ)| ≤ 5 * (2 - γ) := by
        rw [abs_mul, abs_of_pos h2γ_pos]
        refine mul_le_mul_of_nonneg_right ?_ h2γ_pos.le
        rw [abs_le]
        constructor <;> linarith
      exact (abs_add_le _ _).trans (add_le_add habs1 habs2)
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hne : (Set.Icc ((4 - 3 * γ) / 3) (2 - γ)).Nonempty := Set.nonempty_Icc.mpr hab
  obtain ⟨w_max, hw_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  have hM_neg : rightAuxQPlus γ m₀ w_max < 0 :=
    rightAuxQPlus_neg_on_interval hγ1 hγ43 hm₀_gt.le le_rfl hw_max.1 hw_max.2
  refine ⟨min 1 (-rightAuxQPlus γ m₀ w_max / (2 * (C + 1))),
    lt_min zero_lt_one (div_pos (neg_pos.mpr hM_neg) (by linarith)), ?_⟩
  intro ω hω m hm
  by_cases hm_le : m ≤ m₀
  · exact rightAuxQPlus_neg_on_interval hγ1 hγ43 hm.1 hm_le hω.1 hω.2
  · push Not at hm_le
    have hm1 : m ≤ m₀ + 1 := by
      have : min 1 (-rightAuxQPlus γ m₀ w_max / (2 * (C + 1))) ≤ 1 := min_le_left _ _
      linarith [hm.2]
    have hbd := hlip m ω hω.1 hω.2 hm_le.le hm1
    have hfw : rightAuxQPlus γ m₀ ω ≤ rightAuxQPlus γ m₀ w_max := isMaxOn_iff.mp hmax ω hω
    have hm_sub : m - m₀ ≤ -rightAuxQPlus γ m₀ w_max / (2 * (C + 1)) := by
      have : min 1 (-rightAuxQPlus γ m₀ w_max / (2 * (C + 1))) ≤
          -rightAuxQPlus γ m₀ w_max / (2 * (C + 1)) := min_le_right _ _
      linarith [hm.2]
    have hC_sub : C * (m - m₀) ≤ -rightAuxQPlus γ m₀ w_max / 2 := by
      have hCp1 : C + 1 ≠ 0 := by linarith
      calc C * (m - m₀) ≤ (C + 1) * (m - m₀) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ ≤ (C + 1) * (-rightAuxQPlus γ m₀ w_max / (2 * (C + 1))) :=
            mul_le_mul_of_nonneg_left hm_sub (by linarith)
        _ = -rightAuxQPlus γ m₀ w_max / 2 := by field_simp [hCp1]
    have habs : rightAuxQPlus γ m ω - rightAuxQPlus γ m₀ ω ≤ C * (m - m₀) :=
      (le_abs_self _).trans hbd
    linarith

private lemma qmMinus_scaled_eq (γ m ω : ℝ) (hγ2 : γ ≠ 2) :
    (2 - γ) ^ 2 * rightAuxQMinus γ m ω =
      (4 - 3 * γ) * (γ - 1) * (2 - γ) ^ 3 + (-3 * (2 - γ) ^ 3 * (γ - 1)) * ω +
        ((-6 * γ ^ 2 + γ * (20 - 7 * m) + 9 * m - 16) * (2 - γ)) * ω ^ 2 +
        (6 * γ ^ 2 + γ * (m ^ 2 + 8 * m - 24) + m ^ 2 - 16 * m + 24) * ω ^ 3 := by
  have h2γ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ2.symm
  simp only [rightAuxQMinus, rightAuxQ]
  field_simp [h2γ]
  ring

private lemma eval_certNegP6Diff (γ k ω : ℝ) (hγ1 : -1 < γ) :
    evalPoly3Int certNegP6Diff (ω + γ) γ k * ((γ - 1) / (γ + 1)) =
      -(((-3 * (2 - γ) ^ 3 * (γ - 1)) +
        2 * ((-6 * γ ^ 2 + γ * (20 - 7 * (1 + (γ - 1) / (γ + 1) * k)) +
          9 * (1 + (γ - 1) / (γ + 1) * k) - 16) * (2 - γ)) * ω +
        3 * (6 * γ ^ 2 + γ * ((1 + (γ - 1) / (γ + 1) * k) ^ 2 +
          8 * (1 + (γ - 1) / (γ + 1) * k) - 24) +
          (1 + (γ - 1) / (γ + 1) * k) ^ 2 - 16 * (1 + (γ - 1) / (γ + 1) * k) + 24) * ω ^ 2)) := by
  have hgp1 : γ + 1 ≠ 0 := by linarith
  simp only [certNegP6Diff, evalPoly3Int_cons, evalPoly3Int_nil, evalPoly2Int_cons,
    evalPoly2Int_nil, evalPoly1Int_cons, evalPoly1Int_nil]
  field_simp [hgp1]
  ring

/-- For every $\gamma \in (1, \frac{4}{3})$ and $m \in [1, \frac{2\gamma}{\gamma + 1}]$, the
function $\omega \mapsto Q_m^-(\omega)$ is strictly decreasing on
$[\frac{4 - 3\gamma}{3}, 2 - \gamma]$. -/
theorem rightAuxQMinus_strictAntiOn {γ m : ℝ}
    (hγ1 : 1 < γ) (hγ43 : γ < 4 / 3) (hm1 : 1 ≤ m) (hm_hi : m ≤ 2 * γ / (γ + 1)) :
    StrictAntiOn (rightAuxQMinus γ m) (Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) := by
  intro ω₁ hω₁ ω₂ hω₂ hlt
  have hγ2 : γ ≠ 2 := by linarith
  have h2γ_sq : 0 < (2 - γ) ^ 2 := sq_pos_of_pos (by linarith)
  have hgp1 : 0 < γ + 1 := by linarith
  have hgm1 : 0 < γ - 1 := by linarith
  set k : ℝ := (m - 1) * (γ + 1) / (γ - 1)
  have hk0 : 0 ≤ k := div_nonneg (mul_nonneg (sub_nonneg.mpr hm1) hgp1.le) hgm1.le
  have hk1 : k ≤ 1 := by
    rw [div_le_one hgm1]
    have hm_sub : m - 1 ≤ (γ - 1) / (γ + 1) := by
      have : 2 * γ / (γ + 1) - 1 = (γ - 1) / (γ + 1) := by
        field_simp [hgp1.ne']
        ring
      linarith
    exact (le_div_iff₀ hgp1).mp hm_sub
  have hmk : 1 + (γ - 1) / (γ + 1) * k = m := by
    simp only [k]
    field_simp [hgp1.ne', hgm1.ne']
    ring
  suffices hsc : (2 - γ) ^ 2 * rightAuxQMinus γ m ω₂ < (2 - γ) ^ 2 * rightAuxQMinus γ m ω₁ by
    nlinarith
  have hd : ∀ x, HasDerivAt (fun w ↦ (2 - γ) ^ 2 * rightAuxQMinus γ m w)
      ((-3 * (2 - γ) ^ 3 * (γ - 1)) +
        2 * ((-6 * γ ^ 2 + γ * (20 - 7 * m) + 9 * m - 16) * (2 - γ)) * x +
        3 * (6 * γ ^ 2 + γ * (m ^ 2 + 8 * m - 24) + m ^ 2 - 16 * m + 24) * x ^ 2) x := by
    intro x
    have hfun : (fun w ↦ (2 - γ) ^ 2 * rightAuxQMinus γ m w) =
        fun w ↦ (4 - 3 * γ) * (γ - 1) * (2 - γ) ^ 3 + (-3 * (2 - γ) ^ 3 * (γ - 1)) * w +
          ((-6 * γ ^ 2 + γ * (20 - 7 * m) + 9 * m - 16) * (2 - γ)) * w ^ 2 +
          (6 * γ ^ 2 + γ * (m ^ 2 + 8 * m - 24) + m ^ 2 - 16 * m + 24) * w ^ 3 :=
      funext (qmMinus_scaled_eq γ m · hγ2)
    rw [hfun]
    exact hasDerivAt_cubic _ _ _ _ x
  exact lt_of_hasDerivAt_neg_on_Icc (f := fun w ↦ (2 - γ) ^ 2 * rightAuxQMinus γ m w)
    hd hlt (fun x hx ↦ by
    have hp := evalPoly3Int_pos_of_checkBoxPos3Int (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (cs := certNegP6Diff)
      (Dx := 3) (Lx := 4) (Hx := 6) (Dy := 3) (Ly := 3) (Hy := 4)
      (Dz := 1) (Lz := 0) (Hz := 1) (by decide)
      (x := x + γ) (y := γ) (z := k)
      (by norm_num; linarith [hx.1, hω₁.1]) (by norm_num; linarith [hx.2, hω₂.2])
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
    have hmul_pos : 0 < evalPoly3Int certNegP6Diff (x + γ) γ k * ((γ - 1) / (γ + 1)) :=
      mul_pos hp (div_pos hgm1 hgp1)
    rw [eval_certNegP6Diff γ k x (by linarith), hmk] at hmul_pos
    linarith)

/-- Exact factorization of $Q_m^-$ at the Friedman sonic endpoint $\omega = \frac{4 - 3\gamma}{3}$:
$$27 (2 - \gamma)^2 Q_m^-\!\left(\frac{4 - 3\gamma}{3}\right) =
  (4 - 3\gamma)^2 m \bigl((\gamma + 1)(4 - 3\gamma) m - (5 - 3\gamma)(2 - \gamma)\bigr).$$ -/
theorem rightAuxQMinus_left_endpoint {γ m : ℝ} (hγ2 : γ ≠ 2) :
    27 * (2 - γ) ^ 2 * rightAuxQMinus γ m ((4 - 3 * γ) / 3) =
      (4 - 3 * γ) ^ 2 * m * ((γ + 1) * (4 - 3 * γ) * m - (5 - 3 * γ) * (2 - γ)) := by
  have h2γ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ2.symm
  simp only [rightAuxQMinus, rightAuxQ]
  field_simp [h2γ]
  ring

/-- Sharp general negativity of $Q_m^-(\omega)$ across $\omega \in [\frac{4 - 3\gamma}{3},
2 - \gamma]$ for any $\gamma \in (1, \frac{4}{3})$ and $m \in [1, \frac{2\gamma}{\gamma + 1}]$
satisfying $m < \frac{(5 - 3\gamma)(2 - \gamma)}{(\gamma + 1)(4 - 3\gamma)}$. -/
theorem rightAuxQMinus_neg_of_lt_crit {γ m ω : ℝ}
    (hγ1 : 1 < γ) (hγ43 : γ < 4 / 3)
    (hm1 : 1 ≤ m) (hm_hi : m ≤ 2 * γ / (γ + 1))
    (hm_crit : m < (5 - 3 * γ) * (2 - γ) / ((γ + 1) * (4 - 3 * γ)))
    (hω_lo : (4 - 3 * γ) / 3 ≤ ω) (hω_hi : ω ≤ 2 - γ) :
    rightAuxQMinus γ m ω < 0 := by
  have hγ2 : γ ≠ 2 := by linarith
  have h2γ_sq : 0 < (2 - γ) ^ 2 := sq_pos_of_pos (by linarith)
  have hgp1 : 0 < γ + 1 := by linarith
  have h43 : 0 < 4 - 3 * γ := by linarith
  have hend : rightAuxQMinus γ m ((4 - 3 * γ) / 3) < 0 := by
    have hlin : (γ + 1) * (4 - 3 * γ) * m - (5 - 3 * γ) * (2 - γ) < 0 := by
      have hden_pos : 0 < (γ + 1) * (4 - 3 * γ) := mul_pos hgp1 h43
      have := (lt_div_iff₀ hden_pos).mp hm_crit
      linarith
    have hprod_neg : (4 - 3 * γ) ^ 2 * m *
        ((γ + 1) * (4 - 3 * γ) * m - (5 - 3 * γ) * (2 - γ)) < 0 := by
      have hm_pos : 0 < (4 - 3 * γ) ^ 2 * m := mul_pos (sq_pos_of_pos h43) (by linarith)
      exact mul_neg_of_pos_of_neg hm_pos hlin
    have hid := rightAuxQMinus_left_endpoint (m := m) hγ2
    nlinarith
  rcases eq_or_lt_of_le hω_lo with h_eq | hω_gt
  · rw [← h_eq]; exact hend
  · have hanti := rightAuxQMinus_strictAntiOn hγ1 hγ43 hm1 hm_hi
      ⟨le_rfl, by linarith⟩ ⟨hω_lo, hω_hi⟩ hω_gt
    linarith

/-- In particular, $Q_1^-(\omega) < 0$ for all $\gamma \in (1, \frac{4}{3})$ and
$\omega \in [\frac{4 - 3\gamma}{3}, 2 - \gamma]$. -/
theorem rightAuxQMinus_one_neg {γ ω : ℝ}
    (hγ1 : 1 < γ) (hγ43 : γ < 4 / 3)
    (hω_lo : (4 - 3 * γ) / 3 ≤ ω) (hω_hi : ω ≤ 2 - γ) :
    rightAuxQMinus γ 1 ω < 0 := by
  refine rightAuxQMinus_neg_of_lt_crit hγ1 hγ43 le_rfl (two_mul_div_gt_one hγ1).le ?_ hω_lo hω_hi
  have hden : 0 < (γ + 1) * (4 - 3 * γ) := mul_pos (by linarith) (by linarith)
  rw [one_lt_div hden]
  have : (5 - 3 * γ) * (2 - γ) - (γ + 1) * (4 - 3 * γ) = 6 * (γ - 1) ^ 2 := by ring
  have hsq : 0 < (γ - 1) ^ 2 := sq_pos_of_pos (by linarith)
  linarith

/-- Whenever $Q_m^-(\omega_0) \le 0$ at some $\omega_0 \in [\frac{4 - 3\gamma}{3}, 2 - \gamma]$ and
$m \in [1, \frac{2\gamma}{\gamma + 1}]$, strict monotonicity in $\omega$ gives $Q_m^-(\omega) < 0$
for every $\omega \in (\omega_0, 2 - \gamma]$. -/
theorem rightAuxQMinus_neg_of_le_at_left {γ m ω₀ ω : ℝ}
    (hγ1 : 1 < γ) (hγ43 : γ < 4 / 3)
    (hm1 : 1 ≤ m) (hm_hi : m ≤ 2 * γ / (γ + 1))
    (hω₀_lo : (4 - 3 * γ) / 3 ≤ ω₀) (hω₀_le : rightAuxQMinus γ m ω₀ ≤ 0)
    (hω_gt : ω₀ < ω) (hω_hi : ω ≤ 2 - γ) :
    rightAuxQMinus γ m ω < 0 := by
  have hanti := rightAuxQMinus_strictAntiOn hγ1 hγ43 hm1 hm_hi
    ⟨hω₀_lo, le_trans hω_gt.le hω_hi⟩ ⟨le_trans hω₀_lo hω_gt.le, hω_hi⟩ hω_gt
  linarith

/-- Repaired uniform negativity of $Q_m^-(\omega)$ on $m \in [1, \frac{2\gamma}{\gamma + 1} +
\delta_0]$ and $\omega \in [\frac{4 - 3\gamma}{3}, 2 - \gamma]$ for every
$\gamma \in (\frac{10}{9}, \frac{4}{3})$ (`\label{ineq:Qmmax}` for $Q_m^-$). -/
theorem rightAuxQMinus_neg_of_gt_ten_ninths {γ : ℝ} (hγ109 : 10 / 9 < γ) (hγ43 : γ < 4 / 3) :
    ∃ δ₀ > 0, ∀ ω ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ),
      ∀ m ∈ Set.Icc 1 (2 * γ / (γ + 1) + δ₀), rightAuxQMinus γ m ω < 0 := by
  have hγ1 : 1 < γ := by linarith
  have hγ2 : γ ≠ 2 := by linarith
  have h2γ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ2.symm
  have h2γ_pos : 0 < 2 - γ := by linarith
  set m₀ : ℝ := 2 * γ / (γ + 1)
  have hm₀_gt : 1 < m₀ := two_mul_div_gt_one hγ1
  have hm₀_crit : m₀ < (5 - 3 * γ) * (2 - γ) / ((γ + 1) * (4 - 3 * γ)) := by
    have hgp1 : 0 < γ + 1 := by linarith
    have h43 : 0 < 4 - 3 * γ := by linarith
    have hden : 0 < (γ + 1) * (4 - 3 * γ) := mul_pos hgp1 h43
    rw [div_lt_div_iff₀ hgp1 hden]
    have hfac : 2 * γ * ((γ + 1) * (4 - 3 * γ)) - (5 - 3 * γ) * (2 - γ) * (γ + 1) =
        -(γ + 1) * (γ - 1) * (9 * γ - 10) := by ring
    have hpos : 0 < (γ + 1) * (γ - 1) * (9 * γ - 10) :=
      mul_pos (mul_pos hgp1 (by linarith)) (by linarith)
    linarith
  have hab : (4 - 3 * γ) / 3 ≤ 2 - γ := by linarith
  have hcont : Continuous (fun w ↦ rightAuxQMinus γ m₀ w) := by
    simp only [rightAuxQMinus, rightAuxQ]
    fun_prop
  set C : ℝ := 4 / (2 - γ) ^ 2 * ((8 * (2 * m₀ + 1) + 40) + 16 * (2 - γ))
  have hC : 0 ≤ C := by
    have : 0 < m₀ := by linarith
    positivity
  have hlip : ∀ m w, (4 - 3 * γ) / 3 ≤ w → w ≤ 2 - γ → m₀ ≤ m → m ≤ m₀ + 1 →
      |rightAuxQMinus γ m w - rightAuxQMinus γ m₀ w| ≤ C * (m - m₀) := by
    intro m w hw_lo hw_hi hm_lo hm_hi
    have hw0 : 0 ≤ w := by linarith
    have hw2 : w ≤ 2 := by linarith
    have hdiff : rightAuxQMinus γ m w - rightAuxQMinus γ m₀ w =
        (m - m₀) * (w ^ 2 / (2 - γ) ^ 2 *
          (((γ + 1) * (m + m₀) + 8 * γ - 16) * w + (9 - 7 * γ) * (2 - γ))) := by
      have h1 := qmMinus_scaled_eq γ m w hγ2
      have h2 := qmMinus_scaled_eq γ m₀ w hγ2
      have hsub : (2 - γ) ^ 2 * (rightAuxQMinus γ m w - rightAuxQMinus γ m₀ w) =
          (m - m₀) * w ^ 2 *
            (((γ + 1) * (m + m₀) + 8 * γ - 16) * w + (9 - 7 * γ) * (2 - γ)) := by
        linarith [show (2 - γ) ^ 2 * rightAuxQMinus γ m w -
            (2 - γ) ^ 2 * rightAuxQMinus γ m₀ w =
            (m - m₀) * w ^ 2 *
              (((γ + 1) * (m + m₀) + 8 * γ - 16) * w + (9 - 7 * γ) * (2 - γ)) by
          rw [h1, h2]; ring]
      field_simp [h2γ] at hsub ⊢
      linarith
    rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hm_lo), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hm_lo)
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg w), abs_of_pos (sq_pos_of_pos h2γ_pos)]
    have hw_sq : w ^ 2 ≤ 4 := by nlinarith
    have h1 : w ^ 2 / (2 - γ) ^ 2 ≤ 4 / (2 - γ) ^ 2 :=
      div_le_div_of_nonneg_right hw_sq (sq_pos_of_pos h2γ_pos).le
    have h2 : |((γ + 1) * (m + m₀) + 8 * γ - 16) * w + (9 - 7 * γ) * (2 - γ)| ≤
        (8 * (2 * m₀ + 1) + 40) + 16 * (2 - γ) := by
      have habs1 : |((γ + 1) * (m + m₀) + 8 * γ - 16) * w| ≤ 8 * (2 * m₀ + 1) + 40 := by
        rw [abs_mul, abs_of_nonneg hw0]
        have h_in : |(γ + 1) * (m + m₀) + 8 * γ - 16| ≤ 4 * (2 * m₀ + 1) + 20 := by
          rw [abs_le]
          have hmm : 0 ≤ m + m₀ := by linarith
          have hmm_hi : m + m₀ ≤ 2 * m₀ + 1 := by linarith
          have hgp1_hi : γ + 1 ≤ 4 := by linarith
          constructor <;> nlinarith
        nlinarith
      have habs2 : |(9 - 7 * γ) * (2 - γ)| ≤ 16 * (2 - γ) := by
        rw [abs_mul, abs_of_pos h2γ_pos]
        refine mul_le_mul_of_nonneg_right ?_ h2γ_pos.le
        rw [abs_le]
        constructor <;> linarith
      exact (abs_add_le _ _).trans (add_le_add habs1 habs2)
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hne : (Set.Icc ((4 - 3 * γ) / 3) (2 - γ)).Nonempty := Set.nonempty_Icc.mpr hab
  obtain ⟨w_max, hw_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  have hM_neg : rightAuxQMinus γ m₀ w_max < 0 :=
    rightAuxQMinus_neg_of_lt_crit hγ1 hγ43 hm₀_gt.le le_rfl hm₀_crit hw_max.1 hw_max.2
  refine ⟨min 1 (-rightAuxQMinus γ m₀ w_max / (2 * (C + 1))),
    lt_min zero_lt_one (div_pos (neg_pos.mpr hM_neg) (by linarith)), ?_⟩
  intro ω hω m hm
  by_cases hm_le : m ≤ m₀
  · exact rightAuxQMinus_neg_of_lt_crit hγ1 hγ43 hm.1 hm_le
      (lt_of_le_of_lt hm_le hm₀_crit) hω.1 hω.2
  · push Not at hm_le
    have hm1 : m ≤ m₀ + 1 := by
      have : min 1 (-rightAuxQMinus γ m₀ w_max / (2 * (C + 1))) ≤ 1 := min_le_left _ _
      linarith [hm.2]
    have hbd := hlip m ω hω.1 hω.2 hm_le.le hm1
    have hfw : rightAuxQMinus γ m₀ ω ≤ rightAuxQMinus γ m₀ w_max := isMaxOn_iff.mp hmax ω hω
    have hm_sub : m - m₀ ≤ -rightAuxQMinus γ m₀ w_max / (2 * (C + 1)) := by
      have : min 1 (-rightAuxQMinus γ m₀ w_max / (2 * (C + 1))) ≤
          -rightAuxQMinus γ m₀ w_max / (2 * (C + 1)) := min_le_right _ _
      linarith [hm.2]
    have hC_sub : C * (m - m₀) ≤ -rightAuxQMinus γ m₀ w_max / 2 := by
      have hCp1 : C + 1 ≠ 0 := by linarith
      calc C * (m - m₀) ≤ (C + 1) * (m - m₀) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ ≤ (C + 1) * (-rightAuxQMinus γ m₀ w_max / (2 * (C + 1))) :=
            mul_le_mul_of_nonneg_left hm_sub (by linarith)
        _ = -rightAuxQMinus γ m₀ w_max / 2 := by field_simp [hCp1]
    have habs : rightAuxQMinus γ m ω - rightAuxQMinus γ m₀ ω ≤ C * (m - m₀) :=
      (le_abs_self _).trans hbd
    linarith

/-- Combined repaired uniform negativity theorem for $Q_m^+$ and $Q_m^-$ on
$\gamma \in (\frac{10}{9}, \frac{4}{3})$ (`\label{ineq:Qmmax}`). -/
theorem qm_pm_neg {γ : ℝ} (hγ109 : 10 / 9 < γ) (hγ43 : γ < 4 / 3) :
    ∃ δ₀ > 0, ∀ ω ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ),
      ∀ m ∈ Set.Icc 1 (2 * γ / (γ + 1) + δ₀),
        rightAuxQPlus γ m ω < 0 ∧ rightAuxQMinus γ m ω < 0 := by
  obtain ⟨δ₁, hδ₁, hp⟩ := rightAuxQPlus_neg (by linarith) hγ43
  obtain ⟨δ₂, hδ₂, hm⟩ := rightAuxQMinus_neg_of_gt_ten_ninths hγ109 hγ43
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ω hω m hm_mem ↦ ?_⟩
  exact ⟨hp ω hω m ⟨hm_mem.1, by linarith [min_le_left δ₁ δ₂, hm_mem.2]⟩,
    hm ω hω m ⟨hm_mem.1, by linarith [min_le_right δ₁ δ₂, hm_mem.2]⟩⟩

/-- Counterexample refuting the unamended statement of `(3.16)` (`\label{ineq:Qmmax}`) for
$Q_m^-$ on $\gamma \in (1, \frac{4}{3})$: at $\gamma = \frac{21}{20} \in (1, \frac{10}{9})$,
$\omega = \frac{4 - 3\gamma}{3} = \frac{17}{60}$, and $m = \frac{2\gamma}{\gamma + 1} =
\frac{42}{41}$, one has $Q_m^-(\omega) = \frac{22253}{26641800} > 0$. -/
theorem not_rightAuxQMinus_neg_all :
    ¬ (∀ γ : ℝ, 1 < γ → γ < 4 / 3 →
        ∃ δ₀ > 0, ∀ ω ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ),
          ∀ m ∈ Set.Icc 1 (2 * γ / (γ + 1) + δ₀), rightAuxQMinus γ m ω < 0) := by
  intro hall
  obtain ⟨δ₀, hδ₀, hneg⟩ := hall (21 / 20) (by norm_num) (by norm_num)
  have hω : (17 / 60 : ℝ) ∈ Set.Icc ((4 - 3 * (21 / 20 : ℝ)) / 3) (2 - (21 / 20 : ℝ)) := by
    constructor <;> norm_num
  have hm : (42 / 41 : ℝ) ∈ Set.Icc 1 (2 * (21 / 20 : ℝ) / ((21 / 20 : ℝ) + 1) + δ₀) := by
    constructor <;> linarith [hδ₀]
  have hlt := hneg (17 / 60) hω (42 / 41) hm
  have hval : rightAuxQMinus (21 / 20) (42 / 41) (17 / 60) = 22253 / 26641800 := by
    simp only [rightAuxQMinus, rightAuxQ]
    norm_num
  linarith

/-- Strict positivity of $Q_{4/(4 - 3\gamma)}^+(\omega)$ across
$\omega \in [\frac{4 - 3\gamma}{3}, 2 - \gamma]$ for all $\gamma \in (1, \frac{4}{3})$
(`\label{ineq:Qmmin}` for $Q_m^+$). -/
theorem rightAuxQPlus_critical_pos {γ ω : ℝ}
    (hγ1 : 1 < γ) (hγ43 : γ < 4 / 3) (hω_lo : (4 - 3 * γ) / 3 ≤ ω) :
    0 < rightAuxQPlus γ (4 / (4 - 3 * γ)) ω := by
  have h43 : 0 < 4 - 3 * γ := by linarith
  have h2γ : 0 < 2 - γ := by linarith
  set t : ℝ := 3 * ω - (4 - 3 * γ)
  have ht : 0 ≤ t := by simp only [t]; linarith
  have hident : 27 * (4 - 3 * γ) ^ 2 * (2 - γ) ^ 2 * rightAuxQPlus γ (4 / (4 - 3 * γ)) ω =
      evalPoly1Int certQ3T0 γ * (4 - 3 * γ) ^ 3 +
        evalPoly1Int certQ3T1 γ * (4 - 3 * γ) ^ 2 * t +
        evalPoly1Int certQ3T2 γ * (4 - 3 * γ) * t ^ 2 +
        evalPoly1Int certQ3T3 γ * t ^ 3 := by
    have hω_eq : ω = ((4 - 3 * γ) + t) / 3 := by simp only [t]; ring
    rw [hω_eq]
    simp only [rightAuxQPlus, rightAuxQ, certQ3T0, certQ3T1, certQ3T2, certQ3T3,
      evalPoly1Int_cons, evalPoly1Int_nil]
    field_simp [h43.ne', h2γ.ne']
    ring
  have hc0 := evalPoly1Int_pos_of_checkBoxPos1Int (by decide) (by decide)
    (cs := certQ3T0) (D := 3) (L := 3) (H := 4) (by decide)
    (x := γ) (by norm_num; linarith) (by norm_num; linarith)
  have hc1 := evalPoly1Int_pos_of_checkBoxPos1Int (by decide) (by decide)
    (cs := certQ3T1) (D := 3) (L := 3) (H := 4) (by decide)
    (x := γ) (by norm_num; linarith) (by norm_num; linarith)
  have hc2 := evalPoly1Int_pos_of_checkBoxPos1Int (by decide) (by decide)
    (cs := certQ3T2) (D := 3) (L := 3) (H := 4) (by decide)
    (x := γ) (by norm_num; linarith) (by norm_num; linarith)
  have hc3 := evalPoly1Int_pos_of_checkBoxPos1Int (by decide) (by decide)
    (cs := certQ3T3) (D := 3) (L := 3) (H := 4) (by decide)
    (x := γ) (by norm_num; linarith) (by norm_num; linarith)
  have hrhs_pos : 0 < evalPoly1Int certQ3T0 γ * (4 - 3 * γ) ^ 3 +
      evalPoly1Int certQ3T1 γ * (4 - 3 * γ) ^ 2 * t +
      evalPoly1Int certQ3T2 γ * (4 - 3 * γ) * t ^ 2 +
      evalPoly1Int certQ3T3 γ * t ^ 3 := by
    have h0 : 0 < evalPoly1Int certQ3T0 γ * (4 - 3 * γ) ^ 3 := mul_pos hc0 (pow_pos h43 3)
    have h1 : 0 ≤ evalPoly1Int certQ3T1 γ * (4 - 3 * γ) ^ 2 * t := by positivity
    have h2 : 0 ≤ evalPoly1Int certQ3T2 γ * (4 - 3 * γ) * t ^ 2 := by positivity
    have h3 : 0 ≤ evalPoly1Int certQ3T3 γ * t ^ 3 := by positivity
    linarith
  have hden : 0 < 27 * (4 - 3 * γ) ^ 2 * (2 - γ) ^ 2 := by positivity
  rw [← hident] at hrhs_pos
  exact pos_of_mul_pos_right hrhs_pos hden.le

/-- Strict positivity of $Q_{4/(4 - 3\gamma)}^-(\omega)$ across
$\omega \in [\frac{4 - 3\gamma}{3}, 2 - \gamma]$ for all $\gamma \in (1, \frac{4}{3})$
(`\label{ineq:Qmmin}` for $Q_m^-$). -/
theorem rightAuxQMinus_critical_pos {γ ω : ℝ}
    (hγ1 : 1 < γ) (hγ43 : γ < 4 / 3) (hω_lo : (4 - 3 * γ) / 3 ≤ ω) :
    0 < rightAuxQMinus γ (4 / (4 - 3 * γ)) ω := by
  have h43 : 0 < 4 - 3 * γ := by linarith
  have h2γ : 0 < 2 - γ := by linarith
  set t : ℝ := 3 * ω - (4 - 3 * γ)
  have ht : 0 ≤ t := by simp only [t]; linarith
  have hident : 27 * (4 - 3 * γ) ^ 2 * (2 - γ) ^ 2 * rightAuxQMinus γ (4 / (4 - 3 * γ)) ω =
      evalPoly1Int certQ4T0 γ * (4 - 3 * γ) ^ 3 +
        evalPoly1Int certQ4T1 γ * (4 - 3 * γ) ^ 2 * t +
        evalPoly1Int certQ4T2 γ * (4 - 3 * γ) * t ^ 2 +
        evalPoly1Int certQ4T3 γ * t ^ 3 := by
    have hω_eq : ω = ((4 - 3 * γ) + t) / 3 := by simp only [t]; ring
    rw [hω_eq]
    simp only [rightAuxQMinus, rightAuxQ, certQ4T0, certQ4T1, certQ4T2, certQ4T3,
      evalPoly1Int_cons, evalPoly1Int_nil]
    field_simp [h43.ne', h2γ.ne']
    ring
  have hc0 := evalPoly1Int_pos_of_checkBoxPos1Int (by decide) (by decide)
    (cs := certQ4T0) (D := 3) (L := 3) (H := 4) (by decide)
    (x := γ) (by norm_num; linarith) (by norm_num; linarith)
  have hc1 := evalPoly1Int_pos_of_checkBoxPos1Int (by decide) (by decide)
    (cs := certQ4T1) (D := 3) (L := 3) (H := 4) (by decide)
    (x := γ) (by norm_num; linarith) (by norm_num; linarith)
  have hc2 := evalPoly1Int_pos_of_checkBoxPos1Int (by decide) (by decide)
    (cs := certQ4T2) (D := 3) (L := 3) (H := 4) (by decide)
    (x := γ) (by norm_num; linarith) (by norm_num; linarith)
  have hc3 := evalPoly1Int_pos_of_checkBoxPos1Int (by decide) (by decide)
    (cs := certQ4T3) (D := 3) (L := 3) (H := 4) (by decide)
    (x := γ) (by norm_num; linarith) (by norm_num; linarith)
  have hrhs_pos : 0 < evalPoly1Int certQ4T0 γ * (4 - 3 * γ) ^ 3 +
      evalPoly1Int certQ4T1 γ * (4 - 3 * γ) ^ 2 * t +
      evalPoly1Int certQ4T2 γ * (4 - 3 * γ) * t ^ 2 +
      evalPoly1Int certQ4T3 γ * t ^ 3 := by
    have h0 : 0 < evalPoly1Int certQ4T0 γ * (4 - 3 * γ) ^ 3 := mul_pos hc0 (pow_pos h43 3)
    have h1 : 0 ≤ evalPoly1Int certQ4T1 γ * (4 - 3 * γ) ^ 2 * t := by positivity
    have h2 : 0 ≤ evalPoly1Int certQ4T2 γ * (4 - 3 * γ) * t ^ 2 := by positivity
    have h3 : 0 ≤ evalPoly1Int certQ4T3 γ * t ^ 3 := by positivity
    linarith
  have hden : 0 < 27 * (4 - 3 * γ) ^ 2 * (2 - γ) ^ 2 := by positivity
  rw [← hident] at hrhs_pos
  exact pos_of_mul_pos_right hrhs_pos hden.le

/-- Combined strict positivity theorem for $Q_{4/(4 - 3\gamma)}^+(\omega)$ and
$Q_{4/(4 - 3\gamma)}^-(\omega)$ on $[\frac{4 - 3\gamma}{3}, 2 - \gamma]$ for all
$\gamma \in (1, \frac{4}{3})$ (`\label{ineq:Qmmin}`). -/
theorem qm_critical_pos {γ ω : ℝ}
    (hγ1 : 1 < γ) (hγ43 : γ < 4 / 3)
    (hω : ω ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    0 < rightAuxQPlus γ (4 / (4 - 3 * γ)) ω ∧
      0 < rightAuxQMinus γ (4 / (4 - 3 * γ)) ω :=
  ⟨rightAuxQPlus_critical_pos hγ1 hγ43 hω.1, rightAuxQMinus_critical_pos hγ1 hγ43 hω.1⟩

end BernsteinCertificates

end Papers.arxiv_2107_12056
