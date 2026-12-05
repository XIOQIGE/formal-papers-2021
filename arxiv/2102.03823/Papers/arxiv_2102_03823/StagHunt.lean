module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jacek Miȩkisz and Marek Bodnar,
"Evolution of populations with strategy-dependent time delays", arXiv:2102.03823 (v1),
https://arxiv.org/abs/2102.03823, published in Phys. Rev. E 103, 012414 (2021),
https://doi.org/10.1103/PhysRevE.103.012414. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2102_03823.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Stag-Hunt Games with Strategy-Dependent Time Delays

This module formalizes the core Stag-hunt analysis from Section III.A ("Results: A. Stag-hunt
games", lines 285–361) of Jacek Miȩkisz and Marek Bodnar, *"Evolution of populations with
strategy-dependent time delays"* (`arXiv:2102.03823v1`), covering Eqs. (14)–(17), Panel A and
Panel C asymptotics/thresholds, and disproofs of the false inline equivalences at lines 309 and
317. The boundary curve $\tau_D^*(\tau_C^*)$ (Eq. (18) / (A.6)), delay-monotonicity, Panel B
regimes, and Appendix B calculations live in `Papers.arxiv_2102_03823.StagHuntBoundary`.

## Main declarations

* `Papers.arxiv_2102_03823.stagHuntAlpha`, `Papers.arxiv_2102_03823.stagHuntFun`,
  `Papers.arxiv_2102_03823.stagHuntEigenvalue`,
  `Papers.arxiv_2102_03823.isDelayedReplicatorSol_stagHuntMatrix`: delay exponent $\alpha$,
  Stag-hunt stationary function $F(x)$ (Eq. (14)), leading eigenvalue $\bar\lambda$ (Eq. (15)),
  and exact DDE stationary solutions.
* `Papers.arxiv_2102_03823.one_lt_a_of_inv_lt_beta_lt_rpow`,
  `Papers.arxiv_2102_03823.one_lt_a_of_inv_lt_rpow`,
  `Papers.arxiv_2102_03823.exists_stagHuntFun_eq_zero_and_eigenvalue_pos_iff_of_lt`,
  `Papers.arxiv_2102_03823.exists_pos_isStationaryPopEigenvalue_stagHuntMatrix_same_delay_iff`:
  necessary condition $a > 1$ (Eq. (16)), sign regimes, and equal-delay eigenvalues.
* `Papers.arxiv_2102_03823.stagHuntStationaryFreq`,
  `Papers.arxiv_2102_03823.tendsto_stagHuntStationaryFreq_two_mul_atTop`,
  `Papers.arxiv_2102_03823.tendsto_stagHuntFun_atTop`,
  `Papers.arxiv_2102_03823.tendsto_stagHuntStationaryFreq_atTop`: Lambert $W$ formula (Eq. (17))
  and asymptotic limits.
* `Papers.arxiv_2102_03823.stagHuntPanelCCritTau`,
  `Papers.arxiv_2102_03823.existsUnique_stagHuntFun_two_mul_self_eq_zero_Ioo_iff`:
  Panel C critical extinction threshold along $\tau_C = 2\tau, \tau_D = \tau$.
* `Papers.arxiv_2102_03823.not_stagHuntFun_one_pos_iff_beta_lt`,
  `Papers.arxiv_2102_03823.not_stagHuntFun_one_neg_iff_beta_lt`,
  `Papers.arxiv_2102_03823.counterexample_stagHuntFun_one_lt_sign_reversal`,
  `Papers.arxiv_2102_03823.counterexample_stagHuntFun_one_gt_sign_reversal`:
  concrete disproofs of the false inline equivalences at lines 309 and 317.

## Source correspondence

* Eq. (14) (``, lines 294–296, 332): `stagHuntAlpha`, `stagHuntFun`,
  `stationaryFun_stagHuntMatrix_eq_stagHuntFun`, `stagHuntFun_self_two_mul`,
  `isDelayedReplicatorSol_stagHuntMatrix`.
* Eq. (15) (``, lines 298–307): `stagHuntEigenvalue`,
  `stationaryEigenvalue_stagHuntMatrix_eq_stagHuntEigenvalue`, `stagHuntEigenvalue_pos_iff`.
* Eq. (16) (``, lines 308–319): `one_lt_a_of_one_lt_mul_beta`,
  `one_lt_a_of_inv_lt_beta_lt_rpow`, `one_lt_a_of_inv_lt_rpow`, `strictMonoOn_stagHuntFun`,
  `strictAntiOn_stagHuntFun`, `isInteriorStationaryPair_stagHuntMatrix_same_delay_iff`,
  `exists_pos_isStationaryPopEigenvalue_stagHuntMatrix_same_delay_iff`.
* Eq. (17) (``, lines 320–334, 351–353): `stagHuntStationaryFreq`,
  `stagHuntFun_eq_zero_iff_eq_stagHuntStationaryFreq`,
  `tendsto_stagHuntStationaryFreq_two_mul_atTop`, `classicalStagHunt_sqrt_beta_div_a`,
  `tendsto_stagHuntFun_atTop`, `tendsto_stagHuntStationaryFreq_atTop`.
* Figure 1, Panel C ($\tau_C = 2\tau, \tau_D = \tau$, lines 354–361): `stagHuntPanelCCritTau`,
  `stagHuntFun_two_mul_self_one`, `existsUnique_stagHuntFun_two_mul_self_eq_zero_Ioo_iff`,
  `stagHuntFun_two_mul_self_neg_of_ge`,
  `existsUnique_stagHuntFun_two_mul_self_eq_zero_Ioo_of_le`.

## Formalization Notes

* In Section III.A, lines 308–309 ($\tau_C > \tau_D$) and lines 316–317 ($\tau_C < \tau_D$), the
  inline prose writes $F(1) = 1 - a \beta^{\alpha}$ (resp. $F(1) = 1 - a \beta^{-|\alpha|}$),
  omitting $-\frac{\ln \beta}{\tau_C - \tau_D}$ from `\eqref{fsh}`, and states the false
  equivalences $F(1) > 0 \iff \beta < a^{-1/\alpha}$ (line 309) and
  $F(1) < 0 \iff \beta < a^{1/|\alpha|}$ (line 317) (`stagHuntFun_one_ne_one_sub_mul_rpow`,
  `not_stagHuntFun_one_pos_iff_beta_lt`, `not_stagHuntFun_one_neg_iff_beta_lt`,
  `counterexample_stagHuntFun_one_lt_sign_reversal`,
  `counterexample_stagHuntFun_one_gt_sign_reversal`).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2102_03823

/-! ### 1. Stag-hunt stationary function, leading eigenvalue, and equal-delay case -/

/-- Delay ratio exponent $\alpha = \frac{\tau_C}{\tau_C - \tau_D}$. -/
def stagHuntAlpha (τC τD : ℝ) : ℝ := τC / (τC - τD)

/-- Definitional unfolding of `stagHuntAlpha`. -/
theorem stagHuntAlpha_def (τC τD : ℝ) : stagHuntAlpha τC τD = τC / (τC - τD) := by rfl

/-- Algebraic identity $1 - \alpha = -\frac{\tau_D}{\tau_C - \tau_D}$ for $\tau_C \neq \tau_D$. -/
theorem one_sub_stagHuntAlpha {τC τD : ℝ} (hτ : τC ≠ τD) :
    1 - stagHuntAlpha τC τD = -τD / (τC - τD) := by
  rw [stagHuntAlpha_def]; field_simp [sub_ne_zero.mpr hτ]; ring

/-- Algebraic identity $\alpha - 1 = \frac{\tau_D}{\tau_C - \tau_D}$ for $\tau_C \neq \tau_D$. -/
theorem stagHuntAlpha_sub_one {τC τD : ℝ} (hτ : τC ≠ τD) :
    stagHuntAlpha τC τD - 1 = τD / (τC - τD) := by
  rw [stagHuntAlpha_def]; field_simp [sub_ne_zero.mpr hτ]; ring

/-- Stag-hunt stationary function $F(x) = 1 + \frac{1}{\tau_C - \tau_D} \ln(x / \beta) -
a \beta^{\alpha} x^{1 - \alpha}$ where $\alpha = \frac{\tau_C}{\tau_C - \tau_D}$. -/
def stagHuntFun (a β τC τD x : ℝ) : ℝ :=
  1 + (1 / (τC - τD)) * Real.log (x / β) -
    a * β ^ (stagHuntAlpha τC τD) * x ^ (1 - stagHuntAlpha τC τD)

/-- Definitional unfolding of `stagHuntFun`. -/
theorem stagHuntFun_def (a β τC τD x : ℝ) :
    stagHuntFun a β τC τD x = 1 + (1 / (τC - τD)) * Real.log (x / β) -
      a * β ^ (stagHuntAlpha τC τD) * x ^ (1 - stagHuntAlpha τC τD) := by rfl

/-- For $\tau_C \neq 0$, $\frac{1}{\tau_C - \tau_D} \ln(x/\beta) =
\frac{\alpha}{\tau_C} \ln(x/\beta)$. -/
theorem stagHuntFun_eq_div_tauC {τC τD x β : ℝ} (hτC : τC ≠ 0) :
    (1 / (τC - τD)) * Real.log (x / β) = (stagHuntAlpha τC τD / τC) * Real.log (x / β) := by
  rw [stagHuntAlpha_def, div_right_comm, div_self hτC]

/-- Representation of `stagHuntFun` with logarithmic prefactor $\frac{\alpha}{\tau_C}$ when
$\tau_C \neq 0$. -/
theorem stagHuntFun_eq_alpha_div_tauC {a β τC τD x : ℝ} (hτC : τC ≠ 0) :
    stagHuntFun a β τC τD x = 1 + (stagHuntAlpha τC τD / τC) * Real.log (x / β) -
      a * β ^ (stagHuntAlpha τC τD) * x ^ (1 - stagHuntAlpha τC τD) := by
  rw [stagHuntFun_def, stagHuntFun_eq_div_tauC hτC]

/-- Specialization of `stationaryFun` on `stagHuntMatrix a β` to `stagHuntFun` for $a > 0$,
$\beta > 0$, $x > 0$, and $\tau_C \neq \tau_D$. -/
theorem stationaryFun_stagHuntMatrix_eq_stagHuntFun
    {a β τC τD x : ℝ} (ha : 0 < a) (hβ : 0 < β) (hx : 0 < x) (hτ : τC ≠ τD) :
    stationaryFun (stagHuntMatrix a β) τC τD x = stagHuntFun a β τC τD x := by
  rw [stationaryFun_def, stagHuntFun_def, payoffC_stagHuntMatrix, payoffD_stagHuntMatrix]
  rw [show a * x / (β * a) = x / β by rw [mul_comm β a, mul_div_mul_left x β ha.ne'],
    ← stagHuntAlpha_def, (stagHuntAlpha_sub_one hτ).symm,
    Real.mul_rpow hβ.le ha.le, Real.mul_rpow ha.le hx.le]
  set α := stagHuntAlpha τC τD
  have ha_pow : a ^ α / a ^ (α - 1) = a := by
    rw [← Real.rpow_sub ha, sub_sub_cancel, Real.rpow_one]
  have hx_pow : (x ^ (α - 1))⁻¹ = x ^ (1 - α) := by rw [← Real.rpow_neg hx.le, neg_sub]
  rw [show β ^ α * a ^ α / (a ^ (α - 1) * x ^ (α - 1)) =
    (a ^ α / a ^ (α - 1)) * β ^ α * (x ^ (α - 1))⁻¹ by ring, ha_pow, hx_pow]; ring

/-- Leading population eigenvalue $\bar\lambda = \frac{1}{\tau_C - \tau_D} \ln(x / \beta)$. -/
def stagHuntEigenvalue (β τC τD x : ℝ) : ℝ := (1 / (τC - τD)) * Real.log (x / β)

/-- Definitional unfolding of `stagHuntEigenvalue`. -/
theorem stagHuntEigenvalue_def (β τC τD x : ℝ) :
    stagHuntEigenvalue β τC τD x = (1 / (τC - τD)) * Real.log (x / β) := by rfl

/-- For `stagHuntMatrix a β` with $a \neq 0$, `stationaryEigenvalue` equals
`stagHuntEigenvalue`. -/
theorem stationaryEigenvalue_stagHuntMatrix_eq_stagHuntEigenvalue
    {a β τC τD x : ℝ} (ha : a ≠ 0) :
    stationaryEigenvalue (stagHuntMatrix a β) τC τD x = stagHuntEigenvalue β τC τD x := by
  rw [stationaryEigenvalue_def, stagHuntEigenvalue_def, payoffC_stagHuntMatrix,
    payoffD_stagHuntMatrix, mul_comm β a, mul_div_mul_left x β ha]

/-- For $\beta \in (0, 1)$, $\bar x \in (0, 1)$, and $\tau_C \neq \tau_D$,
$\bar\lambda > 0 \iff (\tau_D < \tau_C \wedge \bar x \in (\beta, 1)) \vee
(\tau_C < \tau_D \wedge \bar x \in (0, \beta))$. -/
theorem stagHuntEigenvalue_pos_iff
    {β τC τD xBar : ℝ} (hβ : β ∈ Ioo 0 1) (hx : xBar ∈ Ioo 0 1) (hτ : τC ≠ τD) :
    0 < stagHuntEigenvalue β τC τD xBar ↔
      (τD < τC ∧ xBar ∈ Ioo β 1) ∨ (τC < τD ∧ xBar ∈ Ioo 0 β) := by
  rw [stagHuntEigenvalue_def]
  have hdiv_pos : 0 < xBar / β := div_pos hx.1 hβ.1
  rcases lt_or_gt_of_ne hτ with hlt | hgt
  · have hinv : 1 / (τC - τD) < 0 := one_div_neg.mpr (sub_neg.mpr hlt)
    rw [show 0 < (1 / (τC - τD)) * Real.log (xBar / β) ↔ Real.log (xBar / β) < 0 from
      ⟨fun h ↦ neg_of_mul_pos_right h hinv.le, fun h ↦ mul_pos_of_neg_of_neg hinv h⟩,
      Real.log_neg_iff hdiv_pos, div_lt_one hβ.1]
    exact ⟨fun hxβ ↦ Or.inr ⟨hlt, hx.1, hxβ⟩,
      fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ absurd hlt (not_lt_of_gt h1)) fun ⟨_, _, hxβ⟩ ↦ hxβ⟩
  · rw [mul_pos_iff_of_pos_left (one_div_pos.mpr (sub_pos.mpr hgt)),
      Real.log_pos_iff hdiv_pos.le, one_lt_div hβ.1]
    exact ⟨fun hβx ↦ Or.inl ⟨hgt, hβx, hx.2⟩,
      fun h ↦ h.elim (fun ⟨_, hβx, _⟩ ↦ hβx) fun ⟨h1, _⟩ ↦ absurd hgt (not_lt_of_gt h1)⟩

/-- Any positive root $\bar x > 0$ of `stagHuntFun a β τC τD` yields an exact exponential
stationary solution of `IsDelayedReplicatorSol (stagHuntMatrix a β) τC τD`. -/
theorem isDelayedReplicatorSol_stagHuntMatrix
    {a β τC τD xBar p₀ : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτ : τC ≠ τD)
    (hx : 0 < xBar) (hp₀ : p₀ ≠ 0) (hF : stagHuntFun a β τC τD xBar = 0) :
    IsDelayedReplicatorSol (stagHuntMatrix a β) τC τD
      (fun _ ↦ xBar) (fun t ↦ p₀ * Real.exp (stagHuntEigenvalue β τC τD xBar * t))
      (fun _ ↦ xBar) (fun t ↦ p₀ * Real.exp (stagHuntEigenvalue β τC τD xBar * t)) := by
  have hstat : stationaryFun (stagHuntMatrix a β) τC τD xBar = 0 := by
    rw [stationaryFun_stagHuntMatrix_eq_stagHuntFun ha hβ hx hτ, hF]
  have hlam : stationaryEigenvalue (stagHuntMatrix a β) τC τD xBar =
      stagHuntEigenvalue β τC τD xBar :=
    stationaryEigenvalue_stagHuntMatrix_eq_stagHuntEigenvalue ha.ne'
  simpa only [hlam] using isDelayedReplicatorSol_stationary hτ
    (payoffC_stagHuntMatrix_pos ha hx) (payoffD_stagHuntMatrix_pos ha hβ xBar) hp₀ hstat

/-- For equal delays $\tau_C = \tau_D$ and $a \neq 0$, an interior stationary pair for
`stagHuntMatrix a β` occurs if and only if $\bar x = \beta$. -/
theorem isInteriorStationaryPair_stagHuntMatrix_same_delay_iff
    {a β : ℝ} (ha : a ≠ 0) (τ xBar μ : ℝ) :
    IsInteriorStationaryPair (stagHuntMatrix a β) τ τ xBar μ ↔ xBar = β := by
  rw [isInteriorStationaryPair_same_delay_iff, payoffC_stagHuntMatrix, payoffD_stagHuntMatrix]
  exact ⟨fun h ↦ mul_left_cancel₀ ha (by linarith), fun h ↦ by rw [h, mul_comm]⟩

/-- For equal delays $\tau_C = \tau_D = \tau \ge 0$ at $\bar x = \beta$ with $a > 0$, $\beta > 0$,
a positive population eigenvalue $\mu > 0$ exists if and only if $1 < a \beta$. -/
theorem exists_pos_isStationaryPopEigenvalue_stagHuntMatrix_same_delay_iff
    {a β τ : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτ : 0 ≤ τ) :
    (∃ μ > 0, IsStationaryPopEigenvalue (stagHuntMatrix a β) τ τ β μ) ↔ 1 < a * β := by
  have heq : ∀ μ : ℝ, IsStationaryPopEigenvalue (stagHuntMatrix a β) τ τ β μ ↔
      μ + 1 = a * β * Real.exp (-μ * τ) := fun μ ↦ by
    rw [isStationaryPopEigenvalue_iff, payoffC_stagHuntMatrix, payoffD_stagHuntMatrix]
    constructor <;> intro h <;> linarith
  have hbd : ∀ {μ : ℝ}, 0 ≤ μ → a * β * Real.exp (-μ * τ) ≤ a * β := fun {μ} hμ ↦ by
    simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith))
      (mul_pos ha hβ).le
  constructor
  · rintro ⟨μ, hμ, hpop⟩; rw [heq] at hpop; linarith [hbd hμ.le]
  · intro hab
    set g : ℝ → ℝ := fun μ ↦ μ + 1 - a * β * Real.exp (-μ * τ)
    have hg0 : g 0 ≤ 0 := by dsimp [g]; simp; linarith
    have hg1 : 0 ≤ g (a * β) := by dsimp [g]; linarith [hbd (mul_pos ha hβ).le]
    obtain ⟨μ, hμIcc, hμg⟩ := intermediate_value_Icc (mul_pos ha hβ).le
      (by fun_prop : ContinuousOn g (Icc 0 (a * β))) ⟨hg0, hg1⟩
    exact ⟨μ, lt_of_le_of_ne' hμIcc.1 (by rintro rfl; dsimp [g] at hμg; simp at hμg; linarith),
      (heq μ).mpr (by dsimp [g] at hμg; linarith)⟩

/-! ### 2. Values at $x = \beta$ and $x = 1$, monotonicity, and interior root existence -/

/-- Evaluation of `stagHuntFun` at $x = \beta$: $F(\beta) = 1 - a \beta$. -/
@[simp, grind =]
theorem stagHuntFun_beta {a β τC τD : ℝ} (hβ : 0 < β) :
    stagHuntFun a β τC τD β = 1 - a * β := by
  rw [stagHuntFun_def, div_self hβ.ne', Real.log_one, mul_zero, add_zero, mul_assoc,
    ← Real.rpow_add hβ, add_sub_cancel, Real.rpow_one]

/-- $F(\beta) < 0$ if and only if $a \beta > 1$. -/
theorem stagHuntFun_beta_lt_zero_iff {a β τC τD : ℝ} (hβ : 0 < β) :
    stagHuntFun a β τC τD β < 0 ↔ 1 < a * β := by
  rw [stagHuntFun_beta hβ, sub_lt_zero]

/-- Necessary condition $a > 1$ for $a \beta > 1$ when $\beta \in (0, 1)$. -/
theorem one_lt_a_of_one_lt_mul_beta {a β : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β) :
    1 < a := by
  have := mul_lt_mul_of_pos_left hβ.2 (pos_of_mul_pos_left (zero_lt_one.trans hab) hβ.1.le)
  linarith

/-- Necessary condition $a > 1$ from Eq. (16): $\frac{1}{a} < \beta < a^{-1/\alpha}$ with
$a > 0$ and $\beta \in (0, 1)$. -/
theorem one_lt_a_of_inv_lt_beta_lt_rpow
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : β ∈ Ioo 0 1) (h1 : 1 / a < β)
    (h2 : β < a ^ (-(1 / stagHuntAlpha τC τD))) : 1 < a := by
  by_cases hα : 1 < stagHuntAlpha τC τD
  · have hexp_lt : (-1 : ℝ) < -(1 / stagHuntAlpha τC τD) :=
      neg_lt_neg ((div_lt_one (zero_lt_one.trans hα)).mpr hα)
    have hpow : a ^ (-1 : ℝ) < a ^ (-(1 / stagHuntAlpha τC τD)) := by
      rw [Real.rpow_neg_one, ← one_div]; exact h1.trans h2
    by_contra! ha1
    exact absurd (Real.rpow_le_rpow_of_exponent_ge ha ha1 hexp_lt.le) (not_le_of_gt hpow)
  · exact (div_lt_one ha).mp (h1.trans hβ.2)

/-- Necessary condition $a > 1$ directly from Eq. (16) ($\frac{1}{a} < \beta < a^{-1/\alpha}$)
when $0 < \tau_D < \tau_C$, without assuming $\beta < 1$. -/
theorem one_lt_a_of_inv_lt_rpow
    {a β τC τD : ℝ} (ha : 0 < a) (hτD : 0 < τD) (hτ : τD < τC) (h1 : 1 / a < β)
    (h2 : β < a ^ (-(1 / stagHuntAlpha τC τD))) : 1 < a := by
  have hΔ : 0 < τC - τD := sub_pos.mpr hτ
  have hα : 1 < stagHuntAlpha τC τD := by
    rw [stagHuntAlpha_def, one_lt_div hΔ]; linarith
  have hinvα : 1 / stagHuntAlpha τC τD < 1 := (div_lt_one (zero_lt_one.trans hα)).mpr hα
  have hexp_lt : (-1 : ℝ) < -(1 / stagHuntAlpha τC τD) := neg_lt_neg hinvα
  have hpow : a ^ (-1 : ℝ) < a ^ (-(1 / stagHuntAlpha τC τD)) := by
    rw [Real.rpow_neg_one, ← one_div]; exact h1.trans h2
  by_contra! ha1
  have hle : a ^ (-(1 / stagHuntAlpha τC τD)) ≤ a ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ha ha1 hexp_lt.le
  linarith

/-- Evaluation of `stagHuntFun` at $x = 1$:
$F(1) = 1 - \frac{\ln \beta}{\tau_C - \tau_D} - a \beta^{\alpha}$. -/
theorem stagHuntFun_one (a β τC τD : ℝ) :
    stagHuntFun a β τC τD 1 =
      1 - Real.log β / (τC - τD) - a * β ^ (stagHuntAlpha τC τD) := by
  rw [stagHuntFun_def, one_div β, Real.log_inv, Real.one_rpow, mul_one]; ring

/-- For $\beta \in (0, 1)$ and $\tau_C \neq \tau_D$, $F(1) \neq 1 - a \beta^{\alpha}$. -/
theorem stagHuntFun_one_ne_one_sub_mul_rpow
    {a β τC τD : ℝ} (hβ : β ∈ Ioo 0 1) (hτ : τC ≠ τD) :
    stagHuntFun a β τC τD 1 ≠ 1 - a * β ^ (stagHuntAlpha τC τD) := by
  rw [stagHuntFun_one]
  intro h
  exact div_ne_zero (Real.log_neg hβ.1 hβ.2).ne (sub_ne_zero.mpr hτ) (by linarith)

/-- `stagHuntFun a β τC τD` is continuous on $(0, \infty)$ for $\beta > 0$. -/
theorem continuousOn_stagHuntFun {a β τC τD : ℝ} (hβ : 0 < β) :
    ContinuousOn (stagHuntFun a β τC τD) (Ioi 0) := by
  rw [funext (stagHuntFun_def a β τC τD)]
  refine (continuousOn_const.add ?_).sub
    (continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)))
  exact continuousOn_const.mul
    ((continuousOn_id.div_const β).log fun x hx ↦ div_ne_zero (ne_of_gt hx) hβ.ne')

/-- For $a > 0$, $\beta > 0$, and $0 \le \tau_D < \tau_C$, `stagHuntFun a β τC τD` is strictly
increasing on $(0, \infty)$. -/
theorem strictMonoOn_stagHuntFun
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτD : 0 ≤ τD) (hτ : τD < τC) :
    StrictMonoOn (stagHuntFun a β τC τD) (Ioi 0) := by
  intro x hx y hy hxy
  rw [stagHuntFun_def, stagHuntFun_def]
  have hΔ : 0 < τC - τD := sub_pos.mpr hτ
  have hlog_lt := mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos hx hβ) (div_lt_div_of_pos_right hxy hβ)) (one_div_pos.mpr hΔ)
  have hexp_nonpos : 1 - stagHuntAlpha τC τD ≤ 0 := by
    rw [one_sub_stagHuntAlpha hτ.ne']
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτD) hΔ.le
  have hrpow_le : y ^ (1 - stagHuntAlpha τC τD) ≤ x ^ (1 - stagHuntAlpha τC τD) := by
    have h2 := Real.rpow_le_rpow hx.le hxy.le (neg_nonneg.mpr hexp_nonpos)
    rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le] at h2
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)).mp h2
  linarith [mul_le_mul_of_nonneg_left hrpow_le
    (mul_pos ha (Real.rpow_pos_of_pos hβ (stagHuntAlpha τC τD))).le]

/-- For $a > 0$, $\beta > 0$, and $0 \le \tau_C < \tau_D$, `stagHuntFun a β τC τD` is strictly
decreasing on $(0, \infty)$. -/
theorem strictAntiOn_stagHuntFun
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτC : 0 ≤ τC) (hτ : τC < τD) :
    StrictAntiOn (stagHuntFun a β τC τD) (Ioi 0) := by
  intro x hx y hy hxy
  rw [stagHuntFun_def, stagHuntFun_def]
  have hΔ : τC - τD < 0 := sub_neg.mpr hτ
  have hlog_gt := mul_lt_mul_of_neg_left
    (Real.log_lt_log (div_pos hx hβ) (div_lt_div_of_pos_right hxy hβ)) (one_div_neg.mpr hΔ)
  have hexp_pos : 0 < 1 - stagHuntAlpha τC τD := by
    rw [one_sub_stagHuntAlpha hτ.ne]; exact div_pos_of_neg_of_neg (by linarith) hΔ
  have hrpow_lt := Real.rpow_lt_rpow hx.le hxy hexp_pos
  linarith [mul_lt_mul_of_pos_left hrpow_lt
    (mul_pos ha (Real.rpow_pos_of_pos hβ (stagHuntAlpha τC τD)))]

private lemma tendsto_log_div_nhdsGT_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ ↦ Real.log (x / β)) (nhdsWithin 0 (Ioi 0)) atBot := by
  have hlog : Tendsto Real.log (nhdsWithin 0 (Ioi 0)) atBot := by
    rw [← tendsto_neg_atTop_iff, show (fun x : ℝ ↦ -Real.log x) = fun x ↦ Real.log x⁻¹ by
      ext x; exact (Real.log_inv x).symm]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  refine (hlog.atBot_add (tendsto_const_nhds (x := -Real.log β))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (Real.log_div (ne_of_gt hx) hβ.ne').symm

/-- For $a > 0$, $\beta > 0$, and $\tau_D < \tau_C$, $\lim_{x \to 0^+} F(x) = -\infty$. -/
theorem tendsto_stagHuntFun_nhdsWithin_zero_atBot
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτ : τD < τC) :
    Tendsto (stagHuntFun a β τC τD) (nhdsWithin 0 (Ioi 0)) atBot := by
  have hmul : Tendsto (fun x : ℝ ↦ (1 / (τC - τD)) * Real.log (x / β))
      (nhdsWithin 0 (Ioi 0)) atBot :=
    Tendsto.const_mul_atBot (one_div_pos.mpr (sub_pos.mpr hτ)) (tendsto_log_div_nhdsGT_zero hβ)
  refine tendsto_atBot_mono' _ ?_ ((tendsto_const_nhds (x := (1 : ℝ))).add_atBot hmul)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [stagHuntFun_def]
  linarith [mul_pos (mul_pos ha (Real.rpow_pos_of_pos hβ (stagHuntAlpha τC τD)))
    (Real.rpow_pos_of_pos hx (1 - stagHuntAlpha τC τD))]

/-- For $a > 0$, $\beta > 0$, and $0 \le \tau_C < \tau_D$, $\lim_{x \to 0^+} F(x) = +\infty$. -/
theorem tendsto_stagHuntFun_nhdsWithin_zero_atTop
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτC : 0 ≤ τC) (hτ : τC < τD) :
    Tendsto (stagHuntFun a β τC τD) (nhdsWithin 0 (Ioi 0)) atTop := by
  have hΔ : τC - τD < 0 := sub_neg.mpr hτ
  have hmul : Tendsto (fun x : ℝ ↦ (1 / (τC - τD)) * Real.log (x / β))
      (nhdsWithin 0 (Ioi 0)) atTop :=
    Tendsto.const_mul_atBot_of_neg (one_div_neg.mpr hΔ) (tendsto_log_div_nhdsGT_zero hβ)
  have hexp_pos : 0 < 1 - stagHuntAlpha τC τD := by
    rw [one_sub_stagHuntAlpha hτ.ne]; exact div_pos_of_neg_of_neg (by linarith) hΔ
  refine tendsto_atTop_mono' _ ?_
    (tendsto_const_nhds (x := 1 - a * β ^ (stagHuntAlpha τC τD)).add_atTop hmul)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
    with x hx0 hx1
  rw [stagHuntFun_def]
  have hrpow_le : x ^ (1 - stagHuntAlpha τC τD) ≤ 1 :=
    Real.rpow_le_one hx0.le hx1.le hexp_pos.le
  linarith [mul_le_mul_of_nonneg_left hrpow_le
    (mul_pos ha (Real.rpow_pos_of_pos hβ (stagHuntAlpha τC τD))).le]

/-- For $a > 0$, $\beta > 0$, and $0 \le \tau_D < \tau_C$, an interior root $\bar x \in (0, 1)$
exists if and only if $F(1) > 0$. -/
theorem exists_stagHuntFun_eq_zero_Ioo_iff_of_lt
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτD : 0 ≤ τD) (hτ : τD < τC) :
    (∃ x ∈ Ioo 0 1, stagHuntFun a β τC τD x = 0) ↔ 0 < stagHuntFun a β τC τD 1 := by
  have hmono := strictMonoOn_stagHuntFun ha hβ hτD hτ
  refine ⟨fun ⟨x, hx, hFx⟩ ↦ hFx ▸ hmono hx.1 zero_lt_one hx.2, fun hF1 ↦ ?_⟩
  have hev : ∀ᶠ x in nhdsWithin 0 (Ioi 0), stagHuntFun a β τC τD x < 0 :=
    (tendsto_stagHuntFun_nhdsWithin_zero_atBot ha hβ hτ).eventually (eventually_lt_atBot 0)
  have hmem : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), x ∈ Ioo 0 1 := eventually_nhdsWithin_iff.mpr
    (Filter.eventually_of_mem (Iio_mem_nhds zero_lt_one) fun x hx1 hx0 ↦ ⟨hx0, hx1⟩)
  obtain ⟨x₀, hx₀F, hx₀⟩ := (hev.and hmem).exists
  have hcont : ContinuousOn (stagHuntFun a β τC τD) (Icc x₀ 1) :=
    (continuousOn_stagHuntFun hβ).mono fun z hz ↦ lt_of_lt_of_le hx₀.1 hz.1
  obtain ⟨x, hxIcc, hFx⟩ := intermediate_value_Icc hx₀.2.le hcont ⟨hx₀F.le, hF1.le⟩
  exact ⟨x, ⟨lt_of_lt_of_le hx₀.1 hxIcc.1, lt_of_le_of_ne hxIcc.2 (by rintro rfl; linarith)⟩, hFx⟩

/-- Unique-root form of `exists_stagHuntFun_eq_zero_Ioo_iff_of_lt`. -/
theorem existsUnique_stagHuntFun_eq_zero_Ioo_iff_of_lt
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτD : 0 ≤ τD) (hτ : τD < τC) :
    (∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun a β τC τD x = 0) ↔ 0 < stagHuntFun a β τC τD 1 := by
  rw [← exists_stagHuntFun_eq_zero_Ioo_iff_of_lt ha hβ hτD hτ]
  have hmono := strictMonoOn_stagHuntFun ha hβ hτD hτ
  exact ⟨fun ⟨x, ⟨hx, hFx⟩, _⟩ ↦ ⟨x, hx, hFx⟩, fun ⟨x, hx, hFx⟩ ↦
    ⟨x, ⟨hx, hFx⟩, fun y ⟨hy, hFy⟩ ↦ hmono.injOn hy.1 hx.1 (hFy.trans hFx.symm)⟩⟩

/-- For $a > 0$, $\beta \in (0, 1)$, and $0 \le \tau_D < \tau_C$, an interior root lies in
$(\beta, 1)$ if and only if $1 < a \beta$ and $F(1) > 0$. -/
theorem exists_stagHuntFun_eq_zero_Ioo_beta_one_iff_of_lt
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : β ∈ Ioo 0 1) (hτD : 0 ≤ τD) (hτ : τD < τC) :
    (∃ x ∈ Ioo β 1, stagHuntFun a β τC τD x = 0) ↔
      1 < a * β ∧ 0 < stagHuntFun a β τC τD 1 := by
  have hmono := strictMonoOn_stagHuntFun ha hβ.1 hτD hτ
  constructor
  · rintro ⟨x, ⟨hβx, hx1⟩, hFx⟩
    exact ⟨(stagHuntFun_beta_lt_zero_iff hβ.1).mp (hFx ▸ hmono hβ.1 (hβ.1.trans hβx) hβx),
      hFx ▸ hmono (hβ.1.trans hβx) zero_lt_one hx1⟩
  · rintro ⟨hab, hF1⟩
    have hFβ : stagHuntFun a β τC τD β < 0 := (stagHuntFun_beta_lt_zero_iff hβ.1).mpr hab
    have hcont : ContinuousOn (stagHuntFun a β τC τD) (Icc β 1) :=
      (continuousOn_stagHuntFun hβ.1).mono fun z hz ↦ lt_of_lt_of_le hβ.1 hz.1
    obtain ⟨x, hxIcc, hFx⟩ := intermediate_value_Icc hβ.2.le hcont ⟨hFβ.le, hF1.le⟩
    exact ⟨x, ⟨lt_of_le_of_ne' hxIcc.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hxIcc.2 (by rintro rfl; linarith)⟩, hFx⟩

/-- For $a > 0$, $\beta \in (0, 1)$, and $0 \le \tau_D < \tau_C$, an interior root with positive
leading eigenvalue exists if and only if $1 < a \beta$ and $F(1) > 0$. -/
theorem exists_stagHuntFun_eq_zero_and_eigenvalue_pos_iff_of_lt
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : β ∈ Ioo 0 1) (hτD : 0 ≤ τD) (hτ : τD < τC) :
    (∃ x ∈ Ioo 0 1, stagHuntFun a β τC τD x = 0 ∧ 0 < stagHuntEigenvalue β τC τD x) ↔
      1 < a * β ∧ 0 < stagHuntFun a β τC τD 1 := by
  rw [← exists_stagHuntFun_eq_zero_Ioo_beta_one_iff_of_lt ha hβ hτD hτ]
  constructor
  · rintro ⟨x, hx, hFx, hlam⟩
    rw [stagHuntEigenvalue_pos_iff hβ hx hτ.ne'] at hlam
    exact hlam.elim (fun ⟨_, hxβ1⟩ ↦ ⟨x, hxβ1, hFx⟩) fun ⟨hbad, _⟩ ↦
      absurd hτ (not_lt_of_gt hbad)
  · rintro ⟨x, hxβ1, hFx⟩
    have hx : x ∈ Ioo 0 1 := ⟨hβ.1.trans hxβ1.1, hxβ1.2⟩
    exact ⟨x, hx, hFx, (stagHuntEigenvalue_pos_iff hβ hx hτ.ne').mpr (Or.inl ⟨hτ, hxβ1⟩)⟩

/-- Unique-root form of `exists_stagHuntFun_eq_zero_and_eigenvalue_pos_iff_of_lt`. -/
theorem existsUnique_stagHuntFun_eq_zero_and_eigenvalue_pos_iff_of_lt
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : β ∈ Ioo 0 1) (hτD : 0 ≤ τD) (hτ : τD < τC) :
    (∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun a β τC τD x = 0 ∧
      0 < stagHuntEigenvalue β τC τD x) ↔ 1 < a * β ∧ 0 < stagHuntFun a β τC τD 1 := by
  rw [← exists_stagHuntFun_eq_zero_and_eigenvalue_pos_iff_of_lt ha hβ hτD hτ]
  have hmono := strictMonoOn_stagHuntFun ha hβ.1 hτD hτ
  exact ⟨fun ⟨x, ⟨hx, hFx, hlam⟩, _⟩ ↦ ⟨x, hx, hFx, hlam⟩, fun ⟨x, hx, hFx, hlam⟩ ↦
    ⟨x, ⟨hx, hFx, hlam⟩, fun y ⟨hy, hFy, _⟩ ↦ hmono.injOn hy.1 hx.1 (hFy.trans hFx.symm)⟩⟩

private lemma exists_stagHuntFun_eq_zero_Ioo_zero_iff_of_gt
    {a β τC τD b : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτC : 0 ≤ τC) (hτ : τC < τD) (hb : 0 < b) :
    (∃ x ∈ Ioo 0 b, stagHuntFun a β τC τD x = 0) ↔ stagHuntFun a β τC τD b < 0 := by
  have hanti := strictAntiOn_stagHuntFun ha hβ hτC hτ
  refine ⟨fun ⟨x, hx, hFx⟩ ↦ hFx ▸ hanti hx.1 hb hx.2, fun hFb ↦ ?_⟩
  have hev : ∀ᶠ x in nhdsWithin 0 (Ioi 0), 0 < stagHuntFun a β τC τD x :=
    (tendsto_stagHuntFun_nhdsWithin_zero_atTop ha hβ hτC hτ).eventually (eventually_gt_atTop 0)
  have hmem : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), x ∈ Ioo 0 b := eventually_nhdsWithin_iff.mpr
    (Filter.eventually_of_mem (Iio_mem_nhds hb) fun x hxb hx0 ↦ ⟨hx0, hxb⟩)
  obtain ⟨x₀, hx₀F, hx₀⟩ := (hev.and hmem).exists
  have hcont : ContinuousOn (stagHuntFun a β τC τD) (Icc x₀ b) :=
    (continuousOn_stagHuntFun hβ).mono fun z hz ↦ lt_of_lt_of_le hx₀.1 hz.1
  obtain ⟨x, hxIcc, hFx⟩ := intermediate_value_Icc' hx₀.2.le hcont ⟨hFb.le, hx₀F.le⟩
  exact ⟨x, ⟨lt_of_lt_of_le hx₀.1 hxIcc.1, lt_of_le_of_ne hxIcc.2 (by rintro rfl; linarith)⟩, hFx⟩

/-- For $a > 0$, $\beta > 0$, and $0 \le \tau_C < \tau_D$, an interior root $\bar x \in (0, 1)$
exists if and only if $F(1) < 0$. -/
theorem exists_stagHuntFun_eq_zero_Ioo_iff_of_gt
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτC : 0 ≤ τC) (hτ : τC < τD) :
    (∃ x ∈ Ioo 0 1, stagHuntFun a β τC τD x = 0) ↔ stagHuntFun a β τC τD 1 < 0 :=
  exists_stagHuntFun_eq_zero_Ioo_zero_iff_of_gt ha hβ hτC hτ zero_lt_one

/-- Unique-root form of `exists_stagHuntFun_eq_zero_Ioo_iff_of_gt`. -/
theorem existsUnique_stagHuntFun_eq_zero_Ioo_iff_of_gt
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτC : 0 ≤ τC) (hτ : τC < τD) :
    (∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun a β τC τD x = 0) ↔ stagHuntFun a β τC τD 1 < 0 := by
  rw [← exists_stagHuntFun_eq_zero_Ioo_iff_of_gt ha hβ hτC hτ]
  have hanti := strictAntiOn_stagHuntFun ha hβ hτC hτ
  exact ⟨fun ⟨x, ⟨hx, hFx⟩, _⟩ ↦ ⟨x, hx, hFx⟩, fun ⟨x, hx, hFx⟩ ↦
    ⟨x, ⟨hx, hFx⟩, fun y ⟨hy, hFy⟩ ↦ hanti.injOn hy.1 hx.1 (hFy.trans hFx.symm)⟩⟩

/-- For $a > 0$, $\beta \in (0, 1)$, and $0 \le \tau_C < \tau_D$, an interior root lies in
$(0, \beta)$ if and only if $1 < a \beta$. -/
theorem exists_stagHuntFun_eq_zero_Ioo_zero_beta_iff_of_gt
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : β ∈ Ioo 0 1) (hτC : 0 ≤ τC) (hτ : τC < τD) :
    (∃ x ∈ Ioo 0 β, stagHuntFun a β τC τD x = 0) ↔ 1 < a * β := by
  rw [exists_stagHuntFun_eq_zero_Ioo_zero_iff_of_gt ha hβ.1 hτC hτ hβ.1,
    stagHuntFun_beta_lt_zero_iff hβ.1]

/-- For $a > 0$, $\beta \in (0, 1)$, and $0 \le \tau_C < \tau_D$, an interior root with positive
leading eigenvalue exists if and only if $1 < a \beta$. -/
theorem exists_stagHuntFun_eq_zero_and_eigenvalue_pos_iff_of_gt
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : β ∈ Ioo 0 1) (hτC : 0 ≤ τC) (hτ : τC < τD) :
    (∃ x ∈ Ioo 0 1, stagHuntFun a β τC τD x = 0 ∧ 0 < stagHuntEigenvalue β τC τD x) ↔
      1 < a * β := by
  rw [← exists_stagHuntFun_eq_zero_Ioo_zero_beta_iff_of_gt ha hβ hτC hτ]
  constructor
  · rintro ⟨x, hx, hFx, hlam⟩
    rw [stagHuntEigenvalue_pos_iff hβ hx hτ.ne] at hlam
    exact hlam.elim (fun ⟨hbad, _⟩ ↦ absurd hτ (not_lt_of_gt hbad)) fun ⟨_, hx0β⟩ ↦ ⟨x, hx0β, hFx⟩
  · rintro ⟨x, hx0β, hFx⟩
    have hx : x ∈ Ioo 0 1 := ⟨hx0β.1, hx0β.2.trans hβ.2⟩
    exact ⟨x, hx, hFx, (stagHuntEigenvalue_pos_iff hβ hx hτ.ne).mpr (Or.inr ⟨hτ, hx0β⟩)⟩

/-- When $a > 0$, $\beta \in (0, 1)$, $a \beta \le 1$, and $0 \le \tau_D < \tau_C$, $F(1) > 0$. -/
theorem stagHuntFun_one_pos_of_mul_beta_le_one
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : β ∈ Ioo 0 1) (hab : a * β ≤ 1)
    (hτD : 0 ≤ τD) (hτ : τD < τC) :
    0 < stagHuntFun a β τC τD 1 := by
  rw [stagHuntFun_one]
  have hΔ : 0 < τC - τD := sub_pos.mpr hτ
  have hα : 1 ≤ stagHuntAlpha τC τD := by
    rw [stagHuntAlpha_def, le_div_iff₀ hΔ, one_mul]; linarith
  have hβpow : β ^ stagHuntAlpha τC τD ≤ β := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hβ.1 hβ.2.le hα
  linarith [mul_le_mul_of_nonneg_left hβpow ha.le,
    div_neg_of_neg_of_pos (Real.log_neg hβ.1 hβ.2) hΔ]

/-- When $a > 0$, $\beta \in (0, 1)$, $a \beta \le 1$, and $0 \le \tau_D < \tau_C$, a unique
interior root in $(0, 1)$ always exists. -/
theorem existsUnique_stagHuntFun_eq_zero_Ioo_of_mul_beta_le_one
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : β ∈ Ioo 0 1) (hab : a * β ≤ 1)
    (hτD : 0 ≤ τD) (hτ : τD < τC) :
    ∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun a β τC τD x = 0 :=
  (existsUnique_stagHuntFun_eq_zero_Ioo_iff_of_lt ha hβ.1 hτD hτ).mpr
    (stagHuntFun_one_pos_of_mul_beta_le_one ha hβ hab hτD hτ)

/-- When $1 \le a$, $\beta \in (0, 1)$, and $0 \le \tau_C < \tau_D$, $F(1) < 0$ always holds. -/
theorem stagHuntFun_one_neg_of_lt
    {a β τC τD : ℝ} (ha : 1 ≤ a) (hβ : β ∈ Ioo 0 1) (hτC : 0 ≤ τC) (hτ : τC < τD) :
    stagHuntFun a β τC τD 1 < 0 := by
  rw [stagHuntFun_one]
  have hΔ : τC - τD < 0 := sub_neg.mpr hτ
  have hα : stagHuntAlpha τC τD ≤ 0 := by
    rw [stagHuntAlpha_def]; exact div_nonpos_of_nonneg_of_nonpos hτC hΔ.le
  have hβpow : 1 ≤ β ^ stagHuntAlpha τC τD := by
    simpa [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hβ.1 hβ.2.le hα
  linarith [one_le_mul_of_one_le_of_one_le ha hβpow,
    div_pos_of_neg_of_neg (Real.log_neg hβ.1 hβ.2) hΔ]

/-- When $1 \le a$, $\beta \in (0, 1)$, and $0 \le \tau_C < \tau_D$, a unique interior root in
$(0, 1)$ always exists. -/
theorem existsUnique_stagHuntFun_eq_zero_Ioo_of_lt_one_le
    {a β τC τD : ℝ} (ha : 1 ≤ a) (hβ : β ∈ Ioo 0 1) (hτC : 0 ≤ τC) (hτ : τC < τD) :
    ∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun a β τC τD x = 0 :=
  (existsUnique_stagHuntFun_eq_zero_Ioo_iff_of_gt (zero_lt_one.trans_le ha) hβ.1 hτC hτ).mpr
    (stagHuntFun_one_neg_of_lt ha hβ hτC hτ)

/-- When $\beta \in (0, 1)$, $1 < a \beta$, and $0 \le \tau_C < \tau_D$, a unique interior root
in $(0, 1)$ with positive leading eigenvalue always exists. -/
theorem existsUnique_stagHuntFun_eq_zero_and_eigenvalue_pos_Ioo_of_lt
    {a β τC τD : ℝ} (hβ : β ∈ Ioo 0 1) (hab : 1 < a * β) (hτC : 0 ≤ τC) (hτ : τC < τD) :
    ∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun a β τC τD x = 0 ∧
      0 < stagHuntEigenvalue β τC τD x := by
  have ha : 0 < a := zero_lt_one.trans (one_lt_a_of_one_lt_mul_beta hβ hab)
  obtain ⟨x, hx, hFx, hlam⟩ :=
    (exists_stagHuntFun_eq_zero_and_eigenvalue_pos_iff_of_gt ha hβ hτC hτ).mpr hab
  exact ⟨x, ⟨hx, hFx, hlam⟩, fun y ⟨hy, hFy, _⟩ ↦
    (strictAntiOn_stagHuntFun ha hβ.1 hτC hτ).injOn hy.1 hx.1 (hFy.trans hFx.symm)⟩

/-! ### 3. Explicit Lambert $W$ formula and asymptotic limits -/

/-- Closed-form Lambert $W$ formula for the unique positive root $\bar x$ of `stagHuntFun`. -/
def stagHuntStationaryFreq (a β τC τD : ℝ) : ℝ :=
  (τD * a * β ^ (τC / (τC - τD)) / Real.lambertW (τD * β * a * Real.exp τD)) ^
    ((τC - τD) / τD)

/-- Definitional unfolding of `stagHuntStationaryFreq`. -/
theorem stagHuntStationaryFreq_def (a β τC τD : ℝ) :
    stagHuntStationaryFreq a β τC τD =
      (τD * a * β ^ (τC / (τC - τD)) / Real.lambertW (τD * β * a * Real.exp τD)) ^
        ((τC - τD) / τD) := by rfl

/-- For $a > 0$, $\beta > 0$, and $\tau_D > 0$, `stagHuntStationaryFreq a β τC τD > 0`. -/
theorem stagHuntStationaryFreq_pos
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτD : 0 < τD) :
    0 < stagHuntStationaryFreq a β τC τD := by
  rw [stagHuntStationaryFreq_def]
  have hW := Real.lambertW_pos (mul_pos (mul_pos (mul_pos hτD hβ) ha) (Real.exp_pos τD))
  exact Real.rpow_pos_of_pos
    (div_pos (mul_pos (mul_pos hτD ha) (Real.rpow_pos_of_pos hβ _)) hW) _

private lemma mul_stagHuntFun_eq_log_sub
    {a β τC τD x : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτD : 0 < τD) (hτ : τC ≠ τD) (hx : 0 < x) :
    τD * stagHuntFun a β τC τD x =
      Real.log (τD * β * a * Real.exp τD) -
        (τD * a * β ^ (stagHuntAlpha τC τD) * x ^ (1 - stagHuntAlpha τC τD) +
          Real.log (τD * a * β ^ (stagHuntAlpha τC τD) * x ^ (1 - stagHuntAlpha τC τD))) := by
  have hΔ : τC - τD ≠ 0 := sub_ne_zero.mpr hτ
  set α := stagHuntAlpha τC τD
  have hβpow : 0 < β ^ α := Real.rpow_pos_of_pos hβ α
  have hxpow : 0 < x ^ (1 - α) := Real.rpow_pos_of_pos hx (1 - α)
  have hlog_arg : Real.log (τD * β * a * Real.exp τD) =
      Real.log τD + Real.log β + Real.log a + τD := by
    rw [Real.log_mul (mul_pos (mul_pos hτD hβ) ha).ne' (Real.exp_ne_zero τD),
      Real.log_mul (mul_pos hτD hβ).ne' ha.ne', Real.log_mul hτD.ne' hβ.ne', Real.log_exp]
  have hlog_w : Real.log (τD * a * β ^ α * x ^ (1 - α)) =
      Real.log τD + Real.log a + α * Real.log β + (1 - α) * Real.log x := by
    rw [Real.log_mul (mul_pos (mul_pos hτD ha) hβpow).ne' hxpow.ne',
      Real.log_mul (mul_pos hτD ha).ne' hβpow.ne', Real.log_mul hτD.ne' ha.ne',
      Real.log_rpow hβ, Real.log_rpow hx]
  have hα0 : α = 1 + τD / (τC - τD) := by linarith [stagHuntAlpha_sub_one hτ]
  rw [stagHuntFun_def, hlog_arg, hlog_w, Real.log_div hx.ne' hβ.ne', one_sub_stagHuntAlpha hτ]
  dsimp [α] at hα0 ⊢; rw [hα0]; field_simp [hΔ]; ring

/-- For $a > 0$, $\beta > 0$, $\tau_D > 0$, $\tau_C \neq \tau_D$, and $x > 0$,
`stagHuntFun a β τC τD x = 0 ↔ x = stagHuntStationaryFreq a β τC τD`. -/
theorem stagHuntFun_eq_zero_iff_eq_stagHuntStationaryFreq
    {a β τC τD x : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτD : 0 < τD) (hτ : τC ≠ τD) (hx : 0 < x) :
    stagHuntFun a β τC τD x = 0 ↔ x = stagHuntStationaryFreq a β τC τD := by
  have hΔ : τC - τD ≠ 0 := sub_ne_zero.mpr hτ
  set α := stagHuntAlpha τC τD
  set Y := τD * β * a * Real.exp τD
  set A := τD * a * β ^ α
  set w := A * x ^ (1 - α)
  have hY : 0 < Y := mul_pos (mul_pos (mul_pos hτD hβ) ha) (Real.exp_pos τD)
  have hA : 0 < A := mul_pos (mul_pos hτD ha) (Real.rpow_pos_of_pos hβ α)
  have hw : 0 < w := mul_pos hA (Real.rpow_pos_of_pos hx (1 - α))
  have hW : 0 < Real.lambertW Y := Real.lambertW_pos hY
  have hF_iff : stagHuntFun a β τC τD x = 0 ↔ w + Real.log w = Real.log Y := by
    rw [← mul_eq_zero_iff_left hτD.ne', mul_stagHuntFun_eq_log_sub ha hβ hτD hτ hx,
      sub_eq_zero, eq_comm]
  have hw_iff : w + Real.log w = Real.log Y ↔ Real.lambertW Y = w := by
    rw [Real.lambertW_eq_iff (by linarith [Real.exp_pos (-1), hY]) (by linarith),
      ← show Real.log (w * Real.exp w) = w + Real.log w by
        rw [Real.log_mul hw.ne' (Real.exp_ne_zero w), Real.log_exp, add_comm]]
    exact ⟨fun h ↦ Real.log_injOn_pos (mul_pos hw (Real.exp_pos w)) hY h, congrArg Real.log⟩
  rw [hF_iff, hw_iff, stagHuntStationaryFreq_def]
  change Real.lambertW Y = A * x ^ (1 - α) ↔ x = (A / Real.lambertW Y) ^ ((τC - τD) / τD)
  have hpow_iff : Real.lambertW Y = A * x ^ (1 - α) ↔ x ^ (-(1 - α)) = A / Real.lambertW Y := by
    have hxpow : x ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hx (1 - α)).ne'
    rw [Real.rpow_neg hx.le]
    exact ⟨fun h ↦ by rw [h]; field_simp [hA.ne', hxpow],
      fun h ↦ by rw [← (eq_div_iff hW.ne').mp h]; field_simp [hxpow]⟩
  have hexp_inv : (-(1 - α)) * ((τC - τD) / τD) = 1 := by
    rw [one_sub_stagHuntAlpha hτ]; field_simp [hΔ, hτD.ne']
  rw [hpow_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [h, ← Real.rpow_mul (div_pos hA hW).le, mul_comm, hexp_inv, Real.rpow_one]⟩
  have h1 := congrArg (fun z : ℝ ↦ z ^ ((τC - τD) / τD)) h
  rwa [← Real.rpow_mul hx.le, hexp_inv, Real.rpow_one] at h1

/-- `stagHuntStationaryFreq a β τC τD` is a zero of `stagHuntFun a β τC τD`. -/
theorem stagHuntFun_stagHuntStationaryFreq
    {a β τC τD : ℝ} (ha : 0 < a) (hβ : 0 < β) (hτD : 0 < τD) (hτ : τC ≠ τD) :
    stagHuntFun a β τC τD (stagHuntStationaryFreq a β τC τD) = 0 :=
  (stagHuntFun_eq_zero_iff_eq_stagHuntStationaryFreq ha hβ hτD hτ
    (stagHuntStationaryFreq_pos ha hβ hτD)).mpr rfl

/-- Asymptotic helper: for any $c > 0$, $\frac{W_0(c t e^t)}{t} \to 1$ as $t \to +\infty$. -/
theorem tendsto_lambertW_mul_exp_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.lambertW (c * t * Real.exp t) / t) atTop (𝓝 1) := by
  have hy_top : Tendsto (fun t : ℝ ↦ c * t * Real.exp t) atTop atTop :=
    (tendsto_id.const_mul_atTop hc).atTop_mul_atTop₀ Real.tendsto_exp_atTop
  have hlog_div : Tendsto (fun t : ℝ ↦ Real.log (c * t * Real.exp t) / t) atTop (𝓝 1) := by
    have hsum : Tendsto (fun t : ℝ ↦ Real.log c / t + Real.log t / t + 1) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds.div_atTop tendsto_id).add
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).add (tendsto_const_nhds (x := (1 : ℝ)))
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.log_mul (mul_pos hc ht).ne' (Real.exp_ne_zero t),
      Real.log_mul hc.ne' ht.ne', Real.log_exp]; field_simp [ht.ne']
  have hprod : Tendsto
      (fun t : ℝ ↦ (Real.lambertW (c * t * Real.exp t) / Real.log (c * t * Real.exp t)) *
        (Real.log (c * t * Real.exp t) / t))
      atTop (𝓝 1) := by simpa using (Real.tendsto_lambertW_div_log_atTop.comp hy_top).mul hlog_div
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hy_top.eventually_gt_atTop 1] with t _ hy
  exact div_mul_div_cancel₀ (Real.log_pos hy).ne'

/-- Asymptotic expansion $W_0(a \tau_C e^{\tau_C}) - \tau_C \to \ln a$ as $\tau_C \to +\infty$
for $a > 0$. -/
theorem tendsto_lambertW_mul_exp_sub_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun τC : ℝ ↦ Real.lambertW (a * τC * Real.exp τC) - τC)
      atTop (𝓝 (Real.log a)) := by
  have hlog : Tendsto
      (fun τC : ℝ ↦ Real.log a - Real.log (Real.lambertW (a * τC * Real.exp τC) / τC))
      atTop (𝓝 (Real.log a)) := by
    simpa [Function.comp_def, Real.log_one] using tendsto_const_nhds.sub
      ((Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_lambertW_mul_exp_div_atTop ha))
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hy : 0 < a * t * Real.exp t := mul_pos (mul_pos ha ht) (Real.exp_pos t)
  have hid := Real.lambertW_add_log_eq_log hy
  rw [Real.log_mul (mul_pos ha ht).ne' (Real.exp_ne_zero t),
    Real.log_mul ha.ne' ht.ne', Real.log_exp] at hid
  rw [Real.log_div (Real.lambertW_pos hy).ne' ht.ne']; linarith

/-- For $\tau_C = \tau$ and $\tau_D = 2 \tau$ with $\tau \neq 0$, $\alpha = -1$. -/
@[simp, grind =]
theorem stagHuntAlpha_two_mul {τ : ℝ} (hτ : τ ≠ 0) :
    stagHuntAlpha τ (2 * τ) = -1 := by
  rw [stagHuntAlpha_def, show τ - 2 * τ = -τ by ring, div_neg, div_self hτ]

/-- Simplification of `stagHuntFun` along $\tau_C = \tau$, $\tau_D = 2\tau$ ($\tau \neq 0$):
$F(x) = 1 - \frac{1}{\tau} \ln(x / \beta) - a \beta^{-1} x^2$. -/
theorem stagHuntFun_self_two_mul {a β τ x : ℝ} (hτ : τ ≠ 0) :
    stagHuntFun a β τ (2 * τ) x = 1 - (1 / τ) * Real.log (x / β) - a * β⁻¹ * x ^ 2 := by
  rw [stagHuntFun_def, stagHuntAlpha_two_mul hτ, show τ - 2 * τ = -τ by ring,
    show (1 : ℝ) - (-1) = 2 by ring, Real.rpow_neg_one, Real.rpow_two,
    div_neg, neg_mul, ← sub_eq_add_neg]

/-- For $\tau_C = \tau$ and $\tau_D = 2 \tau$, `stagHuntStationaryFreq a β τ (2 * τ)` converges
to $\sqrt{\beta / a}$ as $\tau \to +\infty$ for $a > 0$ and $\beta > 0$. -/
theorem tendsto_stagHuntStationaryFreq_two_mul_atTop
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    Tendsto (fun τ : ℝ ↦ stagHuntStationaryFreq a β τ (2 * τ))
      atTop (𝓝 (Real.sqrt (β / a))) := by
  have hW_div : Tendsto
      (fun τ : ℝ ↦ Real.lambertW (β * a * (2 * τ) * Real.exp (2 * τ)) / (2 * τ)) atTop (𝓝 1) :=
    (tendsto_lambertW_mul_exp_div_atTop (mul_pos hβ ha)).comp
      (tendsto_id.const_mul_atTop (by norm_num))
  have hbase : Tendsto (fun τ : ℝ ↦ (a * β ^ (-1 : ℝ)) /
      (Real.lambertW (β * a * (2 * τ) * Real.exp (2 * τ)) / (2 * τ)))
      atTop (𝓝 (a * β ^ (-1 : ℝ))) := by
    convert tendsto_const_nhds.div hW_div one_ne_zero using 2; rw [div_one]
  have hrpow := hbase.rpow (tendsto_const_nhds (x := (-1 / 2 : ℝ)))
    (Or.inl (mul_pos ha (Real.rpow_pos_of_pos hβ _)).ne')
  have hlim_eq : (a * β ^ (-1 : ℝ)) ^ (-1 / 2 : ℝ) = Real.sqrt (β / a) := by
    rw [show a * β ^ (-1 : ℝ) = (β / a)⁻¹ by rw [Real.rpow_neg_one, inv_div]; ring,
      ← Real.rpow_neg_one (β / a), ← Real.rpow_mul (div_pos hβ ha).le,
      show (-1 : ℝ) * (-1 / 2 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [← hlim_eq]; refine hrpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  rw [stagHuntStationaryFreq_def, ← stagHuntAlpha_def, stagHuntAlpha_two_mul hτ.ne',
    show (τ - 2 * τ) / (2 * τ) = -1 / 2 by field_simp [hτ.ne']; ring,
    show 2 * τ * β * a = β * a * (2 * τ) by ring]
  congr 1; field_simp [hτ.ne']

/-- Exact radical form $\sqrt{(3 / 5) / 5} = \sqrt{3} / 5$ for `classicalStagHuntMatrix`. -/
theorem classicalStagHunt_sqrt_beta_div_a :
    Real.sqrt ((3 / 5 : ℝ) / 5) = Real.sqrt 3 / 5 := by
  rw [show (3 / 5 : ℝ) / 5 = 3 / 5 ^ 2 by norm_num,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]

/-- For fixed $\tau_C$, as $\tau_D \to +\infty$, `stagHuntAlpha τC τD` tends to $0$. -/
theorem tendsto_stagHuntAlpha_atTop (τC : ℝ) :
    Tendsto (fun τD : ℝ ↦ stagHuntAlpha τC τD) atTop (𝓝 0) := by
  simp only [stagHuntAlpha_def]
  refine (tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop (-τC) tendsto_id) :
      Tendsto (fun τD : ℝ ↦ (-τC) / (τD - τC)) atTop (𝓝 0)).congr fun τD ↦ ?_
  rw [← neg_div_neg_eq, neg_neg, neg_sub]

/-- For fixed $\tau_C$ and $\beta > 0$, $x > 0$, `stagHuntFun a β τC τD x` converges pointwise to
$1 - a x$ as $\tau_D \to +\infty$. -/
theorem tendsto_stagHuntFun_atTop
    {a β : ℝ} (hβ : 0 < β) (τC : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun τD : ℝ ↦ stagHuntFun a β τC τD x) atTop (𝓝 (1 - a * x)) := by
  have hinv : Tendsto (fun τD : ℝ ↦ 1 / (τC - τD)) atTop (𝓝 0) := by
    refine (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (-τC) tendsto_id) :
        Tendsto (fun τD : ℝ ↦ (-1 : ℝ) / (τD - τC)) atTop (𝓝 0)).congr fun τD ↦ ?_
    rw [← neg_div_neg_eq, neg_neg, neg_sub]
  have hα := tendsto_stagHuntAlpha_atTop τC
  have hβpow : Tendsto (fun τD : ℝ ↦ β ^ stagHuntAlpha τC τD) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow hβ.ne').tendsto.comp hα
  have h1α : Tendsto (fun τD : ℝ ↦ 1 - stagHuntAlpha τC τD) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hα
  have hxpow : Tendsto (fun τD : ℝ ↦ x ^ (1 - stagHuntAlpha τC τD)) atTop (𝓝 x) := by
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow hx.ne').tendsto.comp h1α
  rw [show (1 - a * x : ℝ) = 1 + 0 - a * 1 * x by ring]; simp only [stagHuntFun_def]
  exact ((tendsto_const_nhds (x := (1 : ℝ))).add (by
    simpa using hinv.mul_const (Real.log (x / β)))).sub
    ((tendsto_const_nhds (x := a).mul hβpow).mul hxpow)

/-- For fixed $\tau_C$, as $\tau_D \to +\infty$, `stagHuntStationaryFreq a β τC τD` converges to
$1 / a$ for $a > 0$ and $\beta > 0$. -/
theorem tendsto_stagHuntStationaryFreq_atTop
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (τC : ℝ) :
    Tendsto (fun τD : ℝ ↦ stagHuntStationaryFreq a β τC τD) atTop (𝓝 (1 / a)) := by
  have hβpow : Tendsto (fun τD : ℝ ↦ β ^ (stagHuntAlpha τC τD)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_const_rpow hβ.ne').tendsto.comp (tendsto_stagHuntAlpha_atTop τC)
  have hbase : Tendsto (fun τD : ℝ ↦ (a * β ^ (stagHuntAlpha τC τD)) /
      (Real.lambertW (β * a * τD * Real.exp τD) / τD)) atTop (𝓝 a) := by
    convert (tendsto_const_nhds.mul hβpow).div
      (tendsto_lambertW_mul_exp_div_atTop (mul_pos hβ ha)) one_ne_zero using 2
    rw [mul_one, div_one]
  have h1 : Tendsto (fun τD : ℝ ↦ τC / τD - 1) atTop (𝓝 (-1)) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hexp : Tendsto (fun τD : ℝ ↦ (τC - τD) / τD) atTop (𝓝 (-1)) := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τD hτD; rw [sub_div, div_self hτD.ne']
  have hrpow := hbase.rpow hexp (Or.inl ha.ne')
  rw [Real.rpow_neg_one, inv_eq_one_div] at hrpow
  refine hrpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τD hτD
  rw [stagHuntStationaryFreq_def, stagHuntAlpha_def, show τD * β * a = β * a * τD by ring]
  congr 1; field_simp [hτD.ne']

/-! ### 4. Critical extinction threshold along $\tau_C = 2\tau, \tau_D = \tau$ -/

/-- Critical delay threshold $\tau^* = \frac{-\ln \beta}{a \beta^2 - 1}$ along the cross-section
$\tau_C = 2 \tau$, $\tau_D = \tau$ when $a \beta^2 > 1$. -/
def stagHuntPanelCCritTau (a β : ℝ) : ℝ := -Real.log β / (a * β ^ 2 - 1)

/-- Definitional unfolding of `stagHuntPanelCCritTau`. -/
theorem stagHuntPanelCCritTau_def (a β : ℝ) :
    stagHuntPanelCCritTau a β = -Real.log β / (a * β ^ 2 - 1) := by rfl

/-- Along $\tau_C = 2\tau$ and $\tau_D = \tau$ with $\tau \neq 0$, $\alpha = 2$. -/
@[simp, grind =]
theorem stagHuntAlpha_two_mul_self {τ : ℝ} (hτ : τ ≠ 0) :
    stagHuntAlpha (2 * τ) τ = 2 := by
  rw [stagHuntAlpha_def, show 2 * τ - τ = τ by ring, mul_div_cancel_right₀ 2 hτ]

/-- Along $\tau_C = 2\tau$ and $\tau_D = \tau$ with $\tau \neq 0$,
$F(1) = 1 - \frac{\ln \beta}{\tau} - a \beta^2$. -/
theorem stagHuntFun_two_mul_self_one {a β τ : ℝ} (hτ : τ ≠ 0) :
    stagHuntFun a β (2 * τ) τ 1 = 1 - Real.log β / τ - a * β ^ 2 := by
  rw [stagHuntFun_one, stagHuntAlpha_two_mul_self hτ, show 2 * τ - τ = τ by ring, Real.rpow_two]

/-- For $\beta \in (0, 1)$ and $1 < a \beta^2$, `stagHuntPanelCCritTau a β > 0`. -/
theorem stagHuntPanelCCritTau_pos {a β : ℝ} (hβ : β ∈ Ioo 0 1) (hab2 : 1 < a * β ^ 2) :
    0 < stagHuntPanelCCritTau a β :=
  div_pos (neg_pos.mpr (Real.log_neg hβ.1 hβ.2)) (sub_pos.mpr hab2)

/-- For $1 < a \beta^2$ and $\tau > 0$, $F(1) > 0$ along $(2\tau, \tau)$ if and only if
$\tau < \mathrm{stagHuntPanelCCritTau}\;a\;\beta$. -/
theorem stagHuntFun_two_mul_self_one_pos_iff
    {a β τ : ℝ} (hab2 : 1 < a * β ^ 2) (hτ : 0 < τ) :
    0 < stagHuntFun a β (2 * τ) τ 1 ↔ τ < stagHuntPanelCCritTau a β := by
  have hrew : τ * (1 - Real.log β / τ - a * β ^ 2) = -Real.log β - τ * (a * β ^ 2 - 1) := by
    field_simp [hτ.ne']; ring
  rw [stagHuntFun_two_mul_self_one hτ.ne', stagHuntPanelCCritTau_def,
    ← mul_pos_iff_of_pos_left hτ, hrew, sub_pos, lt_div_iff₀ (sub_pos.mpr hab2)]

/-- Along $(2\tau, \tau)$ with $a > 0$, $\beta \in (0, 1)$, $1 < a \beta^2$, and $\tau > 0$,
a unique interior root in $(0, 1)$ exists if and only if
$\tau < \mathrm{stagHuntPanelCCritTau}\;a\;\beta$. -/
theorem existsUnique_stagHuntFun_two_mul_self_eq_zero_Ioo_iff
    {a β τ : ℝ} (ha : 0 < a) (hβ : β ∈ Ioo 0 1) (hab2 : 1 < a * β ^ 2) (hτ : 0 < τ) :
    (∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun a β (2 * τ) τ x = 0) ↔
      τ < stagHuntPanelCCritTau a β := by
  rw [existsUnique_stagHuntFun_eq_zero_Ioo_iff_of_lt ha hβ.1 hτ.le (by linarith),
    stagHuntFun_two_mul_self_one_pos_iff hab2 hτ]

/-- Along $(2\tau, \tau)$ with $\beta \in (0, 1)$, $1 < a \beta^2$, and $\tau > 0$, a unique
interior root with positive leading eigenvalue exists if and only if
$\tau < \mathrm{stagHuntPanelCCritTau}\;a\;\beta$. -/
theorem existsUnique_stagHuntFun_two_mul_self_eq_zero_and_eigenvalue_pos_Ioo_iff
    {a β τ : ℝ} (hβ : β ∈ Ioo 0 1) (hab2 : 1 < a * β ^ 2) (hτ : 0 < τ) :
    (∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun a β (2 * τ) τ x = 0 ∧
      0 < stagHuntEigenvalue β (2 * τ) τ x) ↔ τ < stagHuntPanelCCritTau a β := by
  have ha : 0 < a := pos_of_mul_pos_left (zero_lt_one.trans hab2) (sq_nonneg β)
  have hab : 1 < a * β := by
    have := mul_lt_mul_of_pos_left hβ.2 (mul_pos ha hβ.1)
    linarith [show (a * β) * β = a * β ^ 2 by ring]
  rw [existsUnique_stagHuntFun_eq_zero_and_eigenvalue_pos_iff_of_lt ha hβ hτ.le (by linarith),
    stagHuntFun_two_mul_self_one_pos_iff hab2 hτ]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hab, h⟩⟩

/-- For $\tau \ge \mathrm{stagHuntPanelCCritTau}\;a\;\beta$ ($a > 0$, $\beta \in (0, 1)$,
$1 < a \beta^2$), `stagHuntFun a β (2 * τ) τ x < 0` on $(0, 1)$. -/
theorem stagHuntFun_two_mul_self_neg_of_ge
    {a β τ x : ℝ} (ha : 0 < a) (hβ : β ∈ Ioo 0 1) (hab2 : 1 < a * β ^ 2)
    (hτ : stagHuntPanelCCritTau a β ≤ τ) (hx : x ∈ Ioo 0 1) :
    stagHuntFun a β (2 * τ) τ x < 0 := by
  have hτ_pos : 0 < τ := (stagHuntPanelCCritTau_pos hβ hab2).trans_le hτ
  have hF1 : stagHuntFun a β (2 * τ) τ 1 ≤ 0 := by
    rwa [← not_lt, stagHuntFun_two_mul_self_one_pos_iff hab2 hτ_pos, not_lt]
  exact (strictMonoOn_stagHuntFun ha hβ.1 hτ_pos.le (by linarith : τ < 2 * τ)
    hx.1 zero_lt_one hx.2).trans_le hF1

/-- When $a > 0$, $\beta \in (0, 1)$, and $a \beta^2 \le 1$, a unique interior root of
`stagHuntFun a β (2 * τ) τ` in $(0, 1)$ exists for every $\tau > 0$. -/
theorem existsUnique_stagHuntFun_two_mul_self_eq_zero_Ioo_of_le
    {a β τ : ℝ} (ha : 0 < a) (hβ : β ∈ Ioo 0 1) (hab2 : a * β ^ 2 ≤ 1) (hτ : 0 < τ) :
    ∃! x, x ∈ Ioo 0 1 ∧ stagHuntFun a β (2 * τ) τ x = 0 := by
  rw [existsUnique_stagHuntFun_eq_zero_Ioo_iff_of_lt ha hβ.1 hτ.le (by linarith),
    stagHuntFun_two_mul_self_one hτ.ne']
  linarith [div_neg_of_neg_of_pos (Real.log_neg hβ.1 hβ.2) hτ]

/-! ### 5. Concrete disproofs of false inline equivalences in Section III.A -/

private lemma log_five_div_three_gt : (5108 / 10000 : ℝ) < Real.log (5 / 3) := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [Real.log_five_gt_d9, Real.log_three_lt_d9]

private lemma log_three_div_five_eq : Real.log (3 / 5 : ℝ) = -Real.log (5 / 3) := by
  rw [← Real.log_inv]; norm_num

/-- Concrete sign-reversal counterexample for $\tau_D < \tau_C$: at $a = 5$, $\beta = 3 / 5$,
$\tau_C = 3 / 2$, $\tau_D = 1$, $1 - a \beta^{\alpha} < 0$, yet $F(1) > 0$ and an interior root
of `stagHuntFun` exists in $(0, 1)$. -/
theorem counterexample_stagHuntFun_one_lt_sign_reversal :
    1 - (5 : ℝ) * (3 / 5 : ℝ) ^ stagHuntAlpha (3 / 2) 1 < 0 ∧
      0 < stagHuntFun 5 (3 / 5) (3 / 2) 1 1 ∧
      ∃ x ∈ Ioo 0 1, stagHuntFun 5 (3 / 5) (3 / 2) 1 x = 0 := by
  have hα : stagHuntAlpha (3 / 2) 1 = 3 := by rw [stagHuntAlpha_def]; norm_num
  have hrpow : (3 / 5 : ℝ) ^ (3 : ℝ) = 27 / 125 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hF1 : 0 < stagHuntFun 5 (3 / 5) (3 / 2) 1 1 := by
    rw [stagHuntFun_one, hα, hrpow, log_three_div_five_eq]
    norm_num; linarith [log_five_div_three_gt]
  exact ⟨by rw [hα, hrpow]; norm_num, hF1,
    (exists_stagHuntFun_eq_zero_Ioo_iff_of_lt (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr hF1⟩

/-- Disproof of the false inline equivalence at line 309 ($\tau_C > \tau_D$): at $a = 5$,
$\beta = 3 / 5$, $\tau_C = 3 / 2$, $\tau_D = 1$, we have $F(1) > 0$ while
$\beta \ge a^{-1/\alpha}$. -/
theorem not_stagHuntFun_one_pos_iff_beta_lt :
    ¬ (0 < stagHuntFun 5 (3 / 5) (3 / 2) 1 1 ↔
      (3 / 5 : ℝ) < (5 : ℝ) ^ (-(1 / stagHuntAlpha (3 / 2) 1))) := by
  intro hiff
  have hlt : (3 / 5 : ℝ) < (5 : ℝ) ^ (-(1 / stagHuntAlpha (3 / 2) 1)) :=
    hiff.mp counterexample_stagHuntFun_one_lt_sign_reversal.2.1
  have hα : stagHuntAlpha (3 / 2) 1 = 3 := by rw [stagHuntAlpha_def]; norm_num
  rw [hα] at hlt
  have hpow : (3 / 5 : ℝ) ^ (3 : ℕ) < ((5 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
  have hrhs : ((5 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) = 1 / 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  rw [hrhs] at hpow
  norm_num at hpow

/-- Concrete sign-reversal counterexample for $\tau_C < \tau_D$: at $a = 1 / 2$, $\beta = 1 / 2$,
$\tau_C = 1$, $\tau_D = 3$, $1 - a \beta^{-|\alpha|} > 0$, yet $F(1) < 0$ and an interior root
of `stagHuntFun` exists in $(0, 1)$. -/
theorem counterexample_stagHuntFun_one_gt_sign_reversal :
    0 < 1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (-|stagHuntAlpha 1 3|) ∧
      stagHuntFun (1 / 2) (1 / 2) 1 3 1 < 0 ∧
      ∃ x ∈ Ioo 0 1, stagHuntFun (1 / 2) (1 / 2) 1 3 x = 0 := by
  have hα : stagHuntAlpha 1 3 = -1 / 2 := by rw [stagHuntAlpha_def]; norm_num
  have habs : -|stagHuntAlpha 1 3| = -1 / 2 := by rw [hα]; norm_num
  have hrpow : (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) = Real.sqrt 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num), inv_inv,
      ← Real.sqrt_eq_rpow]
  have hsqrt_gt : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hF1 : stagHuntFun (1 / 2) (1 / 2) 1 3 1 < 0 := by
    rw [stagHuntFun_one, hα, hrpow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    norm_num; linarith [Real.log_two_gt_d9, hsqrt_gt]
  exact ⟨by rw [habs, hrpow]; linarith, hF1,
    (exists_stagHuntFun_eq_zero_Ioo_iff_of_gt (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr hF1⟩

/-- Disproof of the false inline equivalence at line 317 ($\tau_C < \tau_D$): at $a = 1 / 2$,
$\beta = 1 / 2$, $\tau_C = 1$, $\tau_D = 3$, we have $F(1) < 0$ while
$\beta \ge a^{1/|\alpha|}$. -/
theorem not_stagHuntFun_one_neg_iff_beta_lt :
    ¬ (stagHuntFun (1 / 2) (1 / 2) 1 3 1 < 0 ↔
      (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (1 / |stagHuntAlpha 1 3|)) := by
  intro hiff
  have hlt : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (1 / |stagHuntAlpha 1 3|) :=
    hiff.mp counterexample_stagHuntFun_one_gt_sign_reversal.2.1
  have hα : stagHuntAlpha 1 3 = -1 / 2 := by rw [stagHuntAlpha_def]; norm_num
  rw [hα, show 1 / |(-1 / 2 : ℝ)| = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hlt
  norm_num at hlt

end Papers.arxiv_2102_03823

end

end
