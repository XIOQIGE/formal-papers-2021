module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Aïcha Balhag, Zaki Chbani,
   and Hassan Riahi, "Damped inertial dynamics with vanishing Tikhonov regularization: strong
   asymptotic convergence towards the minimum norm solution", arXiv:2108.00203v1 (2021),
   https://arxiv.org/abs/2108.00203 (J. Differential Equations, 2022, DOI
   https://doi.org/10.1016/j.jde.2021.12.005). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tikhonov Regularization Parameter Analysis for Damped Inertial Dynamics

Parameter schedules, controlled-decay hypotheses `(\mathrm{CD})_\lambda` (`IsControlledDecay`) and
`(\mathcal{H}_1)` (`IsControlledDecayH1`), integrating factor `dampingFactor`, and explicit
polynomial and inverse-square schedule asymptotic estimates for the `(TRIGS)` dynamical system.

## Main declarations

* `Papers.arxiv_2108_00203.IsTikhonovSchedule`: regularity, positivity, monotonicity, and
  vanishing
  conditions on a Tikhonov regularization schedule `\varepsilon` on `[t_0, +\infty)`.
* `Papers.arxiv_2108_00203.IsControlledDecay`: the Attouch–László controlled-decay condition
  `(\mathrm{CD})_\lambda` together with parameter bounds (`lambda_range`, `quad_nonpos`).
* `Papers.arxiv_2108_00203.IsControlledDecayH1`: the strengthened controlled-decay condition
  `(\mathcal{H}_1)` with `a, c > 1`, implication `IsControlledDecayH1.isControlledDecay`, and
  universal parameter consistency `exists_h1_params_of_pos`.
* `Papers.arxiv_2108_00203.dampingRate`, `Papers.arxiv_2108_00203.dampingFactor`,
  `Papers.arxiv_2108_00203.lyapEnergyRhs`: integrating factor and right-hand side bound in the
  Lyapunov
  energy estimate.
* `Papers.arxiv_2108_00203.isTikhonovSchedule_rpow_neg`,
  `Papers.arxiv_2108_00203.exists_h1_rpow_neg`,
  `Papers.arxiv_2108_00203.lyapEnergyRhs_rpow_neg_bound`,
  `Papers.arxiv_2108_00203.lyapEnergyRhs_rpow_neg_isBigO`: polynomial schedule `\varepsilon(t) =
  t^{-p}`
  for `0 < p < 2`.
* `Papers.arxiv_2108_00203.isTikhonovSchedule_div_sq`,
  `Papers.arxiv_2108_00203.not_isControlledDecayH1_div_sq_of_le`,
  `Papers.arxiv_2108_00203.exists_c0_isControlledDecayH1_div_sq`,
  `Papers.arxiv_2108_00203.lyapEnergyRhs_div_sq_bound`,
  `Papers.arxiv_2108_00203.lyapEnergyRhs_div_sq_isBigO`: inverse-square schedule
  `\varepsilon(t) = c_0 / t^2`, refuting `(\mathcal{H}_1)` for `c_0 \le 9 / \delta^2` and
  establishing it (with `O(t^{-2})` energy RHS bound) for `c_0` sufficiently large.

## Source correspondence

* `ABCR_Strong_Tikhonov_July_30_2021-JDE.tex`:
  - Standing hypothesis `(\mathcal{H}_0)` for `\varepsilon` (line 243): `IsTikhonovSchedule`.
  - Controlled-decay definition `(\mathrm{CD})_\lambda` (`\label{AL-growth}`, lines 287–293):
    `IsControlledDecay`.
  - Hypothesis `(\mathcal{H}_1)` and `\eqref{Lyap-basic1}` integrating factor (lines 577–593,
    718–726): `IsControlledDecayH1`, `dampingRate`, `dampingFactor`, `lyapEnergyRhs`.
  - Parameter consistency and `(\mathcal{H}_1) \implies (\mathrm{CD})_\lambda` remarks
    (lines 788–823): `exists_h1_params_of_pos`, `IsControlledDecayH1.isControlledDecay`.
  - Polynomial schedule analysis (`\label{thm:model-aa}`, lines 837–943):
    `isTikhonovSchedule_rpow_neg`, `exists_h1_rpow_neg`, `lyapEnergyRhs_rpow_neg_bound`,
    `lyapEnergyRhs_rpow_neg_isBigO`.
  - Inverse-square schedule remark (lines 981–986): `isTikhonovSchedule_div_sq`,
    `not_isControlledDecayH1_div_sq_of_le`, `exists_c0_isControlledDecayH1_div_sq`,
    `lyapEnergyRhs_div_sq_bound`, `lyapEnergyRhs_div_sq_isBigO`.

## Formalization Notes

* `ABCR_Strong_Tikhonov_July_30_2021-JDE.tex` (arXiv:2108.00203v1, Section 3, Remark lines 981–986):
  the remark states that `\varepsilon(t) = c / t^2` satisfies `(\mathcal{H}_1)` for `c`
  sufficiently small. Since `\frac{d}{dt}(1/\sqrt{c/t^2}) = 1/\sqrt{c}` increases as `c` decreases
  while `(\mathcal{H}_1)` bounds this derivative above by
  `\min(2\lambda - \delta, \delta - \frac{a+1}{a}\lambda) < \delta / 3`, `(\mathcal{H}_1)` fails
  whenever `c \le 9 / \delta^2` (`not_isControlledDecayH1_div_sq_of_le`) and holds instead when
  `c` is sufficiently large (`exists_c0_isControlledDecayH1_div_sq`), yielding the `O(1/t^2)`
  Lyapunov bound (`lyapEnergyRhs_div_sq_isBigO`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Interval

namespace Papers.arxiv_2108_00203

/-! ### Tikhonov Regularization Schedules -/

/-- A *Tikhonov schedule* on `[t₀, +∞)` is a positive, nonincreasing, $C^1$ function
$\varepsilon : \mathbb{R} \to \mathbb{R}$ tending to $0$ as $t \to +\infty$. -/
def IsTikhonovSchedule (ε : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  (∀ t ≥ t₀, 0 < ε t) ∧ AntitoneOn ε (Set.Ici t₀) ∧ ContDiffOn ℝ 1 ε (Set.Ici t₀) ∧
    Tendsto ε atTop (𝓝 0)

theorem isTikhonovSchedule_def (ε : ℝ → ℝ) (t₀ : ℝ) :
    IsTikhonovSchedule ε t₀ =
      ((∀ t ≥ t₀, 0 < ε t) ∧ AntitoneOn ε (Set.Ici t₀) ∧ ContDiffOn ℝ 1 ε (Set.Ici t₀) ∧
        Tendsto ε atTop (𝓝 0)) := rfl

@[simp, grind =] theorem isTikhonovSchedule_iff {ε : ℝ → ℝ} {t₀ : ℝ} :
    IsTikhonovSchedule ε t₀ ↔
      (∀ t ≥ t₀, 0 < ε t) ∧ AntitoneOn ε (Set.Ici t₀) ∧ ContDiffOn ℝ 1 ε (Set.Ici t₀) ∧
        Tendsto ε atTop (𝓝 0) :=
  Iff.rfl

namespace IsTikhonovSchedule

/-- Positivity of a Tikhonov schedule on `[t₀, +∞)`. -/
theorem pos {ε : ℝ → ℝ} {t₀ t : ℝ} (hε : IsTikhonovSchedule ε t₀) (ht : t₀ ≤ t) :
    0 < ε t :=
  (isTikhonovSchedule_iff.mp hε).1 t ht

/-- Nonvanishing of a Tikhonov schedule on `[t₀, +∞)`. -/
theorem ne_zero {ε : ℝ → ℝ} {t₀ t : ℝ} (hε : IsTikhonovSchedule ε t₀) (ht : t₀ ≤ t) :
    ε t ≠ 0 :=
  (hε.pos ht).ne'

/-- Monotonicity (`AntitoneOn`) of a Tikhonov schedule on `[t₀, +∞)`. -/
theorem antitoneOn {ε : ℝ → ℝ} {t₀ : ℝ} (hε : IsTikhonovSchedule ε t₀) :
    AntitoneOn ε (Set.Ici t₀) :=
  (isTikhonovSchedule_iff.mp hε).2.1

/-- $C^1$ regularity of a Tikhonov schedule on `[t₀, +∞)`. -/
theorem contDiffOn {ε : ℝ → ℝ} {t₀ : ℝ} (hε : IsTikhonovSchedule ε t₀) :
    ContDiffOn ℝ 1 ε (Set.Ici t₀) :=
  (isTikhonovSchedule_iff.mp hε).2.2.1

/-- Asymptotic vanishing of a Tikhonov schedule at `+\infty`. -/
theorem tendsto {ε : ℝ → ℝ} {t₀ : ℝ} (hε : IsTikhonovSchedule ε t₀) :
    Tendsto ε atTop (𝓝 0) :=
  (isTikhonovSchedule_iff.mp hε).2.2.2

/-- Continuity of a Tikhonov schedule on `[t₀, +∞)`. -/
theorem continuousOn {ε : ℝ → ℝ} {t₀ : ℝ} (hε : IsTikhonovSchedule ε t₀) :
    ContinuousOn ε (Set.Ici t₀) :=
  hε.contDiffOn.continuousOn

/-- Differentiability of a Tikhonov schedule on `[t₀, +∞)`. -/
theorem differentiableOn {ε : ℝ → ℝ} {t₀ : ℝ} (hε : IsTikhonovSchedule ε t₀) :
    DifferentiableOn ℝ ε (Set.Ici t₀) :=
  hε.contDiffOn.differentiableOn one_ne_zero

/-- Within-interval derivative relation for a Tikhonov schedule at `t ≥ t₀`. -/
theorem hasDerivWithinAt {ε : ℝ → ℝ} {t₀ t : ℝ} (hε : IsTikhonovSchedule ε t₀) (ht : t₀ ≤ t) :
    HasDerivWithinAt ε (derivWithin ε (Set.Ici t₀) t) (Set.Ici t₀) t :=
  (hε.differentiableOn t ht).hasDerivWithinAt

/-- Continuity of the within-interval derivative of a Tikhonov schedule on `[t₀, +∞)`. -/
theorem continuousOn_derivWithin {ε : ℝ → ℝ} {t₀ : ℝ} (hε : IsTikhonovSchedule ε t₀) :
    ContinuousOn (derivWithin ε (Set.Ici t₀)) (Set.Ici t₀) :=
  hε.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl

/-- Nonpositivity of the within-interval derivative of a Tikhonov schedule at `t ≥ t₀`. -/
theorem derivWithin_nonpos {ε : ℝ → ℝ} {t₀ t : ℝ} (hε : IsTikhonovSchedule ε t₀) (ht : t₀ ≤ t) :
    derivWithin ε (Set.Ici t₀) t ≤ 0 := by
  have hacc : AccPt t (𝓟 (Set.Ici t₀)) :=
    (uniqueDiffOn_Ici t₀ t ht).accPt
  exact (hε.hasDerivWithinAt ht).nonpos_of_antitoneOn hacc hε.antitoneOn

private lemma rpow_three_halves_eq_sqrt_mul {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = Real.sqrt x * x := by
  have h32 : (3 / 2 : ℝ) = 1 / 2 + 1 := by ring
  rw [h32, Real.rpow_add' hx (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

/-- Derivative of `t ↦ (Real.sqrt (ε t))⁻¹` within `[t₀, +∞)` at `t ≥ t₀`. -/
theorem hasDerivWithinAt_inv_sqrt {ε : ℝ → ℝ} {t₀ t : ℝ} (hε : IsTikhonovSchedule ε t₀)
    (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun s ↦ (Real.sqrt (ε s))⁻¹)
      (-(derivWithin ε (Set.Ici t₀) t) / (2 * (ε t) ^ (3 / 2 : ℝ))) (Set.Ici t₀) t := by
  have hpos : 0 < ε t := hε.pos ht
  have hsqrt_pos : 0 < Real.sqrt (ε t) := Real.sqrt_pos.mpr hpos
  have hd : HasDerivWithinAt (fun s ↦ Real.sqrt (ε s))
      (derivWithin ε (Set.Ici t₀) t / (2 * Real.sqrt (ε t))) (Set.Ici t₀) t :=
    (hε.hasDerivWithinAt ht).sqrt hpos.ne'
  have hinv := hd.inv hsqrt_pos.ne'
  convert hinv using 1
  have hpow : (ε t) ^ (3 / 2 : ℝ) = Real.sqrt (ε t) * ε t :=
    rpow_three_halves_eq_sqrt_mul hpos.le
  have hsq : Real.sqrt (ε t) ^ 2 = ε t := Real.sq_sqrt hpos.le
  rw [hpow]
  field_simp [hsqrt_pos.ne', hpos.ne']
  rw [hsq]

/-- Explicit formula for `derivWithin (fun s ↦ (Real.sqrt (ε s))⁻¹) (Set.Ici t₀) t`
for `t ≥ t₀`. -/
theorem derivWithin_inv_sqrt {ε : ℝ → ℝ} {t₀ t : ℝ} (hε : IsTikhonovSchedule ε t₀)
    (ht : t₀ ≤ t) :
    derivWithin (fun s ↦ (Real.sqrt (ε s))⁻¹) (Set.Ici t₀) t =
      -(derivWithin ε (Set.Ici t₀) t) / (2 * (ε t) ^ (3 / 2 : ℝ)) :=
  (hε.hasDerivWithinAt_inv_sqrt ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)

/-- Nonnegativity of `derivWithin (fun s ↦ (Real.sqrt (ε s))⁻¹) (Set.Ici t₀) t` for `t ≥ t₀`. -/
theorem derivWithin_inv_sqrt_nonneg {ε : ℝ → ℝ} {t₀ t : ℝ} (hε : IsTikhonovSchedule ε t₀)
    (ht : t₀ ≤ t) :
    0 ≤ derivWithin (fun s ↦ (Real.sqrt (ε s))⁻¹) (Set.Ici t₀) t := by
  rw [hε.derivWithin_inv_sqrt ht]
  exact div_nonneg (neg_nonneg.mpr (hε.derivWithin_nonpos ht))
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (hε.pos ht).le _))

end IsTikhonovSchedule

/-! ### Controlled Decay Condition `(CD)_λ` -/

/-- Controlled-decay property `(\mathrm{CD})_\lambda` for a Tikhonov schedule `\varepsilon` on
`[t_0, +\infty)` with damping coefficient `\delta > 0` and Lyapunov parameter `\lambda`. -/
def IsControlledDecay (δ lam : ℝ) (ε : ℝ → ℝ) (t₀ t₁ : ℝ) : Prop :=
  0 < δ ∧ t₀ ≤ t₁ ∧ IsTikhonovSchedule ε t₀ ∧
    (if δ ≤ 2 then δ / 2 < lam ∧ lam < δ
      else (δ + Real.sqrt (δ ^ 2 - 4)) / 2 < lam ∧ lam < δ) ∧
    ∀ t ≥ t₁, derivWithin (fun s ↦ (Real.sqrt (ε s))⁻¹) (Set.Ici t₀) t ≤
      min (2 * lam - δ) (δ - lam)

theorem isControlledDecay_def (δ lam : ℝ) (ε : ℝ → ℝ) (t₀ t₁ : ℝ) :
    IsControlledDecay δ lam ε t₀ t₁ =
      (0 < δ ∧ t₀ ≤ t₁ ∧ IsTikhonovSchedule ε t₀ ∧
        (if δ ≤ 2 then δ / 2 < lam ∧ lam < δ
          else (δ + Real.sqrt (δ ^ 2 - 4)) / 2 < lam ∧ lam < δ) ∧
        ∀ t ≥ t₁, derivWithin (fun s ↦ (Real.sqrt (ε s))⁻¹) (Set.Ici t₀) t ≤
          min (2 * lam - δ) (δ - lam)) := rfl

@[simp, grind =] theorem isControlledDecay_iff {δ lam : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ} :
    IsControlledDecay δ lam ε t₀ t₁ ↔
      0 < δ ∧ t₀ ≤ t₁ ∧ IsTikhonovSchedule ε t₀ ∧
        (if δ ≤ 2 then δ / 2 < lam ∧ lam < δ
          else (δ + Real.sqrt (δ ^ 2 - 4)) / 2 < lam ∧ lam < δ) ∧
        ∀ t ≥ t₁, derivWithin (fun s ↦ (Real.sqrt (ε s))⁻¹) (Set.Ici t₀) t ≤
          min (2 * lam - δ) (δ - lam) :=
  Iff.rfl

namespace IsControlledDecay

/-- Positivity of the damping coefficient `\delta` under `(\mathrm{CD})_\lambda`. -/
theorem pos_delta {δ lam : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hCD : IsControlledDecay δ lam ε t₀ t₁) : 0 < δ :=
  (isControlledDecay_iff.mp hCD).1

/-- Ordering `t_0 \le t_1` under `(\mathrm{CD})_\lambda`. -/
theorem le_start {δ lam : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hCD : IsControlledDecay δ lam ε t₀ t₁) : t₀ ≤ t₁ :=
  (isControlledDecay_iff.mp hCD).2.1

/-- Underlying Tikhonov schedule under `(\mathrm{CD})_\lambda`. -/
theorem schedule {δ lam : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hCD : IsControlledDecay δ lam ε t₀ t₁) : IsTikhonovSchedule ε t₀ :=
  (isControlledDecay_iff.mp hCD).2.2.1

/-- The parameter range `\delta / 2 < \lambda < \delta` implied by `(\mathrm{CD})_\lambda`. -/
theorem lambda_range {δ lam : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hCD : IsControlledDecay δ lam ε t₀ t₁) : δ / 2 < lam ∧ lam < δ := by
  have h0 := (isControlledDecay_iff.mp hCD).2.2.2.1
  split_ifs at h0 with hδ2
  · exact h0
  · have hsqrt : 0 ≤ Real.sqrt (δ ^ 2 - 4) := Real.sqrt_nonneg _
    exact ⟨by linarith, h0.2⟩

/-- Quadratic sign condition `\delta \lambda - \lambda^2 - 1 \le 0` under
`(\mathrm{CD})_\lambda`. -/
theorem quad_nonpos {δ lam : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hCD : IsControlledDecay δ lam ε t₀ t₁) : δ * lam - lam ^ 2 - 1 ≤ 0 := by
  have hδ : 0 < δ := hCD.pos_delta
  have h0 := (isControlledDecay_iff.mp hCD).2.2.2.1
  split_ifs at h0 with hδ2
  · have hsq : 0 ≤ (lam - δ / 2) ^ 2 := sq_nonneg _
    nlinarith
  · have h2 : 2 < δ := lt_of_not_ge hδ2
    have hrad : 0 ≤ δ ^ 2 - 4 := by nlinarith
    have hgt : Real.sqrt (δ ^ 2 - 4) < 2 * lam - δ := by linarith [h0.1]
    have hsqrt_sq : Real.sqrt (δ ^ 2 - 4) ^ 2 = δ ^ 2 - 4 := Real.sq_sqrt hrad
    have hpow : Real.sqrt (δ ^ 2 - 4) ^ 2 < (2 * lam - δ) ^ 2 :=
      pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) (by norm_num)
    nlinarith

/-- Positivity of `\min(2\lambda - \delta, \delta - \lambda)` under `(\mathrm{CD})_\lambda`. -/
theorem min_pos {δ lam : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hCD : IsControlledDecay δ lam ε t₀ t₁) : 0 < min (2 * lam - δ) (δ - lam) :=
  lt_min (by linarith [hCD.lambda_range.1]) (by linarith [hCD.lambda_range.2])

/-- Bounds `0 < \min(2\lambda - \delta, \delta - \lambda) \le \delta / 3` under
`(\mathrm{CD})_\lambda`. -/
theorem min_bounds {δ lam : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hCD : IsControlledDecay δ lam ε t₀ t₁) :
    0 < min (2 * lam - δ) (δ - lam) ∧ min (2 * lam - δ) (δ - lam) ≤ δ / 3 := by
  have h1 : min (2 * lam - δ) (δ - lam) ≤ 2 * lam - δ := min_le_left _ _
  have h2 : min (2 * lam - δ) (δ - lam) ≤ δ - lam := min_le_right _ _
  exact ⟨hCD.min_pos, by linarith⟩

/-- Growth bound on `d/dt (1 / √ε(t))` for `t ≥ t₁` under `(\mathrm{CD})_\lambda`. -/
theorem derivWithin_inv_sqrt_le {δ lam : ℝ} {ε : ℝ → ℝ} {t₀ t₁ t : ℝ}
    (hCD : IsControlledDecay δ lam ε t₀ t₁) (ht : t₁ ≤ t) :
    derivWithin (fun s ↦ (Real.sqrt (ε s))⁻¹) (Set.Ici t₀) t ≤
      min (2 * lam - δ) (δ - lam) :=
  (isControlledDecay_iff.mp hCD).2.2.2.2 t ht

end IsControlledDecay

/-! ### Strengthened Controlled Decay Condition `(ℋ₁)` -/

/-- Strengthened controlled-decay condition `(\mathcal{H}_1)` for a Tikhonov schedule
`\varepsilon` on `[t_0, +\infty)` with `\delta > 0`, auxiliary parameters `a, c > 1`, and
Lyapunov parameter `\lambda`. -/
def IsControlledDecayH1 (δ lam a c : ℝ) (ε : ℝ → ℝ) (t₀ t₁ : ℝ) : Prop :=
  0 < δ ∧ 1 < a ∧ 1 < c ∧ t₀ ≤ t₁ ∧ IsTikhonovSchedule ε t₀ ∧
    (if δ ≤ 2 - 1 / c then δ / 2 < lam ∧ lam < a / (a + 1) * δ
      else (δ + 1 / c + Real.sqrt ((δ + 1 / c) ^ 2 - 4)) / 2 < lam ∧ lam < a / (a + 1) * δ) ∧
    ∀ t ≥ t₁, derivWithin (fun s ↦ (Real.sqrt (ε s))⁻¹) (Set.Ici t₀) t ≤
      min (2 * lam - δ) (δ - (a + 1) / a * lam)

theorem isControlledDecayH1_def (δ lam a c : ℝ) (ε : ℝ → ℝ) (t₀ t₁ : ℝ) :
    IsControlledDecayH1 δ lam a c ε t₀ t₁ =
      (0 < δ ∧ 1 < a ∧ 1 < c ∧ t₀ ≤ t₁ ∧ IsTikhonovSchedule ε t₀ ∧
        (if δ ≤ 2 - 1 / c then δ / 2 < lam ∧ lam < a / (a + 1) * δ
          else (δ + 1 / c + Real.sqrt ((δ + 1 / c) ^ 2 - 4)) / 2 < lam ∧
            lam < a / (a + 1) * δ) ∧
        ∀ t ≥ t₁, derivWithin (fun s ↦ (Real.sqrt (ε s))⁻¹) (Set.Ici t₀) t ≤
          min (2 * lam - δ) (δ - (a + 1) / a * lam)) := rfl

@[simp, grind =] theorem isControlledDecayH1_iff {δ lam a c : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ} :
    IsControlledDecayH1 δ lam a c ε t₀ t₁ ↔
      0 < δ ∧ 1 < a ∧ 1 < c ∧ t₀ ≤ t₁ ∧ IsTikhonovSchedule ε t₀ ∧
        (if δ ≤ 2 - 1 / c then δ / 2 < lam ∧ lam < a / (a + 1) * δ
          else (δ + 1 / c + Real.sqrt ((δ + 1 / c) ^ 2 - 4)) / 2 < lam ∧
            lam < a / (a + 1) * δ) ∧
        ∀ t ≥ t₁, derivWithin (fun s ↦ (Real.sqrt (ε s))⁻¹) (Set.Ici t₀) t ≤
          min (2 * lam - δ) (δ - (a + 1) / a * lam) :=
  Iff.rfl

namespace IsControlledDecayH1

/-- Positivity of `\delta` under `(\mathcal{H}_1)`. -/
theorem pos_delta {δ lam a c : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hH1 : IsControlledDecayH1 δ lam a c ε t₀ t₁) : 0 < δ :=
  (isControlledDecayH1_iff.mp hH1).1

/-- Lower bound `1 < a` under `(\mathcal{H}_1)`. -/
theorem one_lt_a {δ lam a c : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hH1 : IsControlledDecayH1 δ lam a c ε t₀ t₁) : 1 < a :=
  (isControlledDecayH1_iff.mp hH1).2.1

/-- Lower bound `1 < c` under `(\mathcal{H}_1)`. -/
theorem one_lt_c {δ lam a c : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hH1 : IsControlledDecayH1 δ lam a c ε t₀ t₁) : 1 < c :=
  (isControlledDecayH1_iff.mp hH1).2.2.1

/-- Ordering `t_0 \le t_1` under `(\mathcal{H}_1)`. -/
theorem le_start {δ lam a c : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hH1 : IsControlledDecayH1 δ lam a c ε t₀ t₁) : t₀ ≤ t₁ :=
  (isControlledDecayH1_iff.mp hH1).2.2.2.1

/-- Underlying Tikhonov schedule under `(\mathcal{H}_1)`. -/
theorem schedule {δ lam a c : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hH1 : IsControlledDecayH1 δ lam a c ε t₀ t₁) : IsTikhonovSchedule ε t₀ :=
  (isControlledDecayH1_iff.mp hH1).2.2.2.2.1

/-- Parameter range `\delta / 2 < \lambda < \frac{a}{a+1}\delta < \delta` under
`(\mathcal{H}_1)`. -/
theorem lambda_range {δ lam a c : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hH1 : IsControlledDecayH1 δ lam a c ε t₀ t₁) :
    δ / 2 < lam ∧ lam < a / (a + 1) * δ ∧ lam < δ := by
  have hδ : 0 < δ := hH1.pos_delta
  have ha : 1 < a := hH1.one_lt_a
  have hc : 1 < c := hH1.one_lt_c
  have h0 := (isControlledDecayH1_iff.mp hH1).2.2.2.2.2.1
  have ha_lt : a / (a + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h_upper : lam < a / (a + 1) * δ → lam < δ := fun h ↦ by nlinarith
  split_ifs at h0 with hδc
  · exact ⟨h0.1, h0.2, h_upper h0.2⟩
  · have hsqrt : 0 ≤ Real.sqrt ((δ + 1 / c) ^ 2 - 4) := Real.sqrt_nonneg _
    have hc_pos : 0 < 1 / c := one_div_pos.mpr (by linarith)
    exact ⟨by linarith, h0.2, h_upper h0.2⟩

/-- Quadratic sign condition `(\delta + 1/c)\lambda - \lambda^2 - 1 \le 0` under
`(\mathcal{H}_1)`. -/
theorem quad_nonpos {δ lam a c : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hH1 : IsControlledDecayH1 δ lam a c ε t₀ t₁) :
    (δ + 1 / c) * lam - lam ^ 2 - 1 ≤ 0 := by
  have hδ : 0 < δ := hH1.pos_delta
  have hc : 1 < c := hH1.one_lt_c
  have hlam : 0 < lam := by linarith [hH1.lambda_range.1]
  have h0 := (isControlledDecayH1_iff.mp hH1).2.2.2.2.2.1
  split_ifs at h0 with hδc
  · have hle2 : δ + 1 / c ≤ 2 := by linarith
    have hsq : 0 ≤ (lam - 1) ^ 2 := sq_nonneg _
    nlinarith
  · have h2 : 2 < δ + 1 / c := by linarith
    have hrad : 0 ≤ (δ + 1 / c) ^ 2 - 4 := by nlinarith
    have hgt : Real.sqrt ((δ + 1 / c) ^ 2 - 4) < 2 * lam - (δ + 1 / c) := by linarith [h0.1]
    have hsqrt_sq : Real.sqrt ((δ + 1 / c) ^ 2 - 4) ^ 2 = (δ + 1 / c) ^ 2 - 4 :=
      Real.sq_sqrt hrad
    have hpow : Real.sqrt ((δ + 1 / c) ^ 2 - 4) ^ 2 < (2 * lam - (δ + 1 / c)) ^ 2 :=
      pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) (by norm_num)
    nlinarith

/-- Positivity of `\min(2\lambda - \delta, \delta - \frac{a+1}{a}\lambda)` under
`(\mathcal{H}_1)`. -/
theorem min_pos {δ lam a c : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hH1 : IsControlledDecayH1 δ lam a c ε t₀ t₁) :
    0 < min (2 * lam - δ) (δ - (a + 1) / a * lam) := by
  have ha : 1 < a := hH1.one_lt_a
  have ha_pos : 0 < a := by linarith
  have ha1_pos : 0 < a + 1 := by linarith
  obtain ⟨hlo, hhi, _⟩ := hH1.lambda_range
  have h1 : 0 < 2 * lam - δ := by linarith
  have hmul : (a + 1) / a * lam < (a + 1) / a * (a / (a + 1) * δ) :=
    mul_lt_mul_of_pos_left hhi (div_pos ha1_pos ha_pos)
  have hcancel : (a + 1) / a * (a / (a + 1) * δ) = δ := by
    field_simp [ha_pos.ne', ha1_pos.ne']
  have h2 : 0 < δ - (a + 1) / a * lam := by linarith
  exact lt_min h1 h2

/-- Growth bound on `d/dt (1 / √ε(t))` for `t ≥ t₁` under `(\mathcal{H}_1)`. -/
theorem derivWithin_inv_sqrt_le {δ lam a c : ℝ} {ε : ℝ → ℝ} {t₀ t₁ t : ℝ}
    (hH1 : IsControlledDecayH1 δ lam a c ε t₀ t₁) (ht : t₁ ≤ t) :
    derivWithin (fun s ↦ (Real.sqrt (ε s))⁻¹) (Set.Ici t₀) t ≤
      min (2 * lam - δ) (δ - (a + 1) / a * lam) :=
  (isControlledDecayH1_iff.mp hH1).2.2.2.2.2.2 t ht

/-- Any schedule satisfying `(\mathcal{H}_1)` also satisfies `(\mathrm{CD})_\lambda`. -/
theorem isControlledDecay {δ lam a c : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hH1 : IsControlledDecayH1 δ lam a c ε t₀ t₁) :
    IsControlledDecay δ lam ε t₀ t₁ := by
  have hδ : 0 < δ := hH1.pos_delta
  have ha : 1 < a := hH1.one_lt_a
  have hc : 1 < c := hH1.one_lt_c
  obtain ⟨hlo, _, hhi⟩ := hH1.lambda_range
  have hlam_pos : 0 < lam := by linarith
  refine ⟨hδ, hH1.le_start, hH1.schedule, ?_, ?_⟩
  · split_ifs with hδ2
    · exact ⟨hlo, hhi⟩
    · have h2 : 2 < δ := lt_of_not_ge hδ2
      have hc_pos : 0 < 1 / c := one_div_pos.mpr (by linarith)
      have hnot : ¬ δ ≤ 2 - 1 / c := by linarith
      have h0 := (isControlledDecayH1_iff.mp hH1).2.2.2.2.2.1
      split_ifs at h0
      have hrad_le : δ ^ 2 - 4 ≤ (δ + 1 / c) ^ 2 - 4 := by nlinarith
      have hsqrt_le : Real.sqrt (δ ^ 2 - 4) ≤ Real.sqrt ((δ + 1 / c) ^ 2 - 4) :=
        Real.sqrt_le_sqrt hrad_le
      exact ⟨by linarith [h0.1], hhi⟩
  · intro t ht
    have hle := hH1.derivWithin_inv_sqrt_le ht
    have hcoeff : lam < (a + 1) / a * lam := by
      have ha_pos : 0 < a := by linarith
      have hgt : 1 < (a + 1) / a := (one_lt_div ha_pos).mpr (by linarith)
      exact lt_mul_of_one_lt_left hlam_pos hgt
    have hmin : min (2 * lam - δ) (δ - (a + 1) / a * lam) ≤ min (2 * lam - δ) (δ - lam) :=
      min_le_min le_rfl (by linarith)
    exact hle.trans hmin

end IsControlledDecayH1

/-- Consistency of the `(\mathcal{H}_1)` parameter inequalities: for every `\delta > 0`, there
exist `a > 1`, `c > 1`, and `\lambda` satisfying the `(\mathcal{H}_1)` parameter constraints. -/
theorem exists_h1_params_of_pos {δ : ℝ} (hδ : 0 < δ) :
    ∃ a c lam : ℝ, 1 < a ∧ 1 < c ∧
      (if δ ≤ 2 - 1 / c then δ / 2 < lam ∧ lam < a / (a + 1) * δ
        else (δ + 1 / c + Real.sqrt ((δ + 1 / c) ^ 2 - 4)) / 2 < lam ∧
          lam < a / (a + 1) * δ) := by
  by_cases hδ2 : δ < 2
  · have h2m : 0 < 2 - δ := by linarith
    refine ⟨2, max 2 (2 / (2 - δ)), 7 / 12 * δ, by norm_num,
      lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
    have hc_pos : 0 < max 2 (2 / (2 - δ)) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have h1c : 1 / max 2 (2 / (2 - δ)) ≤ (2 - δ) / 2 := by
      rw [one_div, inv_le_iff_one_le_mul₀ hc_pos]
      have : 2 / (2 - δ) * (2 - δ) = 2 := div_mul_cancel₀ _ h2m.ne'
      nlinarith [le_max_right (2 : ℝ) (2 / (2 - δ))]
    have hcond : δ ≤ 2 - 1 / max 2 (2 / (2 - δ)) := by linarith
    split_ifs; refine ⟨by linarith, ?_⟩; norm_num; linarith
  · have h2δ : 2 ≤ δ := le_of_not_gt hδ2
    set c : ℝ := 2 * δ
    have hc : 1 < c := by dsimp [c]; linarith
    have hnot : ¬ δ ≤ 2 - 1 / c := by have : 0 < 1 / c := one_div_pos.mpr (by linarith); linarith
    set L : ℝ := (δ + 1 / c + Real.sqrt ((δ + 1 / c) ^ 2 - 4)) / 2
    have hsub_pos : 0 < δ - 1 / c := by
      have : 1 / c ≤ 1 / 4 := by
        rw [show 1 / c = 1 / (2 * δ) from rfl, one_div_le (by linarith) (by norm_num)]
        linarith
      linarith
    have hsq_lt : (δ + 1 / c) ^ 2 - 4 < (δ - 1 / c) ^ 2 := by
      have hprod : δ * (1 / c) = 1 / 2 := by dsimp [c]; field_simp [hδ.ne']
      nlinarith
    have hsqrt_lt : Real.sqrt ((δ + 1 / c) ^ 2 - 4) < δ - 1 / c :=
      (Real.sqrt_lt' hsub_pos).mpr hsq_lt
    have hL_lt : L < δ := by dsimp [L]; linarith
    have hgap : 0 < δ - L := by linarith
    set a : ℝ := max 2 (δ / (δ - L) + 1)
    have ha : 1 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ha1_pos : 0 < a + 1 := by linarith
    have ha_bound : δ / (δ - L) < a + 1 := by linarith [le_max_right (2 : ℝ) (δ / (δ - L) + 1)]
    have hL_upper : L < a / (a + 1) * δ := by
      have h1 : δ < (a + 1) * (δ - L) := (div_lt_iff₀ hgap).mp ha_bound
      have h2 : δ / (a + 1) < δ - L := (div_lt_iff₀ ha1_pos).mpr (by linarith)
      have h3 : a / (a + 1) * δ = δ - δ / (a + 1) := by field_simp [ha1_pos.ne']; ring
      linarith
    refine ⟨a, c, (L + a / (a + 1) * δ) / 2, ha, hc, ?_⟩
    split_ifs; dsimp [L] at hL_upper ⊢; exact ⟨by linarith, by linarith⟩

/-! ### Integrating Factor and Lyapunov Energy RHS -/

/-- The integrating rate `\mu(s) = -\dot{\varepsilon}(s) / (2 \varepsilon(s)) +
(\delta - \lambda) \sqrt{\varepsilon(s)}` on `[t_0, +\infty)`. -/
def dampingRate (δ lam : ℝ) (ε : ℝ → ℝ) (t₀ s : ℝ) : ℝ :=
  -derivWithin ε (Set.Ici t₀) s / (2 * ε s) + (δ - lam) * Real.sqrt (ε s)

theorem dampingRate_def (δ lam : ℝ) (ε : ℝ → ℝ) (t₀ s : ℝ) :
    dampingRate δ lam ε t₀ s =
      -derivWithin ε (Set.Ici t₀) s / (2 * ε s) + (δ - lam) * Real.sqrt (ε s) := rfl

@[simp, grind =] theorem dampingRate_apply (δ lam : ℝ) (ε : ℝ → ℝ) (t₀ s : ℝ) :
    dampingRate δ lam ε t₀ s =
      -derivWithin ε (Set.Ici t₀) s / (2 * ε s) + (δ - lam) * Real.sqrt (ε s) := rfl

/-- Continuity of `dampingRate` on `[t_0, +\infty)` for any Tikhonov schedule `\varepsilon`. -/
theorem continuousOn_dampingRate {δ lam : ℝ} {ε : ℝ → ℝ} {t₀ : ℝ}
    (hε : IsTikhonovSchedule ε t₀) :
    ContinuousOn (dampingRate δ lam ε t₀) (Set.Ici t₀) := by
  have h1 : ContinuousOn (fun s ↦ -derivWithin ε (Set.Ici t₀) s) (Set.Ici t₀) :=
    hε.continuousOn_derivWithin.neg
  have h2 : ContinuousOn (fun s ↦ 2 * ε s) (Set.Ici t₀) :=
    continuousOn_const.mul hε.continuousOn
  have hdiv : ContinuousOn (fun s ↦ -derivWithin ε (Set.Ici t₀) s / (2 * ε s)) (Set.Ici t₀) :=
    h1.div h2 fun s hs ↦ mul_ne_zero (by norm_num) (hε.ne_zero hs)
  have hsqrt : ContinuousOn (fun s ↦ (δ - lam) * Real.sqrt (ε s)) (Set.Ici t₀) :=
    continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hε.continuousOn)
  exact hdiv.add hsqrt

/-- Nonnegativity of `dampingRate` on `[t_0, +\infty)` when `\lambda \le \delta`. -/
theorem dampingRate_nonneg {δ lam : ℝ} {ε : ℝ → ℝ} {t₀ s : ℝ}
    (hε : IsTikhonovSchedule ε t₀) (hlam : lam ≤ δ) (hs : t₀ ≤ s) :
    0 ≤ dampingRate δ lam ε t₀ s := by
  rw [dampingRate_def]
  refine add_nonneg ?_ ?_
  · exact div_nonneg (neg_nonneg.mpr (hε.derivWithin_nonpos hs))
      (mul_nonneg (by norm_num) (hε.pos hs).le)
  · exact mul_nonneg (sub_nonneg.mpr hlam) (Real.sqrt_nonneg _)

/-- The integrating factor `\gamma(t) = \exp(\int_{t_1}^t \mu(s)\,ds)` associated with the
damping rate `dampingRate`. -/
def dampingFactor (δ lam : ℝ) (ε : ℝ → ℝ) (t₀ t₁ t : ℝ) : ℝ :=
  Real.exp (∫ s in t₁..t, (-derivWithin ε (Set.Ici t₀) s / (2 * ε s) +
    (δ - lam) * Real.sqrt (ε s)))

theorem dampingFactor_def (δ lam : ℝ) (ε : ℝ → ℝ) (t₀ t₁ t : ℝ) :
    dampingFactor δ lam ε t₀ t₁ t =
      Real.exp (∫ s in t₁..t, (-derivWithin ε (Set.Ici t₀) s / (2 * ε s) +
        (δ - lam) * Real.sqrt (ε s))) := rfl

/-- Reformulation of `dampingFactor` as the exponential of the integral of `dampingRate`. -/
theorem dampingFactor_eq_exp_integral (δ lam : ℝ) (ε : ℝ → ℝ) (t₀ t₁ t : ℝ) :
    dampingFactor δ lam ε t₀ t₁ t = Real.exp (∫ s in t₁..t, dampingRate δ lam ε t₀ s) :=
  rfl

/-- At `t = t_1`, the integrating factor equals `1`. -/
@[simp] theorem dampingFactor_self (δ lam : ℝ) (ε : ℝ → ℝ) (t₀ t₁ : ℝ) :
    dampingFactor δ lam ε t₀ t₁ t₁ = 1 := by
  rw [dampingFactor_def, intervalIntegral.integral_same, Real.exp_zero]

/-- Positivity of the integrating factor `dampingFactor`. -/
theorem dampingFactor_pos (δ lam : ℝ) (ε : ℝ → ℝ) (t₀ t₁ t : ℝ) :
    0 < dampingFactor δ lam ε t₀ t₁ t :=
  Real.exp_pos _

private lemma uIcc_subset_Ici {t₀ a b : ℝ} (ha : t₀ ≤ a) (hb : t₀ ≤ b) :
    [[a, b]] ⊆ Set.Ici t₀ :=
  fun _ hx ↦ (le_min ha hb).trans hx.1

/-- Derivative of `t ↦ dampingFactor δ lam ε t₀ t₁ t` within `[t_0, +\infty)` at `t ≥ t_0`. -/
theorem hasDerivWithinAt_dampingFactor {δ lam : ℝ} {ε : ℝ → ℝ} {t₀ t₁ t : ℝ}
    (hε : IsTikhonovSchedule ε t₀) (ht₀₁ : t₀ ≤ t₁) (ht : t₀ ≤ t) :
    HasDerivWithinAt (dampingFactor δ lam ε t₀ t₁)
      (dampingFactor δ lam ε t₀ t₁ t * dampingRate δ lam ε t₀ t) (Set.Ici t₀) t := by
  have hcont : ContinuousOn (dampingRate δ lam ε t₀) (Set.Ici t₀) :=
    continuousOn_dampingRate hε
  have hint : IntervalIntegrable (dampingRate δ lam ε t₀) MeasureTheory.volume t₁ t :=
    (hcont.mono (uIcc_subset_Ici ht₀₁ ht)).intervalIntegrable
  have hd_int : HasDerivWithinAt (fun u ↦ ∫ s in t₁..u, dampingRate δ lam ε t₀ s)
      (dampingRate δ lam ε t₀ t) (Set.Ici t₀) t := by
    rcases eq_or_lt_of_le ht with h_eq | hgt
    · subst h_eq
      have hmeas : StronglyMeasurableAtFilter (dampingRate δ lam ε t₀) (𝓝[Set.Ioi t₀] t₀) :=
        (hcont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioi t₀
      have hcw : ContinuousWithinAt (dampingRate δ lam ε t₀) (Set.Ioi t₀) t₀ :=
        (hcont t₀ le_rfl).mono Set.Ioi_subset_Ici_self
      exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcw
    · have hmeas : StronglyMeasurableAtFilter (dampingRate δ lam ε t₀) (𝓝 t) :=
        (hcont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t hgt
      have hca : ContinuousAt (dampingRate δ lam ε t₀) t :=
        hcont.continuousAt (Ici_mem_nhds hgt)
      exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hca).hasDerivWithinAt
  exact hd_int.exp

/-- The right-hand side upper bound in the Lyapunov energy estimate for a Tikhonov schedule
`\varepsilon` starting at `t_1`, with squared minimizer norm `cStar` and initial energy `e₁`. -/
def lyapEnergyRhs (δ lam a c : ℝ) (ε : ℝ → ℝ) (t₀ t₁ cStar e₁ t : ℝ) : ℝ :=
  cStar / 2 *
    (∫ s in t₁..t,
      ((lam * c + a) * lam * (derivWithin ε (Set.Ici t₀) s) ^ 2 / (ε s) ^ (3 / 2 : ℝ) -
        derivWithin ε (Set.Ici t₀) s) *
        dampingFactor δ lam ε t₀ t₁ s) /
    dampingFactor δ lam ε t₀ t₁ t +
  dampingFactor δ lam ε t₀ t₁ t₁ * e₁ / dampingFactor δ lam ε t₀ t₁ t

theorem lyapEnergyRhs_def (δ lam a c : ℝ) (ε : ℝ → ℝ) (t₀ t₁ cStar e₁ t : ℝ) :
    lyapEnergyRhs δ lam a c ε t₀ t₁ cStar e₁ t =
      cStar / 2 *
        (∫ s in t₁..t,
          ((lam * c + a) * lam * (derivWithin ε (Set.Ici t₀) s) ^ 2 / (ε s) ^ (3 / 2 : ℝ) -
            derivWithin ε (Set.Ici t₀) s) *
            dampingFactor δ lam ε t₀ t₁ s) /
        dampingFactor δ lam ε t₀ t₁ t +
      dampingFactor δ lam ε t₀ t₁ t₁ * e₁ / dampingFactor δ lam ε t₀ t₁ t := rfl

/-- Nonnegativity of `lyapEnergyRhs` for `t \ge t_1` under `(\mathcal{H}_1)` when
`cStar \ge 0` and `e₁ \ge 0`. -/
theorem lyapEnergyRhs_nonneg {δ lam a c : ℝ} {ε : ℝ → ℝ} {t₀ t₁ cStar e₁ t : ℝ}
    (hH1 : IsControlledDecayH1 δ lam a c ε t₀ t₁) (hcStar : 0 ≤ cStar) (he₁ : 0 ≤ e₁)
    (ht : t₁ ≤ t) :
    0 ≤ lyapEnergyRhs δ lam a c ε t₀ t₁ cStar e₁ t := by
  have hε := hH1.schedule
  have ht₀₁ := hH1.le_start
  have ha := hH1.one_lt_a
  have hc := hH1.one_lt_c
  have hlam : 0 < lam := by linarith [hH1.lambda_range.1, hH1.pos_delta]
  have hint_nonneg : 0 ≤ ∫ s in t₁..t,
      ((lam * c + a) * lam * (derivWithin ε (Set.Ici t₀) s) ^ 2 / (ε s) ^ (3 / 2 : ℝ) -
        derivWithin ε (Set.Ici t₀) s) *
        dampingFactor δ lam ε t₀ t₁ s := by
    refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
    have hs₀ : t₀ ≤ s := ht₀₁.trans hs.1
    have h1 : 0 ≤ (lam * c + a) * lam * (derivWithin ε (Set.Ici t₀) s) ^ 2 /
        (ε s) ^ (3 / 2 : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (by nlinarith) hlam.le) (sq_nonneg _))
        (Real.rpow_nonneg (hε.pos hs₀).le _)
    have h2 : 0 ≤ -derivWithin ε (Set.Ici t₀) s := neg_nonneg.mpr (hε.derivWithin_nonpos hs₀)
    have hsub : 0 ≤ (lam * c + a) * lam * (derivWithin ε (Set.Ici t₀) s) ^ 2 /
        (ε s) ^ (3 / 2 : ℝ) - derivWithin ε (Set.Ici t₀) s := by linarith
    exact mul_nonneg hsub (dampingFactor_pos δ lam ε t₀ t₁ s).le
  rw [lyapEnergyRhs_def]
  refine add_nonneg ?_ ?_
  · exact div_nonneg (mul_nonneg (by linarith) hint_nonneg)
      (dampingFactor_pos δ lam ε t₀ t₁ t).le
  · exact div_nonneg (mul_nonneg (dampingFactor_pos δ lam ε t₀ t₁ t₁).le he₁)
      (dampingFactor_pos δ lam ε t₀ t₁ t).le

/-! ### Polynomial Schedule `t ↦ t ^ (-p)` (`0 < p < 2`) -/

/-- The polynomial schedule `\varepsilon(t) = t^{-p}` is a `Tikhonov` schedule on `[t_0, +\infty)`
for `p > 0` and `t_0 > 0`. -/
theorem isTikhonovSchedule_rpow_neg {p t₀ : ℝ} (hp₀ : 0 < p) (ht₀ : 0 < t₀) :
    IsTikhonovSchedule (fun t ↦ t ^ (-p)) t₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le ht₀ ht) (-p)
  · intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ht₀ hx) hxy (by linarith)
  · intro x hx
    have hx_ne : x ≠ 0 := (lt_of_lt_of_le ht₀ hx).ne'
    exact (Real.contDiffAt_rpow_const_of_ne hx_ne).contDiffWithinAt
  · exact tendsto_rpow_neg_atTop hp₀

/-- Derivative of `s ↦ s ^ (-p)` within `[t_0, +\infty)` at `t ≥ t_0 > 0`. -/
theorem derivWithin_rpow_neg {p t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    derivWithin (fun s : ℝ ↦ s ^ (-p)) (Set.Ici t₀) t = -p * t ^ (-p - 1) := by
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hd : HasDerivWithinAt (fun s : ℝ ↦ s ^ (-p)) (-p * t ^ (-p - 1)) (Set.Ici t₀) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).hasDerivWithinAt
  exact hd.derivWithin (uniqueDiffOn_Ici t₀ t ht)

/-- Derivative of `s ↦ (Real.sqrt (s ^ (-p)))⁻¹` within `[t_0, +\infty)` at `t ≥ t_0 > 0`. -/
theorem derivWithin_inv_sqrt_rpow_neg {p t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    derivWithin (fun s : ℝ ↦ (Real.sqrt (s ^ (-p)))⁻¹) (Set.Ici t₀) t =
      p / 2 * t ^ ((p - 2) / 2) := by
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hcongr : EqOn (fun s : ℝ ↦ (Real.sqrt (s ^ (-p)))⁻¹) (fun s : ℝ ↦ s ^ (p / 2))
      (Set.Ici t₀) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le ht₀ hs
    dsimp only
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs_pos.le, ← Real.rpow_neg hs_pos.le]
    ring_nf
  have hd : HasDerivWithinAt (fun s : ℝ ↦ s ^ (p / 2)) (p / 2 * t ^ (p / 2 - 1))
      (Set.Ici t₀) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).hasDerivWithinAt
  have hd' := hd.congr hcongr (hcongr ht)
  rw [hd'.derivWithin (uniqueDiffOn_Ici t₀ t ht)]
  ring_nf

private lemma exists_h1_params_with_min_pos {δ : ℝ} (hδ : 0 < δ) :
    ∃ a c lam : ℝ, 1 < a ∧ 1 < c ∧
      (if δ ≤ 2 - 1 / c then δ / 2 < lam ∧ lam < a / (a + 1) * δ
        else (δ + 1 / c + Real.sqrt ((δ + 1 / c) ^ 2 - 4)) / 2 < lam ∧
          lam < a / (a + 1) * δ) ∧
      0 < min (2 * lam - δ) (δ - (a + 1) / a * lam) := by
  obtain ⟨a, c, lam, ha, hc, hrange⟩ := exists_h1_params_of_pos hδ
  have ha_pos : 0 < a := by linarith
  have ha1_pos : 0 < a + 1 := by linarith
  have hc_pos : 0 < 1 / c := one_div_pos.mpr (by linarith)
  have hlam_lo : δ / 2 < lam := by
    split_ifs at hrange with hδc
    · exact hrange.1
    · have hsqrt : 0 ≤ Real.sqrt ((δ + 1 / c) ^ 2 - 4) := Real.sqrt_nonneg _
      linarith [hrange.1]
  have hlam_hi : lam < a / (a + 1) * δ := by
    split_ifs at hrange with hδc <;> exact hrange.2
  have hmul : (a + 1) / a * lam < (a + 1) / a * (a / (a + 1) * δ) :=
    mul_lt_mul_of_pos_left hlam_hi (div_pos ha1_pos ha_pos)
  have hcancel : (a + 1) / a * (a / (a + 1) * δ) = δ := by
    field_simp [ha_pos.ne', ha1_pos.ne']
  exact ⟨a, c, lam, ha, hc, hrange, lt_min (by linarith) (by linarith)⟩

/-- Existence of `(\mathcal{H}_1)` parameters and starting time `t_1 \ge t_0` for the polynomial
schedule `\varepsilon(t) = t^{-p}` whenever `\delta > 0`, `0 < p < 2`, and `t_0 > 0`. -/
theorem exists_h1_rpow_neg {δ p t₀ : ℝ} (hδ : 0 < δ) (hp₀ : 0 < p) (hp₂ : p < 2) (ht₀ : 0 < t₀) :
    ∃ a c lam t₁, IsControlledDecayH1 δ lam a c (fun t ↦ t ^ (-p)) t₀ t₁ := by
  obtain ⟨a, c, lam, ha, hc, hrange, hm_pos⟩ := exists_h1_params_with_min_pos hδ
  have hsch : IsTikhonovSchedule (fun t ↦ t ^ (-p)) t₀ :=
    isTikhonovSchedule_rpow_neg hp₀ ht₀
  set m : ℝ := min (2 * lam - δ) (δ - (a + 1) / a * lam)
  have htend : Tendsto (fun t : ℝ ↦ p / 2 * t ^ (-((2 - p) / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < (2 - p) / 2)).const_mul (p / 2)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (htend (Iic_mem_nhds hm_pos))
  refine ⟨a, c, lam, max t₀ T, hδ, ha, hc, le_max_left _ _, hsch, hrange, ?_⟩
  intro t ht
  have ht₀_le : t₀ ≤ t := le_trans (le_max_left _ _) ht
  have hT_le : T ≤ t := le_trans (le_max_right _ _) ht
  rw [derivWithin_inv_sqrt_rpow_neg ht₀ ht₀_le, show (p - 2) / 2 = -((2 - p) / 2) by ring]
  exact hT t hT_le

/-- Explicit evaluation of `dampingRate` for `\varepsilon(t) = t^{-p}` on `[t_0, +\infty)`. -/
theorem dampingRate_rpow_neg {δ lam p t₀ s : ℝ} (ht₀ : 0 < t₀) (hs : t₀ ≤ s) :
    dampingRate δ lam (fun t ↦ t ^ (-p)) t₀ s = p / (2 * s) + (δ - lam) * s ^ (-p / 2) := by
  have hs_pos : 0 < s := lt_of_lt_of_le ht₀ hs
  rw [dampingRate_def, derivWithin_rpow_neg ht₀ hs, Real.sqrt_eq_rpow, ← Real.rpow_mul hs_pos.le]
  have h1 : -(-p * s ^ (-p - 1)) / (2 * s ^ (-p)) = p / (2 * s) := by
    have hsub : s ^ (-p - 1) = s ^ (-p) * s⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hs_pos, Real.rpow_neg_one]
    rw [hsub]
    field_simp [(Real.rpow_pos_of_pos hs_pos (-p)).ne', hs_pos.ne']
  have h2 : -p * (1 / 2 : ℝ) = -p / 2 := by ring
  rw [h1, h2]

/-- Explicit formula for `dampingFactor` for `\varepsilon(t) = t^{-p}` with `p < 2`. -/
theorem dampingFactor_rpow_neg {δ lam p t₀ t₁ t : ℝ} (hp₂ : p < 2) (ht₀ : 0 < t₀)
    (ht₀₁ : t₀ ≤ t₁) (ht : t₀ ≤ t) :
    dampingFactor δ lam (fun u ↦ u ^ (-p)) t₀ t₁ t =
      (t / t₁) ^ (p / 2) *
        Real.exp (2 * (δ - lam) / (2 - p) * (t ^ ((2 - p) / 2) - t₁ ^ ((2 - p) / 2))) := by
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ht₀ ht₀₁
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hzero : (0 : ℝ) ∉ [[t₁, t]] := fun hz ↦ by
    have hmem : t₀ ≤ 0 := uIcc_subset_Ici ht₀₁ ht hz
    linarith
  have hcongr : EqOn (dampingRate δ lam (fun u ↦ u ^ (-p)) t₀)
      (fun s ↦ (p / 2) * s⁻¹ + (δ - lam) * s ^ (-p / 2)) [[t₁, t]] := by
    intro s hs
    have hs₀ : t₀ ≤ s := uIcc_subset_Ici ht₀₁ ht hs
    rw [dampingRate_rpow_neg ht₀ hs₀]
    ring
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ (p / 2) * s⁻¹) MeasureTheory.volume t₁ t :=
    ((intervalIntegral.intervalIntegrable_inv fun _ hs h0 ↦ hzero (h0 ▸ hs))
      continuousOn_id).const_mul (p / 2)
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ (δ - lam) * s ^ (-p / 2))
      MeasureTheory.volume t₁ t :=
    (intervalIntegral.intervalIntegrable_rpow'
      (by linarith : -1 < -p / 2)).const_mul (δ - lam)
  rw [dampingFactor_eq_exp_integral, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_inv hzero,
    integral_rpow (Or.inl (by linarith : -1 < -p / 2))]
  have hexp_eq : -p / 2 + 1 = (2 - p) / 2 := by ring
  rw [hexp_eq, Real.exp_add]
  have hlog : Real.exp (p / 2 * Real.log (t / t₁)) = (t / t₁) ^ (p / 2) := by
    rw [mul_comm, Real.rpow_def_of_pos (div_pos ht_pos ht₁_pos)]
  rw [hlog]
  congr 2
  field_simp [(by linarith : 2 - p ≠ 0)]

private lemma pow_rpow_bound_of_pos {x : ℝ} (hx : 0 < x) {α : ℝ} (hα : 0 < α) :
    ∃ n : ℕ, 1 ≤ (n : ℝ) * α ∧
      ∀ t ≥ 1, t ≤ ((x ^ n)⁻¹ * (Nat.factorial n : ℝ)) * Real.exp (x * t ^ α) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / α)
  have h1 : 1 < (n : ℝ) * α := (div_lt_iff₀ hα).mp hn
  refine ⟨n, h1.le, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht
  have hx_nonneg : 0 ≤ x * t ^ α := mul_nonneg hx.le (Real.rpow_nonneg ht_pos.le _)
  have hfac := Real.pow_div_factorial_le_exp (x * t ^ α) hx_nonneg n
  have hpow : t ≤ (t ^ α) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
    conv_lhs => rw [← Real.rpow_one t]
    exact Real.rpow_le_rpow_of_exponent_le ht (mul_comm (n : ℝ) α ▸ h1.le)
  have hmul : x ^ n * t ≤ x ^ n * (t ^ α) ^ n :=
    mul_le_mul_of_nonneg_left hpow (pow_nonneg hx.le _)
  have hdiv : (x ^ n * t) / (Nat.factorial n : ℝ) ≤ Real.exp (x * t ^ α) := by
    calc
      (x ^ n * t) / (Nat.factorial n : ℝ) ≤ (x ^ n * (t ^ α) ^ n) / (Nat.factorial n : ℝ) :=
        div_le_div_of_nonneg_right hmul (Nat.cast_nonneg _)
      _ = (x * t ^ α) ^ n / (Nat.factorial n : ℝ) := by rw [mul_pow]
      _ ≤ Real.exp (x * t ^ α) := hfac
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hxn_pos : 0 < x ^ n := pow_pos hx n
  calc
    t = (x ^ n)⁻¹ * (Nat.factorial n : ℝ) * ((x ^ n * t) / (Nat.factorial n : ℝ)) := by
      field_simp [hxn_pos.ne', hfac_pos.ne']
    _ ≤ (x ^ n)⁻¹ * (Nat.factorial n : ℝ) * Real.exp (x * t ^ α) :=
      mul_le_mul_of_nonneg_left hdiv (mul_nonneg (inv_nonneg.mpr hxn_pos.le) hfac_pos.le)

private lemma hasDerivAt_inv_mul_exp_rpow {ρ δ₀ p s : ℝ} (hρ : ρ ≠ 0) (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ (ρ * u)⁻¹ * Real.exp (δ₀ * u ^ ((2 - p) / 2)))
      ((-1 / (ρ * s ^ 2) + (δ₀ * ((2 - p) / 2)) / (ρ * s ^ ((p + 2) / 2))) *
        Real.exp (δ₀ * s ^ ((2 - p) / 2))) s := by
  have hd_inv : HasDerivAt (fun u : ℝ ↦ (ρ * u)⁻¹) (-ρ / (ρ * s) ^ 2) s := by
    have hlin : HasDerivAt (fun u : ℝ ↦ ρ * u) ρ s := by
      simpa using (hasDerivAt_id s).const_mul ρ
    exact hlin.inv (mul_ne_zero hρ hs.ne')
  have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (δ₀ * u ^ ((2 - p) / 2)))
      (Real.exp (δ₀ * s ^ ((2 - p) / 2)) * (δ₀ * (((2 - p) / 2) * s ^ ((2 - p) / 2 - 1)))) s :=
    ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul δ₀).exp
  have hprod := hd_inv.mul hd_exp
  convert hprod using 1
  have hpow : s⁻¹ * s ^ ((2 - p) / 2 - 1) = (s ^ ((p + 2) / 2))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hs, ← Real.rpow_neg hs.le]
    congr 1
    ring
  calc
    (-1 / (ρ * s ^ 2) + δ₀ * ((2 - p) / 2) / (ρ * s ^ ((p + 2) / 2))) *
        Real.exp (δ₀ * s ^ ((2 - p) / 2))
      = ((-1 / (ρ * s ^ 2)) + δ₀ * ((2 - p) / 2) * ρ⁻¹ * (s ^ ((p + 2) / 2))⁻¹) *
          Real.exp (δ₀ * s ^ ((2 - p) / 2)) := by
        congr 1; ring
    _ = ((-ρ / (ρ * s) ^ 2) * Real.exp (δ₀ * s ^ ((2 - p) / 2)) +
          (ρ * s)⁻¹ * (Real.exp (δ₀ * s ^ ((2 - p) / 2)) *
            (δ₀ * ((2 - p) / 2 * s ^ ((2 - p) / 2 - 1))))) := by
        rw [← hpow]
        field_simp [hρ, hs.ne']

private lemma rpow_neg_integrand_eq {δ lam p t₀ t₁ lam₀ s : ℝ} (hp₂ : p < 2)
    (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) (hs : t₀ ≤ s) :
    (lam₀ * (derivWithin (fun u : ℝ ↦ u ^ (-p)) (Set.Ici t₀) s) ^ 2 /
        (s ^ (-p)) ^ (3 / 2 : ℝ) -
      derivWithin (fun u : ℝ ↦ u ^ (-p)) (Set.Ici t₀) s) *
        dampingFactor δ lam (fun u ↦ u ^ (-p)) t₀ t₁ s =
      (t₁ ^ (p / 2) * Real.exp (2 * (δ - lam) / (2 - p) * t₁ ^ ((2 - p) / 2)))⁻¹ * p *
        (lam₀ * p / s ^ 2 + 1 / s ^ ((p + 2) / 2)) *
        Real.exp (2 * (δ - lam) / (2 - p) * s ^ ((2 - p) / 2)) := by
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ht₀ ht₀₁
  have hs_pos : 0 < s := lt_of_lt_of_le ht₀ hs
  set δ₀ : ℝ := 2 * (δ - lam) / (2 - p)
  set C₁ : ℝ := (t₁ ^ (p / 2) * Real.exp (δ₀ * t₁ ^ ((2 - p) / 2)))⁻¹
  rw [derivWithin_rpow_neg ht₀ hs, dampingFactor_rpow_neg hp₂ ht₀ ht₀₁ hs]
  have hpow1 : (s ^ (-p)) ^ (3 / 2 : ℝ) = s ^ (-3 * p / 2) := by
    rw [← Real.rpow_mul hs_pos.le]; congr 1; ring
  have hpow2 : (-p * s ^ (-p - 1)) ^ 2 = p ^ 2 * s ^ (-2 * p - 2) := by
    rw [mul_pow, neg_sq]; congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; congr 1; ring
  have hpow3 : s ^ (-2 * p - 2) / s ^ (-3 * p / 2) * s ^ (p / 2) = s ^ (-2 : ℝ) := by
    rw [← Real.rpow_sub hs_pos, ← Real.rpow_add hs_pos]; congr 1; ring
  have hpow4 : s ^ (-p - 1) * s ^ (p / 2) = s ^ (-(p + 2) / 2) := by
    rw [← Real.rpow_add hs_pos]; congr 1; ring
  have hdiv_s2 : s ^ (-2 : ℝ) = 1 / s ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le,
      Real.rpow_natCast, one_div]
  have hdiv_sp : s ^ (-(p + 2) / 2) = 1 / s ^ ((p + 2) / 2) := by
    rw [show -(p + 2) / 2 = -((p + 2) / 2) by ring, Real.rpow_neg hs_pos.le, one_div]
  have hratio : (s / t₁) ^ (p / 2) = (t₁ ^ (p / 2))⁻¹ * s ^ (p / 2) := by
    rw [Real.div_rpow hs_pos.le ht₁_pos.le, div_eq_inv_mul, mul_comm]
  have hC₁_fac : (t₁ ^ (p / 2))⁻¹ * Real.exp (δ₀ * (s ^ ((2 - p) / 2) - t₁ ^ ((2 - p) / 2))) =
      C₁ * Real.exp (δ₀ * s ^ ((2 - p) / 2)) := by
    dsimp [C₁]; rw [mul_sub, Real.exp_sub, mul_inv]; ring
  rw [hpow1, hpow2, hratio]
  calc
    (lam₀ * (p ^ 2 * s ^ (-2 * p - 2)) / s ^ (-3 * p / 2) - -p * s ^ (-p - 1)) *
        ((t₁ ^ (p / 2))⁻¹ * s ^ (p / 2) *
          Real.exp (δ₀ * (s ^ ((2 - p) / 2) - t₁ ^ ((2 - p) / 2))))
      = (lam₀ * p ^ 2 * (s ^ (-2 * p - 2) / s ^ (-3 * p / 2) * s ^ (p / 2)) +
          p * (s ^ (-p - 1) * s ^ (p / 2))) *
          ((t₁ ^ (p / 2))⁻¹ * Real.exp (δ₀ * (s ^ ((2 - p) / 2) - t₁ ^ ((2 - p) / 2)))) := by ring
    _ = (lam₀ * p ^ 2 * (1 / s ^ 2) + p * (1 / s ^ ((p + 2) / 2))) *
          (C₁ * Real.exp (δ₀ * s ^ ((2 - p) / 2))) := by
        rw [hpow3, hpow4, hdiv_s2, hdiv_sp, hC₁_fac]
    _ = C₁ * p * (lam₀ * p / s ^ 2 + 1 / s ^ ((p + 2) / 2)) *
          Real.exp (δ₀ * s ^ ((2 - p) / 2)) := by ring

private lemma rpow_neg_dom {δ lam p lam₀ ρ M s : ℝ} (hp₂ : p < 2) (hρ : 0 < ρ)
    (hM : 0 < M) (hM_eq : M = (δ - lam) / ρ - 1) (hs_pos : 0 < s) (hlam₀ : 0 ≤ lam₀ * p)
    (hs_ge : ((lam₀ * p + ρ⁻¹) / M) ^ (2 / (2 - p)) ≤ s) :
    lam₀ * p / s ^ 2 + 1 / s ^ ((p + 2) / 2) ≤
      -1 / (ρ * s ^ 2) + (δ - lam) / (ρ * s ^ ((p + 2) / 2)) := by
  have hrpow_ge : (lam₀ * p + ρ⁻¹) / M ≤ s ^ ((2 - p) / 2) := by
    have harg_nonneg : 0 ≤ (lam₀ * p + ρ⁻¹) / M := div_nonneg (by positivity) hM.le
    have hle := Real.rpow_le_rpow (Real.rpow_nonneg harg_nonneg _) hs_ge
      (by linarith : 0 ≤ (2 - p) / 2)
    rwa [← Real.rpow_mul harg_nonneg,
      show 2 / (2 - p) * ((2 - p) / 2) = 1 by field_simp [(by linarith : 2 - p ≠ 0)],
      Real.rpow_one] at hle
  have hstep1 : (lam₀ * p + ρ⁻¹) / s ^ ((2 - p) / 2) ≤ M := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hs_pos _)]
    rw [div_le_iff₀ hM] at hrpow_ge
    linarith
  have hstep2 : (lam₀ * p + ρ⁻¹) / s ^ 2 ≤ M / s ^ ((p + 2) / 2) := by
    have hs_rpow2 : 0 < s ^ ((p + 2) / 2) := Real.rpow_pos_of_pos hs_pos _
    have hmul := mul_le_mul_of_nonneg_right hstep1 (inv_nonneg.mpr hs_rpow2.le)
    have hL : (lam₀ * p + ρ⁻¹) / s ^ ((2 - p) / 2) * (s ^ ((p + 2) / 2))⁻¹ =
        (lam₀ * p + ρ⁻¹) / s ^ 2 := by
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hs_pos.le, ← Real.rpow_neg hs_pos.le,
        ← Real.rpow_add hs_pos,
        show -((2 - p) / 2) + -((p + 2) / 2) = -((2 : ℕ) : ℝ) by ring,
        Real.rpow_neg hs_pos.le, Real.rpow_natCast, div_eq_mul_inv]
    have hR : M * (s ^ ((p + 2) / 2))⁻¹ = M / s ^ ((p + 2) / 2) := (div_eq_mul_inv _ _).symm
    linarith
  rw [hM_eq] at hstep2
  have h1 : (lam₀ * p + ρ⁻¹) / s ^ 2 = lam₀ * p / s ^ 2 + 1 / (ρ * s ^ 2) := by
    field_simp [hρ.ne', hs_pos.ne']
  have h2 : ((δ - lam) / ρ - 1) / s ^ ((p + 2) / 2) =
      (δ - lam) / (ρ * s ^ ((p + 2) / 2)) - 1 / s ^ ((p + 2) / 2) := by
    field_simp [hρ.ne', (Real.rpow_pos_of_pos hs_pos ((p + 2) / 2)).ne']
  have hneg : -1 / (ρ * s ^ 2) = -(1 / (ρ * s ^ 2)) := neg_div _ _
  have hpos_inv : 0 ≤ 1 / (ρ * s ^ 2) := by positivity
  linarith

private lemma continuousOn_rpow_neg_integrand {δ lam p t₀ t₁ lam₀ : ℝ} (hp₂ : p < 2)
    (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) :
    ContinuousOn (fun s ↦
      (lam₀ * (derivWithin (fun u : ℝ ↦ u ^ (-p)) (Set.Ici t₀) s) ^ 2 /
          (s ^ (-p)) ^ (3 / 2 : ℝ) -
        derivWithin (fun u : ℝ ↦ u ^ (-p)) (Set.Ici t₀) s) *
          dampingFactor δ lam (fun u ↦ u ^ (-p)) t₀ t₁ s) (Set.Ici t₀) := by
  set δ₀ : ℝ := 2 * (δ - lam) / (2 - p)
  set C₁ : ℝ := (t₁ ^ (p / 2) * Real.exp (δ₀ * t₁ ^ ((2 - p) / 2)))⁻¹
  have hs_pos : ∀ s ∈ Set.Ici t₀, 0 < s := fun s hs ↦ lt_of_lt_of_le ht₀ hs
  have h1 : ContinuousOn (fun s ↦ C₁ * p * (lam₀ * p / s ^ 2 + 1 / s ^ ((p + 2) / 2)) *
      Real.exp (δ₀ * s ^ ((2 - p) / 2))) (Set.Ici t₀) :=
    ((continuousOn_const.mul ((continuousOn_const.div (continuous_pow 2).continuousOn
      (fun s hs ↦ pow_ne_zero 2 (hs_pos s hs).ne')).add
      (continuousOn_const.div
        (continuousOn_id.rpow_const (fun s hs ↦ Or.inl (hs_pos s hs).ne'))
        (fun s hs ↦ (Real.rpow_pos_of_pos (hs_pos s hs) _).ne')))).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (continuousOn_id.rpow_const (fun s hs ↦ Or.inl (hs_pos s hs).ne')))))
  exact h1.congr fun s hs ↦ by
    simpa [C₁, δ₀] using rpow_neg_integrand_eq (δ := δ) (lam := lam) hp₂ ht₀ ht₀₁ hs

private lemma rpow_neg_integral_tail_le {δ lam p t₀ t₁ lam₀ ρ δ₀ C₁ t₂ t : ℝ}
    (hp₀ : 0 < p) (hp₂ : p < 2) (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂_pos : 0 < t₂) (ht : t₂ ≤ t) (hρ : 0 < ρ)
    (hC₁_eq : C₁ = (t₁ ^ (p / 2) * Real.exp (δ₀ * t₁ ^ ((2 - p) / 2)))⁻¹)
    (hδ₀_eq : δ₀ = 2 * (δ - lam) / (2 - p)) (hC₁_pos : 0 < C₁)
    (hdom : ∀ s ≥ t₂,
      lam₀ * p / s ^ 2 + 1 / s ^ ((p + 2) / 2) ≤
        -1 / (ρ * s ^ 2) + (δ - lam) / (ρ * s ^ ((p + 2) / 2))) :
    ∫ s in t₂..t,
      (lam₀ * (derivWithin (fun u : ℝ ↦ u ^ (-p)) (Set.Ici t₀) s) ^ 2 /
          (s ^ (-p)) ^ (3 / 2 : ℝ) -
        derivWithin (fun u : ℝ ↦ u ^ (-p)) (Set.Ici t₀) s) *
          dampingFactor δ lam (fun u ↦ u ^ (-p)) t₀ t₁ s ≤
      C₁ * p * ((ρ * t)⁻¹ * Real.exp (δ₀ * t ^ ((2 - p) / 2))) := by
  have ht₀₂ : t₀ ≤ t₂ := ht₀₁.trans ht₁₂
  have ht₀_le : t₀ ≤ t := ht₀₂.trans ht
  set g : ℝ → ℝ := fun s ↦
    (lam₀ * (derivWithin (fun u : ℝ ↦ u ^ (-p)) (Set.Ici t₀) s) ^ 2 /
        (s ^ (-p)) ^ (3 / 2 : ℝ) -
      derivWithin (fun u : ℝ ↦ u ^ (-p)) (Set.Ici t₀) s) *
        dampingFactor δ lam (fun u ↦ u ^ (-p)) t₀ t₁ s
  set F : ℝ → ℝ := fun s ↦ (ρ * s)⁻¹ * Real.exp (δ₀ * s ^ ((2 - p) / 2))
  set F' : ℝ → ℝ := fun s ↦
    (-1 / (ρ * s ^ 2) + (δ - lam) / (ρ * s ^ ((p + 2) / 2))) * Real.exp (δ₀ * s ^ ((2 - p) / 2))
  have hg_eq : ∀ s ≥ t₀, g s =
      C₁ * p * (lam₀ * p / s ^ 2 + 1 / s ^ ((p + 2) / 2)) *
        Real.exp (δ₀ * s ^ ((2 - p) / 2)) := fun s hs ↦ by
    simpa [g, hC₁_eq, hδ₀_eq] using rpow_neg_integrand_eq (δ := δ) (lam := lam) hp₂ ht₀ ht₀₁ hs
  have hs_pos_all : ∀ s ∈ Set.Ici t₀, 0 < s := fun s hs ↦ lt_of_lt_of_le ht₀ hs
  have hg_cont : ContinuousOn g (Set.Ici t₀) :=
    continuousOn_rpow_neg_integrand hp₂ ht₀ ht₀₁
  have hF'_cont : ContinuousOn F' (Set.Ici t₀) :=
    (((continuousOn_const.div (continuousOn_const.mul (continuous_pow 2).continuousOn)
      (fun s hs ↦ mul_ne_zero hρ.ne' (pow_ne_zero 2 (hs_pos_all s hs).ne'))).add
      (continuousOn_const.div (continuousOn_const.mul
        (continuousOn_id.rpow_const (fun s hs ↦ Or.inl (hs_pos_all s hs).ne')))
      (fun s hs ↦ mul_ne_zero hρ.ne'
        (Real.rpow_pos_of_pos (hs_pos_all s hs) _).ne'))).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (continuousOn_id.rpow_const (fun s hs ↦ Or.inl (hs_pos_all s hs).ne')))))
  have hF_deriv : ∀ s ≥ t₀, HasDerivAt F (F' s) s := fun s hs ↦ by
    have hmul : δ₀ * ((2 - p) / 2) = δ - lam := by
      rw [hδ₀_eq]; field_simp [(by linarith : 2 - p ≠ 0)]
    simpa [F, F', hmul] using hasDerivAt_inv_mul_exp_rpow (ρ := ρ) (δ₀ := δ₀) (p := p)
      hρ.ne' (lt_of_lt_of_le ht₀ hs)
  have hi_g : IntervalIntegrable g MeasureTheory.volume t₂ t :=
    (hg_cont.mono (uIcc_subset_Ici ht₀₂ ht₀_le)).intervalIntegrable
  have hi_F' : IntervalIntegrable (fun s ↦ C₁ * p * F' s) MeasureTheory.volume t₂ t :=
    ((hF'_cont.mono (uIcc_subset_Ici ht₀₂ ht₀_le)).intervalIntegrable).const_mul (C₁ * p)
  have hmono : ∫ s in t₂..t, g s ≤ ∫ s in t₂..t, C₁ * p * F' s := by
    refine intervalIntegral.integral_mono_on ht hi_g hi_F' fun s hs ↦ ?_
    rw [hg_eq s (ht₀₂.trans hs.1)]
    have hfac_nn : 0 ≤ C₁ * p * Real.exp (δ₀ * s ^ ((2 - p) / 2)) :=
      mul_nonneg (mul_nonneg hC₁_pos.le hp₀.le) (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_left (hdom s hs.1) hfac_nn
    dsimp [F']
    linarith
  have heval : ∫ s in t₂..t, F' s = F t - F t₂ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hF_deriv s (uIcc_subset_Ici ht₀₂ ht₀_le hs))
      ((hF'_cont.mono (uIcc_subset_Ici ht₀₂ ht₀_le)).intervalIntegrable)
  have hF₂_nn : 0 ≤ F t₂ :=
    mul_nonneg (inv_nonneg.mpr (mul_nonneg hρ.le ht₂_pos.le)) (Real.exp_pos _).le
  calc
    ∫ s in t₂..t, g s ≤ C₁ * p * ∫ s in t₂..t, F' s := by
      rwa [intervalIntegral.integral_const_mul] at hmono
    _ = C₁ * p * (F t - F t₂) := by rw [heval]
    _ ≤ C₁ * p * F t := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₁_pos.le hp₀.le)

/-- Concrete `O(t^{-(p+2)/2})` upper bound on `lyapEnergyRhs` for `\varepsilon(t) = t^{-p}`
under `(\mathcal{H}_1)` with `0 < p < 2`. -/
theorem lyapEnergyRhs_rpow_neg_bound {δ lam a c p t₀ t₁ cStar e₁ : ℝ}
    (hp₀ : 0 < p) (hp₂ : p < 2) (ht₀ : 0 < t₀)
    (hH1 : IsControlledDecayH1 δ lam a c (fun t ↦ t ^ (-p)) t₀ t₁)
    (hcStar : 0 ≤ cStar) (he₁ : 0 ≤ e₁) :
    ∃ t₂ ≥ t₁, ∃ C > 0, ∀ t ≥ t₂,
      lyapEnergyRhs δ lam a c (fun u ↦ u ^ (-p)) t₀ t₁ cStar e₁ t ≤ C * t ^ (-(p + 2) / 2) := by
  have hδ : 0 < δ := hH1.pos_delta
  have ha : 1 < a := hH1.one_lt_a
  have hc : 1 < c := hH1.one_lt_c
  have ht₀₁ : t₀ ≤ t₁ := hH1.le_start
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ht₀ ht₀₁
  obtain ⟨_, hlam_a, hlam_lt⟩ := hH1.lambda_range
  have hlam_pos : 0 < lam := by linarith
  set ε : ℝ → ℝ := fun u ↦ u ^ (-p)
  set lam₀ : ℝ := (lam * c + a) * lam
  have hlam₀_pos : 0 < lam₀ := mul_pos (by nlinarith) hlam_pos
  set δ₀ : ℝ := 2 * (δ - lam) / (2 - p)
  have hδ₀_pos : 0 < δ₀ := div_pos (by linarith) (by linarith)
  set ρ : ℝ := min (1 / 2) (δ / (2 * (a + 1)))
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hρ_lt : ρ < δ / (a + 1) := by
    have h1 : ρ ≤ δ / (2 * (a + 1)) := min_le_right _ _
    have hhalf : δ / (2 * (a + 1)) = (δ / (a + 1)) / 2 := by field_simp
    linarith [div_pos hδ (by linarith : 0 < a + 1)]
  have hgap_pos : 0 < (δ - lam) / ρ - 1 := by
    have h1 : δ / (a + 1) = δ - a / (a + 1) * δ := by
      field_simp [(by linarith : a + 1 ≠ 0)]; ring
    have h3 : 1 < (δ - lam) / ρ := (one_lt_div hρ_pos).mpr (by linarith)
    linarith
  set M : ℝ := (δ - lam) / ρ - 1
  set C₁ : ℝ := (t₁ ^ (p / 2) * Real.exp (δ₀ * t₁ ^ ((2 - p) / 2)))⁻¹
  have hC₁_pos : 0 < C₁ :=
    inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos ht₁_pos _) (Real.exp_pos _))
  set t₂ : ℝ := max (max t₁ 1) (((lam₀ * p + ρ⁻¹) / M) ^ (2 / (2 - p)))
  have ht₁₂ : t₁ ≤ t₂ := le_trans (le_max_left _ _) (le_max_left _ _)
  have h1₂ : 1 ≤ t₂ := le_trans (le_max_right _ _) (le_max_left _ _)
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le one_pos h1₂
  have ht₀₂ : t₀ ≤ t₂ := ht₀₁.trans ht₁₂
  set g : ℝ → ℝ := fun s ↦
    (lam₀ * (derivWithin ε (Set.Ici t₀) s) ^ 2 / (ε s) ^ (3 / 2 : ℝ) -
      derivWithin ε (Set.Ici t₀) s) * dampingFactor δ lam ε t₀ t₁ s
  have hg_cont : ContinuousOn g (Set.Ici t₀) := continuousOn_rpow_neg_integrand hp₂ ht₀ ht₀₁
  set I₀ : ℝ := ∫ s in t₁..t₂, g s
  have hI₀_nonneg : 0 ≤ I₀ := by
    refine intervalIntegral.integral_nonneg ht₁₂ fun s hs ↦ ?_
    have hs₀ : t₀ ≤ s := ht₀₁.trans hs.1
    have hs_pos : 0 < s := lt_of_lt_of_le ht₀ hs₀
    have heq : g s = C₁ * p * (lam₀ * p / s ^ 2 + 1 / s ^ ((p + 2) / 2)) *
        Real.exp (δ₀ * s ^ ((2 - p) / 2)) := by
      simpa [g, ε, C₁, δ₀] using rpow_neg_integrand_eq (δ := δ) (lam := lam) hp₂ ht₀ ht₀₁ hs₀
    rw [heq]; exact mul_nonneg (mul_nonneg (mul_nonneg hC₁_pos.le hp₀.le) (by positivity))
      (Real.exp_pos _).le
  set K₀ : ℝ := cStar / 2 * I₀ + e₁
  have hK₀_nonneg : 0 ≤ K₀ := by positivity
  obtain ⟨n, _, hpow_exp⟩ := pow_rpow_bound_of_pos hδ₀_pos (by linarith : 0 < (2 - p) / 2)
  set B : ℝ := (δ₀ ^ n)⁻¹ * (Nat.factorial n : ℝ)
  have hB_pos : 0 < B :=
    mul_pos (inv_pos.mpr (pow_pos hδ₀_pos n)) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  set C : ℝ := cStar / 2 * (p / ρ) + K₀ * C₁⁻¹ * B + 1
  refine ⟨t₂, ht₁₂, C, by positivity, fun t ht ↦ ?_⟩
  have ht₁_le : t₁ ≤ t := ht₁₂.trans ht
  have ht₀_le : t₀ ≤ t := ht₀₁.trans ht₁_le
  have ht_pos : 0 < t := lt_of_lt_of_le ht₂_pos ht
  have hint_split : ∫ s in t₁..t, g s = I₀ + ∫ s in t₂..t, g s :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont.mono (uIcc_subset_Ici ht₀₁ ht₀₂)).intervalIntegrable)
      ((hg_cont.mono (uIcc_subset_Ici ht₀₂ ht₀_le)).intervalIntegrable)).symm
  have hint_t₂ := rpow_neg_integral_tail_le (δ := δ) (lam := lam) hp₀ hp₂ ht₀ ht₀₁ ht₁₂
    ht₂_pos ht hρ_pos rfl rfl hC₁_pos fun s hs ↦
      rpow_neg_dom hp₂ hρ_pos hgap_pos rfl (lt_of_lt_of_le ht₂_pos hs)
        (mul_nonneg hlam₀_pos.le hp₀.le) (le_trans (le_max_right _ _) hs)
  have hγt : dampingFactor δ lam ε t₀ t₁ t =
      C₁ * t ^ (p / 2) * Real.exp (δ₀ * t ^ ((2 - p) / 2)) := by
    rw [dampingFactor_rpow_neg hp₂ ht₀ ht₀₁ ht₀_le]
    have hratio : (t / t₁) ^ (p / 2) = (t₁ ^ (p / 2))⁻¹ * t ^ (p / 2) := by
      rw [Real.div_rpow ht_pos.le ht₁_pos.le, div_eq_inv_mul, mul_comm]
    rw [hratio, mul_sub, Real.exp_sub]; dsimp [C₁, δ₀]; rw [mul_inv]; ring
  have hpow_split : t ^ (-(p + 2) / 2) = (t ^ (p / 2))⁻¹ * t⁻¹ := by
    rw [← Real.rpow_neg ht_pos.le, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; congr 1; ring
  have hmain_term : cStar / 2 * (∫ s in t₂..t, g s) / dampingFactor δ lam ε t₀ t₁ t ≤
      cStar / 2 * (p / ρ) * t ^ (-(p + 2) / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hint_t₂ (by linarith : 0 ≤ cStar / 2)
    have h2 : cStar / 2 * (C₁ * p * ((ρ * t)⁻¹ * Real.exp (δ₀ * t ^ ((2 - p) / 2)))) /
        dampingFactor δ lam ε t₀ t₁ t = cStar / 2 * (p / ρ) * t ^ (-(p + 2) / 2) := by
      rw [hγt, hpow_split]; field_simp [hC₁_pos.ne', hρ_pos.ne', ht_pos.ne',
        (Real.exp_pos _).ne', (Real.rpow_pos_of_pos ht_pos _).ne']
    exact (div_le_div_of_nonneg_right h1 (dampingFactor_pos δ lam ε t₀ t₁ t).le).trans_eq h2
  have htail_term : K₀ / dampingFactor δ lam ε t₀ t₁ t ≤ K₀ * C₁⁻¹ * B * t ^ (-(p + 2) / 2) := by
    have h1 : (Real.exp (δ₀ * t ^ ((2 - p) / 2)))⁻¹ ≤ B * t⁻¹ := by
      have hmul : t * (Real.exp (δ₀ * t ^ ((2 - p) / 2)))⁻¹ ≤ B := by
        rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; exact hpow_exp t (h1₂.trans ht)
      rw [le_mul_inv_iff₀ ht_pos]; linarith
    have hinv_exp : (dampingFactor δ lam ε t₀ t₁ t)⁻¹ ≤ C₁⁻¹ * B * t ^ (-(p + 2) / 2) := by
      rw [hγt, hpow_split, mul_inv, mul_inv]
      calc C₁⁻¹ * (t ^ (p / 2))⁻¹ * (Real.exp (δ₀ * t ^ ((2 - p) / 2)))⁻¹
        _ ≤ C₁⁻¹ * (t ^ (p / 2))⁻¹ * (B * t⁻¹) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (inv_nonneg.mpr hC₁_pos.le)
              (inv_nonneg.mpr (Real.rpow_pos_of_pos ht_pos _).le))
        _ = C₁⁻¹ * B * ((t ^ (p / 2))⁻¹ * t⁻¹) := by ring
    rw [div_eq_mul_inv]
    calc K₀ * (dampingFactor δ lam ε t₀ t₁ t)⁻¹
      _ ≤ K₀ * (C₁⁻¹ * B * t ^ (-(p + 2) / 2)) := mul_le_mul_of_nonneg_left hinv_exp hK₀_nonneg
      _ = K₀ * C₁⁻¹ * B * t ^ (-(p + 2) / 2) := by ring
  have hrhs_eq : lyapEnergyRhs δ lam a c ε t₀ t₁ cStar e₁ t =
      cStar / 2 * (∫ s in t₂..t, g s) / dampingFactor δ lam ε t₀ t₁ t +
        K₀ / dampingFactor δ lam ε t₀ t₁ t := by
    rw [lyapEnergyRhs_def, dampingFactor_self, one_mul]
    change cStar / 2 * (∫ s in t₁..t, g s) / dampingFactor δ lam ε t₀ t₁ t +
      e₁ / dampingFactor δ lam ε t₀ t₁ t = _
    rw [hint_split]; dsimp [K₀]; ring
  have hpos_rpow : 0 ≤ t ^ (-(p + 2) / 2) := Real.rpow_nonneg ht_pos.le _
  change lyapEnergyRhs δ lam a c ε t₀ t₁ cStar e₁ t ≤ C * t ^ (-(p + 2) / 2)
  rw [hrhs_eq]; dsimp [C]; nlinarith

/-- Asymptotic `O(t^{-(p+2)/2})` estimate for `lyapEnergyRhs` for `\varepsilon(t) = t^{-p}`
under `(\mathcal{H}_1)` with `0 < p < 2`. -/
theorem lyapEnergyRhs_rpow_neg_isBigO {δ lam a c p t₀ t₁ cStar e₁ : ℝ}
    (hp₀ : 0 < p) (hp₂ : p < 2) (ht₀ : 0 < t₀)
    (hH1 : IsControlledDecayH1 δ lam a c (fun t ↦ t ^ (-p)) t₀ t₁)
    (hcStar : 0 ≤ cStar) (he₁ : 0 ≤ e₁) :
    Asymptotics.IsBigO atTop
      (lyapEnergyRhs δ lam a c (fun u ↦ u ^ (-p)) t₀ t₁ cStar e₁)
      (fun t ↦ t ^ (-(p + 2) / 2)) := by
  obtain ⟨t₂, ht₁₂, C, hC, hbound⟩ :=
    lyapEnergyRhs_rpow_neg_bound hp₀ hp₂ ht₀ hH1 hcStar he₁
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max t₂ 1)] with t ht
  have ht₂ : t₂ ≤ t := le_trans (le_max_left _ _) ht
  have ht₁ : t₁ ≤ t := ht₁₂.trans ht₂
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) ht)
  have hnn : 0 ≤ lyapEnergyRhs δ lam a c (fun u ↦ u ^ (-p)) t₀ t₁ cStar e₁ t :=
    lyapEnergyRhs_nonneg hH1 hcStar he₁ ht₁
  have hpow_nn : 0 ≤ t ^ (-(p + 2) / 2) := Real.rpow_nonneg ht_pos.le _
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hpow_nn]
  exact hbound t ht₂

/-! ### Inverse-Square Schedule `t ↦ c₀ / t ^ 2` (`p = 2`) -/

/-- The inverse-square schedule `\varepsilon(t) = c_0 / t^2` is a `Tikhonov` schedule on
`[t_0, +\infty)` for `c_0 > 0` and `t_0 > 0`. -/
theorem isTikhonovSchedule_div_sq {c₀ t₀ : ℝ} (hc₀ : 0 < c₀) (ht₀ : 0 < t₀) :
    IsTikhonovSchedule (fun t ↦ c₀ / t ^ 2) t₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    exact div_pos hc₀ (sq_pos_of_pos (lt_of_lt_of_le ht₀ ht))
  · intro x hx y hy hxy
    have hx_pos : 0 < x := lt_of_lt_of_le ht₀ hx
    exact div_le_div_of_nonneg_left hc₀.le (sq_pos_of_pos hx_pos)
      (pow_le_pow_left₀ hx_pos.le hxy 2)
  · exact contDiffOn_const.div (contDiffOn_id.pow 2) fun x hx ↦
      pow_ne_zero 2 (lt_of_lt_of_le ht₀ hx).ne'
  · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))

/-- Derivative of `s ↦ c_0 / s ^ 2` within `[t_0, +\infty)` at `t ≥ t_0 > 0`. -/
theorem derivWithin_div_sq {c₀ t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    derivWithin (fun s : ℝ ↦ c₀ / s ^ 2) (Set.Ici t₀) t = -(2 * c₀) / t ^ 3 := by
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t ^ 1) t := hasDerivAt_pow 2 t
  have hd_inv : HasDerivAt (fun s : ℝ ↦ c₀ / s ^ 2)
      (c₀ * (-(2 * t ^ 1) / (t ^ 2) ^ 2)) t := by
    simpa [div_eq_mul_inv] using (hd_sq.inv (pow_ne_zero 2 ht_pos.ne')).const_mul c₀
  rw [hd_inv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici t₀ t ht)]
  field_simp [ht_pos.ne']

/-- Derivative of `s ↦ (Real.sqrt (c_0 / s ^ 2))⁻¹` within `[t_0, +\infty)` at
`t ≥ t_0 > 0`. -/
theorem derivWithin_inv_sqrt_div_sq {c₀ t₀ t : ℝ} (hc₀ : 0 < c₀) (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    derivWithin (fun s : ℝ ↦ (Real.sqrt (c₀ / s ^ 2))⁻¹) (Set.Ici t₀) t =
      (Real.sqrt c₀)⁻¹ := by
  have hcongr : EqOn (fun s : ℝ ↦ (Real.sqrt (c₀ / s ^ 2))⁻¹)
      (fun s : ℝ ↦ (Real.sqrt c₀)⁻¹ * s) (Set.Ici t₀) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le ht₀ hs
    dsimp only
    rw [Real.sqrt_div hc₀.le, Real.sqrt_sq hs_pos.le, inv_div, div_eq_mul_inv, mul_comm]
  have hd : HasDerivWithinAt (fun s : ℝ ↦ (Real.sqrt c₀)⁻¹ * s) (Real.sqrt c₀)⁻¹
      (Set.Ici t₀) t := by
    simpa using ((hasDerivAt_id t).const_mul (Real.sqrt c₀)⁻¹).hasDerivWithinAt
  exact (hd.congr hcongr (hcongr ht)).derivWithin (uniqueDiffOn_Ici t₀ t ht)

/-- Refutation of `(\mathcal{H}_1)` for `\varepsilon(t) = c_0 / t^2` when
`c_0 \le 9 / \delta^2`: the growth derivative `1/\sqrt{c_0}` is at least `\delta / 3`, whereas
`(\mathcal{H}_1)` forces `\min(2\lambda - \delta, \delta - \frac{a+1}{a}\lambda) < \delta / 3`. -/
theorem not_isControlledDecayH1_div_sq_of_le {δ c₀ t₀ t₁ a c lam : ℝ}
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 9 / δ ^ 2) (ht₀ : 0 < t₀) :
    ¬ IsControlledDecayH1 δ lam a c (fun t ↦ c₀ / t ^ 2) t₀ t₁ := by
  intro hH1
  have ht₀₁ : t₀ ≤ t₁ := hH1.le_start
  have ha : 1 < a := hH1.one_lt_a
  have hlam : 0 < lam := by linarith [hH1.lambda_range.1]
  have hderiv := hH1.derivWithin_inv_sqrt_le le_rfl
  rw [derivWithin_inv_sqrt_div_sq hc₀ ht₀ ht₀₁] at hderiv
  have ha_pos : 0 < a := by linarith
  have hcoeff : lam < (a + 1) / a * lam :=
    lt_mul_of_one_lt_left hlam ((one_lt_div ha_pos).mpr (by linarith))
  have hm1 : min (2 * lam - δ) (δ - (a + 1) / a * lam) ≤ 2 * lam - δ := min_le_left _ _
  have hm2 : min (2 * lam - δ) (δ - (a + 1) / a * lam) < δ - lam :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hm_lt : min (2 * lam - δ) (δ - (a + 1) / a * lam) < δ / 3 := by linarith
  have hsqrt_le : Real.sqrt c₀ ≤ 3 / δ := by
    have hsq : Real.sqrt c₀ ≤ Real.sqrt (9 / δ ^ 2) := Real.sqrt_le_sqrt hc₀_le
    have h9 : Real.sqrt (9 / δ ^ 2) = 3 / δ := by
      rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), Real.sqrt_sq hδ.le]
    linarith
  have hsqrt_pos : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
  have hinv_ge : δ / 3 ≤ (Real.sqrt c₀)⁻¹ := by
    rw [show δ / 3 = (3 / δ)⁻¹ from (by field_simp [hδ.ne'])]
    exact (inv_le_inv₀ (div_pos (by norm_num : (0 : ℝ) < 3) hδ) hsqrt_pos).mpr hsqrt_le
  linarith

/-- Sharp repair of the `p = 2` remark: for every `\delta > 0` and `t_0 > 0`, there exists
`C_0 > 0` such that `\varepsilon(t) = c_0 / t^2` satisfies `(\mathcal{H}_1)` on
`[t_0, +\infty)` with `t_1 = t_0` whenever `c_0 \ge C_0`. -/
theorem exists_c0_isControlledDecayH1_div_sq {δ t₀ : ℝ} (hδ : 0 < δ) (ht₀ : 0 < t₀) :
    ∃ C₀ > 0, ∀ c₀ ≥ C₀, ∃ a c lam,
      IsControlledDecayH1 δ lam a c (fun t ↦ c₀ / t ^ 2) t₀ t₀ := by
  obtain ⟨a, c, lam, ha, hc, hrange, hm_pos⟩ := exists_h1_params_with_min_pos hδ
  set m : ℝ := min (2 * lam - δ) (δ - (a + 1) / a * lam)
  refine ⟨(1 / m) ^ 2, sq_pos_of_pos (div_pos one_pos hm_pos), fun c₀ hc₀ ↦ ?_⟩
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le (sq_pos_of_pos (div_pos one_pos hm_pos)) hc₀
  have hsqrt_ge : 1 / m ≤ Real.sqrt c₀ := by
    have h1 : Real.sqrt ((1 / m) ^ 2) ≤ Real.sqrt c₀ := Real.sqrt_le_sqrt hc₀
    rwa [Real.sqrt_sq (div_pos one_pos hm_pos).le] at h1
  have hinv_le : (Real.sqrt c₀)⁻¹ ≤ m := by
    have hm_inv : m = (1 / m)⁻¹ := by field_simp [hm_pos.ne']
    rw [hm_inv]
    exact (inv_le_inv₀ (Real.sqrt_pos.mpr hc₀_pos) (div_pos one_pos hm_pos)).mpr hsqrt_ge
  refine ⟨a, c, lam, hδ, ha, hc, le_rfl, isTikhonovSchedule_div_sq hc₀_pos ht₀, hrange, ?_⟩
  intro t ht
  rw [derivWithin_inv_sqrt_div_sq hc₀_pos ht₀ ht]
  exact hinv_le

/-- Explicit evaluation of `dampingRate` for `\varepsilon(t) = c_0 / t^2` on
`[t_0, +\infty)`. -/
theorem dampingRate_div_sq {δ lam c₀ t₀ s : ℝ} (hc₀ : 0 < c₀) (ht₀ : 0 < t₀) (hs : t₀ ≤ s) :
    dampingRate δ lam (fun t ↦ c₀ / t ^ 2) t₀ s = (1 + (δ - lam) * Real.sqrt c₀) / s := by
  have hs_pos : 0 < s := lt_of_lt_of_le ht₀ hs
  rw [dampingRate_def, derivWithin_div_sq ht₀ hs, Real.sqrt_div hc₀.le,
    Real.sqrt_sq hs_pos.le]
  field_simp [hc₀.ne', hs_pos.ne']

/-- Explicit formula for `dampingFactor` for `\varepsilon(t) = c_0 / t^2`. -/
theorem dampingFactor_div_sq {δ lam c₀ t₀ t₁ t : ℝ} (hc₀ : 0 < c₀) (ht₀ : 0 < t₀)
    (ht₀₁ : t₀ ≤ t₁) (ht : t₀ ≤ t) :
    dampingFactor δ lam (fun u ↦ c₀ / u ^ 2) t₀ t₁ t =
      (t / t₁) ^ (1 + (δ - lam) * Real.sqrt c₀) := by
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ht₀ ht₀₁
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hzero : (0 : ℝ) ∉ [[t₁, t]] := fun hz ↦ by
    have hmem : t₀ ≤ 0 := uIcc_subset_Ici ht₀₁ ht hz
    linarith
  set α : ℝ := (δ - lam) * Real.sqrt c₀
  have hcongr : EqOn (dampingRate δ lam (fun u ↦ c₀ / u ^ 2) t₀)
      (fun s ↦ (1 + α) * s⁻¹) [[t₁, t]] := by
    intro s hs
    have hs₀ : t₀ ≤ s := uIcc_subset_Ici ht₀₁ ht hs
    rw [dampingRate_div_sq hc₀ ht₀ hs₀, div_eq_mul_inv]
  rw [dampingFactor_eq_exp_integral, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_const_mul, integral_inv hzero,
    mul_comm, ← Real.rpow_def_of_pos (div_pos ht_pos ht₁_pos)]

private lemma div_sq_integrand_eq {δ lam a c c₀ t₀ t₁ s : ℝ} (hc₀ : 0 < c₀)
    (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) (hs₀ : t₀ ≤ s) :
    ((lam * c + a) * lam * (derivWithin (fun u ↦ c₀ / u ^ 2) (Set.Ici t₀) s) ^ 2 /
        (c₀ / s ^ 2) ^ (3 / 2 : ℝ) -
      derivWithin (fun u ↦ c₀ / u ^ 2) (Set.Ici t₀) s) *
        dampingFactor δ lam (fun u ↦ c₀ / u ^ 2) t₀ t₁ s =
      ((lam * c + a) * lam * (4 * Real.sqrt c₀) + 2 * c₀) *
        t₁ ^ (-(1 + (δ - lam) * Real.sqrt c₀)) *
        s ^ ((δ - lam) * Real.sqrt c₀ - 2) := by
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ht₀ ht₀₁
  have hs_pos : 0 < s := lt_of_lt_of_le ht₀ hs₀
  have hsqrt_pos : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
  set α : ℝ := (δ - lam) * Real.sqrt c₀
  set K : ℝ := (lam * c + a) * lam * (4 * Real.sqrt c₀) + 2 * c₀
  rw [derivWithin_div_sq ht₀ hs₀, dampingFactor_div_sq hc₀ ht₀ ht₀₁ hs₀]
  have hε_pos : 0 < c₀ / s ^ 2 := div_pos hc₀ (sq_pos_of_pos hs_pos)
  have hpow32 : (c₀ / s ^ 2) ^ (3 / 2 : ℝ) = Real.sqrt c₀ * c₀ / s ^ 3 := by
    have h32 : (3 / 2 : ℝ) = 1 / 2 + 1 := by ring
    rw [h32, Real.rpow_add' hε_pos.le (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_div hc₀.le, Real.sqrt_sq hs_pos.le]
    ring
  have hpre : (lam * c + a) * lam * (-(2 * c₀) / s ^ 3) ^ 2 / (c₀ / s ^ 2) ^ (3 / 2 : ℝ) -
      -(2 * c₀) / s ^ 3 = K / s ^ 3 := by
    rw [hpow32]; dsimp [K]; field_simp [hsqrt_pos.ne', hs_pos.ne']
    have hsq : Real.sqrt c₀ * Real.sqrt c₀ = c₀ := Real.mul_self_sqrt hc₀.le
    calc
      2 * c₀ * (lam * (lam * c + a) * 2 - -Real.sqrt c₀)
        = 4 * lam * (lam * c + a) * c₀ + 2 * c₀ * Real.sqrt c₀ := by ring
      _ = 4 * lam * (lam * c + a) * (Real.sqrt c₀ * Real.sqrt c₀) + 2 * c₀ * Real.sqrt c₀ := by
          congr 2; exact hsq.symm
      _ = Real.sqrt c₀ * (lam * (lam * c + a) * Real.sqrt c₀ * 4 + 2 * c₀) := by ring
  have hpow_fac : (s / t₁) ^ (1 + α) = t₁ ^ (-(1 + α)) * s ^ (1 + α) := by
    rw [Real.div_rpow hs_pos.le ht₁_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht₁_pos.le, mul_comm]
  have hs_combine : s ^ (1 + α) / s ^ 3 = s ^ (α - 2) := by
    have hs3 : s ^ 3 = s ^ (3 : ℝ) := by norm_cast
    rw [hs3, ← Real.rpow_sub hs_pos]; congr 1; ring
  rw [hpre, hpow_fac]
  calc
    K / s ^ 3 * (t₁ ^ (-(1 + α)) * s ^ (1 + α))
      = K * t₁ ^ (-(1 + α)) * (s ^ (1 + α) / s ^ 3) := by ring
    _ = K * t₁ ^ (-(1 + α)) * s ^ (α - 2) := by rw [hs_combine]

private lemma div_sq_term1_le {δ lam a c c₀ t₀ t₁ cStar t : ℝ} (hc₀ : 0 < c₀) (ht₀ : 0 < t₀)
    (ht₀₁ : t₀ ≤ t₁) (ht : t₁ ≤ t) (hcStar : 0 ≤ cStar)
    (hα_gt : 1 < (δ - lam) * Real.sqrt c₀)
    (hK_pos : 0 < (lam * c + a) * lam * (4 * Real.sqrt c₀) + 2 * c₀) :
    cStar / 2 * (∫ s in t₁..t,
      ((lam * c + a) * lam * (derivWithin (fun u ↦ c₀ / u ^ 2) (Set.Ici t₀) s) ^ 2 /
          (c₀ / s ^ 2) ^ (3 / 2 : ℝ) -
        derivWithin (fun u ↦ c₀ / u ^ 2) (Set.Ici t₀) s) *
          dampingFactor δ lam (fun u ↦ c₀ / u ^ 2) t₀ t₁ s) /
      dampingFactor δ lam (fun u ↦ c₀ / u ^ 2) t₀ t₁ t ≤
      cStar / 2 * (((lam * c + a) * lam * (4 * Real.sqrt c₀) + 2 * c₀) /
        ((δ - lam) * Real.sqrt c₀ - 1)) / t ^ 2 := by
  set α : ℝ := (δ - lam) * Real.sqrt c₀
  set K : ℝ := (lam * c + a) * lam * (4 * Real.sqrt c₀) + 2 * c₀
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ht₀ ht₀₁
  have ht_pos : 0 < t := lt_of_lt_of_le ht₁_pos ht
  have ht₀_le : t₀ ≤ t := ht₀₁.trans ht
  have hint_eval : ∫ s in t₁..t,
      ((lam * c + a) * lam * (derivWithin (fun u ↦ c₀ / u ^ 2) (Set.Ici t₀) s) ^ 2 /
          (c₀ / s ^ 2) ^ (3 / 2 : ℝ) -
        derivWithin (fun u ↦ c₀ / u ^ 2) (Set.Ici t₀) s) *
          dampingFactor δ lam (fun u ↦ c₀ / u ^ 2) t₀ t₁ s =
      K * t₁ ^ (-(1 + α)) * ((t ^ (α - 1) - t₁ ^ (α - 1)) / (α - 1)) := by
    rw [intervalIntegral.integral_congr (fun s hs ↦
        div_sq_integrand_eq hc₀ ht₀ ht₀₁ (uIcc_subset_Ici ht₀₁ ht₀_le hs)),
      intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < α - 2)), show α - 2 + 1 = α - 1 by ring]
  have hint_le : ∫ s in t₁..t,
      ((lam * c + a) * lam * (derivWithin (fun u ↦ c₀ / u ^ 2) (Set.Ici t₀) s) ^ 2 /
          (c₀ / s ^ 2) ^ (3 / 2 : ℝ) -
        derivWithin (fun u ↦ c₀ / u ^ 2) (Set.Ici t₀) s) *
          dampingFactor δ lam (fun u ↦ c₀ / u ^ 2) t₀ t₁ s ≤
      K * t₁ ^ (-(1 + α)) * t ^ (α - 1) / (α - 1) := by
    rw [hint_eval]
    have hα1 : 0 < α - 1 := by linarith
    have ht₁_pow_nn : 0 ≤ t₁ ^ (α - 1) := Real.rpow_nonneg ht₁_pos.le _
    have hfrac : (t ^ (α - 1) - t₁ ^ (α - 1)) / (α - 1) ≤ t ^ (α - 1) / (α - 1) :=
      div_le_div_of_nonneg_right (by linarith) hα1.le
    have hpref_nn : 0 ≤ K * t₁ ^ (-(1 + α)) :=
      mul_nonneg hK_pos.le (Real.rpow_nonneg ht₁_pos.le _)
    calc
      K * t₁ ^ (-(1 + α)) * ((t ^ (α - 1) - t₁ ^ (α - 1)) / (α - 1))
        ≤ K * t₁ ^ (-(1 + α)) * (t ^ (α - 1) / (α - 1)) :=
          mul_le_mul_of_nonneg_left hfrac hpref_nn
      _ = K * t₁ ^ (-(1 + α)) * t ^ (α - 1) / (α - 1) := by ring
  have hγt : dampingFactor δ lam (fun u ↦ c₀ / u ^ 2) t₀ t₁ t = (t / t₁) ^ (1 + α) :=
    dampingFactor_div_sq hc₀ ht₀ ht₀₁ ht₀_le
  have h1 := mul_le_mul_of_nonneg_left hint_le (by linarith : 0 ≤ cStar / 2)
  have h2 : cStar / 2 * (K * t₁ ^ (-(1 + α)) * t ^ (α - 1) / (α - 1)) /
      dampingFactor δ lam (fun u ↦ c₀ / u ^ 2) t₀ t₁ t = cStar / 2 * (K / (α - 1)) / t ^ 2 := by
    rw [hγt, Real.div_rpow ht_pos.le ht₁_pos.le]
    have hpow_rel : t ^ (α - 1) / t ^ (1 + α) = (t ^ 2)⁻¹ := by
      rw [← Real.rpow_sub ht_pos, show α - 1 - (1 + α) = -((2 : ℕ) : ℝ) by ring,
        Real.rpow_neg ht_pos.le, Real.rpow_natCast]
    have hrec : t₁ ^ (-(1 + α)) * t₁ ^ (1 + α) = 1 := by
      rw [← Real.rpow_add ht₁_pos, neg_add_cancel, Real.rpow_zero]
    have ht₁_pow_ne : t₁ ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos ht₁_pos _).ne'
    have ht_pow_ne : t ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    calc
      cStar / 2 * (K * t₁ ^ (-(1 + α)) * t ^ (α - 1) / (α - 1)) / (t ^ (1 + α) / t₁ ^ (1 + α))
        = cStar / 2 * (K / (α - 1)) * (t₁ ^ (-(1 + α)) * t₁ ^ (1 + α)) *
            (t ^ (α - 1) / t ^ (1 + α)) := by field_simp [ht₁_pow_ne, ht_pow_ne]
      _ = cStar / 2 * (K / (α - 1)) / t ^ 2 := by rw [hrec, hpow_rel, mul_one, ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right h1 (dampingFactor_pos _ _ _ _ _ _).le).trans_eq h2

/-- Concrete `O(t^{-2})` upper bound on `lyapEnergyRhs` for `\varepsilon(t) = c_0 / t^2` under
`(\mathcal{H}_1)`. Notice that `(\mathcal{H}_1)` automatically enforces
`(\delta - \lambda)\sqrt{c_0} > 1`, ensuring integrability at the optimal `t^{-2}` rate. -/
theorem lyapEnergyRhs_div_sq_bound {δ lam a c c₀ t₀ t₁ cStar e₁ : ℝ}
    (hc₀ : 0 < c₀) (ht₀ : 0 < t₀)
    (hH1 : IsControlledDecayH1 δ lam a c (fun t ↦ c₀ / t ^ 2) t₀ t₁)
    (hcStar : 0 ≤ cStar) (he₁ : 0 ≤ e₁) :
    ∃ C > 0, ∀ t ≥ t₁,
      lyapEnergyRhs δ lam a c (fun u ↦ c₀ / u ^ 2) t₀ t₁ cStar e₁ t ≤ C / t ^ 2 := by
  have ha : 1 < a := hH1.one_lt_a
  have hc : 1 < c := hH1.one_lt_c
  have ht₀₁ : t₀ ≤ t₁ := hH1.le_start
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ht₀ ht₀₁
  have hlam_pos : 0 < lam := by linarith [hH1.lambda_range.1, hH1.pos_delta]
  have hcoeff : lam < (a + 1) / a * lam :=
    lt_mul_of_one_lt_left hlam_pos ((one_lt_div (by linarith : 0 < a)).mpr (by linarith))
  have hinv_lt : (Real.sqrt c₀)⁻¹ < δ - lam := by
    have hderiv := hH1.derivWithin_inv_sqrt_le le_rfl
    rw [derivWithin_inv_sqrt_div_sq hc₀ ht₀ ht₀₁] at hderiv
    exact lt_of_le_of_lt (hderiv.trans (min_le_right _ _)) (by linarith)
  have hsqrt_pos : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
  set α : ℝ := (δ - lam) * Real.sqrt c₀
  have hα_gt : 1 < α := by
    have hmul := mul_lt_mul_of_pos_right hinv_lt hsqrt_pos
    rwa [inv_mul_cancel₀ hsqrt_pos.ne'] at hmul
  set K : ℝ := (lam * c + a) * lam * (4 * Real.sqrt c₀) + 2 * c₀
  have hK_pos : 0 < K := by positivity
  set C : ℝ := cStar / 2 * (K / (α - 1)) + e₁ * t₁ ^ 2 + 1
  have hα_sub : 0 < α - 1 := by linarith
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ht₁_pos ht
  have hterm1 := div_sq_term1_le hc₀ ht₀ ht₀₁ ht hcStar hα_gt hK_pos
  have hterm2 : dampingFactor δ lam (fun u ↦ c₀ / u ^ 2) t₀ t₁ t₁ * e₁ /
      dampingFactor δ lam (fun u ↦ c₀ / u ^ 2) t₀ t₁ t ≤ e₁ * t₁ ^ 2 / t ^ 2 := by
    rw [dampingFactor_self, one_mul, dampingFactor_div_sq hc₀ ht₀ ht₀₁ (ht₀₁.trans ht)]
    have hinv_pow : ((t / t₁) ^ (1 + α))⁻¹ = (t₁ / t) ^ (1 + α) := by
      rw [← Real.inv_rpow (div_pos ht_pos ht₁_pos).le, inv_div]
    have hexp_le : (t₁ / t) ^ (1 + α) ≤ (t₁ / t) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos ht₁_pos ht_pos) ((div_le_one ht_pos).mpr ht)
        (by linarith)
    have hsq_eq : (t₁ / t) ^ (2 : ℝ) = t₁ ^ 2 / t ^ 2 := by norm_cast; exact div_pow t₁ t 2
    rw [div_eq_mul_inv, hinv_pow]
    calc
      e₁ * (t₁ / t) ^ (1 + α) ≤ e₁ * (t₁ / t) ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hexp_le he₁
      _ = e₁ * t₁ ^ 2 / t ^ 2 := by rw [hsq_eq]; ring
  rw [lyapEnergyRhs_def]
  have hbound_sum : cStar / 2 * (K / (α - 1)) / t ^ 2 + e₁ * t₁ ^ 2 / t ^ 2 ≤ C / t ^ 2 := by
    dsimp [C]; have h0 : 0 ≤ 1 / t ^ 2 := by positivity
    linarith [show (cStar / 2 * (K / (α - 1)) + e₁ * t₁ ^ 2 + 1) / t ^ 2 =
      cStar / 2 * (K / (α - 1)) / t ^ 2 + e₁ * t₁ ^ 2 / t ^ 2 + 1 / t ^ 2 by ring]
  exact (add_le_add hterm1 hterm2).trans hbound_sum

/-- Asymptotic `O(t^{-2})` estimate for `lyapEnergyRhs` for `\varepsilon(t) = c_0 / t^2`
under `(\mathcal{H}_1)`. -/
theorem lyapEnergyRhs_div_sq_isBigO {δ lam a c c₀ t₀ t₁ cStar e₁ : ℝ}
    (hc₀ : 0 < c₀) (ht₀ : 0 < t₀)
    (hH1 : IsControlledDecayH1 δ lam a c (fun t ↦ c₀ / t ^ 2) t₀ t₁)
    (hcStar : 0 ≤ cStar) (he₁ : 0 ≤ e₁) :
    Asymptotics.IsBigO atTop
      (lyapEnergyRhs δ lam a c (fun u ↦ c₀ / u ^ 2) t₀ t₁ cStar e₁)
      (fun t ↦ 1 / t ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := lyapEnergyRhs_div_sq_bound hc₀ ht₀ hH1 hcStar he₁
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max t₁ 1)] with t ht
  have ht₁ : t₁ ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) ht)
  have hnn : 0 ≤ lyapEnergyRhs δ lam a c (fun u ↦ c₀ / u ^ 2) t₀ t₁ cStar e₁ t :=
    lyapEnergyRhs_nonneg hH1 hcStar he₁ ht₁
  have hpow_nn : 0 ≤ 1 / t ^ 2 := by positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hpow_nn, mul_one_div]
  exact hbound t ht₁

end Papers.arxiv_2108_00203
