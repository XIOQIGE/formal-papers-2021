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

public import Papers.arxiv_2108_00203.StandingAssumptions

import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Attouch–László Lyapunov Function and Convergence Rate Bound for `(TRIGS)`

Formalization of the Attouch–László Lyapunov functional `\mathcal{E}` (`\eqref{Lyapunov-a}`) and
objective-value convergence rate theorem (`\label{AL1}`, `\eqref{basic-Lyap}`) on an arbitrary
real Hilbert space `H`:

1. **Attouch–László Lyapunov functional**: `Papers.arxiv_2108_00203.alLyapunov` defines
   `\mathcal{E}(t) = (f(x(t)) - f(x^*)) + \frac{\varepsilon(t)}{2} \|x(t)\|^2 +`
   `\frac{1}{2} \|\lambda \sqrt{\varepsilon(t)} (x(t) - x^*) + \dot{x}(t)\|^2`, together with
   `alLyapunov_def`, `alLyapunov_apply`, `sub_min_le_alLyapunov`, `sub_sInf_le_alLyapunov`, and
   `alLyapunov_nonneg`.
2. **Exact time derivative along `(TRIGS)`**:
`Papers.arxiv_2108_00203.hasDerivWithinAt_alLyapunov`
   computes `HasDerivWithinAt (alLyapunov f ε lam x x') ... (Set.Ici t₀) t` for `t ≥ t₀`.
3. **Dissipative differential inequality under `(\mathrm{CD})_\lambda`**:
   `Papers.arxiv_2108_00203.alLyapunov_dissipative_ineq` proves
   `derivWithin (fun s ↦ dampingFactor δ lam ε t₀ t₁ s * alLyapunov f ε lam x x' s)`
   `(Set.Ici t₀) t ≤ (lam * ‖trigsMinNorm f‖ ^ 2 / 2) * (ε t) ^ (3 / 2 : ℝ) *`
   `dampingFactor δ lam ε t₀ t₁ t` for `t ≥ t₁`.
4. **Attouch–László value rate bound**:
   `Papers.arxiv_2108_00203.alLyapunov_le_of_isControlledDecay`,
   `Papers.arxiv_2108_00203.attouchLaszlo_lyapunov_bound_min`, and
   `Papers.arxiv_2108_00203.attouchLaszlo_lyapunov_bound` integrate the dissipative inequality on
   `[t₁, t]` for all `t ≥ t₁`.
5. **Integrated `(\mathrm{CD})_\lambda` lower bounds**:
   `Papers.arxiv_2108_00203.IsControlledDecay.inv_sqrt_sub_le` and
   `Papers.arxiv_2108_00203.IsControlledDecay.exists_inv_sq_le` integrate `\eqref{AL-growth}` on
   `[t₁, t]` to establish `(Real.sqrt (ε t))⁻¹ - (Real.sqrt (ε t₁))⁻¹ ≤ m * (t - t₁)` and
   explicit positive constants `C > 0` with `C / t ^ 2 ≤ ε t` and
   `(δ * √C) / t ≤ δ * √(ε t)` for all `t ≥ max t₁ 1`.
6. **Active non-vacuity and sharpness witnesses**: concrete equilibrium checks for
   `f(x) = x ^ 2 / 2` (`x ≡ 0`, `ε(t) = 1 / t`), sharpness at `t₁ = 1` vs `t₁ = 4` for `δ = 1`,
   `lam = 3 / 4`, and a non-stationary inverse-square solution witness on any `[Nontrivial H]`
   real Hilbert space.

## Main declarations

* `Papers.arxiv_2108_00203.alLyapunov`, `Papers.arxiv_2108_00203.alLyapunov_def`,
  `Papers.arxiv_2108_00203.alLyapunov_apply`, `Papers.arxiv_2108_00203.sub_min_le_alLyapunov`,
  `Papers.arxiv_2108_00203.sub_sInf_le_alLyapunov`, `Papers.arxiv_2108_00203.alLyapunov_nonneg`.
* `Papers.arxiv_2108_00203.hasDerivWithinAt_alLyapunov`,
  `Papers.arxiv_2108_00203.alLyapunov_dissipative_ineq`.
* `Papers.arxiv_2108_00203.alLyapunov_le_of_isControlledDecay`,
  `Papers.arxiv_2108_00203.attouchLaszlo_lyapunov_bound_min`,
  `Papers.arxiv_2108_00203.attouchLaszlo_lyapunov_bound`.
* `Papers.arxiv_2108_00203.IsControlledDecay.inv_sqrt_sub_le`,
  `Papers.arxiv_2108_00203.IsControlledDecay.exists_inv_sq_le`.
* `Papers.arxiv_2108_00203.isControlledDecay_inv_one_three_fourths_four`,
  `Papers.arxiv_2108_00203.not_isControlledDecay_inv_one_three_fourths_one`,
  `Papers.arxiv_2108_00203.attouchLaszlo_equilibrium_witness_four`,
  `Papers.arxiv_2108_00203.attouchLaszlo_equilibrium_witness_one`,
  `Papers.arxiv_2108_00203.attouchLaszlo_nonstationary_witness`.

## Source correspondence

* `ABCR_Strong_Tikhonov_July_30_2021-JDE.tex`:
  - Integrated `(\mathrm{CD})_\lambda` lower bounds (`\eqref{AL-growth}`, lines 295–298):
    `Papers.arxiv_2108_00203.IsControlledDecay.inv_sqrt_sub_le`,
    `Papers.arxiv_2108_00203.IsControlledDecay.exists_inv_sq_le`.
  - Attouch–László Lyapunov functional (`\eqref{Lyapunov-a}`, line 320):
    `Papers.arxiv_2108_00203.alLyapunov`.
  - Attouch–László convergence rate theorem (`\label{AL1}`, `\eqref{basic-Lyap}`,
    lines 301–317): `Papers.arxiv_2108_00203.alLyapunov_dissipative_ineq`,
    `Papers.arxiv_2108_00203.alLyapunov_le_of_isControlledDecay`,
    `Papers.arxiv_2108_00203.attouchLaszlo_lyapunov_bound_min`,
    `Papers.arxiv_2108_00203.attouchLaszlo_lyapunov_bound`.

## Formalization Notes

None.
-/

public noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace Interval

namespace Papers.arxiv_2108_00203

/-! ### Attouch–László Lyapunov functional -/

section AlLyapunov

section Normed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Attouch–László Lyapunov functional
`\mathcal{E}(t) = (f(x(t)) - f(x^*)) + \frac{\varepsilon(t)}{2} \|x(t)\|^2 +`
`\frac{1}{2} \|\lambda \sqrt{\varepsilon(t)} (x(t) - x^*) + \dot{x}(t)\|^2`
anchored at `x^* = trigsMinNorm f`. -/
@[expose] def alLyapunov (f : H → ℝ) (ε : ℝ → ℝ) (lam : ℝ) (x x' : ℝ → H) (t : ℝ) : ℝ :=
  (f (x t) - f (trigsMinNorm f)) + ε t / 2 * ‖x t‖ ^ 2 +
    (1 / 2 : ℝ) * ‖(lam * Real.sqrt (ε t)) • (x t - trigsMinNorm f) + x' t‖ ^ 2

/-- Function-level defining formula for `Papers.arxiv_2108_00203.alLyapunov`. -/
theorem alLyapunov_def (f : H → ℝ) (ε : ℝ → ℝ) (lam : ℝ) (x x' : ℝ → H) :
    alLyapunov f ε lam x x' = fun t ↦
      (f (x t) - f (trigsMinNorm f)) + ε t / 2 * ‖x t‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(lam * Real.sqrt (ε t)) • (x t - trigsMinNorm f) + x' t‖ ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2108_00203.alLyapunov`. -/
@[simp, grind =]
theorem alLyapunov_apply (f : H → ℝ) (ε : ℝ → ℝ) (lam : ℝ) (x x' : ℝ → H) (t : ℝ) :
    alLyapunov f ε lam x x' t =
      (f (x t) - f (trigsMinNorm f)) + ε t / 2 * ‖x t‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(lam * Real.sqrt (ε t)) • (x t - trigsMinNorm f) + x' t‖ ^ 2 :=
  rfl

/-- Objective-value gap at `trigsMinNorm f` is bounded above by `alLyapunov` whenever
`0 ≤ ε t`. -/
theorem sub_min_le_alLyapunov (f : H → ℝ) {ε : ℝ → ℝ} (lam : ℝ) (x x' : ℝ → H) {t : ℝ}
    (hε : 0 ≤ ε t) :
    f (x t) - f (trigsMinNorm f) ≤ alLyapunov f ε lam x x' t := by
  rw [alLyapunov_apply]
  have h1 : 0 ≤ ε t / 2 * ‖x t‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * ‖(lam * Real.sqrt (ε t)) • (x t - trigsMinNorm f) + x' t‖ ^ 2 := by
    positivity
  linarith

end Normed

section Complete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Infimal objective-value gap `f (x t) - sInf (Set.range f)` is bounded above by
`alLyapunov` under `IsConvexC1Min f` whenever `0 ≤ ε t`. -/
theorem sub_sInf_le_alLyapunov {f : H → ℝ} (hf : IsConvexC1Min f) {ε : ℝ → ℝ} (lam : ℝ)
    (x x' : ℝ → H) {t : ℝ} (hε : 0 ≤ ε t) :
    f (x t) - sInf (Set.range f) ≤ alLyapunov f ε lam x x' t := by
  rw [sInf_range_eq_trigsMinNorm hf]
  exact sub_min_le_alLyapunov f lam x x' hε

/-- Nonnegativity of `alLyapunov f ε lam x x' t` under `IsConvexC1Min f` whenever `0 ≤ ε t`. -/
theorem alLyapunov_nonneg {f : H → ℝ} (hf : IsConvexC1Min f) {ε : ℝ → ℝ} (lam : ℝ)
    (x x' : ℝ → H) {t : ℝ} (hε : 0 ≤ ε t) :
    0 ≤ alLyapunov f ε lam x x' t := by
  have hgap : 0 ≤ f (x t) - f (trigsMinNorm f) :=
    sub_nonneg.mpr (isMinOn_trigsMinNorm hf (Set.mem_univ (x t)))
  exact hgap.trans (sub_min_le_alLyapunov f lam x x' hε)

end Complete

end AlLyapunov

/-! ### Exact time derivative and dissipative inequality -/

section LyapunovDerivative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma toDual_eq_innerSL_al (v : H) :
    InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w
  simp

private lemma rpow_three_halves_eq_sqrt_mul_al {r : ℝ} (hr : 0 ≤ r) :
    r ^ (3 / 2 : ℝ) = Real.sqrt r * r := by
  have h32 : (3 / 2 : ℝ) = 1 / 2 + 1 := by ring
  rw [h32, Real.rpow_add' hr (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

private noncomputable def alLyapunovDerivVal (f : H → ℝ) (ε : ℝ → ℝ) (δ lam : ℝ)
    (x x' : ℝ → H) (t₀ t : ℝ) : ℝ :=
  derivWithin ε (Set.Ici t₀) t / 2 * ‖x t‖ ^ 2 +
    lam ^ 2 * derivWithin ε (Set.Ici t₀) t / 2 * ‖x t - trigsMinNorm f‖ ^ 2 +
    (lam * derivWithin ε (Set.Ici t₀) t / (2 * Real.sqrt (ε t)) +
      lam * (lam - δ) * ε t) * ⟪x t - trigsMinNorm f, x' t⟫ +
    (lam - δ) * Real.sqrt (ε t) * ‖x' t‖ ^ 2 -
    lam * Real.sqrt (ε t) * ⟪gradient f (x t), x t - trigsMinNorm f⟫ -
    lam * (ε t) ^ (3 / 2 : ℝ) * ⟪x t, x t - trigsMinNorm f⟫

/-- Exact within-interval derivative of `alLyapunov f ε lam x x'` within `Set.Ici t₀` at any
`t ≥ t₀` along a `(TRIGS)` trajectory. -/
theorem hasDerivWithinAt_alLyapunov {f : H → ℝ} {ε : ℝ → ℝ} {δ : ℝ} (lam : ℝ)
    {x x' x'' : ℝ → H} {t₀ : ℝ} (hf : IsConvexC1Min f)
    (hε : IsTikhonovSchedule ε t₀) (hsol : IsTrigsSol f ε δ x x' x'' t₀)
    {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt (alLyapunov f ε lam x x')
      (derivWithin ε (Set.Ici t₀) t / 2 * ‖x t‖ ^ 2 +
        lam ^ 2 * derivWithin ε (Set.Ici t₀) t / 2 * ‖x t - trigsMinNorm f‖ ^ 2 +
        (lam * derivWithin ε (Set.Ici t₀) t / (2 * Real.sqrt (ε t)) +
          lam * (lam - δ) * ε t) * ⟪x t - trigsMinNorm f, x' t⟫ +
        (lam - δ) * Real.sqrt (ε t) * ‖x' t‖ ^ 2 -
        lam * Real.sqrt (ε t) * ⟪gradient f (x t), x t - trigsMinNorm f⟫ -
        lam * (ε t) ^ (3 / 2 : ℝ) * ⟪x t, x t - trigsMinNorm f⟫)
      (Set.Ici t₀) t := by
  let xStar : H := trigsMinNorm f
  let ε' : ℝ := derivWithin ε (Set.Ici t₀) t
  have hε_pos : 0 < ε t := hε.pos ht
  have hsqrt_pos : 0 < Real.sqrt (ε t) := Real.sqrt_pos.mpr hε_pos
  have hsqrt_sq : Real.sqrt (ε t) * Real.sqrt (ε t) = ε t := Real.mul_self_sqrt hε_pos.le
  have hrpow32 : (ε t) ^ (3 / 2 : ℝ) = Real.sqrt (ε t) * ε t :=
    rpow_three_halves_eq_sqrt_mul_al hε_pos.le
  have hεd : HasDerivWithinAt ε ε' (Set.Ici t₀) t := hε.hasDerivWithinAt ht
  have hx : HasDerivWithinAt x (x' t) (Set.Ici t₀) t := hsol.hasDerivWithinAt ht
  have hx' : HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t := hsol.hasDerivWithinAt' ht
  have hode : x'' t + (δ * Real.sqrt (ε t)) • x' t + gradient f (x t) + ε t • x t = 0 :=
    hsol.ode_eq ht
  have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradient f (x t))) (x t) :=
    (hf.differentiable (x t)).hasGradientAt.hasFDerivAt
  have hfx : HasDerivWithinAt (fun s ↦ f (x s) - f xStar) ⟪gradient f (x t), x' t⟫ (Set.Ici t₀)
      t := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hfd.comp_hasDerivWithinAt t hx).sub_const (f xStar)
  have hreg : HasDerivWithinAt (fun s ↦ ε s / 2 * ‖x s‖ ^ 2)
      (ε' / 2 * ‖x t‖ ^ 2 + ε t * ⟪x t, x' t⟫) (Set.Ici t₀) t := by
    have hprod := (hεd.div_const 2).mul hx.norm_sq
    convert hprod using 1
    ring
  let c : ℝ → ℝ := fun s ↦ lam * Real.sqrt (ε s)
  let c' : ℝ := lam * (ε' / (2 * Real.sqrt (ε t)))
  have hc : HasDerivWithinAt c c' (Set.Ici t₀) t :=
    (hεd.sqrt hε_pos.ne').const_mul lam
  let v : ℝ → H := fun s ↦ c s • (x s - xStar) + x' s
  let v' : H := c t • x' t + c' • (x t - xStar) + x'' t
  have hv : HasDerivWithinAt v v' (Set.Ici t₀) t :=
    (hc.smul (hx.sub_const xStar)).add hx'
  have hv2 : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ‖v s‖ ^ 2) ⟪v t, v'⟫ (Set.Ici t₀) t := by
    convert hv.norm_sq.const_mul (1 / 2 : ℝ) using 1
    ring
  have hv'_eq : v' =
      c' • (x t - xStar) + ((lam - δ) * Real.sqrt (ε t)) • x' t - gradient f (x t) -
        ε t • x t := by
    have hsum : (lam * Real.sqrt (ε t)) • x' t + x'' t =
        (x'' t + (δ * Real.sqrt (ε t)) • x' t + gradient f (x t) + ε t • x t) +
          ((lam - δ) * Real.sqrt (ε t)) • x' t - gradient f (x t) - ε t • x t := by
      module
    have hreord : v' = c' • (x t - xStar) + ((lam * Real.sqrt (ε t)) • x' t + x'' t) := by
      dsimp only [v', c]
      abel
    rw [hreord, hsum, hode, zero_add]
    abel
  have hcomm1 : ⟪x' t, gradient f (x t)⟫ = ⟪gradient f (x t), x' t⟫ := real_inner_comm _ _
  have hcomm2 : ⟪x t - xStar, gradient f (x t)⟫ = ⟪gradient f (x t), x t - xStar⟫ :=
    real_inner_comm _ _
  have hcomm3 : ⟪x' t, x t⟫ = ⟪x t, x' t⟫ := real_inner_comm _ _
  have hcomm4 : ⟪x t - xStar, x t⟫ = ⟪x t, x t - xStar⟫ := real_inner_comm _ _
  have hcomm5 : ⟪x' t, x t - xStar⟫ = ⟪x t - xStar, x' t⟫ := real_inner_comm _ _
  have htotal : ⟪gradient f (x t), x' t⟫ + (ε' / 2 * ‖x t‖ ^ 2 + ε t * ⟪x t, x' t⟫) +
      ⟪v t, v'⟫ =
      ε' / 2 * ‖x t‖ ^ 2 +
        lam ^ 2 * ε' / 2 * ‖x t - xStar‖ ^ 2 +
        (lam * ε' / (2 * Real.sqrt (ε t)) + lam * (lam - δ) * ε t) * ⟪x t - xStar, x' t⟫ +
        (lam - δ) * Real.sqrt (ε t) * ‖x' t‖ ^ 2 -
        lam * Real.sqrt (ε t) * ⟪gradient f (x t), x t - xStar⟫ -
        lam * (ε t) ^ (3 / 2 : ℝ) * ⟪x t, x t - xStar⟫ := by
    rw [hv'_eq, inner_sub_right, inner_sub_right, inner_add_right]
    simp only [v, c, c', inner_add_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hcomm1, hcomm2, hcomm3, hcomm4, hcomm5]
    rw [hrpow32]
    field_simp [hsqrt_pos.ne']
    ring_nf
    have hcube : Real.sqrt (ε t) ^ 3 = Real.sqrt (ε t) * ε t := by
      rw [pow_succ, Real.sq_sqrt hε_pos.le]
      ring
    rw [hcube]
    ring
  simpa only [alLyapunov_def, htotal, xStar, ε'] using (hfx.fun_add hreg).fun_add hv2

private lemma alLyapunov_deriv_add_dampingRate_le {f : H → ℝ} {ε : ℝ → ℝ} {δ lam : ℝ}
    {x x' : ℝ → H} {t₀ t₁ t : ℝ} (hf : IsConvexC1Min f)
    (hCD : IsControlledDecay δ lam ε t₀ t₁) (ht : t₁ ≤ t) :
    alLyapunovDerivVal f ε δ lam x x' t₀ t +
        dampingRate δ lam ε t₀ t * alLyapunov f ε lam x x' t ≤
      (lam * ‖trigsMinNorm f‖ ^ 2 / 2) * (ε t) ^ (3 / 2 : ℝ) := by
  have hε : IsTikhonovSchedule ε t₀ := hCD.schedule
  have ht₀ : t₀ ≤ t := hCD.le_start.trans ht
  have hε_pos : 0 < ε t := hε.pos ht₀
  have hsqrt_pos : 0 < Real.sqrt (ε t) := Real.sqrt_pos.mpr hε_pos
  have hsqrt_sq : Real.sqrt (ε t) * Real.sqrt (ε t) = ε t := Real.mul_self_sqrt hε_pos.le
  have hrpow32 : (ε t) ^ (3 / 2 : ℝ) = Real.sqrt (ε t) * ε t :=
    rpow_three_halves_eq_sqrt_mul_al hε_pos.le
  have hδ : 0 < δ := hCD.pos_delta
  obtain ⟨hlam_lo, hlam_hi⟩ := hCD.lambda_range
  have hlam_pos : 0 < lam := by linarith
  have hquad : δ * lam - lam ^ 2 - 1 ≤ 0 := hCD.quad_nonpos
  set xStar : H := trigsMinNorm f
  set ε' : ℝ := derivWithin ε (Set.Ici t₀) t
  set μ : ℝ := dampingRate δ lam ε t₀ t
  have hε'_nonpos : ε' ≤ 0 := hε.derivWithin_nonpos ht₀
  have hinv_le : -ε' / (2 * (ε t) ^ (3 / 2 : ℝ)) ≤ min (2 * lam - δ) (δ - lam) := by
    rw [← hε.derivWithin_inv_sqrt ht₀]
    exact hCD.derivWithin_inv_sqrt_le ht
  have hinv_mul : -ε' / (2 * ε t) = Real.sqrt (ε t) * (-ε' / (2 * (ε t) ^ (3 / 2 : ℝ))) := by
    rw [hrpow32]
    field_simp [hsqrt_pos.ne', hε_pos.ne']
  have hcoeff_gap : μ - lam * Real.sqrt (ε t) ≤ 0 := by
    have hle1 : -ε' / (2 * (ε t) ^ (3 / 2 : ℝ)) ≤ 2 * lam - δ := hinv_le.trans (min_le_left _ _)
    have hmul : Real.sqrt (ε t) * (-ε' / (2 * (ε t) ^ (3 / 2 : ℝ))) ≤
        Real.sqrt (ε t) * (2 * lam - δ) :=
      mul_le_mul_of_nonneg_left hle1 hsqrt_pos.le
    rw [← hinv_mul] at hmul
    dsimp only [μ]
    rw [dampingRate_apply]
    linarith
  have hcoeff_vel : (lam - δ) * Real.sqrt (ε t) + μ / 2 ≤ 0 := by
    have hle2 : -ε' / (2 * (ε t) ^ (3 / 2 : ℝ)) ≤ δ - lam := hinv_le.trans (min_le_right _ _)
    have hmul : Real.sqrt (ε t) * (-ε' / (2 * (ε t) ^ (3 / 2 : ℝ))) ≤
        Real.sqrt (ε t) * (δ - lam) :=
      mul_le_mul_of_nonneg_left hle2 hsqrt_pos.le
    rw [← hinv_mul] at hmul
    dsimp only [μ]
    rw [dampingRate_apply]
    linarith
  have hcoeff_x : ε' / 4 + (δ - 2 * lam) / 2 * (ε t) ^ (3 / 2 : ℝ) ≤ 0 := by
    have h1 : ε' / 4 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hε'_nonpos (by norm_num)
    have h2 : (δ - 2 * lam) / 2 * (ε t) ^ (3 / 2 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hε_pos.le _)
    linarith
  have hcoeff_diff : lam ^ 2 / 4 * ε' + lam / 2 * (ε t) ^ (3 / 2 : ℝ) * (δ * lam - lam ^ 2 - 1) ≤
      0 := by
    have h1 : lam ^ 2 / 4 * ε' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hε'_nonpos
    have h2 : lam / 2 * (ε t) ^ (3 / 2 : ℝ) * (δ * lam - lam ^ 2 - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by linarith) (Real.rpow_nonneg hε_pos.le _)) hquad
    linarith
  have hfd : HasFDerivAt f (innerSL ℝ (gradient f (x t))) (x t) := by
    simpa only [toDual_eq_innerSL_al] using
      (hf.differentiable (x t)).hasGradientAt.hasFDerivAt
  have hconv := ConvexOn.add_inner_le_of_hasFDerivAt hf.convexOn hfd xStar
  have hrev : xStar - x t = -(x t - xStar) := by abel
  rw [hrev, inner_neg_right] at hconv
  have hgrad_le : -lam * Real.sqrt (ε t) * ⟪gradient f (x t), x t - xStar⟫ ≤
      -(lam * Real.sqrt (ε t)) * (f (x t) - f xStar) := by
    have hsub : -⟪gradient f (x t), x t - xStar⟫ ≤ -(f (x t) - f xStar) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (mul_nonneg hlam_pos.le hsqrt_pos.le)
    linarith
  have hpol : 2 * ⟪x t, x t - xStar⟫ = ‖x t‖ ^ 2 - ‖xStar‖ ^ 2 + ‖x t - xStar‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  have hpol_mul : -lam * (ε t) ^ (3 / 2 : ℝ) * ⟪x t, x t - xStar⟫ =
      -(lam / 2 * (ε t) ^ (3 / 2 : ℝ)) * ‖x t‖ ^ 2 +
        (lam / 2 * (ε t) ^ (3 / 2 : ℝ)) * ‖xStar‖ ^ 2 -
        (lam / 2 * (ε t) ^ (3 / 2 : ℝ)) * ‖x t - xStar‖ ^ 2 := by
    calc -lam * (ε t) ^ (3 / 2 : ℝ) * ⟪x t, x t - xStar⟫
        = -(lam / 2 * (ε t) ^ (3 / 2 : ℝ)) * (2 * ⟪x t, x t - xStar⟫) := by ring
      _ = -(lam / 2 * (ε t) ^ (3 / 2 : ℝ)) * (‖x t‖ ^ 2 - ‖xStar‖ ^ 2 + ‖x t - xStar‖ ^ 2) := by
          rw [hpol]
      _ = -(lam / 2 * (ε t) ^ (3 / 2 : ℝ)) * ‖x t‖ ^ 2 +
            (lam / 2 * (ε t) ^ (3 / 2 : ℝ)) * ‖xStar‖ ^ 2 -
            (lam / 2 * (ε t) ^ (3 / 2 : ℝ)) * ‖x t - xStar‖ ^ 2 := by ring
  have hnorm_exp : ‖(lam * Real.sqrt (ε t)) • (x t - xStar) + x' t‖ ^ 2 =
      lam ^ 2 * ε t * ‖x t - xStar‖ ^ 2 +
        2 * lam * Real.sqrt (ε t) * ⟪x t - xStar, x' t⟫ + ‖x' t‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (mul_nonneg hlam_pos.le hsqrt_pos.le),
      real_inner_smul_left, mul_pow, mul_pow, Real.sq_sqrt hε_pos.le]
    ring
  have hcross_zero : lam * ε' / (2 * Real.sqrt (ε t)) + lam * (lam - δ) * ε t +
      μ * (lam * Real.sqrt (ε t)) = 0 := by
    dsimp only [μ]
    rw [dampingRate_apply]
    field_simp [hsqrt_pos.ne', hε_pos.ne']
    rw [Real.sq_sqrt hε_pos.le]
    ring
  have hμ_x : ε' / 2 + μ * (ε t / 2) - lam / 2 * (ε t) ^ (3 / 2 : ℝ) =
      ε' / 4 + (δ - 2 * lam) / 2 * (ε t) ^ (3 / 2 : ℝ) := by
    dsimp only [μ]
    rw [dampingRate_apply, hrpow32]
    field_simp [hε_pos.ne']
    ring
  have hμ_diff : lam ^ 2 * ε' / 2 + μ * (lam ^ 2 * ε t / 2) - lam / 2 * (ε t) ^ (3 / 2 : ℝ) =
      lam ^ 2 / 4 * ε' + lam / 2 * (ε t) ^ (3 / 2 : ℝ) * (δ * lam - lam ^ 2 - 1) := by
    dsimp only [μ]
    rw [dampingRate_apply, hrpow32]
    field_simp [hε_pos.ne']
    ring
  have hsplit : alLyapunovDerivVal f ε δ lam x x' t₀ t + μ * alLyapunov f ε lam x x' t ≤
      (μ - lam * Real.sqrt (ε t)) * (f (x t) - f xStar) +
        (ε' / 4 + (δ - 2 * lam) / 2 * (ε t) ^ (3 / 2 : ℝ)) * ‖x t‖ ^ 2 +
        ((lam - δ) * Real.sqrt (ε t) + μ / 2) * ‖x' t‖ ^ 2 +
        (lam ^ 2 / 4 * ε' + lam / 2 * (ε t) ^ (3 / 2 : ℝ) * (δ * lam - lam ^ 2 - 1)) *
          ‖x t - xStar‖ ^ 2 +
        (lam * ‖xStar‖ ^ 2 / 2) * (ε t) ^ (3 / 2 : ℝ) := by
    have hsub1 : alLyapunovDerivVal f ε δ lam x x' t₀ t +
          μ * ((f (x t) - f xStar) + ε t / 2 * ‖x t‖ ^ 2 +
            (1 / 2 : ℝ) * (lam ^ 2 * ε t * ‖x t - xStar‖ ^ 2 +
              2 * lam * Real.sqrt (ε t) * ⟪x t - xStar, x' t⟫ + ‖x' t‖ ^ 2)) ≤
        (ε' / 2 + μ * (ε t / 2) - lam / 2 * (ε t) ^ (3 / 2 : ℝ)) * ‖x t‖ ^ 2 +
          (lam ^ 2 * ε' / 2 + μ * (lam ^ 2 * ε t / 2) - lam / 2 * (ε t) ^ (3 / 2 : ℝ)) *
            ‖x t - xStar‖ ^ 2 +
          (lam * ε' / (2 * Real.sqrt (ε t)) + lam * (lam - δ) * ε t +
            μ * (lam * Real.sqrt (ε t))) * ⟪x t - xStar, x' t⟫ +
          ((lam - δ) * Real.sqrt (ε t) + μ / 2) * ‖x' t‖ ^ 2 +
          (μ - lam * Real.sqrt (ε t)) * (f (x t) - f xStar) +
          (lam * ‖xStar‖ ^ 2 / 2) * (ε t) ^ (3 / 2 : ℝ) := by
      dsimp only [alLyapunovDerivVal, xStar, ε']
      linarith [hgrad_le, hpol_mul]
    rw [hcross_zero, zero_mul, add_zero, hμ_x, hμ_diff] at hsub1
    rw [alLyapunov_apply]
    dsimp only [alLyapunovDerivVal, xStar, ε'] at hsub1 ⊢
    rw [hnorm_exp]
    linarith
  have hf_gap_nn : 0 ≤ f (x t) - f xStar :=
    sub_nonneg.mpr (isMinOn_trigsMinNorm hf (Set.mem_univ (x t)))
  have ht1 : (μ - lam * Real.sqrt (ε t)) * (f (x t) - f xStar) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoeff_gap hf_gap_nn
  have ht2 : (ε' / 4 + (δ - 2 * lam) / 2 * (ε t) ^ (3 / 2 : ℝ)) * ‖x t‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoeff_x (sq_nonneg _)
  have ht3 : ((lam - δ) * Real.sqrt (ε t) + μ / 2) * ‖x' t‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoeff_vel (sq_nonneg _)
  have ht4 : (lam ^ 2 / 4 * ε' + lam / 2 * (ε t) ^ (3 / 2 : ℝ) * (δ * lam - lam ^ 2 - 1)) *
      ‖x t - xStar‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoeff_diff (sq_nonneg _)
  linarith

private lemma hasDerivWithinAt_dampingFactor_mul_alLyapunov {f : H → ℝ} {ε : ℝ → ℝ} {δ lam : ℝ}
    {x x' x'' : ℝ → H} {t₀ t₁ : ℝ} (hf : IsConvexC1Min f) (hε : IsTikhonovSchedule ε t₀)
    (ht₀₁ : t₀ ≤ t₁) (hsol : IsTrigsSol f ε δ x x' x'' t₀) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun s ↦ dampingFactor δ lam ε t₀ t₁ s * alLyapunov f ε lam x x' s)
      (dampingFactor δ lam ε t₀ t₁ t *
        (alLyapunovDerivVal f ε δ lam x x' t₀ t +
          dampingRate δ lam ε t₀ t * alLyapunov f ε lam x x' t))
      (Set.Ici t₀) t := by
  have hγ := hasDerivWithinAt_dampingFactor (δ := δ) (lam := lam) hε ht₀₁ ht
  have hE : HasDerivWithinAt (alLyapunov f ε lam x x')
      (alLyapunovDerivVal f ε δ lam x x' t₀ t) (Set.Ici t₀) t :=
    hasDerivWithinAt_alLyapunov lam hf hε hsol ht
  exact (hγ.mul hE).congr_deriv (by ring)

/-- Dissipative differential inequality for the damped Attouch–László Lyapunov functional along
any `(TRIGS)` trajectory under `(\mathrm{CD})_\lambda`: for all `t ≥ t₁`,
`(d/dt)(\gamma(t) \mathcal{E}(t)) \le \frac{\lambda \|x^*\|^2}{2} \varepsilon(t)^{3/2} \gamma(t)`.
-/
theorem alLyapunov_dissipative_ineq {f : H → ℝ} {ε : ℝ → ℝ} {δ lam : ℝ}
    {x x' x'' : ℝ → H} {t₀ t₁ : ℝ} (hf : IsConvexC1Min f)
    (hCD : IsControlledDecay δ lam ε t₀ t₁) (hsol : IsTrigsSol f ε δ x x' x'' t₀)
    {t : ℝ} (ht : t₁ ≤ t) :
    derivWithin (fun s ↦ dampingFactor δ lam ε t₀ t₁ s * alLyapunov f ε lam x x' s)
      (Set.Ici t₀) t ≤
      (lam * ‖trigsMinNorm f‖ ^ 2 / 2) * (ε t) ^ (3 / 2 : ℝ) *
        dampingFactor δ lam ε t₀ t₁ t := by
  have ht₀ : t₀ ≤ t := hCD.le_start.trans ht
  have hd := hasDerivWithinAt_dampingFactor_mul_alLyapunov (lam := lam) hf hCD.schedule
    hCD.le_start hsol ht₀
  rw [hd.derivWithin (uniqueDiffOn_Ici t₀ t ht₀)]
  have hle := alLyapunov_deriv_add_dampingRate_le hf hCD ht (x := x) (x' := x')
  have hγ_pos : 0 < dampingFactor δ lam ε t₀ t₁ t := dampingFactor_pos δ lam ε t₀ t₁ t
  calc dampingFactor δ lam ε t₀ t₁ t *
        (alLyapunovDerivVal f ε δ lam x x' t₀ t +
          dampingRate δ lam ε t₀ t * alLyapunov f ε lam x x' t)
      ≤ dampingFactor δ lam ε t₀ t₁ t *
          ((lam * ‖trigsMinNorm f‖ ^ 2 / 2) * (ε t) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hle hγ_pos.le
    _ = (lam * ‖trigsMinNorm f‖ ^ 2 / 2) * (ε t) ^ (3 / 2 : ℝ) *
          dampingFactor δ lam ε t₀ t₁ t := by ring

end LyapunovDerivative

/-! ### Attouch–László convergence rate theorem -/

section AttouchLaszloTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma uIcc_subset_Ici_al {t₀ a b : ℝ} (ha : t₀ ≤ a) (hb : t₀ ≤ b) :
    [[a, b]] ⊆ Set.Ici t₀ :=
  fun _ hx ↦ (le_min ha hb).trans hx.1

/-- Lyapunov energy decay bound in Attouch–László's theorem: for all `t ≥ t₁`,
`\mathcal{E}(t) \le \frac{\lambda \|x^*\|^2}{2 \gamma(t)}`
`\int_{t_1}^t \varepsilon(s)^{3/2} \gamma(s)\,ds + \frac{\mathcal{E}(t_1)}{\gamma(t)}`. -/
theorem alLyapunov_le_of_isControlledDecay {f : H → ℝ} {ε : ℝ → ℝ} {δ lam : ℝ}
    {x x' x'' : ℝ → H} {t₀ t₁ : ℝ} (hf : IsConvexC1Min f)
    (hCD : IsControlledDecay δ lam ε t₀ t₁) (hsol : IsTrigsSol f ε δ x x' x'' t₀)
    {t : ℝ} (ht : t₁ ≤ t) :
    alLyapunov f ε lam x x' t ≤
      lam * ‖trigsMinNorm f‖ ^ 2 / 2 * (1 / dampingFactor δ lam ε t₀ t₁ t) *
        (∫ s in t₁..t, (ε s) ^ (3 / 2 : ℝ) * dampingFactor δ lam ε t₀ t₁ s) +
      alLyapunov f ε lam x x' t₁ / dampingFactor δ lam ε t₀ t₁ t := by
  have hε : IsTikhonovSchedule ε t₀ := hCD.schedule
  have ht₀₁ : t₀ ≤ t₁ := hCD.le_start
  let γ : ℝ → ℝ := dampingFactor δ lam ε t₀ t₁
  let E : ℝ → ℝ := alLyapunov f ε lam x x'
  let c₀ : ℝ := lam * ‖trigsMinNorm f‖ ^ 2 / 2
  let R : ℝ → ℝ := fun s ↦ c₀ * ((ε s) ^ (3 / 2 : ℝ) * γ s)
  have hγ_deriv : ∀ s ∈ Set.Ici t₀,
      HasDerivWithinAt γ (γ s * dampingRate δ lam ε t₀ s) (Set.Ici t₀) s :=
    fun s hs ↦ hasDerivWithinAt_dampingFactor hε ht₀₁ hs
  have hγ_cont : ContinuousOn γ (Set.Ici t₀) := fun s hs ↦ (hγ_deriv s hs).continuousWithinAt
  have hR_cont : ContinuousOn R (Set.Ici t₀) := by
    have hrpow : ContinuousOn (fun s ↦ (ε s) ^ (3 / 2 : ℝ)) (Set.Ici t₀) :=
      hε.continuousOn.rpow_const fun s hs ↦ Or.inl (hε.pos hs).ne'
    exact continuousOn_const.mul (hrpow.mul hγ_cont)
  have hInt_deriv : ∀ s ∈ Set.Ici t₀,
      HasDerivWithinAt (fun u ↦ ∫ v in t₁..u, R v) (R s) (Set.Ici t₀) s := by
    intro s hs
    have hint : IntervalIntegrable R MeasureTheory.volume t₁ s :=
      (hR_cont.mono (uIcc_subset_Ici_al ht₀₁ hs)).intervalIntegrable
    rcases eq_or_lt_of_le hs with h_eq | hgt
    · subst h_eq
      have hmeas : StronglyMeasurableAtFilter R (𝓝[Set.Ioi t₀] t₀) :=
        (hR_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioi t₀
      have hcw : ContinuousWithinAt R (Set.Ioi t₀) t₀ :=
        (hR_cont t₀ le_rfl).mono Set.Ioi_subset_Ici_self
      exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcw
    · have hmeas : StronglyMeasurableAtFilter R (𝓝 s) :=
        (hR_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hgt
      have hca : ContinuousAt R s := hR_cont.continuousAt (Ici_mem_nhds hgt)
      exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hca).hasDerivWithinAt
  let F : ℝ → ℝ := fun s ↦ γ s * E s - ∫ v in t₁..s, R v
  let F' : ℝ → ℝ := fun s ↦
    γ s * (alLyapunovDerivVal f ε δ lam x x' t₀ s + dampingRate δ lam ε t₀ s * E s) - R s
  have hF_deriv : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt F (F' s) (Set.Ici t₀) s := by
    intro s hs
    have hG := hasDerivWithinAt_dampingFactor_mul_alLyapunov (δ := δ) (lam := lam) hf hε ht₀₁
      hsol hs
    exact hG.sub (hInt_deriv s hs)
  have hF_cont : ContinuousOn F (Set.Ici t₁) := fun s hs ↦
    ((hF_deriv s (ht₀₁.trans hs)).continuousWithinAt).mono (Set.Ici_subset_Ici.mpr ht₀₁)
  have hF_anti : AntitoneOn F (Set.Ici t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := F') (convex_Ici t₁) hF_cont ?_ ?_
    · intro s hs
      have hs_ge : t₀ ≤ s := ht₀₁.trans (interior_subset hs)
      exact (hF_deriv s hs_ge).mono (interior_subset.trans (Set.Ici_subset_Ici.mpr ht₀₁))
    · intro s hs
      have hs₁ : t₁ ≤ s := interior_subset hs
      have hle := alLyapunov_deriv_add_dampingRate_le hf hCD hs₁ (x := x) (x' := x')
      have hγ_pos : 0 < γ s := dampingFactor_pos δ lam ε t₀ t₁ s
      have hmul : γ s * (alLyapunovDerivVal f ε δ lam x x' t₀ s +
            dampingRate δ lam ε t₀ s * E s) ≤
          γ s * (c₀ * (ε s) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hle hγ_pos.le
      dsimp only [F', R]
      linarith
  have hFt : F t ≤ F t₁ := hF_anti Set.self_mem_Ici ht ht
  have hFt₁ : F t₁ = E t₁ := by
    dsimp only [F, γ]
    rw [dampingFactor_self, one_mul, intervalIntegral.integral_same, sub_zero]
  have hint_const : (∫ s in t₁..t, R s) =
      c₀ * (∫ s in t₁..t, (ε s) ^ (3 / 2 : ℝ) * γ s) := by
    simpa only [R] using intervalIntegral.integral_const_mul c₀
      (fun s ↦ (ε s) ^ (3 / 2 : ℝ) * γ s)
  have hγE_le : γ t * E t ≤ c₀ * (∫ s in t₁..t, (ε s) ^ (3 / 2 : ℝ) * γ s) + E t₁ := by
    rw [hFt₁] at hFt
    dsimp only [F] at hFt
    rw [hint_const] at hFt
    linarith
  have hγ_pos : 0 < γ t := dampingFactor_pos δ lam ε t₀ t₁ t
  have hdiv := div_le_div_of_nonneg_right hγE_le hγ_pos.le
  rw [mul_div_cancel_left₀ _ hγ_pos.ne'] at hdiv
  calc E t ≤ (c₀ * (∫ s in t₁..t, (ε s) ^ (3 / 2 : ℝ) * γ s) + E t₁) / γ t := hdiv
    _ = c₀ * (1 / γ t) * (∫ s in t₁..t, (ε s) ^ (3 / 2 : ℝ) * γ s) + E t₁ / γ t := by
        field_simp [hγ_pos.ne']

/-- **Attouch–László objective convergence rate bound** (`trigsMinNorm f` form): under
`IsConvexC1Min f`, `IsControlledDecay δ lam ε t₀ t₁`, and `IsTrigsSol f ε δ x x' x'' t₀`, for
all `t ≥ t₁`,
`f(x(t)) - f(x^*) \le \frac{\lambda \|x^*\|^2}{2 \gamma(t)}`
`\int_{t_1}^t \varepsilon(s)^{3/2} \gamma(s)\,ds + \frac{\mathcal{E}(t_1)}{\gamma(t)}`. -/
theorem attouchLaszlo_lyapunov_bound_min {f : H → ℝ} {ε : ℝ → ℝ} {δ lam : ℝ}
    {x x' x'' : ℝ → H} {t₀ t₁ : ℝ} (hf : IsConvexC1Min f)
    (hCD : IsControlledDecay δ lam ε t₀ t₁) (hsol : IsTrigsSol f ε δ x x' x'' t₀)
    {t : ℝ} (ht : t₁ ≤ t) :
    f (x t) - f (trigsMinNorm f) ≤
      lam * ‖trigsMinNorm f‖ ^ 2 / 2 * (1 / dampingFactor δ lam ε t₀ t₁ t) *
        (∫ s in t₁..t, (ε s) ^ (3 / 2 : ℝ) * dampingFactor δ lam ε t₀ t₁ s) +
      alLyapunov f ε lam x x' t₁ / dampingFactor δ lam ε t₀ t₁ t :=
  (sub_min_le_alLyapunov f lam x x' (hCD.schedule.pos (hCD.le_start.trans ht)).le).trans
    (alLyapunov_le_of_isControlledDecay hf hCD hsol ht)

/-- **Attouch–László convergence rate theorem**: under `IsConvexC1Min f`,
`IsControlledDecay δ lam ε t₀ t₁`, and `IsTrigsSol f ε δ x x' x'' t₀`, for all `t ≥ t₁`,
`f(x(t)) - \inf f \le \frac{\lambda \|x^*\|^2}{2 \gamma(t)}`
`\int_{t_1}^t \varepsilon(s)^{3/2} \gamma(s)\,ds + \frac{\mathcal{E}(t_1)}{\gamma(t)}`. -/
theorem attouchLaszlo_lyapunov_bound {f : H → ℝ} {ε : ℝ → ℝ} {δ lam : ℝ}
    {x x' x'' : ℝ → H} {t₀ t₁ : ℝ} (hf : IsConvexC1Min f)
    (hCD : IsControlledDecay δ lam ε t₀ t₁) (hsol : IsTrigsSol f ε δ x x' x'' t₀)
    {t : ℝ} (ht : t₁ ≤ t) :
    f (x t) - sInf (Set.range f) ≤
      lam * ‖trigsMinNorm f‖ ^ 2 / 2 * (1 / dampingFactor δ lam ε t₀ t₁ t) *
        (∫ s in t₁..t, (ε s) ^ (3 / 2 : ℝ) * dampingFactor δ lam ε t₀ t₁ s) +
      alLyapunov f ε lam x x' t₁ / dampingFactor δ lam ε t₀ t₁ t := by
  rw [sInf_range_eq_trigsMinNorm hf]
  exact attouchLaszlo_lyapunov_bound_min hf hCD hsol ht

end AttouchLaszloTheorem

/-! ### Integrated controlled-decay lower bounds -/

section ControlledDecayLowerBounds

/-- Integrating the controlled-decay differential inequality on `[t₁, t]` yields
`(Real.sqrt (ε t))⁻¹ - (Real.sqrt (ε t₁))⁻¹ ≤ min (2 * lam - δ) (δ - lam) * (t - t₁)` for all
`t ≥ t₁`. -/
theorem IsControlledDecay.inv_sqrt_sub_le {δ lam : ℝ} {ε : ℝ → ℝ} {t₀ t₁ t : ℝ}
    (hCD : IsControlledDecay δ lam ε t₀ t₁) (ht : t₁ ≤ t) :
    (Real.sqrt (ε t))⁻¹ - (Real.sqrt (ε t₁))⁻¹ ≤ min (2 * lam - δ) (δ - lam) * (t - t₁) := by
  have hε := hCD.schedule
  have ht₀₁ := hCD.le_start
  let m : ℝ := min (2 * lam - δ) (δ - lam)
  let g : ℝ → ℝ := fun s ↦ (Real.sqrt (ε s))⁻¹ - m * s
  let g' : ℝ → ℝ := fun s ↦ derivWithin (fun u ↦ (Real.sqrt (ε u))⁻¹) (Set.Ici t₀) s - m
  have hg_deriv : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt g (g' s) (Set.Ici t₀) s := by
    intro s hs
    have hinv := hε.hasDerivWithinAt_inv_sqrt hs
    rw [← hε.derivWithin_inv_sqrt hs] at hinv
    have hlin : HasDerivWithinAt (fun u : ℝ ↦ m * u) m (Set.Ici t₀) s := by
      simpa only [mul_one, id_eq] using (hasDerivWithinAt_id s (Set.Ici t₀)).const_mul m
    exact hinv.sub hlin
  have hg_cont : ContinuousOn g (Set.Ici t₁) := fun s hs ↦
    ((hg_deriv s (ht₀₁.trans hs)).continuousWithinAt).mono (Set.Ici_subset_Ici.mpr ht₀₁)
  have hg_anti : AntitoneOn g (Set.Ici t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Ici t₁) hg_cont ?_ ?_
    · intro s hs
      have hs_ge : t₀ ≤ s := ht₀₁.trans (interior_subset hs)
      exact (hg_deriv s hs_ge).mono (interior_subset.trans (Set.Ici_subset_Ici.mpr ht₀₁))
    · intro s hs
      have hs₁ : t₁ ≤ s := interior_subset hs
      exact sub_nonpos.mpr (hCD.derivWithin_inv_sqrt_le hs₁)
  have hle : g t ≤ g t₁ := hg_anti Set.self_mem_Ici ht ht
  dsimp only [g, m] at hle
  linarith

/-- Under `IsControlledDecay δ lam ε t₀ t₁`, there exists `C > 0` such that for all
`t ≥ max t₁ 1`, the schedule satisfies the inverse-square lower bound `C / t ^ 2 ≤ ε t` and the
damping coefficient satisfies `(δ * Real.sqrt C) / t ≤ δ * Real.sqrt (ε t)`. -/
theorem IsControlledDecay.exists_inv_sq_le {δ lam : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hCD : IsControlledDecay δ lam ε t₀ t₁) :
    ∃ C > 0, ∀ t ≥ max t₁ 1, C / t ^ 2 ≤ ε t ∧ (δ * Real.sqrt C) / t ≤ δ * Real.sqrt (ε t) := by
  let m : ℝ := min (2 * lam - δ) (δ - lam)
  let K : ℝ := (Real.sqrt (ε t₁))⁻¹ + m * max (-t₁) 0 + m
  have hε₁_pos : 0 < ε t₁ := hCD.schedule.pos hCD.le_start
  have hinv₁_pos : 0 < (Real.sqrt (ε t₁))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hε₁_pos)
  have hm_pos : 0 < m := hCD.min_pos
  have hK_pos : 0 < K := by
    have hmax_nn : 0 ≤ m * max (-t₁) 0 := mul_nonneg hm_pos.le (le_max_right _ _)
    dsimp only [K]
    linarith
  refine ⟨K⁻¹ ^ 2, sq_pos_of_pos (inv_pos.mpr hK_pos), fun t ht ↦ ?_⟩
  have ht₁ : t₁ ≤ t := (le_max_left t₁ 1).trans ht
  have ht_one : (1 : ℝ) ≤ t := (le_max_right t₁ 1).trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_one
  have hεt_pos : 0 < ε t := hCD.schedule.pos (hCD.le_start.trans ht₁)
  have hsqrt_t_pos : 0 < Real.sqrt (ε t) := Real.sqrt_pos.mpr hεt_pos
  have hsub := hCD.inv_sqrt_sub_le ht₁
  have hlin : (Real.sqrt (ε t))⁻¹ ≤ K * t := by
    have hconst : (Real.sqrt (ε t₁))⁻¹ + m * (-t₁) ≤
        ((Real.sqrt (ε t₁))⁻¹ + m * max (-t₁) 0) * t := by
      have h1 : (Real.sqrt (ε t₁))⁻¹ + m * (-t₁) ≤ (Real.sqrt (ε t₁))⁻¹ + m * max (-t₁) 0 := by
        have := mul_le_mul_of_nonneg_left (le_max_left (-t₁) (0 : ℝ)) hm_pos.le
        linarith
      have hnn : 0 ≤ (Real.sqrt (ε t₁))⁻¹ + m * max (-t₁) 0 := by
        have := mul_nonneg hm_pos.le (le_max_right (-t₁) (0 : ℝ))
        linarith
      nlinarith
    have hsum : (Real.sqrt (ε t))⁻¹ ≤ (Real.sqrt (ε t₁))⁻¹ + m * (-t₁) + m * t := by
      dsimp only [m]
      linarith
    dsimp only [K]
    nlinarith
  have hsqrt_le : K⁻¹ / t ≤ Real.sqrt (ε t) := by
    have hKt_pos : 0 < K * t := mul_pos hK_pos ht_pos
    have hinv_le : (K * t)⁻¹ ≤ ((Real.sqrt (ε t))⁻¹)⁻¹ :=
      inv_anti₀ (inv_pos.mpr hsqrt_t_pos) hlin
    rw [inv_inv, mul_inv, ← div_eq_mul_inv] at hinv_le
    exact hinv_le
  have hsq : (K⁻¹ / t) ^ 2 ≤ ε t := by
    have hnn : 0 ≤ K⁻¹ / t := div_nonneg (inv_nonneg.mpr hK_pos.le) ht_pos.le
    calc (K⁻¹ / t) ^ 2 ≤ (Real.sqrt (ε t)) ^ 2 := pow_le_pow_left₀ hnn hsqrt_le 2
      _ = ε t := Real.sq_sqrt hεt_pos.le
  rw [div_pow] at hsq
  refine ⟨hsq, ?_⟩
  rw [Real.sqrt_sq (inv_nonneg.mpr hK_pos.le), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hsqrt_le hCD.pos_delta.le

end ControlledDecayLowerBounds

/-! ### Active non-vacuity and sharpness witnesses -/

section Witnesses

private lemma isTikhonovSchedule_one_div : IsTikhonovSchedule (fun t : ℝ ↦ 1 / t) 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    exact div_pos one_pos (by linarith)
  · intro a ha b _ hab
    exact one_div_le_one_div_of_le (by linarith [Set.mem_Ici.mp ha]) hab
  · refine contDiffOn_const.div contDiffOn_id fun t ht ↦ ?_
    exact (lt_of_lt_of_le zero_lt_one ht).ne'
  · exact tendsto_const_nhds.div_atTop tendsto_id

private lemma derivWithin_inv_sqrt_one_div {t : ℝ} (ht : 1 ≤ t) :
    derivWithin (fun s : ℝ ↦ (Real.sqrt (1 / s))⁻¹) (Set.Ici 1) t = 1 / (2 * Real.sqrt t) := by
  have hcongr : EqOn (fun s : ℝ ↦ (Real.sqrt (1 / s))⁻¹) Real.sqrt (Set.Ici 1) := by
    intro s hs
    dsimp only
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv]
  have hd : HasDerivWithinAt Real.sqrt (1 / (2 * Real.sqrt t)) (Set.Ici 1) t :=
    (Real.hasDerivAt_sqrt (lt_of_lt_of_le zero_lt_one ht).ne').hasDerivWithinAt
  have hd' := hd.congr hcongr (hcongr ht)
  simpa only [one_div] using hd'.derivWithin (uniqueDiffOn_Ici 1 t ht)

/-- Controlled-decay witness for `\varepsilon(t) = 1 / t` with `\delta = 1`, `\lambda = 3 / 4`,
`t₀ = 1`, and `t₁ = 4`. -/
theorem isControlledDecay_inv_one_three_fourths_four :
    IsControlledDecay 1 (3 / 4) (fun t : ℝ ↦ 1 / t) 1 4 := by
  refine isControlledDecay_iff.mpr ⟨one_pos, by norm_num, isTikhonovSchedule_one_div, ?_, ?_⟩
  · split_ifs with h
    · norm_num
    · exfalso; linarith
  · intro t ht
    have ht1 : 1 ≤ t := by linarith
    rw [derivWithin_inv_sqrt_one_div ht1]
    have hsqrt_ge : 2 ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by linarith)
    have hdiv : 1 / (2 * Real.sqrt t) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hmin : min (2 * (3 / 4 : ℝ) - 1) (1 - 3 / 4) = 1 / 4 := by norm_num
    linarith

/-- Sharpness check for `\varepsilon(t) = 1 / t` with `\delta = 1`, `\lambda = 3 / 4`,
`t₀ = 1`: `(\mathrm{CD})_\lambda` fails at `t₁ = 1` because at `t = 1` the derivative of
`1 / \sqrt{\varepsilon(t)}` is `1 / 2 > 1 / 4 = \min(2\lambda - \delta, \delta - \lambda)`. -/
theorem not_isControlledDecay_inv_one_three_fourths_one :
    ¬ IsControlledDecay 1 (3 / 4) (fun t : ℝ ↦ 1 / t) 1 1 := by
  intro hCD
  have hle := hCD.derivWithin_inv_sqrt_le le_rfl
  rw [derivWithin_inv_sqrt_one_div le_rfl, Real.sqrt_one] at hle
  norm_num at hle

private lemma isControlledDecay_inv_three_halves_one :
    IsControlledDecay (3 / 2) 1 (fun t : ℝ ↦ 1 / t) 1 1 := by
  refine isControlledDecay_iff.mpr
    ⟨by norm_num, le_rfl, isTikhonovSchedule_one_div, ?_, ?_⟩
  · split_ifs with h
    · norm_num
    · exfalso; linarith
  · intro t ht
    rw [derivWithin_inv_sqrt_one_div ht]
    have hsqrt_ge : 1 ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by linarith)
    have hdiv : 1 / (2 * Real.sqrt t) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hmin : min (2 * (1 : ℝ) - 3 / 2) (3 / 2 - 1) = 1 / 2 := by norm_num
    linarith

private lemma half_sq_real_eq :
    (fun x : ℝ ↦ x ^ 2 / 2) = fun x : ℝ ↦ 1 / 2 * ‖x - (0 : ℝ)‖ ^ 2 := by
  ext x
  simp only [sub_zero, Real.norm_eq_abs, sq_abs]
  ring

private lemma isConvexC1Min_half_sq_real : IsConvexC1Min (fun x : ℝ ↦ x ^ 2 / 2) := by
  rw [half_sq_real_eq]
  exact isConvexC1Min_half_norm_sub_sq (0 : ℝ)

private lemma trigsMinNorm_half_sq_real : trigsMinNorm (fun x : ℝ ↦ x ^ 2 / 2) = 0 := by
  rw [half_sq_real_eq]
  exact trigsMinNorm_half_norm_sub_sq (0 : ℝ)

private lemma gradient_half_sq_real_zero : gradient (fun x : ℝ ↦ x ^ 2 / 2) 0 = 0 := by
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2)
  exact hd.hasGradientAt.gradient

private lemma isTrigsSol_half_sq_zero (ε : ℝ → ℝ) (δ t₀ : ℝ) :
    IsTrigsSol (fun x : ℝ ↦ x ^ 2 / 2) ε δ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) t₀ := by
  refine isTrigsSol_iff.mpr ⟨fun t _ ↦ hasDerivWithinAt_const t _ (0 : ℝ),
    fun t _ ↦ hasDerivWithinAt_const t _ (0 : ℝ), fun t _ ↦ ?_⟩
  simp only [smul_zero, add_zero, gradient_half_sq_real_zero]

/-- Concrete equilibrium witness for `attouchLaszlo_lyapunov_bound`: `f(x) = x ^ 2 / 2`,
`x ≡ 0`, `\varepsilon(t) = 1 / t`, `\delta = 1`, `\lambda = 3 / 4`, `t₀ = 1`, and `t₁ = 4`. -/
theorem attouchLaszlo_equilibrium_witness_four :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let ε : ℝ → ℝ := fun t ↦ 1 / t
    let x : ℝ → ℝ := fun _ ↦ 0
    IsConvexC1Min f ∧ IsControlledDecay 1 (3 / 4) ε 1 4 ∧ IsTrigsSol f ε 1 x x x 1 ∧
      trigsMinNorm f = 0 ∧
      ∀ t ≥ 4,
        f (x t) - sInf (Set.range f) ≤
          (3 / 4 : ℝ) * ‖trigsMinNorm f‖ ^ 2 / 2 * (1 / dampingFactor 1 (3 / 4) ε 1 4 t) *
            (∫ s in (4 : ℝ)..t, (ε s) ^ (3 / 2 : ℝ) * dampingFactor 1 (3 / 4) ε 1 4 s) +
          alLyapunov f ε (3 / 4) x x 4 / dampingFactor 1 (3 / 4) ε 1 4 t := by
  refine ⟨isConvexC1Min_half_sq_real, isControlledDecay_inv_one_three_fourths_four,
    isTrigsSol_half_sq_zero _ 1 1, trigsMinNorm_half_sq_real, fun t ht ↦ ?_⟩
  exact attouchLaszlo_lyapunov_bound isConvexC1Min_half_sq_real
    isControlledDecay_inv_one_three_fourths_four (isTrigsSol_half_sq_zero _ 1 1) ht

/-- Concrete equilibrium witness at `t₀ = 1`, `t₁ = 1` for `attouchLaszlo_lyapunov_bound`:
`f(x) = x ^ 2 / 2`, `x ≡ 0`, `\varepsilon(t) = 1 / t`, `\delta = 3 / 2`, `\lambda = 1`. -/
theorem attouchLaszlo_equilibrium_witness_one :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let ε : ℝ → ℝ := fun t ↦ 1 / t
    let x : ℝ → ℝ := fun _ ↦ 0
    IsConvexC1Min f ∧ IsControlledDecay (3 / 2) 1 ε 1 1 ∧
      IsTrigsSol f ε (3 / 2) x x x 1 ∧ trigsMinNorm f = 0 ∧
      ∀ t ≥ 1,
        f (x t) - sInf (Set.range f) ≤
          (1 : ℝ) * ‖trigsMinNorm f‖ ^ 2 / 2 * (1 / dampingFactor (3 / 2) 1 ε 1 1 t) *
            (∫ s in (1 : ℝ)..t, (ε s) ^ (3 / 2 : ℝ) * dampingFactor (3 / 2) 1 ε 1 1 s) +
          alLyapunov f ε 1 x x 1 / dampingFactor (3 / 2) 1 ε 1 1 t := by
  refine ⟨isConvexC1Min_half_sq_real, isControlledDecay_inv_three_halves_one,
    isTrigsSol_half_sq_zero _ (3 / 2) 1, trigsMinNorm_half_sq_real, fun t ht ↦ ?_⟩
  exact attouchLaszlo_lyapunov_bound isConvexC1Min_half_sq_real
    isControlledDecay_inv_three_halves_one (isTrigsSol_half_sq_zero _ (3 / 2) 1) ht

private lemma argminSet_zero_hilbert {H : Type*} :
    ConvexTikhonov.argminSet (fun _ : H ↦ ((0 : ℝ) : EReal)) = Set.univ := by
  ext x
  rw [ConvexTikhonov.mem_argminSet_coe_iff, isMinOn_univ_iff]
  exact ⟨fun _ ↦ Set.mem_univ x, fun _ _ ↦ le_rfl⟩

section HilbertNonStationaryWitness

private lemma isConvexC1Min_zero_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : IsConvexC1Min (fun _ : H ↦ (0 : ℝ)) := by
  refine isConvexC1Min_iff.mpr ⟨convexOn_const 0 convex_univ, contDiff_const, ?_⟩
  rw [argminSet_zero_hilbert]
  exact ⟨0, Set.mem_univ 0⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma isControlledDecay_nine_div_sq :
    IsControlledDecay (5 / 2) (13 / 6) (fun t : ℝ ↦ 9 / t ^ 2) 1 1 := by
  refine isControlledDecay_iff.mpr ⟨by norm_num, le_rfl,
    isTikhonovSchedule_div_sq (by norm_num) zero_lt_one, ?_, ?_⟩
  · split_ifs with h
    · exfalso; linarith
    · have hsqrt : Real.sqrt ((5 / 2 : ℝ) ^ 2 - 4) = 3 / 2 := by
        rw [show (5 / 2 : ℝ) ^ 2 - 4 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsqrt]
      norm_num
  · intro t ht
    rw [derivWithin_inv_sqrt_div_sq (by norm_num) zero_lt_one ht]
    have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt9]
    norm_num

private lemma isTrigsSol_zero_rpow_neg_two (u₀ : H) :
    IsTrigsSol (fun _ : H ↦ (0 : ℝ)) (fun t : ℝ ↦ 9 / t ^ 2) (5 / 2)
      (fun t ↦ t ^ (-2 : ℝ) • u₀)
      (fun t ↦ (-2 * t ^ (-3 : ℝ)) • u₀)
      (fun t ↦ (6 * t ^ (-4 : ℝ)) • u₀) 1 := by
  refine isTrigsSol_iff.mpr ⟨?_, ?_, ?_⟩
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ (-2 : ℝ)) (-2 * t ^ (-3 : ℝ)) t := by
      simpa [show (-2 : ℝ) - 1 = -3 by norm_num] using
        Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne') (p := (-2 : ℝ))
    exact (hd.smul_const u₀).hasDerivWithinAt
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hd0 : HasDerivAt (fun s : ℝ ↦ s ^ (-3 : ℝ)) (-3 * t ^ (-4 : ℝ)) t := by
      simpa [show (-3 : ℝ) - 1 = -4 by norm_num] using
        Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne') (p := (-3 : ℝ))
    have hd : HasDerivAt (fun s : ℝ ↦ -2 * s ^ (-3 : ℝ)) (6 * t ^ (-4 : ℝ)) t := by
      convert hd0.const_mul (-2 : ℝ) using 1
      ring
    exact (hd.smul_const u₀).hasDerivWithinAt
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hgrad : gradient (fun _ : H ↦ (0 : ℝ)) (t ^ (-2 : ℝ) • u₀) = 0 := by
      have hg : HasGradientAt (fun _ : H ↦ (0 : ℝ)) 0 (t ^ (-2 : ℝ) • u₀) := by
        rw [hasGradientAt_iff_hasFDerivAt, map_zero]
        exact hasFDerivAt_const (0 : ℝ) (t ^ (-2 : ℝ) • u₀)
      exact hg.gradient
    rw [hgrad, add_zero]
    have hsqrt : Real.sqrt (9 / t ^ 2) = 3 / t := by
      rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), Real.sqrt_sq ht_pos.le]
    have hrpow2 : (t ^ (-2 : ℝ)) = 1 / t ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
        Real.rpow_natCast, one_div]
    have hrpow3 : (t ^ (-3 : ℝ)) = 1 / t ^ 3 := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
        Real.rpow_natCast, one_div]
    have hrpow4 : (t ^ (-4 : ℝ)) = 1 / t ^ 4 := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
        Real.rpow_natCast, one_div]
    rw [hsqrt, hrpow2, hrpow3, hrpow4]
    have hcoeff : 6 * (1 / t ^ 4) + (5 / 2 * (3 / t)) * (-2 * (1 / t ^ 3)) +
        (9 / t ^ 2) * (1 / t ^ 2) = 0 := by
      field_simp [ht_pos.ne']
      ring
    calc (6 * (1 / t ^ 4)) • u₀ + (5 / 2 * (3 / t)) • ((-2 * (1 / t ^ 3)) • u₀) +
          (9 / t ^ 2) • ((1 / t ^ 2) • u₀)
        = (6 * (1 / t ^ 4) + (5 / 2 * (3 / t)) * (-2 * (1 / t ^ 3)) +
            (9 / t ^ 2) * (1 / t ^ 2)) • u₀ := by module
      _ = 0 := by rw [hcoeff, zero_smul]

/-- Active non-stationary dynamic witness on any nontrivial real Hilbert space `H`: for
`f ≡ 0`, `\varepsilon(t) = 9 / t^2`, `\delta = 5 / 2`, `\lambda = 13 / 6`, `t₀ = t₁ = 1`,
and `u₀ ≠ 0`, `x(t) = t^{-2} u₀` solves `(TRIGS)` with `x(1) ≠ 0`, `x'(1) ≠ 0`,
`0 < alLyapunov f ε (13 / 6) x x' 1`, and satisfies `attouchLaszlo_lyapunov_bound`. -/
theorem attouchLaszlo_nonstationary_witness [Nontrivial H] :
    ∃ u₀ : H, u₀ ≠ 0 ∧
      let f : H → ℝ := fun _ ↦ 0
      let ε : ℝ → ℝ := fun t ↦ 9 / t ^ 2
      let x : ℝ → H := fun t ↦ t ^ (-2 : ℝ) • u₀
      let x' : ℝ → H := fun t ↦ (-2 * t ^ (-3 : ℝ)) • u₀
      let x'' : ℝ → H := fun t ↦ (6 * t ^ (-4 : ℝ)) • u₀
      IsConvexC1Min f ∧ IsControlledDecay (5 / 2) (13 / 6) ε 1 1 ∧
        IsTrigsSol f ε (5 / 2) x x' x'' 1 ∧ x 1 ≠ 0 ∧ x' 1 ≠ 0 ∧
        0 < alLyapunov f ε (13 / 6) x x' 1 ∧
        ∀ t ≥ 1,
          f (x t) - sInf (Set.range f) ≤
            (13 / 6 : ℝ) * ‖trigsMinNorm f‖ ^ 2 / 2 *
                (1 / dampingFactor (5 / 2) (13 / 6) ε 1 1 t) *
                (∫ s in (1 : ℝ)..t, (ε s) ^ (3 / 2 : ℝ) * dampingFactor (5 / 2) (13 / 6) ε 1 1 s) +
              alLyapunov f ε (13 / 6) x x' 1 / dampingFactor (5 / 2) (13 / 6) ε 1 1 t := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
  have hf := isConvexC1Min_zero_hilbert (H := H)
  have hCD := isControlledDecay_nine_div_sq
  have hsol := isTrigsSol_zero_rpow_neg_two u₀
  refine ⟨u₀, hu₀, hf, hCD, hsol, ?_, ?_, ?_, fun t ht ↦ ?_⟩
  · simp [hu₀]
  · simp [hu₀]
  · rw [alLyapunov_apply]
    have hnorm : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀)
    have h1 : (9 / (1 : ℝ) ^ 2) / 2 * ‖(1 : ℝ) ^ (-2 : ℝ) • u₀‖ ^ 2 = 9 / 2 * ‖u₀‖ ^ 2 := by
      simp
    have h2 : 0 ≤ (1 / 2 : ℝ) * ‖((13 / 6 : ℝ) * Real.sqrt (9 / (1 : ℝ) ^ 2)) •
        ((1 : ℝ) ^ (-2 : ℝ) • u₀ - trigsMinNorm (fun _ : H ↦ (0 : ℝ))) +
        (-2 * (1 : ℝ) ^ (-3 : ℝ)) • u₀‖ ^ 2 := by
      positivity
    rw [sub_self, zero_add, h1]
    linarith
  · exact attouchLaszlo_lyapunov_bound hf hCD hsol ht

end HilbertNonStationaryWitness

end Witnesses

end Papers.arxiv_2108_00203

end
