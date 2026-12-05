module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Majic, Walter R. C. Somerville, Eric
   C. Le Ru, "Mean path length inside non-scattering refractive objects", arXiv:2107.05308 (v1),
   https://arxiv.org/abs/2107.05308, DOI: https://doi.org/10.1103/PhysRevA.103.L031502. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2107_05308.Foundations

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zero-Scattering Mean Path Length in Two-Dimensional Convex Shapes

Exact analytical evaluation of the zero-scattering mean path length $\langle L^0 \rangle$ and
comparison with the refractive scattering mean path length $\langle L \rangle = (\pi A / P) s$
for two-dimensional convex geometries under diffuse Lambertian illumination, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `stripPathLength`, `stripZeroScatteringMeanPath`, `trappingProbStrip`,
  `stripZeroScatteringMeanPath_eq`, `stripZeroScatteringMeanPath_eq_trapping`,
  `stripZeroScatteringMeanPath_lt_scattering`:
  infinite 2D strip of width $a > 0$, giving $\langle L^0 \rangle = a s \theta_c
  = (1 - P_T)(a s \pi / 2) < a s \pi / 2$.
- `circlePathLength`, `circleZeroScatteringMeanPath`, `circleZeroScatteringMeanPath_eq`,
  `circleScatteringMeanPath_eq`, `circleZeroScatteringMeanPath_lt_scattering`,
  `circle_eq40_counterexample`: 2D disk of radius $a > 0$, giving
  $\langle L^0 \rangle = a(s\theta_c + \cos\theta_c) < \pi a s / 2$ for $s > 1$, and showing that
  Eq. (40) of the source omits a factor of $\pi$.
- `squareRayPathLength`, `squareIntegralLeSqrtTwo`, `squareIntegralLeSqrtTwo_eq_rayIntegral`,
  `squareIntegralLeSqrtTwo_eq`, `squareIntegralGeSqrtTwo`, `squareIntegralGeSqrtTwo_eq`,
  `squareZeroScatteringMeanPath`, `squareZeroScatteringMeanPath_sqrt_two`,
  `continuousAt_squareZeroScatteringMeanPath`:
  2D square of side $a > 0$, evaluating the piecewise ray integral for $1 \le s \le \sqrt{2}$ to
  $(\pi / 4) a s$ and for $s \ge \sqrt{2}$ to $a s \theta_c$, with continuity across
  $s = \sqrt{2}$.
- `rectangleZeroScatteringMeanPath`, `rectangleZeroScatteringMeanPath_eq_scattering_of_le`,
  `rectangleZeroScatteringMeanPath_of_sqrt_two_le`, `continuousAt_rectangleZeroScatteringMeanPath`,
  `rectangleZeroScatteringMeanPath_diag`: 2D rectangle of sides $a, b > 0$.

## Source correspondence
- `arXiv:2107.05308v1` (Phys. Rev. A 103, L031502, 2021), Sec. S.VIII (`App2D`, Eqs. (33)–(47)).

## Formalization Notes
- In Sec. S.VIII, Eq. (40) states $\langle L_{\mathrm{circle}} \rangle = a s / 2$, omitting a
  factor of $\pi$ from Cauchy's 2D mean chord formula $\langle L \rangle = (\pi A / P) s
  = \pi a s / 2$. At $s = 1$, $a s / 2 = a / 2 < \pi a / 2 = \langle L^0_{\mathrm{circle}}
  \rangle$, contradicting the inequality $\langle L^0_{\mathrm{circle}} \rangle \le
  \langle L_{\mathrm{circle}} \rangle$ stated immediately above Eq. (40). See
  `circleScatteringMeanPath_eq` and `circle_eq40_counterexample`.
-/

namespace Papers.arxiv_2107_05308

open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

public section

/-! ### 1. Infinite 2D Strip (Eqs. (35)–(37)) -/

/-- Geometric chord length $L_{\mathrm{strip}}(\theta_2) = a / \cos\theta_2$ across an infinite 2D
strip of width $a > 0$ at internal angle $\theta_2$. -/
noncomputable def stripPathLength (a θ₂ : ℝ) : ℝ := a / Real.cos θ₂

theorem stripPathLength_def : stripPathLength = fun a θ₂ ↦ a / Real.cos θ₂ := by rfl

@[simp]
theorem stripPathLength_apply (a θ₂ : ℝ) : stripPathLength a θ₂ = a / Real.cos θ₂ := by rfl

/-- Zero-scattering mean path length $\langle L^0_{\mathrm{strip}} \rangle$ in an infinite 2D
strip of width $a$ and relative refractive index $s$. -/
noncomputable def stripZeroScatteringMeanPath (a s : ℝ) : ℝ :=
  internalAngleAvg2D s (stripPathLength a)

theorem stripZeroScatteringMeanPath_def :
    stripZeroScatteringMeanPath = fun a s ↦ internalAngleAvg2D s (stripPathLength a) := by rfl

@[simp]
theorem stripZeroScatteringMeanPath_apply (a s : ℝ) :
    stripZeroScatteringMeanPath a s = internalAngleAvg2D s (stripPathLength a) := by rfl

/-- Trapping probability $P_T = 1 - 2\theta_c / \pi$ in an infinite 2D strip of relative
refractive index $s$. -/
noncomputable def trappingProbStrip (s : ℝ) : ℝ := 1 - 2 * criticalAngle s / Real.pi

theorem trappingProbStrip_def :
    trappingProbStrip = fun s ↦ 1 - 2 * criticalAngle s / Real.pi := by rfl

@[simp]
theorem trappingProbStrip_apply (s : ℝ) :
    trappingProbStrip s = 1 - 2 * criticalAngle s / Real.pi := by rfl

/-- Exact zero-scattering mean path length in an infinite 2D strip (Eq. (36)):
$\langle L^0_{\mathrm{strip}} \rangle = a s \theta_c$ for $s \ge 1$. -/
theorem stripZeroScatteringMeanPath_eq (a : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    stripZeroScatteringMeanPath a s = a * s * criticalAngle s := by
  rw [stripZeroScatteringMeanPath_apply, internalAngleAvg2D_apply]
  have hle : -criticalAngle s ≤ criticalAngle s := by linarith [criticalAngle_nonneg hs]
  have hae : ∀ᵐ θ ∂volume, θ ∈ uIoc (-criticalAngle s) (criticalAngle s) →
      stripPathLength a θ * Real.cos θ = a := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (criticalAngle s))] with θ hθ_ne hmem
    rw [uIoc_of_le hle] at hmem
    have hlow : -(Real.pi / 2) < θ := by linarith [hmem.1, criticalAngle_le_pi_div_two hs]
    have hhigh : θ < Real.pi / 2 :=
      (lt_of_le_of_ne hmem.2 hθ_ne).trans_le (criticalAngle_le_pi_div_two hs)
    rw [stripPathLength_apply]
    exact div_mul_cancel₀ a (Real.cos_pos_of_mem_Ioo ⟨hlow, hhigh⟩).ne'
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Relation between the zero-scattering mean path length and the trapping probability in an
infinite 2D strip: $\langle L^0_{\mathrm{strip}} \rangle = (1 - P_T)(a s \pi / 2)$. -/
theorem stripZeroScatteringMeanPath_eq_trapping (a : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    stripZeroScatteringMeanPath a s = (1 - trappingProbStrip s) * (a * s * (Real.pi / 2)) := by
  rw [stripZeroScatteringMeanPath_eq a hs, trappingProbStrip_apply]
  field_simp [Real.pi_ne_zero]
  ring

/-- Combined Eq. (36) and trapping-probability identity for the infinite 2D strip. -/
theorem stripZeroScatteringMeanPath_formulas (a : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    stripZeroScatteringMeanPath a s = a * s * criticalAngle s ∧
      stripZeroScatteringMeanPath a s = (1 - trappingProbStrip s) * (a * s * (Real.pi / 2)) :=
  ⟨stripZeroScatteringMeanPath_eq a hs, stripZeroScatteringMeanPath_eq_trapping a hs⟩

/-- For $s > 1$ and $a > 0$, the zero-scattering mean path length in an infinite 2D strip is
strictly smaller than the scattering mean path length $a s \pi / 2$ (Eq. (37)). -/
theorem stripZeroScatteringMeanPath_lt_scattering {a s : ℝ} (ha : 0 < a) (hs : 1 < s) :
    stripZeroScatteringMeanPath a s < a * s * (Real.pi / 2) := by
  rw [stripZeroScatteringMeanPath_eq a hs.le]
  exact mul_lt_mul_of_pos_left (criticalAngle_lt_pi_div_two hs) (by positivity)

/-! ### 2. 2D Circle (Eqs. (38)–(40)) -/

/-- Geometric chord length $L_{\mathrm{circle}}(\theta_2) = 2 a \cos\theta_2$ across a 2D disk of
radius $a > 0$ at internal angle $\theta_2$. -/
noncomputable def circlePathLength (a θ₂ : ℝ) : ℝ := 2 * a * Real.cos θ₂

theorem circlePathLength_def : circlePathLength = fun a θ₂ ↦ 2 * a * Real.cos θ₂ := by rfl

@[simp]
theorem circlePathLength_apply (a θ₂ : ℝ) : circlePathLength a θ₂ = 2 * a * Real.cos θ₂ := by rfl

/-- Zero-scattering mean path length $\langle L^0_{\mathrm{circle}} \rangle$ in a 2D disk of
radius $a$ and relative refractive index $s$. -/
noncomputable def circleZeroScatteringMeanPath (a s : ℝ) : ℝ :=
  internalAngleAvg2D s (circlePathLength a)

theorem circleZeroScatteringMeanPath_def :
    circleZeroScatteringMeanPath = fun a s ↦ internalAngleAvg2D s (circlePathLength a) := by rfl

@[simp]
theorem circleZeroScatteringMeanPath_apply (a s : ℝ) :
    circleZeroScatteringMeanPath a s = internalAngleAvg2D s (circlePathLength a) := by rfl

/-- Exact zero-scattering mean path length in a 2D circle of radius $a$ (Eq. (39)):
$\langle L^0_{\mathrm{circle}} \rangle = a (s \theta_c + \cos\theta_c)$ for $s \ge 1$. -/
theorem circleZeroScatteringMeanPath_eq (a : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    circleZeroScatteringMeanPath a s =
      a * (s * criticalAngle s + Real.cos (criticalAngle s)) := by
  rw [circleZeroScatteringMeanPath_apply, internalAngleAvg2D_apply]
  have hderiv : ∀ x ∈ uIcc (-criticalAngle s) (criticalAngle s),
      HasDerivAt (fun θ ↦ a * (θ + Real.sin θ * Real.cos θ))
        (circlePathLength a x * Real.cos x) x := by
    intro x _
    have h1 := (((hasDerivAt_id x).add
      ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x))).const_mul a)
    refine h1.congr_deriv ?_
    rw [circlePathLength_apply]
    linear_combination -a * Real.sin_sq_add_cos_sq x
  have hint : IntervalIntegrable (fun θ ↦ circlePathLength a θ * Real.cos θ) volume
      (-criticalAngle s) (criticalAngle s) :=
    Continuous.intervalIntegrable (by simp only [circlePathLength_apply]; fun_prop) _ _
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, Real.sin_neg, Real.cos_neg]
  have hscrit : s * Real.sin (criticalAngle s) = 1 := by
    rw [sin_criticalAngle hs]; exact mul_one_div_cancel (by positivity)
  calc
    (s / 2) * (a * (criticalAngle s + Real.sin (criticalAngle s) * Real.cos (criticalAngle s)) -
        a * (-criticalAngle s + -Real.sin (criticalAngle s) * Real.cos (criticalAngle s)))
      = a * (s * criticalAngle s +
          (s * Real.sin (criticalAngle s)) * Real.cos (criticalAngle s)) := by ring
    _ = a * (s * criticalAngle s + Real.cos (criticalAngle s)) := by rw [hscrit, one_mul]

/-- Exact scattering mean path length in a 2D circle of radius $a > 0$:
$\langle L_{\mathrm{circle}} \rangle = (\pi A / P) s = \pi a s / 2$ (repairing Eq. (40)). -/
theorem circleScatteringMeanPath_eq {a : ℝ} (ha : 0 < a) (s : ℝ) :
    scatteringMeanPath2D (Real.pi * a ^ 2) (2 * Real.pi * a) s = Real.pi * a * s / 2 := by
  rw [scatteringMeanPath2D_apply, meanChordLength2D_apply]
  field_simp [ha.ne', Real.pi_ne_zero]

/-- For $s > 1$ and $a > 0$, the zero-scattering mean path length in a 2D circle is strictly
smaller than the scattering mean path length $\pi a s / 2$. -/
theorem circleZeroScatteringMeanPath_lt_scattering {a s : ℝ} (ha : 0 < a) (hs : 1 < s) :
    circleZeroScatteringMeanPath a s < Real.pi * a * s / 2 := by
  rw [circleZeroScatteringMeanPath_eq a hs.le]
  set φ := Real.pi / 2 - criticalAngle s
  have hφ_pos : 0 < φ := sub_pos.mpr (criticalAngle_lt_pi_div_two hs)
  have hφ_lt : φ < Real.pi / 2 := sub_lt_self _ (criticalAngle_pos hs.le)
  have hsin_lt : Real.sin φ < φ := Real.sin_lt hφ_pos
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ_lt⟩
  have hcos_le : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hsin_pos : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith [Real.pi_pos])
  have hprod : Real.sin φ * Real.cos φ < φ := by nlinarith
  have hscos : s * Real.cos φ = 1 := by
    rw [Real.cos_pi_div_two_sub, sin_criticalAngle hs.le]
    exact mul_one_div_cancel (by positivity)
  have hcos_bound : Real.cos (criticalAngle s) < s * (Real.pi / 2 - criticalAngle s) := by
    calc
      Real.cos (criticalAngle s) = (s * Real.cos φ) * Real.sin φ := by
        rw [hscos, one_mul, Real.sin_pi_div_two_sub]
      _ = s * (Real.sin φ * Real.cos φ) := by ring
      _ < s * φ := mul_lt_mul_of_pos_left hprod (by positivity)
  have hinner : s * criticalAngle s + Real.cos (criticalAngle s) < s * (Real.pi / 2) := by
    linarith
  calc
    a * (s * criticalAngle s + Real.cos (criticalAngle s))
      < a * (s * (Real.pi / 2)) := mul_lt_mul_of_pos_left hinner ha
    _ = Real.pi * a * s / 2 := by ring

/-- Counterexample showing that Eq. (40) of Sec. S.VIII ($a s / 2$, omitting $\pi$) evaluates to
$a / 2 < \pi a / 2 = \langle L^0_{\mathrm{circle}} \rangle$ at $s = 1$ for every $a > 0$. -/
theorem circle_eq40_counterexample {a : ℝ} (ha : 0 < a) :
    circleZeroScatteringMeanPath a 1 = a * Real.pi / 2 ∧
      a * (1 : ℝ) / 2 < circleZeroScatteringMeanPath a 1 := by
  have heq : circleZeroScatteringMeanPath a 1 = a * Real.pi / 2 := by
    rw [circleZeroScatteringMeanPath_eq a le_rfl, criticalAngle_one, Real.cos_pi_div_two]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  nlinarith [Real.pi_gt_three]

/-! ### 3. 2D Square (Eqs. (41)–(45)) -/

/-- Piecewise ray path length $L_{\mathrm{square}}(z, \theta_2)$ in a square of side $a > 0$ for
an entry point at distance $z \in [0, a]$ from the top corner and internal angle
$\theta_2 \in [0, \theta_c(s)]$ (Eq. (43)). -/
noncomputable def squareRayPathLength (a s z θ₂ : ℝ) : ℝ :=
  if θ₂ ≤ max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a)) then
    a / Real.cos θ₂
  else
    z / Real.sin θ₂

theorem squareRayPathLength_def :
    squareRayPathLength = fun a s z θ₂ ↦
      if θ₂ ≤ max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a)) then
        a / Real.cos θ₂
      else
        z / Real.sin θ₂ := by rfl

@[simp]
theorem squareRayPathLength_apply (a s z θ₂ : ℝ) :
    squareRayPathLength a s z θ₂ =
      if θ₂ ≤ max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a)) then
        a / Real.cos θ₂
      else
        z / Real.sin θ₂ := by rfl

/-- Double integral for the zero-scattering mean path length in a square of side $a > 0$ when
$1 \le s \le \sqrt{2}$ (Eqs. (44)–(45)). -/
noncomputable def squareIntegralLeSqrtTwo (a s : ℝ) : ℝ :=
  (s / a) * ∫ z in (0 : ℝ)..a,
    ((∫ _θ₂ in (0 : ℝ)..(max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a))), a) +
     (∫ θ₂ in (max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a)))..(criticalAngle s),
        z * Real.cos θ₂ / Real.sin θ₂))

theorem squareIntegralLeSqrtTwo_def :
    squareIntegralLeSqrtTwo = fun a s ↦
      (s / a) * ∫ z in (0 : ℝ)..a,
        ((∫ _θ₂ in (0 : ℝ)..(max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a))), a) +
         (∫ θ₂ in (max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a)))..(criticalAngle s),
            z * Real.cos θ₂ / Real.sin θ₂)) := by rfl

@[simp]
theorem squareIntegralLeSqrtTwo_apply (a s : ℝ) :
    squareIntegralLeSqrtTwo a s =
      (s / a) * ∫ z in (0 : ℝ)..a,
        ((∫ _θ₂ in (0 : ℝ)..(max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a))), a) +
         (∫ θ₂ in (max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a)))..(criticalAngle s),
            z * Real.cos θ₂ / Real.sin θ₂)) := by rfl

/-- Angular integral for the zero-scattering mean path length in a square of side $a > 0$ when
$s \ge \sqrt{2}$ (Eq. (42)). -/
noncomputable def squareIntegralGeSqrtTwo (a s : ℝ) : ℝ :=
  s * ∫ θ₂ in (0 : ℝ)..(criticalAngle s), (a / Real.cos θ₂) * Real.cos θ₂

theorem squareIntegralGeSqrtTwo_def :
    squareIntegralGeSqrtTwo = fun a s ↦
      s * ∫ θ₂ in (0 : ℝ)..(criticalAngle s), (a / Real.cos θ₂) * Real.cos θ₂ := by rfl

@[simp]
theorem squareIntegralGeSqrtTwo_apply (a s : ℝ) :
    squareIntegralGeSqrtTwo a s =
      s * ∫ θ₂ in (0 : ℝ)..(criticalAngle s), (a / Real.cos θ₂) * Real.cos θ₂ := by rfl

/-- Zero-scattering mean path length $\langle L^0_{\mathrm{square}} \rangle$ in a square of side
$a > 0$ and relative refractive index $s$. -/
noncomputable def squareZeroScatteringMeanPath (a s : ℝ) : ℝ :=
  if s ≤ Real.sqrt 2 then squareIntegralLeSqrtTwo a s else squareIntegralGeSqrtTwo a s

theorem squareZeroScatteringMeanPath_def :
    squareZeroScatteringMeanPath = fun a s ↦
      if s ≤ Real.sqrt 2 then squareIntegralLeSqrtTwo a s else squareIntegralGeSqrtTwo a s := by
  rfl

@[simp]
theorem squareZeroScatteringMeanPath_apply (a s : ℝ) :
    squareZeroScatteringMeanPath a s =
      if s ≤ Real.sqrt 2 then squareIntegralLeSqrtTwo a s else squareIntegralGeSqrtTwo a s := by
  rfl

private lemma integral_cos_div_sin {α β : ℝ} (hα : 0 < α) (hab : α ≤ β) (hβ : β < Real.pi) :
    ∫ θ in α..β, Real.cos θ / Real.sin θ = Real.log (Real.sin β) - Real.log (Real.sin α) := by
  have hsin_pos : ∀ x ∈ uIcc α β, 0 < Real.sin x := fun x hx ↦ by
    rw [uIcc_of_le hab] at hx
    exact Real.sin_pos_of_pos_of_lt_pi (hα.trans_le hx.1) (hx.2.trans_lt hβ)
  have hderiv : ∀ x ∈ uIcc α β,
      HasDerivAt (fun t ↦ Real.log (Real.sin t)) (Real.cos x / Real.sin x) x := fun x hx ↦
    ((Real.hasDerivAt_log (hsin_pos x hx).ne').comp x (Real.hasDerivAt_sin x)).congr_deriv
      (div_eq_inv_mul (Real.cos x) (Real.sin x)).symm
  have hcont : ContinuousOn (fun θ ↦ Real.cos θ / Real.sin θ) (uIcc α β) :=
    Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn
      fun x hx ↦ (hsin_pos x hx).ne'
  exact integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

private lemma log_sin_arctan_div {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    Real.log (Real.sin (Real.arctan (z / a))) =
      Real.log z - (1 / 2) * Real.log (a ^ 2 + z ^ 2) := by
  have hsin : Real.sin (Real.arctan (z / a)) = z / Real.sqrt (a ^ 2 + z ^ 2) := by
    rw [Real.sin_arctan]
    have h1 : 1 + (z / a) ^ 2 = (a ^ 2 + z ^ 2) / a ^ 2 := by field_simp [ha.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le, div_div_div_cancel_right₀ ha.ne']
  rw [hsin, Real.log_div hz.ne' (Real.sqrt_ne_zero'.mpr (by positivity)),
    Real.log_sqrt (by positivity)]
  ring

/-- Derivation of Eq. (44) from Eq. (43): for $a > 0$, $1 \le s \le \sqrt{2}$, and $z \in (0, a]$,
integrating $L_{\mathrm{square}}(z, \theta_2) \cos\theta_2$ over $[0, \theta_c(s)]$ splits into
the two sub-integrals of `squareIntegralLeSqrtTwo`. -/
theorem squareRayPathLength_integral_eq {a s z : ℝ} (ha : 0 < a) (hs1 : 1 ≤ s)
    (hs2 : s ≤ Real.sqrt 2) (hz0 : 0 < z) (hza : z ≤ a) :
    ∫ θ₂ in (0 : ℝ)..(criticalAngle s), squareRayPathLength a s z θ₂ * Real.cos θ₂ =
      (∫ _θ₂ in (0 : ℝ)..(max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a))), a) +
      (∫ θ₂ in (max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a)))..(criticalAngle s),
        z * Real.cos θ₂ / Real.sin θ₂) := by
  set m := max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a))
  have harc_pos : 0 < Real.arctan (z / a) := Real.arctan_pos.mpr (div_pos hz0 ha)
  have harc_le : Real.arctan (z / a) ≤ Real.pi / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_mono ((div_le_one ha).mpr hza)
  have hθc_ge : Real.pi / 4 ≤ criticalAngle s := pi_div_four_le_criticalAngle hs1 hs2
  have hθc_le : criticalAngle s ≤ Real.pi / 2 := criticalAngle_le_pi_div_two hs1
  have hm_pos : 0 < m := harc_pos.trans_le (le_max_right _ _)
  have hm_le_θc : m ≤ criticalAngle s :=
    max_le (by linarith) (harc_le.trans hθc_ge)
  have heq1 : ∀ᵐ θ₂ ∂volume, θ₂ ∈ uIoc 0 m →
      squareRayPathLength a s z θ₂ * Real.cos θ₂ = a := by
    filter_upwards with θ₂ hmem
    rw [uIoc_of_le hm_pos.le] at hmem
    have hlt_pi2 : θ₂ < Real.pi / 2 := by
      rcases eq_or_lt_of_le hθc_le with h_eq | h_lt
      · have hm_eq : m = Real.arctan (z / a) := by
          simp only [m, h_eq, sub_self]
          exact max_eq_right harc_pos.le
        exact (hmem.2.trans_eq hm_eq).trans_lt (harc_le.trans_lt (by linarith [Real.pi_pos]))
      · exact (hmem.2.trans hm_le_θc).trans_lt h_lt
    have hcos : 0 < Real.cos θ₂ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, Real.pi_pos], hlt_pi2⟩
    rw [squareRayPathLength_apply, ite_eq_left_iff.mpr fun h ↦ (h hmem.2).elim]
    exact div_mul_cancel₀ a hcos.ne'
  have heq2 : ∀ᵐ θ₂ ∂volume, θ₂ ∈ uIoc m (criticalAngle s) →
      squareRayPathLength a s z θ₂ * Real.cos θ₂ = z * Real.cos θ₂ / Real.sin θ₂ := by
    filter_upwards with θ₂ hmem
    rw [uIoc_of_le hm_le_θc] at hmem
    rw [squareRayPathLength_apply, ite_eq_right_iff.mpr fun hle ↦ (not_lt_of_ge hle hmem.1).elim,
      div_mul_eq_mul_div]
  have hint1 : IntervalIntegrable (fun θ₂ ↦ squareRayPathLength a s z θ₂ * Real.cos θ₂)
      volume 0 m :=
    (intervalIntegrable_const (c := a)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (heq1.mono fun x hx hm' ↦ (hx hm').symm))
  have hcont2 : ContinuousOn (fun θ₂ ↦ z * Real.cos θ₂ / Real.sin θ₂)
      (uIcc m (criticalAngle s)) := by
    refine (continuous_const.mul Real.continuous_cos).continuousOn.div
      Real.continuous_sin.continuousOn fun x hx ↦ ?_
    rw [uIcc_of_le hm_le_θc] at hx
    exact (Real.sin_pos_of_pos_of_lt_pi (hm_pos.trans_le hx.1)
      (hx.2.trans_lt (hθc_le.trans_lt (by linarith [Real.pi_pos])))).ne'
  have hint2 : IntervalIntegrable (fun θ₂ ↦ squareRayPathLength a s z θ₂ * Real.cos θ₂)
      volume m (criticalAngle s) :=
    hcont2.intervalIntegrable.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (heq2.mono fun x hx hm' ↦ (hx hm').symm))
  rw [← integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_congr_ae heq1, intervalIntegral.integral_congr_ae heq2]

/-- Equivalence of `squareIntegralLeSqrtTwo` with the perimeter-and-angle integral of
`squareRayPathLength` (Eqs. (43)–(44)). -/
theorem squareIntegralLeSqrtTwo_eq_rayIntegral {a s : ℝ} (ha : 0 < a) (hs1 : 1 ≤ s)
    (hs2 : s ≤ Real.sqrt 2) :
    squareIntegralLeSqrtTwo a s =
      (s / a) * ∫ z in (0 : ℝ)..a,
        ∫ θ₂ in (0 : ℝ)..(criticalAngle s), squareRayPathLength a s z θ₂ * Real.cos θ₂ := by
  rw [squareIntegralLeSqrtTwo_apply]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with z hz
  rw [uIoc_of_le ha.le] at hz
  exact (squareRayPathLength_integral_eq ha hs1 hs2 hz.1 hz.2).symm

private noncomputable def squareUpperIntegrand (a s z : ℝ) : ℝ :=
  a * Real.arctan (z / a) + z * Real.log (Real.sin (criticalAngle s)) -
    z * Real.log z + (1 / 2) * z * Real.log (a ^ 2 + z ^ 2)

private noncomputable def squareUpperPrimitive (a s z : ℝ) : ℝ :=
  a * z * Real.arctan (z / a) + (1 / 2) * z ^ 2 * Real.log (Real.sin (criticalAngle s)) -
    (1 / 2) * z ^ 2 * Real.log z + (1 / 4) * (z ^ 2 - a ^ 2) * Real.log (a ^ 2 + z ^ 2)

private lemma hasDerivAt_squareUpperPrimitive {a z : ℝ} (ha : 0 < a) (hz : 0 < z) (s : ℝ) :
    HasDerivAt (squareUpperPrimitive a s) (squareUpperIntegrand a s z) z := by
  have hden : 0 < a ^ 2 + z ^ 2 := by positivity
  have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have h1 : HasDerivAt (fun t ↦ a * t * Real.arctan (t / a))
      (a * Real.arctan (z / a) + a * z * (1 / (1 + (z / a) ^ 2) * (1 / a))) z := by
    have hmul : HasDerivAt (fun t ↦ a * t) a z := by simpa using (hasDerivAt_id z).const_mul a
    have harc : HasDerivAt (fun t ↦ Real.arctan (t / a))
        (1 / (1 + (z / a) ^ 2) * (1 / a)) z := by
      have hc := HasDerivAt.comp z (Real.hasDerivAt_arctan (z / a))
        ((hasDerivAt_id z).div_const a)
      exact hc
    exact hmul.mul harc
  have h2 : HasDerivAt (fun t ↦ (1 / 2) * t ^ 2 * Real.log (Real.sin (criticalAngle s)))
      (z * Real.log (Real.sin (criticalAngle s))) z :=
    ((hp2.const_mul (1 / 2)).mul_const (Real.log (Real.sin (criticalAngle s)))).congr_deriv
      (by ring)
  have h3 : HasDerivAt (fun t ↦ (1 / 2) * t ^ 2 * Real.log t)
      (z * Real.log z + (1 / 2) * z ^ 2 * z⁻¹) z :=
    ((hp2.const_mul (1 / 2)).congr_deriv (by ring)).mul (Real.hasDerivAt_log hz.ne')
  have h4 : HasDerivAt (fun t ↦ (1 / 4) * (t ^ 2 - a ^ 2) * Real.log (a ^ 2 + t ^ 2))
      ((1 / 2) * z * Real.log (a ^ 2 + z ^ 2) +
        (1 / 4) * (z ^ 2 - a ^ 2) * ((a ^ 2 + z ^ 2)⁻¹ * (2 * z))) z := by
    have hpoly : HasDerivAt (fun t : ℝ ↦ (1 / 4) * (t ^ 2 - a ^ 2)) ((1 / 2) * z) z :=
      ((hp2.sub_const (a ^ 2)).const_mul (1 / 4)).congr_deriv (by ring)
    have harg : HasDerivAt (fun t : ℝ ↦ a ^ 2 + t ^ 2) (2 * z) z := by
      simpa using hp2.const_add (a ^ 2)
    have hlog : HasDerivAt (fun t ↦ Real.log (a ^ 2 + t ^ 2))
        ((a ^ 2 + z ^ 2)⁻¹ * (2 * z)) z := by
      have hc := HasDerivAt.comp z (Real.hasDerivAt_log hden.ne') harg
      exact hc
    exact hpoly.mul hlog
  refine (((h1.add h2).sub h3).add h4).congr_deriv ?_
  unfold squareUpperIntegrand
  have h1z : 1 + (z / a) ^ 2 ≠ 0 := by positivity
  field_simp [ha.ne', hz.ne', hden.ne', h1z]
  ring

private lemma continuous_squareUpperPrimitive {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Continuous (squareUpperPrimitive a s) := by
  have hmul_log : Continuous (fun t : ℝ ↦ (1 / 2) * t ^ 2 * Real.log t) := by
    have heq : (fun t : ℝ ↦ (1 / 2) * t ^ 2 * Real.log t) =
        fun t : ℝ ↦ ((1 / 2) * t) * (t * Real.log t) := by ext t; ring
    rw [heq]
    exact (by fun_prop : Continuous fun t : ℝ ↦ (1 / 2) * t).mul Real.continuous_mul_log
  have hlog_quad : Continuous (fun t : ℝ ↦ Real.log (a ^ 2 + t ^ 2)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ a ^ 2 + t ^ 2).log fun t ↦ by positivity
  have hc1 : Continuous (fun t : ℝ ↦ a * t * Real.arctan (t / a) +
      (1 / 2) * t ^ 2 * Real.log (Real.sin (criticalAngle s))) := by fun_prop
  have hc2 : Continuous (fun t : ℝ ↦ (1 / 4) * (t ^ 2 - a ^ 2)) := by fun_prop
  unfold squareUpperPrimitive
  exact (hc1.sub hmul_log).add (hc2.mul hlog_quad)

private lemma continuous_squareUpperIntegrand {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Continuous (squareUpperIntegrand a s) := by
  have hlog_quad : Continuous (fun t : ℝ ↦ Real.log (a ^ 2 + t ^ 2)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ a ^ 2 + t ^ 2).log fun t ↦ by positivity
  have hc1 : Continuous (fun t : ℝ ↦ a * Real.arctan (t / a) +
      t * Real.log (Real.sin (criticalAngle s))) := by fun_prop
  have hc2 : Continuous (fun t : ℝ ↦ (1 / 2) * t) := by fun_prop
  unfold squareUpperIntegrand
  exact (hc1.sub Real.continuous_mul_log).add (hc2.mul hlog_quad)

private lemma criticalAngle_gt_pi_div_four {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < Real.sqrt 2) :
    Real.pi / 4 < criticalAngle s := by
  have h1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hpos_inv : 0 < 1 / Real.sqrt 2 := by positivity
  rw [← criticalAngle_sqrt_two, criticalAngle_of_one_le h1, criticalAngle_of_one_le hs1]
  refine Real.arcsin_lt_arcsin (by linarith)
    (one_div_lt_one_div_of_lt (by positivity) hs2) ?_
  rw [one_div]
  exact inv_le_one_of_one_le₀ hs1

private lemma square_split_point_bounds {a s : ℝ} (ha : 0 < a) (hs1 : 1 ≤ s)
    (hs2 : s < Real.sqrt 2) :
    0 ≤ a * (Real.tan (criticalAngle s))⁻¹ ∧ a * (Real.tan (criticalAngle s))⁻¹ < a := by
  rw [cot_criticalAngle hs1]
  have hs_pos : 0 < s := by positivity
  have hs_sq2 : s ^ 2 < 2 := by
    have hlt : s ^ 2 < (Real.sqrt 2) ^ 2 := pow_lt_pow_left₀ hs2 hs_pos.le (by norm_num)
    rwa [Real.sq_sqrt (by norm_num)] at hlt
  have hsqrt_lt : Real.sqrt (s ^ 2 - 1) < 1 := by
    have hlt : Real.sqrt (s ^ 2 - 1) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
    rwa [Real.sqrt_one] at hlt
  exact ⟨mul_nonneg ha.le (Real.sqrt_nonneg _), mul_lt_of_lt_one_right ha hsqrt_lt⟩

private lemma arctan_split_point {a s : ℝ} (ha : 0 < a) (hs1 : 1 < s) (hs2 : s < Real.sqrt 2) :
    Real.arctan ((a * (Real.tan (criticalAngle s))⁻¹) / a) = Real.pi / 2 - criticalAngle s := by
  have hθc_gt : Real.pi / 4 < criticalAngle s := criticalAngle_gt_pi_div_four hs1.le hs2
  have hθc_lt : criticalAngle s < Real.pi / 2 := criticalAngle_lt_pi_div_two hs1
  have htan : (Real.tan (criticalAngle s))⁻¹ = Real.tan (Real.pi / 2 - criticalAngle s) := by
    rw [Real.tan_pi_div_two_sub, inv_eq_one_div]
  rw [mul_div_cancel_left₀ _ ha.ne', htan]
  exact Real.arctan_tan (by linarith) (by linarith)

private lemma square_inner_of_lt_split {a s z : ℝ} (ha : 0 < a) (hs1 : 1 < s)
    (hs2 : s < Real.sqrt 2) (hzz : z < a * (Real.tan (criticalAngle s))⁻¹) :
    ((∫ _θ₂ in (0 : ℝ)..(max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a))), a) +
     (∫ θ₂ in (max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a)))..(criticalAngle s),
        z * Real.cos θ₂ / Real.sin θ₂)) =
      a * (Real.pi / 2 - criticalAngle s) + z * Real.log (Real.tan (criticalAngle s)) := by
  have hθc_gt : Real.pi / 4 < criticalAngle s := criticalAngle_gt_pi_div_four hs1.le hs2
  have hθc_lt : criticalAngle s < Real.pi / 2 := criticalAngle_lt_pi_div_two hs1
  have harc_lt : Real.arctan (z / a) < Real.pi / 2 - criticalAngle s := by
    rw [← arctan_split_point ha hs1 hs2]
    exact Real.arctan_lt_arctan_iff.mpr (div_lt_div_of_pos_right hzz ha)
  have hmax : max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a)) =
      Real.pi / 2 - criticalAngle s := max_eq_left harc_lt.le
  have hrew : (fun θ₂ ↦ z * Real.cos θ₂ / Real.sin θ₂) =
      fun θ₂ ↦ z * (Real.cos θ₂ / Real.sin θ₂) := by ext θ₂; ring
  rw [hmax, intervalIntegral.integral_const, smul_eq_mul, sub_zero, hrew,
    intervalIntegral.integral_const_mul,
    integral_cos_div_sin (by linarith) (by linarith) (by linarith [Real.pi_pos]),
    Real.sin_pi_div_two_sub]
  have hsin_pos : 0 < Real.sin (criticalAngle s) := by rw [sin_criticalAngle hs1.le]; positivity
  rw [← Real.log_div hsin_pos.ne' (cos_criticalAngle_pos hs1).ne', ← Real.tan_eq_sin_div_cos]
  ring

private lemma square_inner_of_gt_split {a s z : ℝ} (ha : 0 < a) (hs1 : 1 ≤ s)
    (hs2 : s < Real.sqrt 2) (hzz : a * (Real.tan (criticalAngle s))⁻¹ < z) (hza : z < a) :
    ((∫ _θ₂ in (0 : ℝ)..(max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a))), a) +
     (∫ θ₂ in (max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a)))..(criticalAngle s),
        z * Real.cos θ₂ / Real.sin θ₂)) =
      squareUpperIntegrand a s z := by
  have hz_pos : 0 < z := lt_of_le_of_lt (square_split_point_bounds ha hs1 hs2).1 hzz
  have hθc_gt : Real.pi / 4 < criticalAngle s := criticalAngle_gt_pi_div_four hs1 hs2
  have hθc_le : criticalAngle s ≤ Real.pi / 2 := criticalAngle_le_pi_div_two hs1
  have harc_pos : 0 < Real.arctan (z / a) := Real.arctan_pos.mpr (div_pos hz_pos ha)
  have harc_lt_pi4 : Real.arctan (z / a) < Real.pi / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_lt_arctan_iff.mpr ((div_lt_one ha).mpr hza)
  have hle_arc : Real.pi / 2 - criticalAngle s ≤ Real.arctan (z / a) := by
    rcases eq_or_lt_of_le hs1 with rfl | hs1_gt
    · rw [criticalAngle_one, sub_self]; exact harc_pos.le
    · rw [← arctan_split_point ha hs1_gt hs2]
      exact (Real.arctan_lt_arctan_iff.mpr (div_lt_div_of_pos_right hzz ha)).le
  have hrew : (fun θ₂ ↦ z * Real.cos θ₂ / Real.sin θ₂) =
      fun θ₂ ↦ z * (Real.cos θ₂ / Real.sin θ₂) := by ext θ₂; ring
  rw [max_eq_right hle_arc, intervalIntegral.integral_const, smul_eq_mul, sub_zero, hrew,
    intervalIntegral.integral_const_mul,
    integral_cos_div_sin harc_pos (harc_lt_pi4.trans hθc_gt).le
      (hθc_le.trans_lt (by linarith [Real.pi_pos])),
    log_sin_arctan_div ha hz_pos]
  unfold squareUpperIntegrand
  ring

private lemma square_split_algebra {a s : ℝ} (ha : 0 < a) (hs1 : 1 ≤ s)
    (hs2 : s < Real.sqrt 2) :
    let θc := criticalAngle s
    let z₀ := a * (Real.tan θc)⁻¹
    (a * (Real.pi / 2 - θc) * z₀ + (1 / 2) * z₀ ^ 2 * Real.log (Real.tan θc)) +
      (squareUpperPrimitive a s a - squareUpperPrimitive a s z₀) = (Real.pi / 4) * a ^ 2 := by
  intro θc z₀
  unfold squareUpperPrimitive
  have harc_one : Real.arctan (a / a) = Real.pi / 4 := by rw [div_self ha.ne', Real.arctan_one]
  rcases eq_or_lt_of_le hs1 with rfl | hs1_gt
  · have hθc : θc = Real.pi / 2 := criticalAngle_one
    have hz₀ : z₀ = 0 := by simp [z₀, hθc]
    have hlog_sq : Real.log (a ^ 2 + 0 ^ 2) = 2 * Real.log a := by
      have ha2 : a ^ 2 + (0 : ℝ) ^ 2 = a * a := by ring
      rw [ha2, Real.log_mul ha.ne' ha.ne']; ring
    rw [hθc, hz₀, harc_one, criticalAngle_one, Real.sin_pi_div_two, Real.log_one, hlog_sq]
    ring
  · have hsin_pos : 0 < Real.sin θc := by dsimp only [θc]; rw [sin_criticalAngle hs1]; positivity
    have hcos_pos : 0 < Real.cos θc := cos_criticalAngle_pos hs1_gt
    have htan_pos : 0 < Real.tan θc := by
      rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
    have hz₀_pos : 0 < z₀ := mul_pos ha (inv_pos.mpr htan_pos)
    have harc_z₀ : Real.arctan (z₀ / a) = Real.pi / 2 - θc := arctan_split_point ha hs1_gt hs2
    have hlog_tan : Real.log (Real.tan θc) = Real.log a - Real.log z₀ := by
      have hdiv : a / z₀ = Real.tan θc := by dsimp only [z₀]; field_simp [ha.ne', htan_pos.ne']
      rw [← hdiv, Real.log_div ha.ne' hz₀_pos.ne']
    have hquad : a ^ 2 + z₀ ^ 2 = (a / Real.sin θc) ^ 2 := by
      have hsc : Real.sin θc ^ 2 + Real.cos θc ^ 2 = 1 := Real.sin_sq_add_cos_sq θc
      have hne1 : Real.sin θc ^ 2 ≠ 0 := pow_ne_zero 2 hsin_pos.ne'
      dsimp only [z₀]
      rw [Real.tan_eq_sin_div_cos, inv_div, mul_pow, div_pow, div_pow, eq_div_iff hne1]
      calc
        (a ^ 2 + a ^ 2 * (Real.cos θc ^ 2 / Real.sin θc ^ 2)) * Real.sin θc ^ 2
          = a ^ 2 * Real.sin θc ^ 2 +
              a ^ 2 * (Real.cos θc ^ 2 / Real.sin θc ^ 2 * Real.sin θc ^ 2) := by ring
        _ = a ^ 2 * Real.sin θc ^ 2 + a ^ 2 * Real.cos θc ^ 2 := by rw [div_mul_cancel₀ _ hne1]
        _ = a ^ 2 * (Real.sin θc ^ 2 + Real.cos θc ^ 2) := by ring
        _ = a ^ 2 := by rw [hsc, mul_one]
    have hlog_quad : Real.log (a ^ 2 + z₀ ^ 2) = 2 * (Real.log a - Real.log (Real.sin θc)) := by
      rw [hquad, sq, Real.log_mul (div_ne_zero ha.ne' hsin_pos.ne')
        (div_ne_zero ha.ne' hsin_pos.ne'), Real.log_div ha.ne' hsin_pos.ne']
      ring
    have hθc_def : criticalAngle s = θc := rfl
    rw [harc_one, harc_z₀, hlog_tan, hlog_quad, hθc_def]
    ring

/-- Exact evaluation of the piecewise ray integral for a square of side $a > 0$ when
$1 \le s \le \sqrt{2}$ (Eqs. (41), (44)–(45)):
$\langle L^0_{\mathrm{square}}(s \le \sqrt{2}) \rangle = (\pi / 4) a s$. -/
theorem squareIntegralLeSqrtTwo_eq {a s : ℝ} (ha : 0 < a) (hs1 : 1 ≤ s) (hs2 : s ≤ Real.sqrt 2) :
    squareIntegralLeSqrtTwo a s = (Real.pi / 4) * a * s := by
  rw [squareIntegralLeSqrtTwo_apply]
  rcases eq_or_lt_of_le hs2 with rfl | hs2_lt
  · have heq : EqOn
        (fun z ↦
          (∫ _θ₂ in (0 : ℝ)..(max (Real.pi / 2 - criticalAngle (Real.sqrt 2))
            (Real.arctan (z / a))), a) +
          (∫ θ₂ in (max (Real.pi / 2 - criticalAngle (Real.sqrt 2))
            (Real.arctan (z / a)))..(criticalAngle (Real.sqrt 2)),
            z * Real.cos θ₂ / Real.sin θ₂))
        (fun _ ↦ a * (Real.pi / 4)) (uIcc 0 a) := by
      intro z hz
      dsimp only
      rw [uIcc_of_le ha.le] at hz
      have harc_le : Real.arctan (z / a) ≤ Real.pi / 4 := by
        rw [← Real.arctan_one]; exact Real.arctan_mono ((div_le_one ha).mpr hz.2)
      have hmax : max (Real.pi / 2 - criticalAngle (Real.sqrt 2)) (Real.arctan (z / a)) =
          Real.pi / 4 := by
        rw [criticalAngle_sqrt_two]
        have hsub : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
        rw [hsub]; exact max_eq_left harc_le
      rw [hmax, criticalAngle_sqrt_two, intervalIntegral.integral_same, add_zero,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
    field_simp [ha.ne']
  · let f : ℝ → ℝ := fun z ↦
      (∫ _θ₂ in (0 : ℝ)..(max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a))), a) +
      (∫ θ₂ in (max (Real.pi / 2 - criticalAngle s) (Real.arctan (z / a)))..(criticalAngle s),
        z * Real.cos θ₂ / Real.sin θ₂)
    let z₀ := a * (Real.tan (criticalAngle s))⁻¹
    obtain ⟨hz₀_nonneg, hz₀_lt⟩ := square_split_point_bounds ha hs1 hs2_lt
    let g₁ : ℝ → ℝ := fun z ↦
      a * (Real.pi / 2 - criticalAngle s) + z * Real.log (Real.tan (criticalAngle s))
    have hint₁ : IntervalIntegrable g₁ volume 0 z₀ :=
      Continuous.intervalIntegrable (by unfold g₁; fun_prop) _ _
    have hint₂ : IntervalIntegrable (squareUpperIntegrand a s) volume z₀ a :=
      (continuous_squareUpperIntegrand ha s).intervalIntegrable _ _
    have hae₁ : ∀ᵐ z ∂volume, z ∈ uIoc (0 : ℝ) z₀ → f z = g₁ z := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton z₀)] with z hzne hmem
      rw [uIoc_of_le hz₀_nonneg] at hmem
      have hzz : z < z₀ := lt_of_le_of_ne hmem.2 hzne
      have hs1_gt : 1 < s := by
        rcases eq_or_lt_of_le hs1 with rfl | hgt
        · simp [z₀] at hzz; linarith [hmem.1]
        · exact hgt
      exact square_inner_of_lt_split ha hs1_gt hs2_lt hzz
    have hae₂ : ∀ᵐ z ∂volume, z ∈ uIoc z₀ a → f z = squareUpperIntegrand a s z := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with z hzne hmem
      rw [uIoc_of_le hz₀_lt.le] at hmem
      exact square_inner_of_gt_split ha hs1 hs2_lt hmem.1 (lt_of_le_of_ne hmem.2 hzne)
    have hf₁ : IntervalIntegrable f volume 0 z₀ :=
      hint₁.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (hae₁.mono fun z hz hmem ↦ (hz hmem).symm))
    have hf₂ : IntervalIntegrable f volume z₀ a :=
      hint₂.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (hae₂.mono fun z hz hmem ↦ (hz hmem).symm))
    have hsplit : ∫ z in (0 : ℝ)..a, f z = (∫ z in (0 : ℝ)..z₀, f z) + ∫ z in z₀..a, f z :=
      (integral_add_adjacent_intervals hf₁ hf₂).symm
    have heval₁ : ∫ z in (0 : ℝ)..z₀, f z =
        a * (Real.pi / 2 - criticalAngle s) * z₀ +
          (1 / 2) * z₀ ^ 2 * Real.log (Real.tan (criticalAngle s)) := by
      rw [intervalIntegral.integral_congr_ae hae₁]
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) z₀,
          HasDerivAt (fun z ↦ a * (Real.pi / 2 - criticalAngle s) * z +
            (1 / 2) * z ^ 2 * Real.log (Real.tan (criticalAngle s))) (g₁ x) x := fun x _ ↦ by
        have hp2 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        exact (((hasDerivAt_id x).const_mul (a * (Real.pi / 2 - criticalAngle s))).add
          ((hp2.const_mul (1 / 2)).mul_const (Real.log (Real.tan (criticalAngle s))))).congr_deriv
          (by unfold g₁; ring)
      rw [integral_eq_sub_of_hasDerivAt hderiv hint₁]
      ring
    have heval₂ : ∫ z in z₀..a, f z =
        squareUpperPrimitive a s a - squareUpperPrimitive a s z₀ := by
      rw [intervalIntegral.integral_congr_ae hae₂]
      exact integral_eq_sub_of_hasDerivAt_of_le hz₀_lt.le
        (continuous_squareUpperPrimitive ha s).continuousOn
        (fun z hz ↦ hasDerivAt_squareUpperPrimitive ha (lt_of_le_of_lt hz₀_nonneg hz.1) s)
        hint₂
    change (s / a) * (∫ z in (0 : ℝ)..a, f z) = (Real.pi / 4) * a * s
    rw [hsplit, heval₁, heval₂, square_split_algebra ha hs1 hs2_lt]
    field_simp [ha.ne']

/-- Exact zero-scattering mean path length in a square of side $a$ when $s \ge \sqrt{2}$
(Eq. (42)): $\langle L^0_{\mathrm{square}}(s \ge \sqrt{2}) \rangle = a s \theta_c$. -/
theorem squareIntegralGeSqrtTwo_eq (a : ℝ) {s : ℝ} (hs : Real.sqrt 2 ≤ s) :
    squareIntegralGeSqrtTwo a s = a * s * criticalAngle s := by
  rw [squareIntegralGeSqrtTwo_apply]
  have h1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs1 : 1 ≤ s := h1.trans hs
  have heq : EqOn (fun θ₂ ↦ (a / Real.cos θ₂) * Real.cos θ₂) (fun _ ↦ a)
      (uIcc 0 (criticalAngle s)) := fun θ₂ hθ₂ ↦ by
    rw [uIcc_of_le (criticalAngle_nonneg hs1)] at hθ₂
    have hlt_pi2 : θ₂ < Real.pi / 2 :=
      hθ₂.2.trans_lt ((criticalAngle_le_pi_div_four hs).trans_lt (by linarith [Real.pi_pos]))
    exact div_mul_cancel₀ a
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₂.1, Real.pi_pos], hlt_pi2⟩).ne'
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

/-- The two regimes of $\langle L^0_{\mathrm{square}} \rangle$ coincide at $s = \sqrt{2}$:
$\langle L^0_{\mathrm{square}}(\sqrt{2}) \rangle = (\pi / 4) a \sqrt{2}$. -/
theorem squareZeroScatteringMeanPath_sqrt_two {a : ℝ} (ha : 0 < a) :
    squareIntegralLeSqrtTwo a (Real.sqrt 2) = squareIntegralGeSqrtTwo a (Real.sqrt 2) := by
  have h1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [squareIntegralLeSqrtTwo_eq ha h1 le_rfl, squareIntegralGeSqrtTwo_eq a le_rfl,
    criticalAngle_sqrt_two]
  ring

/-- Continuity of $\langle L^0_{\mathrm{square}}(s) \rangle$ at the transition point
$s = \sqrt{2}$ for every $a > 0$. -/
theorem continuousAt_squareZeroScatteringMeanPath {a : ℝ} (ha : 0 < a) :
    ContinuousAt (squareZeroScatteringMeanPath a) (Real.sqrt 2) := by
  let g : ℝ → ℝ := fun s ↦
    if s ≤ Real.sqrt 2 then (Real.pi / 4) * a * s else a * s * criticalAngle s
  have h1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hev : g =ᶠ[𝓝 (Real.sqrt 2)] squareZeroScatteringMeanPath a := by
    filter_upwards [Ioi_mem_nhds h1] with s hs
    simp only [squareZeroScatteringMeanPath_apply, g]
    split_ifs with hle
    · exact (squareIntegralLeSqrtTwo_eq ha hs.le hle).symm
    · exact (squareIntegralGeSqrtTwo_eq a (le_of_not_ge hle)).symm
  refine ContinuousAt.congr ?_ hev
  have hcont_on : ContinuousOn g (Ioi 1) := by
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro s ⟨_, hfr⟩
      have hset : {x : ℝ | x ≤ Real.sqrt 2} = Iic (Real.sqrt 2) := rfl
      rw [hset, frontier_Iic, mem_singleton_iff] at hfr
      rw [hfr, criticalAngle_sqrt_two]; ring
    · exact (by fun_prop : Continuous fun s : ℝ ↦ (Real.pi / 4) * a * s).continuousOn
    · have hcrit_on : ContinuousOn criticalAngle (Ioi 1) := by
        refine ContinuousOn.congr ?_ fun s hs ↦ criticalAngle_of_one_le (le_of_lt hs)
        exact Real.continuous_arcsin.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun s hs ↦ by linarith [mem_Ioi.mp hs])
      exact ((continuousOn_const.mul continuousOn_id).mul hcrit_on).mono inter_subset_left
  exact hcont_on.continuousAt (Ioi_mem_nhds h1)

/-! ### 4. 2D Rectangle (Eqs. (46)–(47)) -/

/-- Zero-scattering mean path length $\langle L^0_{\mathrm{rect}} \rangle$ in a 2D rectangle of
sides $a, b > 0$ and relative refractive index $s$ (Eqs. (46)–(47)):
equals $\pi a b s / (2(a + b))$ for $s \le \sqrt{2}$ and $2 a b s \theta_c / (a + b)$ for
$s > \sqrt{2}$. -/
noncomputable def rectangleZeroScatteringMeanPath (a b s : ℝ) : ℝ :=
  if s ≤ Real.sqrt 2 then
    (Real.pi * a * b * s) / (2 * (a + b))
  else
    (2 * a * b * s * criticalAngle s) / (a + b)

theorem rectangleZeroScatteringMeanPath_def :
    rectangleZeroScatteringMeanPath = fun a b s ↦
      if s ≤ Real.sqrt 2 then
        (Real.pi * a * b * s) / (2 * (a + b))
      else
        (2 * a * b * s * criticalAngle s) / (a + b) := by rfl

@[simp]
theorem rectangleZeroScatteringMeanPath_apply (a b s : ℝ) :
    rectangleZeroScatteringMeanPath a b s =
      if s ≤ Real.sqrt 2 then
        (Real.pi * a * b * s) / (2 * (a + b))
      else
        (2 * a * b * s * criticalAngle s) / (a + b) := by rfl

/-- For $s \le \sqrt{2}$, the zero-scattering mean path length in a rectangle of sides $a, b$
equals the scattering mean path length $(\pi A / P) s = \pi a b s / (2(a + b))$ (Eq. (46)). -/
theorem rectangleZeroScatteringMeanPath_eq_scattering_of_le (a b : ℝ) {s : ℝ}
    (hs : s ≤ Real.sqrt 2) :
    rectangleZeroScatteringMeanPath a b s = scatteringMeanPath2D (a * b) (2 * (a + b)) s := by
  rw [rectangleZeroScatteringMeanPath_apply, scatteringMeanPath2D_apply, meanChordLength2D_apply,
    ite_eq_left_iff.mpr fun h ↦ (h hs).elim]
  ring

/-- For $s \ge \sqrt{2}$, the zero-scattering mean path length in a rectangle of sides $a, b$
equals $2 a b s \theta_c / (a + b)$ (Eq. (47)). -/
theorem rectangleZeroScatteringMeanPath_of_sqrt_two_le (a b : ℝ) {s : ℝ}
    (hs : Real.sqrt 2 ≤ s) :
    rectangleZeroScatteringMeanPath a b s = (2 * a * b * s * criticalAngle s) / (a + b) := by
  rw [rectangleZeroScatteringMeanPath_apply]
  split_ifs with hle
  · have hEq : s = Real.sqrt 2 := le_antisymm hle hs
    rw [hEq, criticalAngle_sqrt_two]
    by_cases h0 : a + b = 0
    · simp [h0]
    · field_simp [h0]
      ring
  · rfl

/-- Continuity of $\langle L^0_{\mathrm{rect}}(a, b, s) \rangle$ at $s = \sqrt{2}$. -/
theorem continuousAt_rectangleZeroScatteringMeanPath (a b : ℝ) :
    ContinuousAt (rectangleZeroScatteringMeanPath a b) (Real.sqrt 2) := by
  have h1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcont_on : ContinuousOn (rectangleZeroScatteringMeanPath a b) (Ioi 1) := by
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro s ⟨_, hfr⟩
      have hset : {x : ℝ | x ≤ Real.sqrt 2} = Iic (Real.sqrt 2) := rfl
      rw [hset, frontier_Iic, mem_singleton_iff] at hfr
      rw [hfr, criticalAngle_sqrt_two]
      by_cases h0 : a + b = 0
      · simp [h0]
      · field_simp [h0]
        ring
    · exact (by fun_prop : Continuous fun s : ℝ ↦
        (Real.pi * a * b * s) / (2 * (a + b))).continuousOn
    · have hcrit_on : ContinuousOn criticalAngle (Ioi 1) := by
        refine ContinuousOn.congr ?_ fun s hs ↦ criticalAngle_of_one_le (le_of_lt hs)
        exact Real.continuous_arcsin.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun s hs ↦ by linarith [mem_Ioi.mp hs])
      exact (((continuousOn_const.mul continuousOn_id).mul hcrit_on).div_const
        (a + b)).mono inter_subset_left
  exact hcont_on.continuousAt (Ioi_mem_nhds h1)

/-- Specializing the rectangle formula to a square ($b = a > 0$) recovers
$\langle L^0_{\mathrm{square}} \rangle$ for all $s \ge 1$. -/
theorem rectangleZeroScatteringMeanPath_diag {a s : ℝ} (ha : 0 < a) (hs : 1 ≤ s) :
    rectangleZeroScatteringMeanPath a a s = squareZeroScatteringMeanPath a s := by
  rw [rectangleZeroScatteringMeanPath_apply, squareZeroScatteringMeanPath_apply]
  split_ifs with hle
  · rw [squareIntegralLeSqrtTwo_eq ha hs hle]; field_simp [ha.ne']; ring
  · rw [squareIntegralGeSqrtTwo_eq a (le_of_not_ge hle)]; field_simp [ha.ne']; ring

end

end Papers.arxiv_2107_05308
