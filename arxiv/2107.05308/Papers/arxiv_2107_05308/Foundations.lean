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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Foundations of Zero-Scattering Mean Path Length in Refractive Objects

Core definitions and general theorems for geometric-optics mean path lengths inside
non-scattering and weakly scattering convex refractive objects under Lambertian illumination.

## Main declarations
- `criticalAngle`: critical angle $\theta_c = \arcsin(1/s)$ for relative refractive index $s \ge 1$
  (and $\pi/2$ for $s < 1$).
- `meanChordLength3D`, `scatteringMeanPath3D`, `meanChordLength2D`, `scatteringMeanPath2D`:
  Cauchy mean chord length $4V/S$ (3D) and $\pi A / P$ (2D), and their refractive
  scattering counterparts $(4V/S)s^2$ and $(\pi A/P)s$.
- `lambertianAngleAvg3D`, `internalAngleAvg3D`, `snell_change_of_vars_3d`: 3D Lambertian
  angular average and Snell change of variables $\sin\theta_1 = s\sin\theta_2$.
- `lambertianAngleAvg2D`, `internalAngleAvg2D`, `snell_change_of_vars_2d`: 2D Lambertian
  angular average and Snell change of variables.
- `outgoingFluxBalance`, `ingoingFluxBalance`, `multiBounceFactor`,
  `reflection_cancellation_geometric_series`: reflection cancellation via optical reciprocity
  $T_{12}(\theta_1) = T_{21}(\theta_2)$.
- `trappedMeanPath`, `lowScatteringMeanPath`, `lowScatteringMeanPath_eq`: uniform trapped-ray
  geometric series and low-scattering transition
  $\langle L \rangle = \langle L^0 \rangle / (1 - P_T)$.
- `nonUniformTrappingProb`, `nonUniformLowScatteringSeries`: non-uniform trapping probability
  series via Abel summation.

## Source correspondence
- `arXiv:2107.05308v1` (Phys. Rev. A 103, L031502, 2021), Main text Eqs. (1)–(5),
  Sec. S.I (`AppOnetoone`), Sec. S.II (`AppCancel`, Eq. (13)), Sec. S.III (`AppTransition`,
  Eqs. (14)–(16)), and Sec. S.VIII (`App2D`, Eqs. (33)–(34)).

## Formalization Notes
- In Sec. S.III, Eq. (16) states $\langle L \rangle = \langle L_0 \rangle + \langle L_0 \rangle
  (1 - \bar{P}_{T,\infty}) \sum_{n=1}^\infty n \prod_{k=1}^n \bar{P}_{T,k}$, which disagrees
  with the Abel-summed series $\langle L_0 \rangle (1 + \sum_{n=1}^\infty \prod_{k=1}^n
  \bar{P}_{T,k})$ derived from Eq. (15) whenever $\bar{P}_{T,n+1} \ne \bar{P}_{T,\infty}$
  for some $n \ge 1$. See `nonUniformLowScatteringSeries` and
  `nonUniform_eq16_counterexample`.
-/

namespace Papers.arxiv_2107_05308

open Real Set MeasureTheory intervalIntegral

public section

/-- Relative refractive index $s = n_2 / n_1$ of medium 2 with respect to medium 1. -/
noncomputable def relativeRefractiveIndex (n₁ n₂ : ℝ) : ℝ := n₂ / n₁

@[simp]
lemma relativeRefractiveIndex_apply (n₁ n₂ : ℝ) : relativeRefractiveIndex n₁ n₂ = n₂ / n₁ := by
  rfl

/-- Critical angle $\theta_c(s) = \arcsin(1/s)$ for $s \ge 1$, and $\pi / 2$ for $s < 1$. -/
noncomputable def criticalAngle (s : ℝ) : ℝ :=
  if 1 ≤ s then Real.arcsin (1 / s) else Real.pi / 2

lemma criticalAngle_def (s : ℝ) :
    criticalAngle s = if 1 ≤ s then Real.arcsin (1 / s) else Real.pi / 2 := by
  rfl

lemma criticalAngle_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    criticalAngle s = Real.arcsin (1 / s) := by
  simp [criticalAngle, hs]

lemma criticalAngle_of_lt_one {s : ℝ} (hs : s < 1) :
    criticalAngle s = Real.pi / 2 := by
  simp [criticalAngle, not_le.mpr hs]

@[simp]
lemma criticalAngle_one : criticalAngle 1 = Real.pi / 2 := by
  simp [criticalAngle]

lemma criticalAngle_nonneg {s : ℝ} (hs : 1 ≤ s) : 0 ≤ criticalAngle s := by
  rw [criticalAngle_of_one_le hs]
  exact Real.arcsin_nonneg.mpr (by positivity)

lemma criticalAngle_pos {s : ℝ} (hs : 1 ≤ s) : 0 < criticalAngle s := by
  rw [criticalAngle_of_one_le hs, Real.arcsin_pos]
  positivity

lemma criticalAngle_le_pi_div_two {s : ℝ} (hs : 1 ≤ s) : criticalAngle s ≤ Real.pi / 2 := by
  rw [criticalAngle_of_one_le hs]
  exact Real.arcsin_le_pi_div_two _

lemma criticalAngle_lt_pi_div_two {s : ℝ} (hs : 1 < s) : criticalAngle s < Real.pi / 2 := by
  rw [criticalAngle_of_one_le hs.le, Real.arcsin_lt_pi_div_two, one_div]
  exact inv_lt_one_of_one_lt₀ hs

@[simp]
lemma sin_criticalAngle {s : ℝ} (hs : 1 ≤ s) : Real.sin (criticalAngle s) = 1 / s := by
  rw [criticalAngle_of_one_le hs]
  have hnonneg : 0 ≤ 1 / s := by positivity
  refine Real.sin_arcsin (by linarith) ?_
  rw [one_div]
  exact inv_le_one_of_one_le₀ hs

@[simp]
lemma cos_criticalAngle {s : ℝ} (hs : 1 ≤ s) :
    Real.cos (criticalAngle s) = Real.sqrt (1 - 1 / s ^ 2) := by
  rw [criticalAngle_of_one_le hs, Real.cos_arcsin]
  ring_nf

lemma cos_criticalAngle_pos {s : ℝ} (hs : 1 < s) : 0 < Real.cos (criticalAngle s) := by
  rw [cos_criticalAngle hs.le, Real.sqrt_pos]
  have h1 : 1 < s ^ 2 := one_lt_pow₀ hs (by norm_num)
  have h2 : 1 / s ^ 2 < 1 := (div_lt_one (by positivity)).mpr h1
  linarith

lemma tan_criticalAngle {s : ℝ} (hs : 1 < s) :
    Real.tan (criticalAngle s) = 1 / Real.sqrt (s ^ 2 - 1) := by
  have hs0 : 0 < s := by positivity
  rw [Real.tan_eq_sin_div_cos, sin_criticalAngle hs.le, cos_criticalAngle hs.le]
  have hsub : 1 - 1 / s ^ 2 = (s ^ 2 - 1) / s ^ 2 := by field_simp
  rw [hsub, Real.sqrt_div (by nlinarith), Real.sqrt_sq hs0.le]
  field_simp

lemma cot_criticalAngle {s : ℝ} (hs : 1 ≤ s) :
    (Real.tan (criticalAngle s))⁻¹ = Real.sqrt (s ^ 2 - 1) := by
  rcases eq_or_lt_of_le hs with rfl | hgt
  · simp
  · rw [tan_criticalAngle hgt, one_div, inv_inv]

@[simp]
lemma criticalAngle_sqrt_two : criticalAngle (Real.sqrt 2) = Real.pi / 4 := by
  have hge : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [criticalAngle_of_one_le hge]
  have hsin : 1 / Real.sqrt 2 = Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.sqrt_div_self, one_div]
  rw [hsin]
  exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

lemma criticalAngle_le_pi_div_four {s : ℝ} (hs : Real.sqrt 2 ≤ s) :
    criticalAngle s ≤ Real.pi / 4 := by
  have h1 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [← criticalAngle_sqrt_two, criticalAngle_of_one_le h1, criticalAngle_of_one_le (h1.trans hs)]
  exact Real.arcsin_le_arcsin (one_div_le_one_div_of_le (by positivity) hs)

lemma pi_div_four_le_criticalAngle {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ Real.sqrt 2) :
    Real.pi / 4 ≤ criticalAngle s := by
  rw [← criticalAngle_sqrt_two, criticalAngle_of_one_le hs1,
    criticalAngle_of_one_le (hs1.trans hs2)]
  exact Real.arcsin_le_arcsin (one_div_le_one_div_of_le (by positivity) hs2)

/-- Cauchy mean chord length in 3D: $\langle C \rangle = 4 V / \Sigma$. -/
noncomputable def meanChordLength3D (V S : ℝ) : ℝ := 4 * V / S

@[simp]
lemma meanChordLength3D_apply (V S : ℝ) : meanChordLength3D V S = 4 * V / S := by rfl

/-- Scattering mean path length in a 3D refractive object:
$\langle L \rangle = (4 V / S) s^2$. -/
noncomputable def scatteringMeanPath3D (V S s : ℝ) : ℝ := meanChordLength3D V S * s ^ 2

@[simp]
lemma scatteringMeanPath3D_apply (V S s : ℝ) :
    scatteringMeanPath3D V S s = meanChordLength3D V S * s ^ 2 := by rfl

/-- Cauchy mean chord length in 2D: $\langle C \rangle = \pi A / P$. -/
noncomputable def meanChordLength2D (A P : ℝ) : ℝ := Real.pi * A / P

@[simp]
lemma meanChordLength2D_apply (A P : ℝ) : meanChordLength2D A P = Real.pi * A / P := by rfl

/-- Scattering mean path length in a 2D refractive object:
$\langle L \rangle = (\pi A / P) s$. -/
noncomputable def scatteringMeanPath2D (A P s : ℝ) : ℝ := meanChordLength2D A P * s

@[simp]
lemma scatteringMeanPath2D_apply (A P s : ℝ) :
    scatteringMeanPath2D A P s = meanChordLength2D A P * s := by rfl

/-- Mean path length conditioned on rays that enter the object ($L > 0$), excluding
externally reflected rays: $\langle L_{L>0} \rangle = \langle L \rangle / \bar{T}_{12}$. -/
noncomputable def enteringMeanPath (L Tbar : ℝ) : ℝ := L / Tbar

@[simp]
lemma enteringMeanPath_apply (L Tbar : ℝ) : enteringMeanPath L Tbar = L / Tbar := by rfl

/-- 3D Lambertian angular density $p(\theta_1) = \sin(2\theta_1)$ on $[0, \pi/2]$. -/
noncomputable def lambertianDensity3D (θ : ℝ) : ℝ := Real.sin (2 * θ)

@[simp]
lemma lambertianDensity3D_apply (θ : ℝ) : lambertianDensity3D θ = Real.sin (2 * θ) := by rfl

/-- 2D Lambertian angular density $p(\theta_1) = \frac{1}{2}\cos\theta_1$ on $[-\pi/2, \pi/2]$. -/
noncomputable def lambertianDensity2D (θ : ℝ) : ℝ := Real.cos θ / 2

@[simp]
lemma lambertianDensity2D_apply (θ : ℝ) : lambertianDensity2D θ = Real.cos θ / 2 := by rfl

/-- 3D Lambertian angular expectation
$\int_0^{\pi/2} f(\theta_1)\sin(2\theta_1)\,\mathrm{d}\theta_1$. -/
noncomputable def lambertianAngleAvg3D (f : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ * lambertianDensity3D θ

@[simp]
lemma lambertianAngleAvg3D_apply (f : ℝ → ℝ) :
    lambertianAngleAvg3D f = ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ * lambertianDensity3D θ := by
  rfl

/-- 3D internal angular integral
$s^2 \int_0^{\theta_c(s)} g(\theta_2)\sin(2\theta_2)\,\mathrm{d}\theta_2$. -/
noncomputable def internalAngleAvg3D (s : ℝ) (g : ℝ → ℝ) : ℝ :=
  s ^ 2 * ∫ θ in (0 : ℝ)..(criticalAngle s), g θ * Real.sin (2 * θ)

@[simp]
lemma internalAngleAvg3D_apply (s : ℝ) (g : ℝ → ℝ) :
    internalAngleAvg3D s g =
      s ^ 2 * ∫ θ in (0 : ℝ)..(criticalAngle s), g θ * Real.sin (2 * θ) := by rfl

/-- 2D Lambertian angular expectation
$\frac{1}{2}\int_{-\pi/2}^{\pi/2} f(\theta_1)\cos\theta_1\,\mathrm{d}\theta_1$. -/
noncomputable def lambertianAngleAvg2D (f : ℝ → ℝ) : ℝ :=
  ∫ θ in (-Real.pi / 2)..(Real.pi / 2), f θ * lambertianDensity2D θ

@[simp]
lemma lambertianAngleAvg2D_apply (f : ℝ → ℝ) :
    lambertianAngleAvg2D f =
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2), f θ * lambertianDensity2D θ := by rfl

/-- 2D internal angular integral
$\frac{s}{2}\int_{-\theta_c(s)}^{\theta_c(s)} g(\theta_2)\cos\theta_2\,\mathrm{d}\theta_2$. -/
noncomputable def internalAngleAvg2D (s : ℝ) (g : ℝ → ℝ) : ℝ :=
  (s / 2) * ∫ θ in (-criticalAngle s)..(criticalAngle s), g θ * Real.cos θ

@[simp]
lemma internalAngleAvg2D_apply (s : ℝ) (g : ℝ → ℝ) :
    internalAngleAvg2D s g =
      (s / 2) * ∫ θ in (-criticalAngle s)..(criticalAngle s), g θ * Real.cos θ := by rfl

/-- Normalization of the 3D Lambertian angular density on $[0, \pi/2]$. -/
theorem lambertianAngleAvg3D_one : lambertianAngleAvg3D (fun _ ↦ 1) = 1 := by
  unfold lambertianAngleAvg3D lambertianDensity3D
  simp only [one_mul]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t ↦ -Real.cos (2 * t) / 2) (Real.sin (2 * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t ↦ -Real.cos (2 * t) / 2)
        (-(-Real.sin (2 * x) * (2 * 1)) / 2) x :=
      ((Real.hasDerivAt_cos (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).neg.div_const 2
    convert h1 using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [hpi, Real.cos_pi]
  norm_num

/-- Normalization of the 2D Lambertian angular density on $[-\pi/2, \pi/2]$. -/
theorem lambertianAngleAvg2D_one : lambertianAngleAvg2D (fun _ ↦ 1) = 1 := by
  unfold lambertianAngleAvg2D lambertianDensity2D
  simp only [one_mul]
  have hderiv : ∀ x ∈ uIcc (-Real.pi / 2) (Real.pi / 2),
      HasDerivAt (fun t ↦ Real.sin t / 2) (Real.cos x / 2) x := by
    intro x _
    exact (Real.hasDerivAt_sin x).div_const 2
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hneg : -Real.pi / 2 = -(Real.pi / 2) := by ring
  rw [hneg, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

/-- Snell's law change of variables in 3D: under $\sin\theta_1 = s \sin\theta_2$ ($s \ge 1$),
$\int_0^{\pi/2} g(\arcsin(\sin\theta_1 / s)) \sin(2\theta_1)\,\mathrm{d}\theta_1
  = s^2 \int_0^{\theta_c(s)} g(\theta_2)\sin(2\theta_2)\,\mathrm{d}\theta_2$. -/
theorem snell_change_of_vars_3d {s : ℝ} (hs : 1 ≤ s) {g : ℝ → ℝ} (hg : Continuous g) :
    lambertianAngleAvg3D (fun θ₁ ↦ g (Real.arcsin (Real.sin θ₁ / s))) =
      internalAngleAvg3D s g := by
  have hs0 : 0 < s := by positivity
  have hsin_deriv : ∀ x ∈ Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      HasDerivWithinAt Real.sin (Real.cos x) (Ioi x) x := fun x _ ↦
    (Real.hasDerivAt_sin x).hasDerivWithinAt
  have hsin_crit_deriv : ∀ x ∈ Ioo (min (0 : ℝ) (criticalAngle s)) (max (0 : ℝ) (criticalAngle s)),
      HasDerivWithinAt Real.sin (Real.cos x) (Ioi x) x := fun x _ ↦
    (Real.hasDerivAt_sin x).hasDerivWithinAt
  have hcont_g1 : Continuous (fun u : ℝ ↦ g (Real.arcsin (u / s)) * (2 * u)) :=
    (hg.comp (Real.continuous_arcsin.comp (continuous_id.div_const s))).mul
      (continuous_const.mul continuous_id)
  have hcont_g2 : Continuous (fun v : ℝ ↦ g (Real.arcsin v) * (2 * v)) :=
    (hg.comp Real.continuous_arcsin).mul (continuous_const.mul continuous_id)
  have h1 : lambertianAngleAvg3D (fun θ₁ ↦ g (Real.arcsin (Real.sin θ₁ / s))) =
      ∫ u in (0 : ℝ)..1, g (Real.arcsin (u / s)) * (2 * u) := by
    unfold lambertianAngleAvg3D lambertianDensity3D
    have hrewrite : (fun θ₁ ↦ g (Real.arcsin (Real.sin θ₁ / s)) * Real.sin (2 * θ₁)) =
        fun θ₁ ↦ ((fun u ↦ g (Real.arcsin (u / s)) * (2 * u)) ∘ Real.sin) θ₁ * Real.cos θ₁ := by
      ext θ₁
      simp only [Function.comp_apply, Real.sin_two_mul]
      ring
    rw [hrewrite]
    have hchg := integral_comp_mul_deriv'' Real.continuous_sin.continuousOn hsin_deriv
      Real.continuous_cos.continuousOn hcont_g1.continuousOn
    rw [Real.sin_zero, Real.sin_pi_div_two] at hchg
    exact hchg
  have h2 : internalAngleAvg3D s g =
      s ^ 2 * ∫ v in (0 : ℝ)..(1 / s), g (Real.arcsin v) * (2 * v) := by
    unfold internalAngleAvg3D
    congr 1
    have heq_on : EqOn (fun θ₂ ↦ g θ₂ * Real.sin (2 * θ₂))
        (((fun v ↦ g (Real.arcsin v) * (2 * v)) ∘ Real.sin) * Real.cos)
        (uIcc 0 (criticalAngle s)) := by
      intro θ₂ hθ₂
      rw [uIcc_of_le (criticalAngle_nonneg hs)] at hθ₂
      have harc : Real.arcsin (Real.sin θ₂) = θ₂ :=
        Real.arcsin_sin (by linarith [hθ₂.1, Real.pi_pos])
          (hθ₂.2.trans (criticalAngle_le_pi_div_two hs))
      simp only [Pi.mul_apply, Function.comp_apply, harc, Real.sin_two_mul]
      ring
    rw [integral_congr heq_on]
    have hchg := integral_comp_mul_deriv'' Real.continuous_sin.continuousOn hsin_crit_deriv
      Real.continuous_cos.continuousOn hcont_g2.continuousOn
    simpa [sin_criticalAngle hs] using hchg
  rw [h1, h2]
  have hscale : ∫ v in (0 : ℝ)..(1 / s), g (Real.arcsin ((s * v) / s)) * (2 * (s * v)) =
      s⁻¹ * ∫ u in (0 : ℝ)..1, g (Real.arcsin (u / s)) * (2 * u) := by
    have h := integral_comp_mul_left (fun u ↦ g (Real.arcsin (u / s)) * (2 * u)) hs0.ne'
      (a := (0 : ℝ)) (b := 1 / s)
    have hmul_inv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
    simpa [hmul_inv, smul_eq_mul, one_div] using h
  have hsimp : ∀ v : ℝ, g (Real.arcsin ((s * v) / s)) * (2 * (s * v)) =
      s * (g (Real.arcsin v) * (2 * v)) := by
    intro v
    rw [mul_div_cancel_left₀ _ hs0.ne']
    ring
  simp_rw [hsimp, intervalIntegral.integral_const_mul] at hscale
  have hmul : s ^ 2 * ∫ v in (0 : ℝ)..(1 / s), g (Real.arcsin v) * (2 * v) =
      s * (s * ∫ v in (0 : ℝ)..(1 / s), g (Real.arcsin v) * (2 * v)) := by ring
  rw [hmul, hscale, ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]

/-- Snell's law change of variables in 2D: under $\sin\theta_1 = s\sin\theta_2$ ($s \ge 1$),
$\frac{1}{2}\int_{-\pi/2}^{\pi/2} g(\arcsin(\sin\theta_1 / s))\cos\theta_1\,\mathrm{d}\theta_1
  = \frac{s}{2}\int_{-\theta_c(s)}^{\theta_c(s)} g(\theta_2)\cos\theta_2\,\mathrm{d}\theta_2$. -/
theorem snell_change_of_vars_2d {s : ℝ} (hs : 1 ≤ s) {g : ℝ → ℝ} (hg : Continuous g) :
    lambertianAngleAvg2D (fun θ₁ ↦ g (Real.arcsin (Real.sin θ₁ / s))) =
      internalAngleAvg2D s g := by
  have hs0 : 0 < s := by positivity
  have hsin_deriv : ∀ x ∈ Ioo (min (-Real.pi / 2) (Real.pi / 2))
      (max (-Real.pi / 2) (Real.pi / 2)),
      HasDerivWithinAt Real.sin (Real.cos x) (Ioi x) x := fun x _ ↦
    (Real.hasDerivAt_sin x).hasDerivWithinAt
  have hsin_crit_deriv : ∀ x ∈ Ioo (min (-criticalAngle s) (criticalAngle s))
      (max (-criticalAngle s) (criticalAngle s)),
      HasDerivWithinAt Real.sin (Real.cos x) (Ioi x) x := fun x _ ↦
    (Real.hasDerivAt_sin x).hasDerivWithinAt
  have hcont_g1 : Continuous (fun u : ℝ ↦ g (Real.arcsin (u / s))) :=
    hg.comp (Real.continuous_arcsin.comp (continuous_id.div_const s))
  have hcont_g2 : Continuous (fun v : ℝ ↦ g (Real.arcsin v)) :=
    hg.comp Real.continuous_arcsin
  have h1 : lambertianAngleAvg2D (fun θ₁ ↦ g (Real.arcsin (Real.sin θ₁ / s))) =
      (1 / 2) * ∫ u in (-1 : ℝ)..1, g (Real.arcsin (u / s)) := by
    unfold lambertianAngleAvg2D lambertianDensity2D
    have hchg := integral_comp_mul_deriv'' Real.continuous_sin.continuousOn hsin_deriv
      Real.continuous_cos.continuousOn hcont_g1.continuousOn
    have hneg : -Real.pi / 2 = -(Real.pi / 2) := by ring
    rw [hneg, Real.sin_neg, Real.sin_pi_div_two] at hchg
    have heq : (fun θ₁ ↦ g (Real.arcsin (Real.sin θ₁ / s)) * (Real.cos θ₁ / 2)) =
        fun θ₁ ↦ (1 / 2) * (((fun u ↦ g (Real.arcsin (u / s))) ∘ Real.sin) θ₁ * Real.cos θ₁) := by
      ext θ₁; simp only [Function.comp_apply]; ring
    simp_rw [heq, intervalIntegral.integral_const_mul]
    rw [hneg, hchg]
  have h2 : internalAngleAvg2D s g =
      (s / 2) * ∫ v in (-1 / s)..(1 / s), g (Real.arcsin v) := by
    unfold internalAngleAvg2D
    congr 1
    have hle : -criticalAngle s ≤ criticalAngle s := by linarith [criticalAngle_nonneg hs]
    have heq_on : EqOn (fun θ₂ ↦ g θ₂ * Real.cos θ₂)
        (((fun v ↦ g (Real.arcsin v)) ∘ Real.sin) * Real.cos)
        (uIcc (-criticalAngle s) (criticalAngle s)) := by
      intro θ₂ hθ₂
      rw [uIcc_of_le hle] at hθ₂
      have harc : Real.arcsin (Real.sin θ₂) = θ₂ :=
        Real.arcsin_sin (by linarith [hθ₂.1, criticalAngle_le_pi_div_two hs])
          (hθ₂.2.trans (criticalAngle_le_pi_div_two hs))
      simp only [Pi.mul_apply, Function.comp_apply, harc]
    rw [integral_congr heq_on]
    have hchg := integral_comp_mul_deriv'' Real.continuous_sin.continuousOn hsin_crit_deriv
      Real.continuous_cos.continuousOn hcont_g2.continuousOn
    rw [Real.sin_neg, sin_criticalAngle hs, ← neg_div] at hchg
    exact hchg
  rw [h1, h2]
  have hscale : ∫ v in (-1 / s)..(1 / s), g (Real.arcsin ((s * v) / s)) =
      s⁻¹ * ∫ u in (-1 : ℝ)..1, g (Real.arcsin (u / s)) := by
    have h := integral_comp_mul_left (fun u ↦ g (Real.arcsin (u / s))) hs0.ne'
      (a := -1 / s) (b := 1 / s)
    have hmul1 : s * (-1 / s) = -1 := by field_simp [hs0.ne']
    have hmul_inv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
    simpa [hmul1, hmul_inv, smul_eq_mul, one_div] using h
  have hsimp : ∀ v : ℝ, g (Real.arcsin ((s * v) / s)) = g (Real.arcsin v) := fun v ↦ by
    rw [mul_div_cancel_left₀ _ hs0.ne']
  simp_rw [hsimp] at hscale
  rw [hscale]
  calc
    (1 / 2) * ∫ u in (-1 : ℝ)..1, g (Real.arcsin (u / s))
      = (s * s⁻¹) * ((1 / 2) * ∫ u in (-1 : ℝ)..1, g (Real.arcsin (u / s))) := by
        rw [mul_inv_cancel₀ hs0.ne', one_mul]
    _ = s / 2 * (s⁻¹ * ∫ u in (-1 : ℝ)..1, g (Real.arcsin (u / s))) := by ring

/-- Total outgoing ray density at angle $\theta_1$ combining external reflection $1 - T_{12}$
and internal transmission $T_{21}$. -/
def outgoingFluxBalance (T₁₂ T₂₁ : ℝ) : ℝ := (1 - T₁₂) + T₂₁

@[simp]
lemma outgoingFluxBalance_apply (T₁₂ T₂₁ : ℝ) : outgoingFluxBalance T₁₂ T₂₁ = (1 - T₁₂) + T₂₁ := by
  rfl

/-- Total ingoing ray density at Snell-matched angle $\theta_2$ combining external transmission
$T_{12}$ and internal reflection $1 - T_{21}$. -/
def ingoingFluxBalance (T₁₂ T₂₁ : ℝ) : ℝ := T₁₂ + (1 - T₂₁)

@[simp]
lemma ingoingFluxBalance_apply (T₁₂ T₂₁ : ℝ) : ingoingFluxBalance T₁₂ T₂₁ = T₁₂ + (1 - T₂₁) := by
  rfl

/-- Optical reciprocity ($T_{12}(\theta_1) = T_{21}(\theta_2)$) implies conservation of
unit outgoing and ingoing flux densities, equivalent to ignoring non-TIR reflections. -/
theorem flux_balance_of_reciprocity {T₁₂ T₂₁ : ℝ} (hrec : T₁₂ = T₂₁) :
    outgoingFluxBalance T₁₂ T₂₁ = 1 ∧ ingoingFluxBalance T₁₂ T₂₁ = 1 := by
  unfold outgoingFluxBalance ingoingFluxBalance
  constructor <;> linarith

/-- Geometric-series bounce multiplier $f = \sum_{n=0}^\infty (1 - T_{21})^n$ for a symmetric
geometry with constant chord length and internal angle across bounces. -/
noncomputable def multiBounceFactor (T₂₁ : ℝ) : ℝ := ∑' n : ℕ, (1 - T₂₁) ^ n

@[simp]
lemma multiBounceFactor_apply (T₂₁ : ℝ) : multiBounceFactor T₂₁ = ∑' n : ℕ, (1 - T₂₁) ^ n := by
  rfl

/-- Explicit reflection cancellation in symmetric geometries:
$T_{12} \cdot C \cdot \sum_{n=0}^\infty (1 - T_{21})^n = C$ whenever $0 < T_{21} \le 1$ and
$T_{12} = T_{21}$. -/
theorem reflection_cancellation_geometric_series {T₁₂ T₂₁ C : ℝ}
    (hpos : 0 < T₂₁) (hle : T₂₁ ≤ 1) (hrec : T₁₂ = T₂₁) :
    T₁₂ * C * multiBounceFactor T₂₁ = C := by
  have hnonneg : 0 ≤ 1 - T₂₁ := sub_nonneg.mpr hle
  have hlt : 1 - T₂₁ < 1 := sub_lt_self 1 hpos
  have hgeom : multiBounceFactor T₂₁ = (1 - (1 - T₂₁))⁻¹ :=
    tsum_geometric_of_lt_one hnonneg hlt
  rw [hgeom, hrec]
  have hsub : 1 - (1 - T₂₁) = T₂₁ := by ring
  rw [hsub]
  field_simp [hpos.ne']

/-- Mean path length of trapped rays undergoing successive trapping events with uniform
probability $P_T$: $\langle L^T \rangle = \sum_{k=0}^\infty P_T^k l_\alpha$. -/
noncomputable def trappedMeanPath (lα PT : ℝ) : ℝ := ∑' k : ℕ, PT ^ k * lα

@[simp]
lemma trappedMeanPath_apply (lα PT : ℝ) : trappedMeanPath lα PT = ∑' k : ℕ, PT ^ k * lα := by
  rfl

theorem trappedMeanPath_eq {lα PT : ℝ} (h0 : 0 ≤ PT) (h1 : PT < 1) :
    trappedMeanPath lα PT = lα / (1 - PT) := by
  unfold trappedMeanPath
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1, inv_mul_eq_div]

/-- Low-scattering mean path length incorporating trapped trajectories:
$\langle L \rangle = \langle L^0 \rangle + (\alpha \langle L^0 \rangle P_T)\langle L^T \rangle$. -/
noncomputable def lowScatteringMeanPath (L₀ α PT : ℝ) : ℝ :=
  L₀ + (α * L₀ * PT) * trappedMeanPath (1 / α) PT

@[simp]
lemma lowScatteringMeanPath_apply (L₀ α PT : ℝ) :
    lowScatteringMeanPath L₀ α PT = L₀ + (α * L₀ * PT) * trappedMeanPath (1 / α) PT := by rfl

/-- Exact transition formula $\langle L \rangle = \langle L^0 \rangle / (1 - P_T)$
for $\alpha \ne 0$ and $0 \le P_T < 1$. -/
theorem lowScatteringMeanPath_eq {L₀ α PT : ℝ} (hα : α ≠ 0) (h0 : 0 ≤ PT) (h1 : PT < 1) :
    lowScatteringMeanPath L₀ α PT = L₀ / (1 - PT) := by
  unfold lowScatteringMeanPath
  rw [trappedMeanPath_eq h0 h1]
  have hne : 1 - PT ≠ 0 := sub_ne_zero.mpr h1.ne'
  field_simp [hα, hne]
  ring

/-- Zero-scattering mean path length in terms of the scattering mean path length when $P_T$
is uniform: $\langle L^0 \rangle = (1 - P_T)\langle L \rangle$. -/
theorem zeroScattering_of_uniform_trapping {L₀ L α PT : ℝ}
    (hα : α ≠ 0) (h0 : 0 ≤ PT) (h1 : PT < 1) (hL : L = lowScatteringMeanPath L₀ α PT) :
    L₀ = (1 - PT) * L := by
  rw [hL, lowScatteringMeanPath_eq hα h0 h1]
  have hne : 1 - PT ≠ 0 := sub_ne_zero.mpr h1.ne'
  field_simp [hne]

/-- Probability $P_n$ ($n \ge 1$) of being trapped in exactly $n$ consecutive scattering events
with step-dependent average trapping probabilities $\bar{P}_{T,k}$ ($k \ge 1$). -/
noncomputable def nonUniformTrappingProb (α L₀ : ℝ) (PTseq : ℕ → ℝ) (n : ℕ) : ℝ :=
  α * L₀ * (1 - PTseq (n + 1)) * ∏ k ∈ Finset.range n, PTseq (k + 1)

@[simp]
lemma nonUniformTrappingProb_apply (α L₀ : ℝ) (PTseq : ℕ → ℝ) (n : ℕ) :
    nonUniformTrappingProb α L₀ PTseq n =
      α * L₀ * (1 - PTseq (n + 1)) * ∏ k ∈ Finset.range n, PTseq (k + 1) := by rfl

/-- Exact Abel-summed low-scattering mean path length for non-uniform trapping probabilities:
$\langle L_0 \rangle + \sum_{n=1}^\infty P_n (n l_\alpha)
  = \langle L_0 \rangle \left(1 + \sum_{n=1}^\infty \prod_{k=1}^n \bar{P}_{T,k}\right)$
whenever $\alpha l_\alpha = 1$ and $\bar{P}_{T,k} \in [0, r]$ with $r < 1$. -/
theorem nonUniformLowScatteringSeries {α lα L₀ r : ℝ} (hαl : α * lα = 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {PTseq : ℕ → ℝ}
    (hPT : ∀ k, 0 ≤ PTseq (k + 1) ∧ PTseq (k + 1) ≤ r) :
    L₀ + ∑' n : ℕ, nonUniformTrappingProb α L₀ PTseq (n + 1) * ((n + 1 : ℝ) * lα) =
      L₀ * (1 + ∑' n : ℕ, ∏ k ∈ Finset.range (n + 1), PTseq (k + 1)) := by
  let a : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.range n, PTseq (k + 1)
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n ↦ Finset.prod_nonneg fun k _ ↦ (hPT k).1
  have ha_le : ∀ n, a n ≤ r ^ n := by
    intro n
    induction n with
    | zero => simp [a]
    | succ n ih =>
      simp only [a, Finset.prod_range_succ, pow_succ]
      exact mul_le_mul ih (hPT n).2 (hPT n).1 (pow_nonneg hr0 n)
  have hsum_a : Summable a :=
    Summable.of_nonneg_of_le ha_nonneg ha_le (summable_geometric_of_lt_one hr0 hr1)
  have hterm : ∀ n : ℕ,
      nonUniformTrappingProb α L₀ PTseq (n + 1) * ((n + 1 : ℝ) * lα) =
        L₀ * (((n + 1 : ℝ) * a (n + 1)) - ((n + 1 : ℝ) * a (n + 2))) := by
    intro n
    have ha_succ : a (n + 2) = a (n + 1) * PTseq (n + 2) := by
      simp [a, Finset.prod_range_succ]
    unfold nonUniformTrappingProb
    calc
      α * L₀ * (1 - PTseq (n + 2)) * (∏ k ∈ Finset.range (n + 1), PTseq (k + 1)) *
          ((n + 1 : ℝ) * lα)
        = (α * lα) * L₀ * ((n + 1 : ℝ) * a (n + 1) -
            (n + 1 : ℝ) * (a (n + 1) * PTseq (n + 2))) := by
          dsimp only [a]; ring
      _ = L₀ * (((n + 1 : ℝ) * a (n + 1)) - ((n + 1 : ℝ) * a (n + 2))) := by
          rw [hαl, one_mul, ha_succ]
  have hnorm_r : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]
    exact hr1
  have hsum_na : Summable (fun n : ℕ ↦ (n : ℝ) * a n) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (ha_nonneg n))
      (fun n ↦ mul_le_mul_of_nonneg_left (ha_le n) (Nat.cast_nonneg n)) ?_
    exact (hasSum_coe_mul_geometric_of_norm_lt_one hnorm_r).summable
  have hsum_shift : Summable (fun n : ℕ ↦ (n + 1 : ℝ) * a (n + 1)) := by
    have h1 := (summable_nat_add_iff 1).mpr hsum_na
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hsum_next : Summable (fun n : ℕ ↦ (n + 1 : ℝ) * a (n + 2)) := by
    have h1 : Summable (fun n : ℕ ↦ (n + 2 : ℝ) * a (n + 2)) := by
      have h2 := (summable_nat_add_iff 2).mpr hsum_na
      simpa [Nat.cast_add, add_assoc] using h2
    have h2 : Summable (fun n : ℕ ↦ a (n + 2)) := (summable_nat_add_iff 2).mpr hsum_a
    have hsub := h1.sub h2
    convert hsub using 1
    ext n
    ring
  have hdiff_sum :
      ∑' n : ℕ, (((n + 1 : ℝ) * a (n + 1)) - ((n + 1 : ℝ) * a (n + 2))) =
        ∑' n : ℕ, a (n + 1) := by
    rw [hsum_shift.tsum_sub hsum_next]
    have hsplit : ∑' n : ℕ, (n + 1 : ℝ) * a (n + 1) =
        1 * a 1 + ∑' n : ℕ, ((n + 1 : ℝ) + 1) * a (n + 2) := by
      rw [hsum_shift.tsum_eq_zero_add]
      simp [add_assoc]
    rw [hsplit]
    have hsplit_next :
        ∑' n : ℕ, ((n + 1 : ℝ) + 1) * a (n + 2) =
          (∑' n : ℕ, (n + 1 : ℝ) * a (n + 2)) + ∑' n : ℕ, a (n + 2) := by
      have heq : (fun n : ℕ ↦ ((n + 1 : ℝ) + 1) * a (n + 2)) =
          (fun n : ℕ ↦ (n + 1 : ℝ) * a (n + 2) + a (n + 2)) := by
        ext n; ring
      rw [heq, hsum_next.tsum_add ((summable_nat_add_iff 2).mpr hsum_a)]
    rw [hsplit_next]
    have ha1_split : ∑' n : ℕ, a (n + 1) = a 1 + ∑' n : ℕ, a (n + 2) := by
      rw [((summable_nat_add_iff 1).mpr hsum_a).tsum_eq_zero_add]
    rw [ha1_split]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, hdiff_sum]
  ring

/-- Counterexample showing that Eq. (16) of Sec. S.III ($\langle L_0 \rangle + \langle L_0 \rangle
(1 - \bar{P}_{T,\infty}) \sum_{n=1}^\infty n \prod_{k=1}^n \bar{P}_{T,k}$) differs from the
exact sum $\langle L_0 \rangle (1 + \sum_{n=1}^\infty \prod_{k=1}^n \bar{P}_{T,k})$ when
$\bar{P}_{T,1} = 1/2$, $\bar{P}_{T,2} = 1/4$, and $\bar{P}_{T,k} = 1/2$ for $k \ge 3$
($\bar{P}_{T,\infty} = 1/2$): the true sum is $(7/4)\langle L_0 \rangle$, whereas Eq. (16)
evaluates to $(13/8)\langle L_0 \rangle$. -/
theorem nonUniform_eq16_counterexample :
    let PTseq : ℕ → ℝ := fun k ↦ if k = 2 then 1 / 4 else 1 / 2
    let exactSeries : ℝ := 1 + ∑' n : ℕ, ∏ k ∈ Finset.range (n + 1), PTseq (k + 1)
    let eq16Series : ℝ :=
      1 + (1 - (1 / 2 : ℝ)) * ∑' n : ℕ, ((n + 1 : ℝ) * ∏ k ∈ Finset.range (n + 1), PTseq (k + 1))
    exactSeries = 7 / 4 ∧ eq16Series = 13 / 8 ∧ exactSeries ≠ eq16Series := by
  intro PTseq exactSeries eq16Series
  have hprod0 : ∏ k ∈ Finset.range 1, PTseq (k + 1) = 1 / 2 := by
    simp [PTseq]
  have hprod_succ : ∀ m : ℕ,
      ∏ k ∈ Finset.range (m + 2), PTseq (k + 1) = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      simp [Finset.prod_range_succ, PTseq]
      norm_num
    | succ m ih =>
      rw [Finset.prod_range_succ, ih]
      have hne : m + 2 + 1 ≠ 2 := by omega
      simp only [PTseq, hne, ↓reduceIte]
      ring
  have hsum1 : Summable (fun m : ℕ ↦ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hval1 : ∑' m : ℕ, (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m = 1 / 4 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hsum_all1 : Summable (fun n : ℕ ↦ ∏ k ∈ Finset.range (n + 1), PTseq (k + 1)) := by
    rw [← summable_nat_add_iff 1]
    convert hsum1 using 1
    ext m
    exact hprod_succ m
  have hexact : exactSeries = 7 / 4 := by
    dsimp only [exactSeries]
    rw [hsum_all1.tsum_eq_zero_add, hprod0]
    have hshift : (∑' n : ℕ, ∏ k ∈ Finset.range ((n + 1) + 1), PTseq (k + 1)) = 1 / 4 := by
      convert hval1 using 1
      congr 1
      ext m
      exact hprod_succ m
    rw [hshift]
    norm_num
  have hsum_geom_n : Summable (fun m : ℕ ↦ (m : ℝ) * (1 / 2 : ℝ) ^ m) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num)).summable
  have hval_geom_n : ∑' m : ℕ, (m : ℝ) * (1 / 2 : ℝ) ^ m = 2 := by
    have h1 := tsum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    norm_num at h1
    exact h1
  have hsum2 : Summable (fun m : ℕ ↦ ((m + 2 : ℝ) * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m))) := by
    have heq : (fun m : ℕ ↦ ((m + 2 : ℝ) * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m))) =
        (fun m : ℕ ↦ (1 / 8 : ℝ) * ((m : ℝ) * (1 / 2 : ℝ) ^ m) +
          2 * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m)) := by
      ext m; ring
    rw [heq]
    exact (hsum_geom_n.mul_left _).add (hsum1.mul_left _)
  have hval2 : ∑' m : ℕ, ((m + 2 : ℝ) * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m)) = 3 / 4 := by
    have heq : (fun m : ℕ ↦ ((m + 2 : ℝ) * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m))) =
        (fun m : ℕ ↦ (1 / 8 : ℝ) * ((m : ℝ) * (1 / 2 : ℝ) ^ m) +
          2 * ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m)) := by
      ext m; ring
    rw [heq, (hsum_geom_n.mul_left _).tsum_add (hsum1.mul_left _), tsum_mul_left, hval_geom_n,
      tsum_mul_left, hval1]
    norm_num
  have hsum_all2 : Summable (fun n : ℕ ↦
      ((n + 1 : ℝ) * ∏ k ∈ Finset.range (n + 1), PTseq (k + 1))) := by
    rw [← summable_nat_add_iff 1]
    convert hsum2 using 1
    ext m
    rw [hprod_succ]
    push_cast
    ring
  have heq16 : eq16Series = 13 / 8 := by
    dsimp only [eq16Series]
    rw [hsum_all2.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, one_mul, hprod0]
    have hshift : (∑' n : ℕ, (((n + 1 : ℕ) + 1 : ℝ) *
        ∏ k ∈ Finset.range ((n + 1) + 1), PTseq (k + 1))) = 3 / 4 := by
      convert hval2 using 1
      congr 1
      ext m
      rw [hprod_succ]
      push_cast
      ring
    rw [hshift]
    norm_num
  exact ⟨hexact, heq16, by linarith⟩

end

end Papers.arxiv_2107_05308
