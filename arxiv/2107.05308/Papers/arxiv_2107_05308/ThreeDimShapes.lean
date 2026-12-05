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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2107_05308.Foundations

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zero-Scattering Mean Path Lengths for 3D Canonical Shapes

Exact analytical formulas for the zero-scattering mean path length $\langle L^0 \rangle$ and
comparisons with the scattering mean path length $\langle L \rangle = (4V/\Sigma)s^2$ for three
canonical three-dimensional convex refractive geometries under Lambertian illumination:
1. Infinite slab of width $a$ (Eq. (6));
2. Sphere of radius $a$ (Eq. (7));
3. Infinite circular cylinder of radius $a$ (Sec. S.VI, Eqs. (29)–(30)).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `slabPathLength`, `slabZeroScatteringMeanPath`, `trappingProbSlab`,
  `slabZeroScatteringMeanPath_eq`, `slabZeroScatteringMeanPath_lt_scattering`:
  exact evaluation $\langle L^0_{\mathrm{slab}} \rangle = 2as^2(1 - \sqrt{1 - 1/s^2})$ and strict
  bound $\langle L^0_{\mathrm{slab}} \rangle < 2as^2$ for $s > 1$.
- `spherePathLength`, `sphereZeroScatteringMeanPath`, `sphereMeanChord_eq`,
  `sphereZeroScatteringMeanPath_eq`, `sphereZeroScatteringMeanPath_lt_scattering`:
  Cauchy mean chord length $4a/3$, exact evaluation
  $\langle L^0_{\mathrm{sphere}} \rangle = \frac{4a}{3} s^2 [1 - (1 - 1/s^2)^{3/2}]$, and strict
  bound $\langle L^0_{\mathrm{sphere}} \rangle < \frac{4}{3} a s^2$ for $s > 1$.
- `cylinderPathLength`, `cylinderPathLength_of_cosine_rule`,
  `cylinderZeroScatteringMeanPath`, `azimuthal_inv_one_sub_sq_cos`,
  `cylinderZeroScatteringMeanPath_eq`, `cylinderZeroScatteringMeanPath_lt_scattering`:
  chord length derivation from the law of cosines, azimuthal integral
  $\int_0^{2\pi} (1 - r^2 \cos^2\phi)^{-1}\,\mathrm{d}\phi = 2\pi / \sqrt{1 - r^2}$,
  $s$-independent mean path length $\langle L^0_{\mathrm{cylinder}} \rangle = 2a$, and strict
  bound $\langle L^0_{\mathrm{cylinder}} \rangle < 2as^2$ for $s > 1$.

## Source correspondence
- `arXiv:2107.05308v1` (Phys. Rev. A 103, L031502, 2021), Main text lines 201–227 (Eqs. (6)–(7))
  and Supplemental Material Sec. S.VI (`AppCylinder`, lines 481–504, Eqs. (29)–(30)).
-/

namespace Papers.arxiv_2107_05308

open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

public section

/-! ### 1. 3D Infinite Slab of Width `a` -/

/-- Single-pass chord length $L(\theta_2) = a / \cos\theta_2$ inside an infinite slab of width
$a$ at internal polar angle $\theta_2$. -/
noncomputable def slabPathLength (a θ₂ : ℝ) : ℝ := a / Real.cos θ₂

@[simp]
theorem slabPathLength_apply (a θ₂ : ℝ) : slabPathLength a θ₂ = a / Real.cos θ₂ := by rfl

theorem slabPathLength_def : slabPathLength = fun a θ₂ ↦ a / Real.cos θ₂ := by
  ext a θ₂; exact slabPathLength_apply a θ₂

/-- Zero-scattering mean path length $\langle L^0_{\mathrm{slab}} \rangle$ inside an infinite
slab of width $a$ and relative refractive index $s$. -/
noncomputable def slabZeroScatteringMeanPath (a s : ℝ) : ℝ :=
  internalAngleAvg3D s (slabPathLength a)

@[simp]
theorem slabZeroScatteringMeanPath_apply (a s : ℝ) :
    slabZeroScatteringMeanPath a s = internalAngleAvg3D s (slabPathLength a) := by rfl

theorem slabZeroScatteringMeanPath_def :
    slabZeroScatteringMeanPath = fun a s ↦ internalAngleAvg3D s (slabPathLength a) := by
  ext a s; exact slabZeroScatteringMeanPath_apply a s

/-- Uniform internal trapping probability $P_T = \cos\theta_c(s)$ for an infinite slab. -/
noncomputable def trappingProbSlab (s : ℝ) : ℝ := Real.cos (criticalAngle s)

@[simp]
theorem trappingProbSlab_apply (s : ℝ) : trappingProbSlab s = Real.cos (criticalAngle s) := by rfl

theorem trappingProbSlab_def : trappingProbSlab = fun s ↦ Real.cos (criticalAngle s) := by
  ext s; exact trappingProbSlab_apply s

private lemma slab_integral_eq {a s : ℝ} (hs : 1 ≤ s) :
    ∫ θ in (0 : ℝ)..(criticalAngle s), slabPathLength a θ * Real.sin (2 * θ) =
      2 * a * (1 - Real.cos (criticalAngle s)) := by
  have hae : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (criticalAngle s) →
      slabPathLength a θ * Real.sin (2 * θ) = 2 * a * Real.sin θ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (criticalAngle s))] with θ hθ_ne hθ
    rw [uIoc_of_le (criticalAngle_nonneg hs)] at hθ
    have hlt_crit : θ < criticalAngle s := lt_of_le_of_ne hθ.2 hθ_ne
    have hlt_pi2 : θ < Real.pi / 2 := hlt_crit.trans_le (criticalAngle_le_pi_div_two hs)
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hlt_pi2⟩
    simp only [slabPathLength_apply, Real.sin_two_mul]
    field_simp [hcos_pos.ne']
  rw [intervalIntegral.integral_congr_ae hae]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (criticalAngle s),
      HasDerivAt (fun t ↦ -2 * a * Real.cos t) (2 * a * Real.sin x) x := by
    intro x _
    have h1 := (Real.hasDerivAt_cos x).const_mul (-2 * a)
    convert h1 using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [Real.cos_zero]
  ring

/-- Expression of $\langle L^0_{\mathrm{slab}} \rangle$ via the uniform trapping probability
$P_T = \cos\theta_c(s)$: $\langle L^0_{\mathrm{slab}} \rangle = (1 - P_T)(2as^2)$. -/
theorem slabZeroScatteringMeanPath_eq_trapping {a s : ℝ} (ha : 0 < a) (hs : 1 ≤ s) :
    slabZeroScatteringMeanPath a s = (1 - trappingProbSlab s) * (2 * a * s ^ 2) := by
  have ha0 : a ≠ 0 := ha.ne'
  rw [slabZeroScatteringMeanPath_apply, internalAngleAvg3D_apply, trappingProbSlab_apply,
    slab_integral_eq hs]
  field_simp [ha0]

/-- Exact zero-scattering mean path length inside an infinite slab of width $a > 0$ for
$s \ge 1$:
$\langle L^0_{\mathrm{slab}} \rangle = 2as^2\left(1 - \sqrt{1 - 1/s^2}\right)$. -/
theorem slabZeroScatteringMeanPath_eq {a s : ℝ} (ha : 0 < a) (hs : 1 ≤ s) :
    slabZeroScatteringMeanPath a s = 2 * a * s ^ 2 * (1 - Real.sqrt (1 - 1 / s ^ 2)) := by
  rw [slabZeroScatteringMeanPath_eq_trapping ha hs, trappingProbSlab_apply, cos_criticalAngle hs]
  ring

/-- Strict inequality $\langle L^0_{\mathrm{slab}} \rangle < 2as^2$ between the
zero-scattering and scattering mean path lengths in an infinite slab for $a > 0$ and $s > 1$. -/
theorem slabZeroScatteringMeanPath_lt_scattering {a s : ℝ} (ha : 0 < a) (hs : 1 < s) :
    slabZeroScatteringMeanPath a s < 2 * a * s ^ 2 := by
  rw [slabZeroScatteringMeanPath_eq_trapping ha hs.le, trappingProbSlab_apply]
  have hcos : 0 < Real.cos (criticalAngle s) := cos_criticalAngle_pos hs
  have hs0 : 0 < s := by positivity
  have hfac : 0 < 2 * a * s ^ 2 := by positivity
  nlinarith

/-! ### 2. 3D Sphere of Radius `a` -/

/-- Single-pass chord length $L(\theta_2) = 2a\cos\theta_2$ inside a sphere of radius $a$ at
internal polar angle $\theta_2$. -/
noncomputable def spherePathLength (a θ₂ : ℝ) : ℝ := 2 * a * Real.cos θ₂

@[simp]
theorem spherePathLength_apply (a θ₂ : ℝ) : spherePathLength a θ₂ = 2 * a * Real.cos θ₂ := by rfl

theorem spherePathLength_def : spherePathLength = fun a θ₂ ↦ 2 * a * Real.cos θ₂ := by
  ext a θ₂; exact spherePathLength_apply a θ₂

/-- Zero-scattering mean path length $\langle L^0_{\mathrm{sphere}} \rangle$ inside a sphere
of radius $a$ and relative refractive index $s$. -/
noncomputable def sphereZeroScatteringMeanPath (a s : ℝ) : ℝ :=
  internalAngleAvg3D s (spherePathLength a)

@[simp]
theorem sphereZeroScatteringMeanPath_apply (a s : ℝ) :
    sphereZeroScatteringMeanPath a s = internalAngleAvg3D s (spherePathLength a) := by rfl

theorem sphereZeroScatteringMeanPath_def :
    sphereZeroScatteringMeanPath = fun a s ↦ internalAngleAvg3D s (spherePathLength a) := by
  ext a s; exact sphereZeroScatteringMeanPath_apply a s

/-- Cauchy mean chord length $\langle C \rangle = 4V / \Sigma = 4a / 3$ of a sphere of
radius $a > 0$. -/
theorem sphereMeanChord_eq {a : ℝ} (ha : 0 < a) :
    meanChordLength3D (4 / 3 * Real.pi * a ^ 3) (4 * Real.pi * a ^ 2) = 4 * a / 3 := by
  rw [meanChordLength3D_apply]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have ha0 : a ≠ 0 := ha.ne'
  field_simp [hpi, ha0]

/-- Scattering mean path length $\langle L_{\mathrm{sphere}} \rangle = (4a/3)s^2$ of a sphere of
radius $a > 0$. -/
theorem sphereScatteringMeanPath_eq {a : ℝ} (ha : 0 < a) (s : ℝ) :
    scatteringMeanPath3D (4 / 3 * Real.pi * a ^ 3) (4 * Real.pi * a ^ 2) s =
      4 * a / 3 * s ^ 2 := by
  rw [scatteringMeanPath3D_apply, sphereMeanChord_eq ha]

private lemma sphere_integral_eq (a s : ℝ) :
    ∫ θ in (0 : ℝ)..(criticalAngle s), spherePathLength a θ * Real.sin (2 * θ) =
      (4 * a / 3) * (1 - Real.cos (criticalAngle s) ^ 3) := by
  have heq : (fun θ ↦ spherePathLength a θ * Real.sin (2 * θ)) =
      fun θ ↦ 4 * a * Real.cos θ ^ 2 * Real.sin θ := by
    ext θ
    simp only [spherePathLength_apply, Real.sin_two_mul]
    ring
  rw [heq]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (criticalAngle s),
      HasDerivAt (fun t ↦ -(4 * a / 3) * Real.cos t ^ 3)
        (4 * a * Real.cos x ^ 2 * Real.sin x) x := by
    intro x _
    have h1 := ((Real.hasDerivAt_cos x).pow 3).const_mul (-(4 * a / 3))
    convert h1 using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [Real.cos_zero, one_pow]
  ring

/-- Trigonometric form of $\langle L^0_{\mathrm{sphere}} \rangle$ in terms of the critical angle:
$\langle L^0_{\mathrm{sphere}} \rangle = \frac{4a}{3}s^2(1 - \cos^3\theta_c(s))$. -/
theorem sphereZeroScatteringMeanPath_eq_cos {a s : ℝ} (ha : 0 < a) (hs : 1 ≤ s) :
    sphereZeroScatteringMeanPath a s =
      (4 * a / 3) * s ^ 2 * (1 - Real.cos (criticalAngle s) ^ 3) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hs0 : s ≠ 0 := by positivity
  rw [sphereZeroScatteringMeanPath_apply, internalAngleAvg3D_apply, sphere_integral_eq a s]
  field_simp [ha0, hs0]

/-- Exact zero-scattering mean path length inside a sphere of radius $a > 0$ for $s \ge 1$:
$\langle L^0_{\mathrm{sphere}} \rangle = \frac{4a}{3}s^2\left[1 - (1 - 1/s^2)^{3/2}\right]$. -/
theorem sphereZeroScatteringMeanPath_eq {a s : ℝ} (ha : 0 < a) (hs : 1 ≤ s) :
    sphereZeroScatteringMeanPath a s =
      (4 * a / 3) * s ^ 2 * (1 - (1 - 1 / s ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [sphereZeroScatteringMeanPath_eq_cos ha hs, cos_criticalAngle hs]
  have hs0 : 0 < s := by positivity
  have hs_sq : 1 ≤ s ^ 2 := one_le_pow₀ hs
  have hdiv : 1 / s ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hs_sq
  have hx : 0 ≤ 1 - 1 / s ^ 2 := sub_nonneg.mpr hdiv
  have hrpow : Real.sqrt (1 - 1 / s ^ 2) ^ 3 = (1 - 1 / s ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  rw [hrpow]

/-- Strict inequality $\langle L^0_{\mathrm{sphere}} \rangle < \frac{4}{3} a s^2$ between the
zero-scattering and scattering mean path lengths in a sphere for $a > 0$ and $s > 1$. -/
theorem sphereZeroScatteringMeanPath_lt_scattering {a s : ℝ} (ha : 0 < a) (hs : 1 < s) :
    sphereZeroScatteringMeanPath a s < (4 / 3) * a * s ^ 2 := by
  rw [sphereZeroScatteringMeanPath_eq_cos ha hs.le]
  have hcos : 0 < Real.cos (criticalAngle s) := cos_criticalAngle_pos hs
  have hcos3 : 0 < Real.cos (criticalAngle s) ^ 3 := pow_pos hcos 3
  have hs0 : 0 < s := by positivity
  have hfac : 0 < (4 * a / 3) * s ^ 2 := by positivity
  have hlt : (4 * a / 3) * s ^ 2 * (1 - Real.cos (criticalAngle s) ^ 3) <
      (4 * a / 3) * s ^ 2 * 1 := mul_lt_mul_of_pos_left (by linarith) hfac
  linarith

/-! ### 3. 3D Infinite Circular Cylinder of Radius `a` -/

/-- Single-pass chord length
$L(\theta_2, \phi) = \frac{2a\cos\theta_2}{1 - \sin^2\theta_2\cos^2\phi}$ inside an infinite
circular cylinder of radius $a$ at internal polar angle $\theta_2$ and azimuthal angle $\phi$. -/
noncomputable def cylinderPathLength (a θ₂ φ : ℝ) : ℝ :=
  (2 * a * Real.cos θ₂) / (1 - Real.sin θ₂ ^ 2 * Real.cos φ ^ 2)

@[simp]
theorem cylinderPathLength_apply (a θ₂ φ : ℝ) :
    cylinderPathLength a θ₂ φ =
      (2 * a * Real.cos θ₂) / (1 - Real.sin θ₂ ^ 2 * Real.cos φ ^ 2) := by rfl

theorem cylinderPathLength_def :
    cylinderPathLength =
      fun a θ₂ φ ↦ (2 * a * Real.cos θ₂) / (1 - Real.sin θ₂ ^ 2 * Real.cos φ ^ 2) := by
  ext a θ₂ φ; exact cylinderPathLength_apply a θ₂ φ

/-- Derivation of the cylinder chord length $L_{\mathrm{cylinder}}$ from the Pythagorean
relation $c^2 = h^2 + a^2$, axial displacement $h = L\sin\theta_2\cos\phi$, and law of cosines
$c^2 = L^2 + a^2 - 2aL\cos\theta_2$ for any non-axial ray ($\cos\theta_2 \ne 0$) with $L > 0$. -/
theorem cylinderPathLength_of_cosine_rule {a L h c θ₂ φ : ℝ}
    (hL : 0 < L) (hcos : Real.cos θ₂ ≠ 0)
    (hh : h = L * Real.sin θ₂ * Real.cos φ)
    (hpyth : c ^ 2 = h ^ 2 + a ^ 2)
    (hcosrule : c ^ 2 = L ^ 2 + a ^ 2 - 2 * a * L * Real.cos θ₂) :
    L = cylinderPathLength a θ₂ φ := by
  have hdenom_eq : 1 - Real.sin θ₂ ^ 2 * Real.cos φ ^ 2 =
      Real.cos θ₂ ^ 2 + (Real.sin θ₂ * Real.sin φ) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq θ₂
    have h2 := Real.sin_sq_add_cos_sq φ
    linear_combination -h1 - Real.sin θ₂ ^ 2 * h2
  have hcos_sq_pos : 0 < Real.cos θ₂ ^ 2 := sq_pos_of_ne_zero hcos
  have hsin_sq_nonneg : 0 ≤ (Real.sin θ₂ * Real.sin φ) ^ 2 := sq_nonneg _
  have hdenom_ne : 1 - Real.sin θ₂ ^ 2 * Real.cos φ ^ 2 ≠ 0 := by linarith
  have hquad : L * (L * (1 - Real.sin θ₂ ^ 2 * Real.cos φ ^ 2) - 2 * a * Real.cos θ₂) = 0 := by
    calc
      L * (L * (1 - Real.sin θ₂ ^ 2 * Real.cos φ ^ 2) - 2 * a * Real.cos θ₂)
        = (L ^ 2 + a ^ 2 - 2 * a * L * Real.cos θ₂) -
            ((L * Real.sin θ₂ * Real.cos φ) ^ 2 + a ^ 2) := by ring
      _ = c ^ 2 - (h ^ 2 + a ^ 2) := by rw [← hcosrule, ← hh]
      _ = 0 := by rw [hpyth, sub_self]
  have hlin : L * (1 - Real.sin θ₂ ^ 2 * Real.cos φ ^ 2) = 2 * a * Real.cos θ₂ := by
    rcases mul_eq_zero.mp hquad with h0 | h1
    · linarith
    · linarith
  rw [cylinderPathLength_apply, eq_div_iff hdenom_ne]
  exact hlin

/-- Zero-scattering mean path length $\langle L^0_{\mathrm{cylinder}} \rangle$ inside an
infinite circular cylinder of radius $a$ and relative refractive index $s$. -/
noncomputable def cylinderZeroScatteringMeanPath (a s : ℝ) : ℝ :=
  (s ^ 2 / Real.pi) *
    ∫ θ₂ in (0 : ℝ)..(criticalAngle s),
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        cylinderPathLength a θ₂ φ * Real.cos θ₂ * Real.sin θ₂

@[simp]
theorem cylinderZeroScatteringMeanPath_apply (a s : ℝ) :
    cylinderZeroScatteringMeanPath a s =
      (s ^ 2 / Real.pi) *
        ∫ θ₂ in (0 : ℝ)..(criticalAngle s),
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            cylinderPathLength a θ₂ φ * Real.cos θ₂ * Real.sin θ₂ := by rfl

theorem cylinderZeroScatteringMeanPath_def :
    cylinderZeroScatteringMeanPath = fun a s ↦
      (s ^ 2 / Real.pi) *
        ∫ θ₂ in (0 : ℝ)..(criticalAngle s),
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            cylinderPathLength a θ₂ φ * Real.cos θ₂ * Real.sin θ₂ := by
  ext a s; exact cylinderZeroScatteringMeanPath_apply a s

private lemma one_sub_sq_mul_cos_sq_pos {r : ℝ} (hr : |r| < 1) (φ : ℝ) :
    0 < 1 - r ^ 2 * Real.cos φ ^ 2 := by
  have ⟨hr1, hr2⟩ := abs_lt.mp hr
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hcos2 : Real.cos φ ^ 2 ≤ 1 := Real.cos_sq_le_one φ
  have hr2_nonneg : 0 ≤ r ^ 2 := sq_nonneg r
  nlinarith

private lemma continuous_inv_one_sub_sq_cos {r : ℝ} (hr : |r| < 1) :
    Continuous (fun φ : ℝ ↦ 1 / (1 - r ^ 2 * Real.cos φ ^ 2)) := by
  refine continuous_const.div (by fun_prop) fun φ ↦ ?_
  exact (one_sub_sq_mul_cos_sq_pos hr φ).ne'

private lemma quarter_azimuthal_inv_one_sub_sq_cos {r : ℝ} (hr : |r| < 1) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), 1 / (1 - r ^ 2 * Real.cos φ ^ 2) =
      Real.pi / (2 * Real.sqrt (1 - r ^ 2)) := by
  have ⟨hr1, hr2⟩ := abs_lt.mp hr
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hk_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hk_ne : Real.sqrt (1 - r ^ 2) ≠ 0 := hk_pos.ne'
  have hk_sq : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by linarith)
  set k := Real.sqrt (1 - r ^ 2)
  let G : ℝ → ℝ := fun t ↦
    if t = Real.pi / 2 then Real.pi / (2 * k) else Real.arctan (Real.tan t / k) / k
  have hG0 : G 0 = 0 := by
    have hne : (0 : ℝ) ≠ Real.pi / 2 := by linarith [Real.pi_pos]
    simp [G, hne]
  have hGpi2 : G (Real.pi / 2) = Real.pi / (2 * k) := by simp [G]
  have hcont_inner : ContinuousOn (fun t ↦ Real.arctan (Real.tan t / k) / k)
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    ((Real.continuous_arctan.comp_continuousOn
      (Real.continuousOn_tan_Ioo.div_const k)).div_const k)
  have hlim_pi2 : Tendsto (fun t ↦ Real.arctan (Real.tan t / k) / k)
      (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / (2 * k))) := by
    have h1 : Tendsto (fun t ↦ Real.tan t / k) (𝓝[<] (Real.pi / 2)) atTop :=
      Real.tendsto_tan_pi_div_two.atTop_div_const hk_pos
    have h2 : Tendsto (fun t ↦ Real.arctan (Real.tan t / k))
        (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
    have h3 : Tendsto (fun t ↦ Real.arctan (Real.tan t / k) / k)
        (𝓝[<] (Real.pi / 2)) (𝓝 ((Real.pi / 2) / k)) := h2.div_const k
    convert h3 using 2
    ring
  have hcont : ContinuousOn G (Icc 0 (Real.pi / 2)) := by
    intro x hx
    by_cases hxeq : x = Real.pi / 2
    · subst hxeq
      have hnhds : 𝓝[Icc (0 : ℝ) (Real.pi / 2)] (Real.pi / 2) ≤
          𝓝[<] (Real.pi / 2) ⊔ pure (Real.pi / 2) := by
        intro s hs_mem
        have ⟨hs_lt, hs_pure⟩ : s ∈ 𝓝[<] (Real.pi / 2) ∧ Real.pi / 2 ∈ s := hs_mem
        rw [mem_nhdsWithin] at hs_lt ⊢
        rcases hs_lt with ⟨u, hu_open, hu_mem, hu_sub⟩
        refine ⟨u, hu_open, hu_mem, fun y hy ↦ ?_⟩
        by_cases hyeq : y = Real.pi / 2
        · subst hyeq
          exact hs_pure
        · exact hu_sub ⟨hy.1, lt_of_le_of_ne hy.2.2 hyeq⟩
      refine Tendsto.mono_left ?_ hnhds
      refine Filter.Tendsto.sup ?_ ?_
      · rw [hGpi2]
        refine hlim_pi2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hne : t ≠ Real.pi / 2 := ne_of_lt ht
        simp [G, hne]
      · exact tendsto_pure_nhds G (Real.pi / 2)
    · have hx_ioo : x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hx.1, Real.pi_pos], lt_of_le_of_ne hx.2 hxeq⟩
      have hcat : ContinuousAt (fun t ↦ Real.arctan (Real.tan t / k) / k) x :=
        hcont_inner.continuousAt (Ioo_mem_nhds hx_ioo.1 hx_ioo.2)
      have hev : (fun t ↦ Real.arctan (Real.tan t / k) / k) =ᶠ[𝓝 x] G := by
        filter_upwards [isOpen_ne.mem_nhds hxeq] with t ht
        simp [G, ht]
      exact (hcat.congr_of_eventuallyEq hev.symm).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt G (1 / (1 - r ^ 2 * Real.cos x ^ 2)) x := by
    intro x hx
    have hx_ioo : x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hcos_ne : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo hx_ioo).ne'
    have h1 := ((Real.hasDerivAt_arctan (Real.tan x / k)).comp x
      ((Real.hasDerivAt_tan hcos_ne).div_const k)).div_const k
    have hval : 1 / (1 + (Real.tan x / k) ^ 2) * ((1 / Real.cos x ^ 2) / k) / k =
        1 / (1 - r ^ 2 * Real.cos x ^ 2) := by
      have hden_alg : k ^ 2 * Real.cos x ^ 2 + Real.sin x ^ 2 = 1 - r ^ 2 * Real.cos x ^ 2 := by
        have htrig := Real.sin_sq_add_cos_sq x
        linear_combination Real.cos x ^ 2 * hk_sq + htrig
      have hden_ne : k ^ 2 * Real.cos x ^ 2 + Real.sin x ^ 2 ≠ 0 := by
        rw [hden_alg]
        exact (one_sub_sq_mul_cos_sq_pos hr x).ne'
      rw [← hden_alg, Real.tan_eq_sin_div_cos]
      have hsub : 1 + (Real.sin x / Real.cos x / k) ^ 2 =
          (k ^ 2 * Real.cos x ^ 2 + Real.sin x ^ 2) / (k ^ 2 * Real.cos x ^ 2) := by
        field_simp [hk_ne, hcos_ne]
      rw [hsub]
      field_simp [hk_ne, hcos_ne, hden_ne]
    have h1' : HasDerivAt (fun t ↦ Real.arctan (Real.tan t / k) / k)
        (1 / (1 - r ^ 2 * Real.cos x ^ 2)) x := by
      rw [← hval]
      exact h1
    have hev : (fun t ↦ Real.arctan (Real.tan t / k) / k) =ᶠ[𝓝 x] G := by
      filter_upwards [isOpen_ne.mem_nhds hx.2.ne] with t ht
      simp [G, ht]
    exact h1'.congr_of_eventuallyEq hev.symm
  rw [integral_eq_sub_of_hasDerivAt_of_le (by linarith [Real.pi_pos]) hcont hderiv
    ((continuous_inv_one_sub_sq_cos hr).intervalIntegrable _ _), hGpi2, hG0, sub_zero]

private lemma half_azimuthal_inv_one_sub_sq_cos {r : ℝ} (hr : |r| < 1) :
    ∫ φ in (0 : ℝ)..Real.pi, 1 / (1 - r ^ 2 * Real.cos φ ^ 2) =
      Real.pi / Real.sqrt (1 - r ^ 2) := by
  let f : ℝ → ℝ := fun φ ↦ 1 / (1 - r ^ 2 * Real.cos φ ^ 2)
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun a b ↦ (continuous_inv_one_sub_sq_cos hr).intervalIntegrable a b
  have hq1 : ∫ φ in (0 : ℝ)..(Real.pi / 2), f φ = Real.pi / (2 * Real.sqrt (1 - r ^ 2)) :=
    quarter_azimuthal_inv_one_sub_sq_cos hr
  have hq2 : ∫ φ in (Real.pi / 2)..Real.pi, f φ = Real.pi / (2 * Real.sqrt (1 - r ^ 2)) := by
    have hsub := integral_comp_sub_left f Real.pi (a := 0) (b := Real.pi / 2)
    have hpi_sub : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [hpi_sub, sub_zero] at hsub
    have hsymm : (fun u ↦ f (Real.pi - u)) = f := by
      ext u
      simp [f, Real.cos_pi_sub]
    rw [hsymm, hq1] at hsub
    exact hsub.symm
  rw [← integral_add_adjacent_intervals (hf_int 0 (Real.pi / 2)) (hf_int (Real.pi / 2) Real.pi),
    hq1, hq2]
  ring

/-- Azimuthal integral identity for $|r| < 1$:
$\int_0^{2\pi} \frac{\mathrm{d}\phi}{1 - r^2 \cos^2\phi} = \frac{2\pi}{\sqrt{1 - r^2}}$. -/
theorem azimuthal_inv_one_sub_sq_cos {r : ℝ} (hr : |r| < 1) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), 1 / (1 - r ^ 2 * Real.cos φ ^ 2) =
      2 * Real.pi / Real.sqrt (1 - r ^ 2) := by
  let f : ℝ → ℝ := fun φ ↦ 1 / (1 - r ^ 2 * Real.cos φ ^ 2)
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun a b ↦ (continuous_inv_one_sub_sq_cos hr).intervalIntegrable a b
  have hh1 : ∫ φ in (0 : ℝ)..Real.pi, f φ = Real.pi / Real.sqrt (1 - r ^ 2) :=
    half_azimuthal_inv_one_sub_sq_cos hr
  have hh2 : ∫ φ in Real.pi..(2 * Real.pi), f φ = Real.pi / Real.sqrt (1 - r ^ 2) := by
    have hadd := integral_comp_add_left f Real.pi (a := 0) (b := Real.pi)
    have h2pi : Real.pi + Real.pi = 2 * Real.pi := by ring
    rw [add_zero, h2pi] at hadd
    have hsymm : (fun u ↦ f (Real.pi + u)) = f := by
      ext u
      simp only [f, add_comm Real.pi u, Real.cos_add_pi, neg_sq]
    rw [hsymm, hh1] at hadd
    exact hadd.symm
  rw [← integral_add_adjacent_intervals (hf_int 0 Real.pi) (hf_int Real.pi (2 * Real.pi)),
    hh1, hh2]
  ring

private lemma cylinder_inner_azimuthal_integral {a θ₂ : ℝ}
    (hθ₀ : 0 < θ₂) (hθ₂ : θ₂ < Real.pi / 2) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), cylinderPathLength a θ₂ φ * Real.cos θ₂ * Real.sin θ₂) =
      2 * Real.pi * a * Real.sin (2 * θ₂) := by
  have hcos_pos : 0 < Real.cos θ₂ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₂⟩
  have hsin_nonneg : 0 ≤ Real.sin θ₂ :=
    Real.sin_nonneg_of_mem_Icc ⟨hθ₀.le, by linarith [Real.pi_pos]⟩
  have hsin_lt_one : Real.sin θ₂ < 1 := by
    have hsq : Real.sin θ₂ ^ 2 < 1 := by
      have h := Real.sin_sq_add_cos_sq θ₂
      have hcos2 : 0 < Real.cos θ₂ ^ 2 := sq_pos_of_pos hcos_pos
      linarith
    nlinarith
  have habs : |Real.sin θ₂| < 1 := abs_lt.mpr ⟨by linarith, hsin_lt_one⟩
  have heq : (fun φ ↦ cylinderPathLength a θ₂ φ * Real.cos θ₂ * Real.sin θ₂) =
      fun φ ↦ (2 * a * Real.cos θ₂ ^ 2 * Real.sin θ₂) *
        (1 / (1 - Real.sin θ₂ ^ 2 * Real.cos φ ^ 2)) := by
    ext φ
    simp only [cylinderPathLength_apply]
    ring
  rw [heq, intervalIntegral.integral_const_mul, azimuthal_inv_one_sub_sq_cos habs]
  have hsqrt : Real.sqrt (1 - Real.sin θ₂ ^ 2) = Real.cos θ₂ := by
    rw [← Real.cos_sq' θ₂, Real.sqrt_sq hcos_pos.le]
  rw [hsqrt, Real.sin_two_mul]
  field_simp [hcos_pos.ne']

/-- Exact $s$-independent zero-scattering mean path length inside an infinite circular cylinder
of radius $a > 0$ for $s \ge 1$:
$\langle L^0_{\mathrm{cylinder}} \rangle = 2a$. -/
theorem cylinderZeroScatteringMeanPath_eq {a s : ℝ} (ha : 0 < a) (hs : 1 ≤ s) :
    cylinderZeroScatteringMeanPath a s = 2 * a := by
  rw [cylinderZeroScatteringMeanPath_apply]
  have hae : ∀ᵐ θ₂ ∂volume, θ₂ ∈ uIoc 0 (criticalAngle s) →
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        cylinderPathLength a θ₂ φ * Real.cos θ₂ * Real.sin θ₂) =
        2 * Real.pi * a * Real.sin (2 * θ₂) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (criticalAngle s))] with θ₂ hθ₂_ne hθ₂
    rw [uIoc_of_le (criticalAngle_nonneg hs)] at hθ₂
    have hlt_crit : θ₂ < criticalAngle s := lt_of_le_of_ne hθ₂.2 hθ₂_ne
    have hlt_pi2 : θ₂ < Real.pi / 2 := hlt_crit.trans_le (criticalAngle_le_pi_div_two hs)
    exact cylinder_inner_azimuthal_integral hθ₂.1 hlt_pi2
  rw [intervalIntegral.integral_congr_ae hae]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (criticalAngle s),
      HasDerivAt (fun t ↦ -Real.pi * a * Real.cos (2 * t))
        (2 * Real.pi * a * Real.sin (2 * x)) x := by
    intro x _
    have h1 := ((Real.hasDerivAt_cos (2 * x)).comp x
      ((hasDerivAt_id x).const_mul 2)).const_mul (-Real.pi * a)
    simp only [Function.comp_apply] at h1
    convert h1 using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hcos2 : Real.cos (2 * criticalAngle s) = 1 - 2 / s ^ 2 := by
    rw [Real.cos_two_mul', Real.cos_sq', sin_criticalAngle hs]
    ring
  rw [mul_zero, Real.cos_zero, hcos2]
  have ha0 : a ≠ 0 := ha.ne'
  have hs0 : s ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [ha0, hs0, hpi]
  ring

/-- Strict inequality $\langle L^0_{\mathrm{cylinder}} \rangle < 2as^2$ between the
zero-scattering and scattering mean path lengths in an infinite circular cylinder for
$a > 0$ and $s > 1$. -/
theorem cylinderZeroScatteringMeanPath_lt_scattering {a s : ℝ} (ha : 0 < a) (hs : 1 < s) :
    cylinderZeroScatteringMeanPath a s < 2 * a * s ^ 2 := by
  rw [cylinderZeroScatteringMeanPath_eq ha hs.le]
  have hs2 : 1 < s ^ 2 := one_lt_pow₀ hs (by norm_num)
  nlinarith

end

end Papers.arxiv_2107_05308
