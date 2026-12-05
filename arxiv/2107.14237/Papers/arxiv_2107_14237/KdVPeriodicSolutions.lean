module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Karczewska, Piotr Rozmej, "Inverted
   solutions of KdV-type and Gardner equations", arXiv:2107.14237,
   https://arxiv.org/abs/2107.14237, DOI: https://doi.org/10.12693/APhysPolA.140.445. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14237.KdVSolutions
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic Cnoidal and Khare-Saxena Superposition KdV Solutions

Formalization of the periodic parts of Section 1.1 (`main.tex:76-88, 103`) of Anna Karczewska and
Piotr Rozmej, *"Inverted solutions of KdV-type and Gardner equations"* (`arXiv:2107.14237v1`),
under standard Lean axioms:

1. Periodic cnoidal wave solutions (``, `main.tex:52, 76-81, 103`): exact fixed-,
   unit-speed, and constant-velocity moving-frame KdV proofs, non-constancy, profile and
   physical-space volume conservation (including inverted waves) over one wavelength, and inversion
   symmetry.
2. Khare-Saxena superposition periodic solutions (``, `main.tex:52, 83-88, 103`): full
   analytical fixed-, unit-speed, and constant-velocity moving-frame KdV proofs, non-constancy,
   profile and physical-space volume conservation (including inverted waves) over one wavelength,
   and inversion symmetry.
-/

public section

namespace Papers.arxiv_2107_14237

open TauCeti.Real

/-! ### 1. Periodic cnoidal wave solution (``, `main.tex:76-81, 103`) -/

/-- Wavenumber $B = \sqrt{\frac{3\alpha}{4\beta}\frac{A}{m}}$ (``, `main.tex:78`). -/
noncomputable def kdvCnoidalB (α β A m : ℝ) : ℝ := Real.sqrt ((3 * α / (4 * β)) * (A / m))

theorem kdvCnoidalB_def (α β A m : ℝ) :
    kdvCnoidalB α β A m = Real.sqrt ((3 * α / (4 * β)) * (A / m)) := by rfl

@[simp]
theorem kdvCnoidalB_neg (α β A m : ℝ) : kdvCnoidalB (-α) β (-A) m = kdvCnoidalB α β A m := by
  rw [kdvCnoidalB_def, kdvCnoidalB_def]; congr 1; ring

/-- Phase velocity $v$ of the KdV cnoidal wave (``, `main.tex:78`). -/
noncomputable def kdvCnoidalVel (α A m : ℝ) : ℝ :=
  1 + (α / 2) * (A / m) * (2 - m - 3 * (legendreEc (Real.sqrt m) / legendreK (Real.sqrt m)))

theorem kdvCnoidalVel_def (α A m : ℝ) :
    kdvCnoidalVel α A m =
      1 + (α / 2) * (A / m) *
        (2 - m - 3 * (legendreEc (Real.sqrt m) / legendreK (Real.sqrt m))) := by rfl

@[simp]
theorem kdvCnoidalVel_neg (α A m : ℝ) : kdvCnoidalVel (-α) (-A) m = kdvCnoidalVel α A m := by
  rw [kdvCnoidalVel_def, kdvCnoidalVel_def]; ring

/-- Volume-conserving offset $D$ of the KdV cnoidal wave (``, `main.tex:78-80`). -/
noncomputable def kdvCnoidalD (A m : ℝ) : ℝ :=
  -(A / m) * (legendreEc (Real.sqrt m) / legendreK (Real.sqrt m) + m - 1)

theorem kdvCnoidalD_def (A m : ℝ) :
    kdvCnoidalD A m =
      -(A / m) * (legendreEc (Real.sqrt m) / legendreK (Real.sqrt m) + m - 1) := by rfl

@[simp]
theorem kdvCnoidalD_neg (A m : ℝ) : kdvCnoidalD (-A) m = -kdvCnoidalD A m := by
  rw [kdvCnoidalD_def, kdvCnoidalD_def]; ring

/-- Periodic cnoidal wave $u(x, t) = A\,\mathrm{cn}^2(B(x - vt), m) + D$ (``). -/
noncomputable def kdvCnoidalWave (α β A m : ℝ) (x t : ℝ) : ℝ :=
  travellingWave A (kdvCnoidalB α β A m) (kdvCnoidalVel α A m) (kdvCnoidalD A m)
    (fun θ ↦ jacobiCn (Real.sqrt m) θ ^ 2) x t

theorem kdvCnoidalWave_def (α β A m x t : ℝ) :
    kdvCnoidalWave α β A m x t =
      A * jacobiCn (Real.sqrt m) (kdvCnoidalB α β A m * (x - kdvCnoidalVel α A m * t)) ^ 2 +
        kdvCnoidalD A m := by simp [kdvCnoidalWave]

/-- Simultaneous sign reversal $(A, \alpha) \mapsto (-A, -\alpha)$ inverts `kdvCnoidalWave`. -/
@[simp]
theorem kdvCnoidalWave_neg (α β A m : ℝ) :
    kdvCnoidalWave (-α) β (-A) m = invertWave (kdvCnoidalWave α β A m) := by
  unfold kdvCnoidalWave
  rw [kdvCnoidalB_neg, kdvCnoidalVel_neg, kdvCnoidalD_neg, travellingWave_neg_amp_offset]

/-- First derivative of $\mathrm{cn}(k, \theta)^2$. -/
theorem hasDerivAt_jacobiCn_sq {k : ℝ} (hk : k ^ 2 < 1) (θ : ℝ) :
    HasDerivAt (fun y ↦ jacobiCn k y ^ 2) (-2 * jacobiSn k θ * jacobiCn k θ * jacobiDn k θ) θ :=
  ((hasDerivAt_jacobiCn hk θ).pow 2).congr_deriv (by ring)

/-- Second derivative of $\mathrm{cn}(k, \theta)^2$. -/
theorem hasDerivAt_jacobiCn_sq_deriv1 {k : ℝ} (hk : k ^ 2 < 1) (θ : ℝ) :
    HasDerivAt (fun y ↦ -2 * jacobiSn k y * jacobiCn k y * jacobiDn k y)
      (2 * (1 - k ^ 2) + (8 * k ^ 2 - 4) * jacobiCn k θ ^ 2 - 6 * k ^ 2 * jacobiCn k θ ^ 4) θ := by
  have hd := (((hasDerivAt_jacobiSn hk θ).const_mul (-2)).mul (hasDerivAt_jacobiCn hk θ)).mul
    (hasDerivAt_jacobiDn hk θ)
  refine hd.congr_deriv ?_; simp only [Pi.mul_apply]
  have hsn : jacobiSn k θ ^ 2 = 1 - jacobiCn k θ ^ 2 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq k θ]
  have hdn : jacobiDn k θ ^ 2 = 1 - k ^ 2 * jacobiSn k θ ^ 2 := jacobiDn_sq hk.le θ
  linear_combination (-2 * jacobiCn k θ ^ 2 + 2 * jacobiSn k θ ^ 2) * hdn +
    (2 - 2 * k ^ 2 + 6 * k ^ 2 * jacobiCn k θ ^ 2 - 2 * k ^ 2 * jacobiSn k θ ^ 2) * hsn

/-- Third derivative of $\mathrm{cn}(k, \theta)^2$. -/
theorem hasDerivAt_jacobiCn_sq_deriv2 {k : ℝ} (hk : k ^ 2 < 1) (θ : ℝ) :
    HasDerivAt (fun y ↦ 2 * (1 - k ^ 2) + (8 * k ^ 2 - 4) * jacobiCn k y ^ 2 -
        6 * k ^ 2 * jacobiCn k y ^ 4)
      ((8 * k ^ 2 - 4 - 12 * k ^ 2 * jacobiCn k θ ^ 2) *
        (-2 * jacobiSn k θ * jacobiCn k θ * jacobiDn k θ)) θ := by
  have h1 := hasDerivAt_jacobiCn_sq hk θ
  rw [show (fun y : ℝ ↦ 2 * (1 - k ^ 2) + (8 * k ^ 2 - 4) * jacobiCn k y ^ 2 -
      6 * k ^ 2 * jacobiCn k y ^ 4) = fun y ↦ 2 * (1 - k ^ 2) +
      (8 * k ^ 2 - 4) * jacobiCn k y ^ 2 - 6 * k ^ 2 * (jacobiCn k y ^ 2) ^ 2 by ext y; ring]
  exact (((h1.const_mul (8 * k ^ 2 - 4)).const_add (2 * (1 - k ^ 2))).sub
    ((h1.pow 2).const_mul (6 * k ^ 2))).congr_deriv (by ring)

/-- $\mathrm{cn}(k, \cdot)^2$ is $C^3$ for $k^2 < 1$. -/
theorem contDiff_jacobiCn_sq {k : ℝ} (hk : k ^ 2 < 1) :
    ContDiff ℝ 3 (fun θ ↦ jacobiCn k θ ^ 2) :=
  contDiff_three_of_hasDerivAt (hasDerivAt_jacobiCn_sq hk) (hasDerivAt_jacobiCn_sq_deriv1 hk)
    (hasDerivAt_jacobiCn_sq_deriv2 hk) <| by
    have := continuous_jacobiSn k; have := continuous_jacobiCn k; have := continuous_jacobiDn k
    fun_prop

/-- The periodic cnoidal wave (``, `main.tex:77-80`) is a classical KdV solution. -/
theorem isKdVSolution_kdvCnoidalWave {α β A m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hβ : β ≠ 0) (hB : 0 ≤ (3 * α / (4 * β)) * (A / m)) :
    IsKdVSolution α β (kdvCnoidalWave α β A m) := by
  have hksq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
  have hk : Real.sqrt m ^ 2 < 1 := by rwa [hksq]
  rw [isKdVSolution_iff]
  refine ⟨fun x t ↦ differentiableAt_travellingWave_time A _ _ _ (hasDerivAt_jacobiCn_sq hk) x t,
    fun t ↦ contDiff_travellingWave_space A _ _ _ (contDiff_jacobiCn_sq hk) t, fun x t ↦ ?_⟩
  unfold kdvCnoidalWave
  rw [kdvResidual_def, timeDeriv_travellingWave A _ _ _ (hasDerivAt_jacobiCn_sq hk) x t,
    spaceDeriv_travellingWave A _ _ _ (hasDerivAt_jacobiCn_sq hk) x t,
    spaceIteratedDeriv_three_travellingWave A _ _ _ (hasDerivAt_jacobiCn_sq hk)
      (hasDerivAt_jacobiCn_sq_deriv1 hk) (hasDerivAt_jacobiCn_sq_deriv2 hk) x t,
    travellingWave_apply, kdvCnoidalVel_def, kdvCnoidalD_def]
  have hfac : kdvCnoidalB α β A m ^ 3 = kdvCnoidalB α β A m * ((3 * α / (4 * β)) * (A / m)) := by
    rw [pow_succ', kdvCnoidalB_def, Real.sq_sqrt hB]
  rw [hfac, hksq]; field_simp [hβ, hm0.ne']; ring

/-- The periodic cnoidal wave is a classical solution of the moving-frame KdV equation
(``, ``). -/
theorem isKdVMovingSolution_kdvCnoidalWave {α β A m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hβ : β ≠ 0) (hB : 0 ≤ (3 * α / (4 * β)) * (A / m)) :
    IsKdVMovingSolution α β (toMovingFrame (kdvCnoidalWave α β A m)) := by
  have hk : Real.sqrt m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0.le]
  exact (isKdVMovingSolution_toMovingFrame_iff
    (differentiable_travellingWave_uncurry A _ _ _ (hasDerivAt_jacobiCn_sq hk))).2
    (isKdVSolution_kdvCnoidalWave hm0 hm1 hβ hB)

/-- Inversion symmetry (`main.tex:103`) of the periodic cnoidal wave (``) in the
fixed reference frame: `kdvCnoidalWave (-α) β (-A) m` (which equals
`invertWave (kdvCnoidalWave α β A m)` by `kdvCnoidalWave_neg`) solves the fixed-frame KdV
equation with parameter $-\alpha$. -/
theorem isKdVSolution_invertWave_cnoidal {α β A m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hβ : β ≠ 0) (hB : 0 ≤ (3 * α / (4 * β)) * (A / m)) :
    IsKdVSolution (-α) β (kdvCnoidalWave (-α) β (-A) m) :=
  kdvCnoidalWave_neg α β A m ▸
    isKdVSolution_invertWave (isKdVSolution_kdvCnoidalWave hm0 hm1 hβ hB)

/-- Moving-frame inversion symmetry (`main.tex:91, 103`) of the periodic cnoidal wave
(``, ``): `toMovingFrame (kdvCnoidalWave (-α) β (-A) m)` (which
equals `invertWave (toMovingFrame (kdvCnoidalWave α β A m))`) solves the moving-frame KdV
equation with parameter $-\alpha$. -/
theorem isKdVMovingSolution_invertWave_cnoidal {α β A m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hβ : β ≠ 0) (hB : 0 ≤ (3 * α / (4 * β)) * (A / m)) :
    IsKdVMovingSolution (-α) β (toMovingFrame (kdvCnoidalWave (-α) β (-A) m)) :=
  kdvCnoidalWave_neg α β A m ▸ toMovingFrame_invertWave (kdvCnoidalWave α β A m) ▸
    isKdVMovingSolution_invertWave (isKdVMovingSolution_kdvCnoidalWave hm0 hm1 hβ hB)

/-- The periodic cnoidal wave in any constant-velocity moving frame solves
`IsKdVVelMovingSolution c α β` (``, `main.tex:52`). -/
theorem isKdVVelMovingSolution_kdvCnoidalWave {c α β A m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hβ : β ≠ 0) (hB : 0 ≤ (3 * α / (4 * β)) * (A / m)) :
    IsKdVVelMovingSolution c α β (toMovingFrameVel c (kdvCnoidalWave α β A m)) := by
  have hk : Real.sqrt m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0.le]
  exact (isKdVVelMovingSolution_toMovingFrameVel_iff
    (differentiable_travellingWave_uncurry A _ _ _ (hasDerivAt_jacobiCn_sq hk))).2
    (isKdVSolution_kdvCnoidalWave hm0 hm1 hβ hB)

/-- Constant-velocity moving-frame inversion symmetry (`main.tex:52, 103`) of the periodic cnoidal
wave (``): `toMovingFrameVel c (kdvCnoidalWave (-α) β (-A) m)` (which equals
`invertWave (toMovingFrameVel c (kdvCnoidalWave α β A m))`) solves `IsKdVVelMovingSolution` with
parameter $-\alpha$. -/
theorem isKdVVelMovingSolution_invertWave_cnoidal {c α β A m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hβ : β ≠ 0) (hB : 0 ≤ (3 * α / (4 * β)) * (A / m)) :
    IsKdVVelMovingSolution c (-α) β (toMovingFrameVel c (kdvCnoidalWave (-α) β (-A) m)) :=
  kdvCnoidalWave_neg α β A m ▸ toMovingFrameVel_invertWave c (kdvCnoidalWave α β A m) ▸
    isKdVVelMovingSolution_invertWave (isKdVVelMovingSolution_kdvCnoidalWave hm0 hm1 hβ hB)

/-- For $A \neq 0$ and $\frac{3\alpha A}{4\beta m} > 0$, `kdvCnoidalWave` is non-constant. -/
theorem kdvCnoidalWave_nonconstant {α β A m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hA : A ≠ 0) (hB : 0 < (3 * α / (4 * β)) * (A / m)) (t : ℝ) :
    kdvCnoidalWave α β A m (kdvCnoidalVel α A m * t) t ≠
      kdvCnoidalWave α β A m
        (kdvCnoidalVel α A m * t + legendreK (Real.sqrt m) / kdvCnoidalB α β A m) t := by
  have hk : Real.sqrt m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0.le]
  have hBne : kdvCnoidalB α β A m ≠ 0 := (Real.sqrt_pos.2 hB).ne'
  rw [kdvCnoidalWave_def, kdvCnoidalWave_def]
  have h0 : kdvCnoidalB α β A m * (kdvCnoidalVel α A m * t - kdvCnoidalVel α A m * t) = 0 := by ring
  have h1 : kdvCnoidalB α β A m *
      (kdvCnoidalVel α A m * t + legendreK (Real.sqrt m) / kdvCnoidalB α β A m -
        kdvCnoidalVel α A m * t) = legendreK (Real.sqrt m) := by field_simp [hBne]; ring
  rw [h0, h1, jacobiCn_zero, jacobiCn_legendreK hk]; intro heq; exact hA (by linarith)

private lemma hasDerivAt_legendreE_jacobiAm {k : ℝ} (hk : k ^ 2 < 1) (θ : ℝ) :
    HasDerivAt (fun y ↦ legendreE (jacobiAm k y) k) (jacobiDn k θ ^ 2) θ := by
  refine ((hasDerivAt_legendreE k (jacobiAm k θ)).comp θ (hasDerivAt_jacobiAm hk θ)).congr_deriv ?_
  rw [← jacobiSn_def, ← Real.sqrt_eq_rpow, ← jacobiDn_def, sq]

/-- Fundamental period integral $\int_0^{2K(k)} \mathrm{dn}(k, \theta)^2\,d\theta = 2 E(k)$. -/
theorem integral_jacobiDn_sq_period {k : ℝ} (hk : k ^ 2 < 1) :
    (∫ θ in (0 : ℝ)..(2 * legendreK k), jacobiDn k θ ^ 2) = 2 * legendreEc k := by
  have hint : IntervalIntegrable (fun θ ↦ jacobiDn k θ ^ 2) MeasureTheory.volume
      0 (2 * legendreK k) := ((continuous_jacobiDn k).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ hasDerivAt_legendreE_jacobiAm hk θ) hint,
    show jacobiAm k (2 * legendreK k) = Real.pi by
      simpa [jacobiAm_zero] using jacobiAm_add_two_mul_legendreK hk 0,
    show legendreE Real.pi k = 2 * legendreEc k by
      simpa [legendreE_zero] using legendreE_add_pi 0 k,
    jacobiAm_zero, legendreE_zero, sub_zero]

/-- Volume conservation for the cnoidal wave (`main.tex:80`) over $[0, 2K(\sqrt{m})]$. -/
theorem integral_kdvCnoidalProfile_period_eq_zero {A m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    (∫ θ in (0 : ℝ)..(2 * legendreK (Real.sqrt m)),
      (A * jacobiCn (Real.sqrt m) θ ^ 2 + kdvCnoidalD A m)) = 0 := by
  have hk : Real.sqrt m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0.le]
  have hK : legendreK (Real.sqrt m) ≠ 0 := (legendreK_pos hk).ne'
  have hfun : (fun θ ↦ A * jacobiCn (Real.sqrt m) θ ^ 2 + kdvCnoidalD A m) =
      fun θ ↦ (A / m) * jacobiDn (Real.sqrt m) θ ^ 2 -
        (A / m) * (legendreEc (Real.sqrt m) / legendreK (Real.sqrt m)) := by
    ext θ
    have hsn : jacobiSn (Real.sqrt m) θ ^ 2 = 1 - jacobiCn (Real.sqrt m) θ ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq (Real.sqrt m) θ]
    have hdn : jacobiDn (Real.sqrt m) θ ^ 2 = 1 - m * jacobiSn (Real.sqrt m) θ ^ 2 := by
      simpa [Real.sq_sqrt hm0.le] using jacobiDn_sq hk.le θ
    rw [kdvCnoidalD_def, hdn, hsn]; field_simp [hm0.ne']; ring
  have hint : IntervalIntegrable (fun θ ↦ (A / m) * jacobiDn (Real.sqrt m) θ ^ 2)
      MeasureTheory.volume 0 (2 * legendreK (Real.sqrt m)) :=
    (continuous_const.mul ((continuous_jacobiDn _).pow 2)).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_sub hint intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_jacobiDn_sq_period hk,
    intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hm0.ne', hK]; ring

/-- Physical-space volume conservation for `kdvCnoidalWave` (`main.tex:80`) over one spatial
wavelength $[x_0, x_0 + 2K(\sqrt{m}) / B]$. -/
theorem integral_kdvCnoidalWave_period_eq_zero {α β A m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hB : kdvCnoidalB α β A m ≠ 0) (x₀ t : ℝ) :
    (∫ x in x₀..(x₀ + 2 * legendreK (Real.sqrt m) / kdvCnoidalB α β A m),
      kdvCnoidalWave α β A m x t) = 0 := by
  have hk : Real.sqrt m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0.le]
  let B := kdvCnoidalB α β A m
  let v := kdvCnoidalVel α A m
  let f : ℝ → ℝ := fun θ ↦ A * jacobiCn (Real.sqrt m) θ ^ 2 + kdvCnoidalD A m
  have hper : Function.Periodic f (2 * legendreK (Real.sqrt m)) := fun θ ↦ by
    simp only [f, jacobiCn_antiperiodic hk θ, neg_sq]
  have hrew : (fun x ↦ kdvCnoidalWave α β A m x t) = fun x ↦ f (B * x - B * v * t) := by
    ext x; simp only [kdvCnoidalWave_def, f, B, v]; congr 2; ring
  have hBB : B * (2 * legendreK (Real.sqrt m) / B) = 2 * legendreK (Real.sqrt m) :=
    mul_div_cancel₀ _ hB
  have hupper : B * (x₀ + 2 * legendreK (Real.sqrt m) / B) - B * v * t =
      (B * x₀ - B * v * t) + 2 * legendreK (Real.sqrt m) := by linear_combination hBB
  have hint := intervalIntegral.integral_comp_mul_sub (c := B) (d := B * v * t) (f := f)
    (a := x₀) (b := x₀ + 2 * legendreK (Real.sqrt m) / B) hB
  rw [hrew, hint, hupper,
    hper.intervalIntegral_add_eq (B * x₀ - B * v * t) 0, zero_add,
    integral_kdvCnoidalProfile_period_eq_zero hm0 hm1, smul_zero]

private lemma intervalIntegral_max_zero_eq_of_integral_eq_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hint : (∫ x in a..b, f x) = 0) :
    (∫ x in a..b, max (f x) 0) = ∫ x in a..b, max (-f x) 0 := by
  have hfun : f = fun x ↦ max (f x) 0 - max (-f x) 0 := by
    ext x
    rcases le_total (f x) 0 with hx | hx <;> simp [hx]
  have hint1 : IntervalIntegrable (fun x ↦ max (f x) 0) MeasureTheory.volume a b :=
    (hf.max continuous_const).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun x ↦ max (-f x) 0) MeasureTheory.volume a b :=
    (hf.neg.max continuous_const).intervalIntegrable a b
  rw [hfun, intervalIntegral.integral_sub hint1 hint2, sub_eq_zero] at hint
  exact hint

/-- Physical-space volume conservation (`main.tex:80`) for `kdvCnoidalWave` over one spatial
wavelength $[x_0, x_0 + 2K(\sqrt{m}) / B]$: the volume of the elevated part equals the volume of
its lowered part. -/
theorem integral_posPart_eq_negPart_kdvCnoidalWave {α β A m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hB : kdvCnoidalB α β A m ≠ 0) (x₀ t : ℝ) :
    (∫ x in x₀..(x₀ + 2 * legendreK (Real.sqrt m) / kdvCnoidalB α β A m),
      max (kdvCnoidalWave α β A m x t) 0) =
      ∫ x in x₀..(x₀ + 2 * legendreK (Real.sqrt m) / kdvCnoidalB α β A m),
        max (-kdvCnoidalWave α β A m x t) 0 := by
  refine intervalIntegral_max_zero_eq_of_integral_eq_zero ?_
    (integral_kdvCnoidalWave_period_eq_zero hm0 hm1 hB x₀ t)
  simp only [kdvCnoidalWave_def]
  have := continuous_jacobiCn (Real.sqrt m)
  fun_prop

/-- Physical-space volume conservation (`main.tex:80, 103`) for the inverted cnoidal wave
`invertWave (kdvCnoidalWave α β A m)` over one spatial wavelength
$[x_0, x_0 + 2K(\sqrt{m}) / B]$: the volume of the elevated part equals the volume of its lowered
part. -/
theorem integral_posPart_eq_negPart_invertWave_cnoidal {α β A m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hB : kdvCnoidalB α β A m ≠ 0) (x₀ t : ℝ) :
    (∫ x in x₀..(x₀ + 2 * legendreK (Real.sqrt m) / kdvCnoidalB α β A m),
      max (invertWave (kdvCnoidalWave α β A m) x t) 0) =
      ∫ x in x₀..(x₀ + 2 * legendreK (Real.sqrt m) / kdvCnoidalB α β A m),
        max (-invertWave (kdvCnoidalWave α β A m) x t) 0 := by
  simp only [invertWave_apply, neg_neg]
  exact (integral_posPart_eq_negPart_kdvCnoidalWave hm0 hm1 hB x₀ t).symm

/-! ### 2. Khare-Saxena superposition periodic solutions (``, `main.tex:83-88, 103`) -/

/-- Wavenumber $B = \sqrt{\frac{3\alpha}{4\beta}A}$ of the superposition wave (``). -/
noncomputable def kdvSuperpositionB (α β A : ℝ) : ℝ := Real.sqrt ((3 * α / (4 * β)) * A)

theorem kdvSuperpositionB_def (α β A : ℝ) :
    kdvSuperpositionB α β A = Real.sqrt ((3 * α / (4 * β)) * A) := by rfl

@[simp]
theorem kdvSuperpositionB_neg (α β A : ℝ) :
    kdvSuperpositionB (-α) β (-A) = kdvSuperpositionB α β A := by
  rw [kdvSuperpositionB_def, kdvSuperpositionB_def]; congr 1; ring

/-- Mean-level offset $D = -\frac{A}{2}\frac{E(m)}{K(m)}$ (``, `main.tex:85-87`). -/
noncomputable def kdvSuperpositionD (A m : ℝ) : ℝ :=
  -(A / 2) * (legendreEc (Real.sqrt m) / legendreK (Real.sqrt m))

theorem kdvSuperpositionD_def (A m : ℝ) :
    kdvSuperpositionD A m =
      -(A / 2) * (legendreEc (Real.sqrt m) / legendreK (Real.sqrt m)) := by rfl

@[simp]
theorem kdvSuperpositionD_neg (A m : ℝ) : kdvSuperpositionD (-A) m = -kdvSuperpositionD A m := by
  rw [kdvSuperpositionD_def, kdvSuperpositionD_def]; ring

/-- Phase velocity of the Khare-Saxena superposition solution (``, `main.tex:87`). -/
noncomputable def kdvSuperpositionVel (α A m : ℝ) : ℝ :=
  1 + (α * A / 8) * (5 - m - 6 * (legendreEc (Real.sqrt m) / legendreK (Real.sqrt m)))

theorem kdvSuperpositionVel_def (α A m : ℝ) :
    kdvSuperpositionVel α A m =
      1 + (α * A / 8) *
        (5 - m - 6 * (legendreEc (Real.sqrt m) / legendreK (Real.sqrt m))) := by rfl

@[simp]
theorem kdvSuperpositionVel_neg (α A m : ℝ) :
    kdvSuperpositionVel (-α) (-A) m = kdvSuperpositionVel α A m := by
  rw [kdvSuperpositionVel_def, kdvSuperpositionVel_def]; ring

/-- Superposition profile $\frac{1}{2}(\mathrm{dn}^2 + s\sqrt{m}\,\mathrm{cn}\,\mathrm{dn})$. -/
noncomputable def kdvSuperpositionProfile (sign m : ℝ) (θ : ℝ) : ℝ :=
  (1 / 2) * (jacobiDn (Real.sqrt m) θ ^ 2 +
    sign * Real.sqrt m * jacobiCn (Real.sqrt m) θ * jacobiDn (Real.sqrt m) θ)

theorem kdvSuperpositionProfile_def (sign m θ : ℝ) :
    kdvSuperpositionProfile sign m θ =
      (1 / 2) * (jacobiDn (Real.sqrt m) θ ^ 2 +
        sign * Real.sqrt m * jacobiCn (Real.sqrt m) θ * jacobiDn (Real.sqrt m) θ) := by rfl

/-- Khare-Saxena superposition periodic wave (``, `main.tex:84-87`). -/
noncomputable def kdvSuperpositionWave (sign α β A m : ℝ) (x t : ℝ) : ℝ :=
  travellingWave A (kdvSuperpositionB α β A) (kdvSuperpositionVel α A m) (kdvSuperpositionD A m)
    (kdvSuperpositionProfile sign m) x t

theorem kdvSuperpositionWave_def (sign α β A m x t : ℝ) :
    kdvSuperpositionWave sign α β A m x t =
      A * kdvSuperpositionProfile sign m
        (kdvSuperpositionB α β A * (x - kdvSuperpositionVel α A m * t)) +
        kdvSuperpositionD A m := by simp [kdvSuperpositionWave]

/-- Simultaneous sign reversal $(A, \alpha) \mapsto (-A, -\alpha)$ inverts the superposition
wave. -/
@[simp]
theorem kdvSuperpositionWave_neg (sign α β A m : ℝ) :
    kdvSuperpositionWave sign (-α) β (-A) m = invertWave (kdvSuperpositionWave sign α β A m) := by
  unfold kdvSuperpositionWave
  rw [kdvSuperpositionB_neg, kdvSuperpositionVel_neg, kdvSuperpositionD_neg,
    travellingWave_neg_amp_offset]

private noncomputable def supW (sign k θ : ℝ) : ℝ :=
  jacobiDn k θ ^ 2 + sign * k * jacobiCn k θ * jacobiDn k θ

private noncomputable def supW1 (sign k θ : ℝ) : ℝ :=
  -2 * k ^ 2 * jacobiSn k θ * jacobiCn k θ * jacobiDn k θ -
    sign * k * jacobiSn k θ * (jacobiDn k θ ^ 2 + k ^ 2 * jacobiCn k θ ^ 2)

private noncomputable def supW2 (sign k θ : ℝ) : ℝ :=
  -3 * supW sign k θ ^ 2 + (5 - k ^ 2) * supW sign k θ - 2 * (1 - k ^ 2)

private lemma hasDerivAt_supW {sign k : ℝ} (hk : k ^ 2 < 1) (θ : ℝ) :
    HasDerivAt (supW sign k) (supW1 sign k θ) θ :=
  (((hasDerivAt_jacobiDn hk θ).pow 2).add
    (((hasDerivAt_jacobiCn hk θ).const_mul (sign * k)).mul (hasDerivAt_jacobiDn hk θ))).congr_deriv
    (by dsimp only [supW1]; ring)

private lemma hasDerivAt_supW1 {sign k : ℝ} (hs : sign ^ 2 = 1) (hk : k ^ 2 < 1) (θ : ℝ) :
    HasDerivAt (supW1 sign k) (supW2 sign k θ) θ := by
  have h1 := (((hasDerivAt_jacobiSn hk θ).const_mul (-2 * k ^ 2)).mul
    (hasDerivAt_jacobiCn hk θ)).mul (hasDerivAt_jacobiDn hk θ)
  have h2 := ((hasDerivAt_jacobiSn hk θ).const_mul (sign * k)).mul
    (((hasDerivAt_jacobiDn hk θ).pow 2).add (((hasDerivAt_jacobiCn hk θ).pow 2).const_mul (k ^ 2)))
  refine (h1.sub h2).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, supW2, supW]
  have hsn : jacobiSn k θ ^ 2 + jacobiCn k θ ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k θ
  have hdn : jacobiDn k θ ^ 2 = 1 - k ^ 2 * jacobiSn k θ ^ 2 := jacobiDn_sq hk.le θ
  linear_combination
    (3 * k ^ 2 * jacobiCn k θ ^ 2 * jacobiDn k θ ^ 2) * hs +
    (3 * jacobiDn k θ ^ 2 + k ^ 2 * jacobiCn k θ ^ 2 - k ^ 2 * jacobiSn k θ ^ 2 + k ^ 2 - 2 +
      5 * sign * k * jacobiCn k θ * jacobiDn k θ) * hdn +
    (k ^ 2 * (1 + k ^ 2 * jacobiSn k θ ^ 2) - sign * k ^ 3 * jacobiCn k θ * jacobiDn k θ) * hsn

private lemma hasDerivAt_supW2 {sign k : ℝ} (hk : k ^ 2 < 1) (θ : ℝ) :
    HasDerivAt (supW2 sign k) ((5 - k ^ 2 - 6 * supW sign k θ) * supW1 sign k θ) θ :=
  ((((hasDerivAt_supW hk θ).pow 2).const_mul (-3)).add
    ((hasDerivAt_supW hk θ).const_mul (5 - k ^ 2))).sub_const (2 * (1 - k ^ 2)) |>.congr_deriv
    (by ring)

private lemma hasDerivAt_kdvSuperpositionProfile {sign m : ℝ} (hk : Real.sqrt m ^ 2 < 1) (θ : ℝ) :
    HasDerivAt (kdvSuperpositionProfile sign m) ((1 / 2) * supW1 sign (Real.sqrt m) θ) θ :=
  (hasDerivAt_supW hk θ).const_mul _

/-- The Khare-Saxena superposition periodic wave (``, `main.tex:84-87`) is a classical
solution of the fixed-frame KdV equation for both sign branches $s = \pm 1$. -/
theorem isKdVSolution_kdvSuperpositionWave {sign α β A m : ℝ}
    (hsign : sign ^ 2 = 1) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hβ : β ≠ 0) (hB : 0 ≤ (3 * α / (4 * β)) * A) :
    IsKdVSolution α β (kdvSuperpositionWave sign α β A m) := by
  have hksq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
  have hk : Real.sqrt m ^ 2 < 1 := by rwa [hksq]
  have hf1 : ∀ θ, HasDerivAt (kdvSuperpositionProfile sign m)
      ((1 / 2) * supW1 sign (Real.sqrt m) θ) θ := hasDerivAt_kdvSuperpositionProfile hk
  have hf2 : ∀ θ, HasDerivAt (fun y ↦ (1 / 2) * supW1 sign (Real.sqrt m) y)
      ((1 / 2) * supW2 sign (Real.sqrt m) θ) θ := fun θ ↦ (hasDerivAt_supW1 hsign hk θ).const_mul _
  have hf3 : ∀ θ, HasDerivAt (fun y ↦ (1 / 2) * supW2 sign (Real.sqrt m) y)
      ((1 / 2) * ((5 - Real.sqrt m ^ 2 - 6 * supW sign (Real.sqrt m) θ) *
        supW1 sign (Real.sqrt m) θ)) θ := fun θ ↦ (hasDerivAt_supW2 hk θ).const_mul _
  have hcf : ContDiff ℝ 3 (kdvSuperpositionProfile sign m) :=
    contDiff_three_of_hasDerivAt hf1 hf2 hf3 <| by
      simp only [supW, supW1]; have := continuous_jacobiSn (Real.sqrt m)
      have := continuous_jacobiCn (Real.sqrt m); have := continuous_jacobiDn (Real.sqrt m); fun_prop
  rw [isKdVSolution_iff]
  refine ⟨fun x t ↦ differentiableAt_travellingWave_time A _ _ _ hf1 x t,
    fun t ↦ contDiff_travellingWave_space A _ _ _ hcf t, fun x t ↦ ?_⟩
  unfold kdvSuperpositionWave
  rw [kdvResidual_def, timeDeriv_travellingWave A _ _ _ hf1 x t,
    spaceDeriv_travellingWave A _ _ _ hf1 x t,
    spaceIteratedDeriv_three_travellingWave A _ _ _ hf1 hf2 hf3 x t,
    travellingWave_apply, kdvSuperpositionVel_def, kdvSuperpositionD_def,
    kdvSuperpositionProfile_def]
  have hBfac : kdvSuperpositionB α β A ^ 3 = kdvSuperpositionB α β A * ((3 * α / (4 * β)) * A) := by
    rw [pow_succ', kdvSuperpositionB_def, Real.sq_sqrt hB]
  rw [hBfac, hksq]; dsimp only [supW]; field_simp [hβ]; ring

/-- The Khare-Saxena superposition periodic wave is a classical solution of the moving-frame KdV
equation (``, ``). -/
theorem isKdVMovingSolution_kdvSuperpositionWave {sign α β A m : ℝ}
    (hsign : sign ^ 2 = 1) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hβ : β ≠ 0) (hB : 0 ≤ (3 * α / (4 * β)) * A) :
    IsKdVMovingSolution α β (toMovingFrame (kdvSuperpositionWave sign α β A m)) := by
  have hk : Real.sqrt m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0]
  exact (isKdVMovingSolution_toMovingFrame_iff
    (differentiable_travellingWave_uncurry A _ _ _ (hasDerivAt_kdvSuperpositionProfile hk))).2
    (isKdVSolution_kdvSuperpositionWave hsign hm0 hm1 hβ hB)

/-- Inversion symmetry (`main.tex:103`) of the Khare-Saxena superposition periodic wave
(``) in the fixed reference frame: `kdvSuperpositionWave sign (-α) β (-A) m` (which
equals `invertWave (kdvSuperpositionWave sign α β A m)` by `kdvSuperpositionWave_neg`) solves
the fixed-frame KdV equation with parameter $-\alpha$. -/
theorem isKdVSolution_invertWave_superposition {sign α β A m : ℝ}
    (hsign : sign ^ 2 = 1) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hβ : β ≠ 0) (hB : 0 ≤ (3 * α / (4 * β)) * A) :
    IsKdVSolution (-α) β (kdvSuperpositionWave sign (-α) β (-A) m) :=
  kdvSuperpositionWave_neg sign α β A m ▸
    isKdVSolution_invertWave (isKdVSolution_kdvSuperpositionWave hsign hm0 hm1 hβ hB)

/-- Moving-frame inversion symmetry (`main.tex:91, 103`) of the Khare-Saxena superposition
periodic wave (``, ``):
`toMovingFrame (kdvSuperpositionWave sign (-α) β (-A) m)` (which equals
`invertWave (toMovingFrame (kdvSuperpositionWave sign α β A m))`) solves the moving-frame KdV
equation with parameter $-\alpha$. -/
theorem isKdVMovingSolution_invertWave_superposition {sign α β A m : ℝ}
    (hsign : sign ^ 2 = 1) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hβ : β ≠ 0) (hB : 0 ≤ (3 * α / (4 * β)) * A) :
    IsKdVMovingSolution (-α) β (toMovingFrame (kdvSuperpositionWave sign (-α) β (-A) m)) :=
  kdvSuperpositionWave_neg sign α β A m ▸
    toMovingFrame_invertWave (kdvSuperpositionWave sign α β A m) ▸
    isKdVMovingSolution_invertWave (isKdVMovingSolution_kdvSuperpositionWave hsign hm0 hm1 hβ hB)

/-- The Khare-Saxena superposition periodic wave in any constant-velocity moving frame solves
`IsKdVVelMovingSolution c α β` (``, `main.tex:52`). -/
theorem isKdVVelMovingSolution_kdvSuperpositionWave {c sign α β A m : ℝ}
    (hsign : sign ^ 2 = 1) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hβ : β ≠ 0) (hB : 0 ≤ (3 * α / (4 * β)) * A) :
    IsKdVVelMovingSolution c α β (toMovingFrameVel c (kdvSuperpositionWave sign α β A m)) := by
  have hk : Real.sqrt m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0]
  exact (isKdVVelMovingSolution_toMovingFrameVel_iff
    (differentiable_travellingWave_uncurry A _ _ _ (hasDerivAt_kdvSuperpositionProfile hk))).2
    (isKdVSolution_kdvSuperpositionWave hsign hm0 hm1 hβ hB)

/-- Constant-velocity moving-frame inversion symmetry (`main.tex:52, 103`) of the Khare-Saxena
superposition periodic wave (``):
`toMovingFrameVel c (kdvSuperpositionWave sign (-α) β (-A) m)` (which equals
`invertWave (toMovingFrameVel c (kdvSuperpositionWave sign α β A m))`) solves
`IsKdVVelMovingSolution` with parameter $-\alpha$. -/
theorem isKdVVelMovingSolution_invertWave_superposition {c sign α β A m : ℝ}
    (hsign : sign ^ 2 = 1) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hβ : β ≠ 0) (hB : 0 ≤ (3 * α / (4 * β)) * A) :
    IsKdVVelMovingSolution c (-α) β
      (toMovingFrameVel c (kdvSuperpositionWave sign (-α) β (-A) m)) :=
  kdvSuperpositionWave_neg sign α β A m ▸
    toMovingFrameVel_invertWave c (kdvSuperpositionWave sign α β A m) ▸
    isKdVVelMovingSolution_invertWave
      (isKdVVelMovingSolution_kdvSuperpositionWave hsign hm0 hm1 hβ hB)

/-- For $A \neq 0$, $0 < m < 1$, and $\frac{3\alpha A}{4\beta} > 0$, `kdvSuperpositionWave` is
non-constant. -/
theorem kdvSuperpositionWave_nonconstant {sign α β A m : ℝ}
    (hsign : sign ^ 2 = 1) (hm0 : 0 < m) (hm1 : m < 1)
    (hA : A ≠ 0) (hB : 0 < (3 * α / (4 * β)) * A) (t : ℝ) :
    kdvSuperpositionWave sign α β A m (kdvSuperpositionVel α A m * t) t ≠
      kdvSuperpositionWave sign α β A m
        (kdvSuperpositionVel α A m * t +
          2 * legendreK (Real.sqrt m) / kdvSuperpositionB α β A) t := by
  have hk : Real.sqrt m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0.le]
  have hkpos : Real.sqrt m ≠ 0 := (Real.sqrt_pos.2 hm0).ne'
  have hsign0 : sign ≠ 0 := by
    intro hs0; rw [hs0] at hsign; norm_num at hsign
  have hBne : kdvSuperpositionB α β A ≠ 0 := (Real.sqrt_pos.2 hB).ne'
  rw [kdvSuperpositionWave_def, kdvSuperpositionWave_def]
  have h0 : kdvSuperpositionB α β A *
      (kdvSuperpositionVel α A m * t - kdvSuperpositionVel α A m * t) = 0 := by ring
  have h1 : kdvSuperpositionB α β A *
      (kdvSuperpositionVel α A m * t +
        2 * legendreK (Real.sqrt m) / kdvSuperpositionB α β A -
        kdvSuperpositionVel α A m * t) = 2 * legendreK (Real.sqrt m) := by
    field_simp [hBne]; ring
  have hcn2K : jacobiCn (Real.sqrt m) (2 * legendreK (Real.sqrt m)) = -1 := by
    rw [(jacobiCn_antiperiodic hk).eq, jacobiCn_zero]
  have hdn2K : jacobiDn (Real.sqrt m) (2 * legendreK (Real.sqrt m)) = 1 := by
    rw [(jacobiDn_periodic hk).eq, jacobiDn_zero]
  rw [h0, h1, kdvSuperpositionProfile_def, kdvSuperpositionProfile_def,
    jacobiCn_zero, jacobiDn_zero, hcn2K, hdn2K]
  intro heq
  have hprod : A * sign * Real.sqrt m = 0 := by linarith
  exact mul_ne_zero (mul_ne_zero hA hsign0) hkpos hprod

/-- Volume conservation for the Khare-Saxena superposition solution over $[0, 4K(\sqrt{m})]$. -/
theorem integral_kdvSuperpositionProfile_period_eq_zero {sign A m : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1) :
    (∫ θ in (0 : ℝ)..(4 * legendreK (Real.sqrt m)),
      (A * kdvSuperpositionProfile sign m θ + kdvSuperpositionD A m)) = 0 := by
  have hk : Real.sqrt m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0]
  have hK : legendreK (Real.sqrt m) ≠ 0 := (legendreK_pos hk).ne'
  let k := Real.sqrt m
  let G : ℝ → ℝ := fun θ ↦ (A / 2) * legendreE (jacobiAm k θ) k +
    (A / 2) * sign * k * jacobiSn k θ + kdvSuperpositionD A m * θ
  have hG : ∀ θ, HasDerivAt G (A * kdvSuperpositionProfile sign m θ + kdvSuperpositionD A m) θ :=
    fun θ ↦ (((hasDerivAt_legendreE_jacobiAm hk θ).const_mul (A / 2)).add
      ((hasDerivAt_jacobiSn hk θ).const_mul ((A / 2) * sign * k))).add
      ((hasDerivAt_id θ).const_mul (kdvSuperpositionD A m)) |>.congr_deriv <| by
        rw [kdvSuperpositionProfile_def]; dsimp only [k]; ring
  have hint : IntervalIntegrable
      (fun θ ↦ A * kdvSuperpositionProfile sign m θ + kdvSuperpositionD A m)
      MeasureTheory.volume 0 (4 * legendreK k) := by
    refine Continuous.intervalIntegrable ?_ _ _
    simp only [kdvSuperpositionProfile_def]
    have := continuous_jacobiCn k; have := continuous_jacobiDn k; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hG θ) hint]
  have ham : jacobiAm k (4 * legendreK k) = 2 * Real.pi := by
    have h := jacobiAm_add_two_mul_int_mul_legendreK hk 0 2
    rw [jacobiAm_zero, show (0 : ℝ) + 2 * ((2 : ℤ) : ℝ) * legendreK (Real.sqrt m) =
      4 * legendreK k by dsimp only [k]; push_cast; ring] at h
    dsimp only [k]; rw [h]; norm_num
  have hE : legendreE (2 * Real.pi) k = 4 * legendreEc k := by
    have h := legendreE_int_mul_pi k 2
    rw [show ((2 : ℤ) : ℝ) * Real.pi = 2 * Real.pi by norm_num] at h
    rw [h]; norm_num
  have hsn : jacobiSn k (4 * legendreK k) = 0 := by
    simpa [jacobiSn_zero] using jacobiSn_periodic hk 0
  dsimp only [G]
  rw [ham, hE, hsn, jacobiAm_zero, legendreE_zero, jacobiSn_zero, kdvSuperpositionD_def]
  field_simp [hK]; ring

/-- Physical-space volume conservation for `kdvSuperpositionWave` (`main.tex:85-87`) over one
spatial wavelength $[x_0, x_0 + 4K(\sqrt{m}) / B]$. -/
theorem integral_kdvSuperpositionWave_period_eq_zero {sign α β A m : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1) (hB : kdvSuperpositionB α β A ≠ 0) (x₀ t : ℝ) :
    (∫ x in x₀..(x₀ + 4 * legendreK (Real.sqrt m) / kdvSuperpositionB α β A),
      kdvSuperpositionWave sign α β A m x t) = 0 := by
  have hk : Real.sqrt m ^ 2 < 1 := by rwa [Real.sq_sqrt hm0]
  let B := kdvSuperpositionB α β A
  let v := kdvSuperpositionVel α A m
  let f : ℝ → ℝ := fun θ ↦ A * kdvSuperpositionProfile sign m θ + kdvSuperpositionD A m
  have hdn4 : Function.Periodic (jacobiDn (Real.sqrt m)) (4 * legendreK (Real.sqrt m)) := fun θ ↦ by
    calc jacobiDn (Real.sqrt m) (θ + 4 * legendreK (Real.sqrt m))
        = jacobiDn (Real.sqrt m)
            ((θ + 2 * legendreK (Real.sqrt m)) + 2 * legendreK (Real.sqrt m)) := by
            congr 1; ring
      _ = jacobiDn (Real.sqrt m) (θ + 2 * legendreK (Real.sqrt m)) := jacobiDn_periodic hk _
      _ = jacobiDn (Real.sqrt m) θ := jacobiDn_periodic hk _
  have hper : Function.Periodic f (4 * legendreK (Real.sqrt m)) := fun θ ↦ by
    simp only [f, kdvSuperpositionProfile_def, jacobiCn_periodic hk θ, hdn4 θ]
  have hrew : (fun x ↦ kdvSuperpositionWave sign α β A m x t) = fun x ↦ f (B * x - B * v * t) := by
    ext x; simp only [kdvSuperpositionWave_def, f, B, v]; congr 2; ring
  have hBB : B * (4 * legendreK (Real.sqrt m) / B) = 4 * legendreK (Real.sqrt m) :=
    mul_div_cancel₀ _ hB
  have hupper : B * (x₀ + 4 * legendreK (Real.sqrt m) / B) - B * v * t =
      (B * x₀ - B * v * t) + 4 * legendreK (Real.sqrt m) := by linear_combination hBB
  have hint := intervalIntegral.integral_comp_mul_sub (c := B) (d := B * v * t) (f := f)
    (a := x₀) (b := x₀ + 4 * legendreK (Real.sqrt m) / B) hB
  rw [hrew, hint, hupper,
    hper.intervalIntegral_add_eq (B * x₀ - B * v * t) 0, zero_add,
    integral_kdvSuperpositionProfile_period_eq_zero hm0 hm1, smul_zero]

/-- Physical-space volume conservation (`main.tex:80`, ``) for `kdvSuperpositionWave`
over one spatial wavelength $[x_0, x_0 + 4K(\sqrt{m}) / B]$: the volume of the elevated part
equals the volume of its lowered part. -/
theorem integral_posPart_eq_negPart_kdvSuperpositionWave {sign α β A m : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1) (hB : kdvSuperpositionB α β A ≠ 0) (x₀ t : ℝ) :
    (∫ x in x₀..(x₀ + 4 * legendreK (Real.sqrt m) / kdvSuperpositionB α β A),
      max (kdvSuperpositionWave sign α β A m x t) 0) =
      ∫ x in x₀..(x₀ + 4 * legendreK (Real.sqrt m) / kdvSuperpositionB α β A),
        max (-kdvSuperpositionWave sign α β A m x t) 0 := by
  refine intervalIntegral_max_zero_eq_of_integral_eq_zero ?_
    (integral_kdvSuperpositionWave_period_eq_zero hm0 hm1 hB x₀ t)
  simp only [kdvSuperpositionWave_def, kdvSuperpositionProfile_def]
  have := continuous_jacobiCn (Real.sqrt m)
  have := continuous_jacobiDn (Real.sqrt m)
  fun_prop

/-- Physical-space volume conservation (`main.tex:80, 103`, ``) for the inverted
Khare-Saxena superposition wave `invertWave (kdvSuperpositionWave sign α β A m)` over one spatial
wavelength $[x_0, x_0 + 4K(\sqrt{m}) / B]$: the volume of the elevated part equals the volume of
its lowered part. -/
theorem integral_posPart_eq_negPart_invertWave_superposition {sign α β A m : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1) (hB : kdvSuperpositionB α β A ≠ 0) (x₀ t : ℝ) :
    (∫ x in x₀..(x₀ + 4 * legendreK (Real.sqrt m) / kdvSuperpositionB α β A),
      max (invertWave (kdvSuperpositionWave sign α β A m) x t) 0) =
      ∫ x in x₀..(x₀ + 4 * legendreK (Real.sqrt m) / kdvSuperpositionB α β A),
        max (-invertWave (kdvSuperpositionWave sign α β A m) x t) 0 := by
  simp only [invertWave_apply, neg_neg]
  exact (integral_posPart_eq_negPart_kdvSuperpositionWave hm0 hm1 hB x₀ t).symm

/-! ### 3. Concrete non-vacuity witness for periodic KdV solutions -/

/-- Joint concrete non-vacuity witness for periodic KdV solutions (``,
``, `main.tex:80, 103`) at $\alpha = 1$, $\beta = 1$, $A = 1$, $m = 1/2$, and
$s = 1$: both the cnoidal wave and the Khare-Saxena superposition wave solve fixed- and
moving-frame KdV, their inverted waves solve fixed- and moving-frame KdV with $\alpha' = -1$,
both are spatially non-constant at $t = 0$, and both have equal elevated and lowered integrals
over one wavelength. -/
theorem exists_nonconstant_periodic_kdv_solutions :
    (IsKdVSolution 1 1 (kdvCnoidalWave 1 1 1 (1 / 2)) ∧
      IsKdVMovingSolution 1 1 (toMovingFrame (kdvCnoidalWave 1 1 1 (1 / 2))) ∧
      IsKdVSolution (-1) 1 (invertWave (kdvCnoidalWave 1 1 1 (1 / 2))) ∧
      IsKdVMovingSolution (-1) 1
        (toMovingFrame (invertWave (kdvCnoidalWave 1 1 1 (1 / 2)))) ∧
      kdvCnoidalWave 1 1 1 (1 / 2) 0 0 ≠
        kdvCnoidalWave 1 1 1 (1 / 2)
          (legendreK (Real.sqrt (1 / 2)) / kdvCnoidalB 1 1 1 (1 / 2)) 0 ∧
      ∀ x₀ t : ℝ,
        (∫ x in x₀..(x₀ + 2 * legendreK (Real.sqrt (1 / 2)) / kdvCnoidalB 1 1 1 (1 / 2)),
          max (kdvCnoidalWave 1 1 1 (1 / 2) x t) 0) =
          ∫ x in x₀..(x₀ + 2 * legendreK (Real.sqrt (1 / 2)) / kdvCnoidalB 1 1 1 (1 / 2)),
            max (-kdvCnoidalWave 1 1 1 (1 / 2) x t) 0) ∧
    (IsKdVSolution 1 1 (kdvSuperpositionWave 1 1 1 1 (1 / 2)) ∧
      IsKdVMovingSolution 1 1 (toMovingFrame (kdvSuperpositionWave 1 1 1 1 (1 / 2))) ∧
      IsKdVSolution (-1) 1 (invertWave (kdvSuperpositionWave 1 1 1 1 (1 / 2))) ∧
      IsKdVMovingSolution (-1) 1
        (toMovingFrame (invertWave (kdvSuperpositionWave 1 1 1 1 (1 / 2)))) ∧
      kdvSuperpositionWave 1 1 1 1 (1 / 2) 0 0 ≠
        kdvSuperpositionWave 1 1 1 1 (1 / 2)
          (2 * legendreK (Real.sqrt (1 / 2)) / kdvSuperpositionB 1 1 1) 0 ∧
      ∀ x₀ t : ℝ,
        (∫ x in x₀..(x₀ + 4 * legendreK (Real.sqrt (1 / 2)) / kdvSuperpositionB 1 1 1),
          max (kdvSuperpositionWave 1 1 1 1 (1 / 2) x t) 0) =
          ∫ x in x₀..(x₀ + 4 * legendreK (Real.sqrt (1 / 2)) / kdvSuperpositionB 1 1 1),
            max (-kdvSuperpositionWave 1 1 1 1 (1 / 2) x t) 0) := by
  have hm0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hm1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hBc_pos : 0 < (3 * (1 : ℝ) / (4 * 1)) * (1 / (1 / 2)) := by norm_num
  have hBc_ne : kdvCnoidalB 1 1 1 (1 / 2) ≠ 0 := by
    rw [kdvCnoidalB_def]; exact (Real.sqrt_pos.2 hBc_pos).ne'
  have hBs_pos : 0 < (3 * (1 : ℝ) / (4 * 1)) * 1 := by norm_num
  have hBs_ne : kdvSuperpositionB 1 1 1 ≠ 0 := by
    rw [kdvSuperpositionB_def]; exact (Real.sqrt_pos.2 hBs_pos).ne'
  refine ⟨⟨isKdVSolution_kdvCnoidalWave hm0 hm1 one_ne_zero hBc_pos.le,
      isKdVMovingSolution_kdvCnoidalWave hm0 hm1 one_ne_zero hBc_pos.le,
      kdvCnoidalWave_neg 1 1 1 (1 / 2) ▸
        isKdVSolution_invertWave_cnoidal hm0 hm1 one_ne_zero hBc_pos.le,
      kdvCnoidalWave_neg 1 1 1 (1 / 2) ▸
        isKdVMovingSolution_invertWave_cnoidal hm0 hm1 one_ne_zero hBc_pos.le,
      ?_,
      fun x₀ t ↦ integral_posPart_eq_negPart_kdvCnoidalWave hm0 hm1 hBc_ne x₀ t⟩,
    ⟨isKdVSolution_kdvSuperpositionWave (by norm_num) hm0.le hm1 one_ne_zero hBs_pos.le,
      isKdVMovingSolution_kdvSuperpositionWave (by norm_num) hm0.le hm1 one_ne_zero hBs_pos.le,
      kdvSuperpositionWave_neg 1 1 1 1 (1 / 2) ▸
        isKdVSolution_invertWave_superposition (by norm_num) hm0.le hm1 one_ne_zero hBs_pos.le,
      kdvSuperpositionWave_neg 1 1 1 1 (1 / 2) ▸
        isKdVMovingSolution_invertWave_superposition (by norm_num) hm0.le hm1 one_ne_zero
          hBs_pos.le,
      ?_,
      fun x₀ t ↦ integral_posPart_eq_negPart_kdvSuperpositionWave hm0.le hm1 hBs_ne x₀ t⟩⟩
  · simpa using kdvCnoidalWave_nonconstant hm0 hm1 one_ne_zero hBc_pos 0
  · simpa using kdvSuperpositionWave_nonconstant (sign := 1) (by norm_num) hm0 hm1 one_ne_zero
      hBs_pos 0

end Papers.arxiv_2107_14237
