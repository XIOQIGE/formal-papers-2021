module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gavhale, Karel Svadlenka,
   "Dewetting dynamics of anisotropic particles -- a level set numerical approach",
   arXiv:2105.13171, https://arxiv.org/abs/2105.13171. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13171.BMO
public import Papers.arxiv_2105_13171.EEKernels
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Esedoglu--Jacobs--Zhang (EJZ) Type I Physical-Domain Kernel

This module formalizes the Esedoglu--Jacobs--Zhang (EJZ) Type I physical-domain kernel
construction in Section 3.2 of Siddharth Gavhale and Karel Svadlenka,
*Dewetting dynamics of anisotropic particles -- a level set numerical approach*
(`arXiv:2105.13171`):

- **EJZ Type I physical-domain kernel**:
  `ejzBump x = exp (-1 / (x^2 (x - 2)^2))` on `(0, 2)` (`0` otherwise), moments
  `ejzBumpMoment j = ∫_0^2 x^j η(x) dx`, the polar kernel `ejzPhysicalKernel α β x`, the exact
  polar radial integral `∫_0^∞ r^j η(r b) dr = b^{-(j+1)} m_j`, the exact 2D hyperplane integral
  `∫_{(cos θ, sin θ)^⊥} K = (α(θ + π/2)/β(θ + π/2) + α(θ - π/2)/β(θ - π/2)) m₀`, the exact 2D
  polar surface tension `kernelSurfaceTension K (cos θ, sin θ) = (1/2) m₂ ∫_{-π}^{π}
  α(φ) β(φ)⁻³ |cos(φ - θ)| dφ` via `integral_comp_polarCoord_symm`, exact surface-tension
  recovery `kernelSurfaceTension_ejzPhysical_eq_gamma` via `eeInvCosine2D_cosine_transform` when
  `α, β` solve `α β⁻³ m₂ = 2 T⁻¹ γ`, constant-factor analysis of the Type I parameter formula at
  `γ ≡ 1, μ ≡ 1` (`ejzPhysical_paper_const_one`, documented in `README.md#formalization-notes`), and
  end-to-end
  surface-tension recovery, hyperplane-mobility recovery, and kernel admissibility for
  `ejzPhysicalKernel (ejzPhysicalAlphaExact γ μ) (ejzPhysicalBetaExact γ μ)`.

## Main declarations

- `Papers.«arxiv-2105.13171».ejzBump`, `ejzBumpMoment`, `ejzBumpMoment_pos`,
  `integral_Ioi_pow_mul_ejzBump_mul`, `ejzPhysicalKernel`,
  `integral_line_ejzPhysical_eq`, `kernelSurfaceTension_ejzPhysical_eq`,
  `kernelSurfaceTension_ejzPhysical_eq_gamma`, `ejzPhysical_paper_const_one`,
  `ejzPhysicalAlphaPaper`, `ejzPhysicalBetaPaper`,
  `ejzPhysicalAlphaExact`, `ejzPhysicalBetaExact`,
  `kernelSurfaceTension_ejzPhysicalExact_eq_gamma`,
  `inv_integral_line_ejzPhysicalExact_eq_mu`,
  `isAdmissibleKernel_ejzPhysicalExact`.

## Source correspondence

- Section 3.2 (EJZ Type I physical-domain kernel, `\eqref{ab1}`) of `arXiv:2105.13171`.
- EJZ Type II Fourier-domain kernel (`\eqref{ab2}`) and FFT convolution identity are in
  `Papers/arxiv-2105.13171/EJZFourierKernels.lean`.

## Formalization notes

- Constant-factor discrepancy in the EJZ Type I formula documented in
  `README.md#formalization-notes`.
-/

@[expose] public section

open Complex MeasureTheory Set Real
open scoped BigOperators Convolution FourierTransform Pointwise RealInnerProductSpace

namespace Papers.arxiv_2105_13171

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. EJZ Type I Physical-Domain Kernel and Polar Formulas -/

/-- Smooth compactly supported bump function `η(x)` supported on `(0, 2)` for the EJZ Type I
physical-domain kernel. -/
noncomputable def ejzBump (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 2 then Real.exp (-1 / (x ^ 2 * (x - 2) ^ 2)) else 0

/-- Definitional unfolding of `ejzBump`. -/
theorem ejzBump_def (x : ℝ) :
    ejzBump x = if 0 < x ∧ x < 2 then Real.exp (-1 / (x ^ 2 * (x - 2) ^ 2)) else 0 := rfl

/-- `ejzBump x ≥ 0` everywhere. -/
theorem ejzBump_nonneg (x : ℝ) : 0 ≤ ejzBump x := by
  rw [ejzBump_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- `ejzBump x > 0` for `x ∈ (0, 2)`. -/
theorem ejzBump_pos {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2) : 0 < ejzBump x := by
  rw [ejzBump_def]
  split_ifs with h
  · exact Real.exp_pos _
  · exact absurd ⟨hx0, hx2⟩ h

/-- `ejzBump x = 0` outside `(0, 2)`. -/
theorem ejzBump_eq_zero_of_not_mem {x : ℝ} (hx : ¬ (0 < x ∧ x < 2)) : ejzBump x = 0 := by
  rw [ejzBump_def, ite_eq_right (fun h ↦ absurd h hx)]

/-- `ejzBump x ≤ 1` everywhere. -/
theorem ejzBump_le_one (x : ℝ) : ejzBump x ≤ 1 := by
  rw [ejzBump_def]
  split_ifs with h
  · rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · norm_num

/-- Measurability of `ejzBump`. -/
theorem measurable_ejzBump : Measurable ejzBump := by
  refine Measurable.ite (measurableSet_Ioo (a := (0 : ℝ)) (b := 2)) ?_ measurable_const
  fun_prop

/-- Continuity of `ejzBump` on `(0, 2)`. -/
theorem continuousOn_ejzBump_Ioo : ContinuousOn ejzBump (Set.Ioo 0 2) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (-1 / (x ^ 2 * (x - 2) ^ 2))) (Set.Ioo 0 2) := by
    refine ContinuousOn.rexp (continuousOn_const.div ?_ fun x hx ↦ ?_)
    · fun_prop
    · exact mul_ne_zero (pow_ne_zero 2 hx.1.ne') (pow_ne_zero 2 (sub_ne_zero.mpr hx.2.ne))
  refine hcont.congr fun x hx ↦ ?_
  rw [ejzBump_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hx.1, hx.2⟩ h

/-- Integrability of `x ↦ x ^ j * ejzBump x` on `[0, 2]`. -/
theorem intervalIntegrable_pow_mul_ejzBump (j : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ j * ejzBump x) volume 0 2 := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 ?_
  refine IntegrableOn.mono_set (hst := Set.Ioc_subset_Icc_self) ?_
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ j * ejzBump x)
      (volume.restrict (Set.Icc 0 2)) :=
    ((continuous_pow j).measurable.mul measurable_ejzBump).aestronglyMeasurable.restrict
  refine (integrableOn_const (C := (2 : ℝ) ^ j) (hs := by simp)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx.1 _),
    abs_of_nonneg (ejzBump_nonneg x)]
  calc x ^ j * ejzBump x ≤ x ^ j * 1 :=
        mul_le_mul_of_nonneg_left (ejzBump_le_one x) (pow_nonneg hx.1 _)
    _ = x ^ j := mul_one _
    _ ≤ 2 ^ j := pow_le_pow_left₀ hx.1 hx.2 j

/-- Moments `m_j = ∫_0^2 x^j η(x) dx` of the EJZ Type I bump function. -/
noncomputable def ejzBumpMoment (j : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..2, x ^ j * ejzBump x

/-- Definitional unfolding of `ejzBumpMoment`. -/
theorem ejzBumpMoment_def (j : ℕ) :
    ejzBumpMoment j = ∫ x in (0 : ℝ)..2, x ^ j * ejzBump x := rfl

/-- Strict positivity of every moment `m_j > 0`. -/
theorem ejzBumpMoment_pos (j : ℕ) : 0 < ejzBumpMoment j := by
  rw [ejzBumpMoment_def, intervalIntegral.integral_of_le (by norm_num)]
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ j * ejzBump x) (Set.Icc (1 / 2 : ℝ) (3 / 2)) := by
    refine (continuous_pow j).continuousOn.mul ?_
    exact continuousOn_ejzBump_Ioo.mono (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hpos_pt : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), 0 < x ^ j * ejzBump x := fun x hx ↦
    mul_pos (pow_pos (by linarith [hx.1]) _)
      (ejzBump_pos (by linarith [hx.1]) (by linarith [hx.2]))
  have hnonneg : ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 2)), 0 ≤ x ^ j * ejzBump x := by
    filter_upwards with x
    by_cases hx : 0 < x
    · exact mul_nonneg (pow_nonneg hx.le _) (ejzBump_nonneg x)
    · have hxle : ¬ (0 < x ∧ x < 2) := fun h ↦ hx h.1
      rw [ejzBump_eq_zero_of_not_mem hxle, mul_zero]
  have hint_full : IntegrableOn (fun x : ℝ ↦ x ^ j * ejzBump x) (Set.Ioc 0 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1
      (intervalIntegrable_pow_mul_ejzBump j)
  have hsub : Set.Icc (1 / 2 : ℝ) (3 / 2) ⊆ Set.Ioc 0 2 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint_sub : IntegrableOn (fun x : ℝ ↦ x ^ j * ejzBump x) (Set.Icc (1 / 2 : ℝ) (3 / 2)) :=
    hint_full.mono_set hsub
  obtain ⟨c, hc_mem, hc_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, by norm_num, by norm_num⟩ hcont
  have hc_pos : 0 < c ^ j * ejzBump c := hpos_pt c hc_mem
  have hsub_ge : c ^ j * ejzBump c ≤
      ∫ x in Set.Icc (1 / 2 : ℝ) (3 / 2), x ^ j * ejzBump x := by
    have hc_int : IntegrableOn (fun _ : ℝ ↦ c ^ j * ejzBump c) (Set.Icc (1 / 2 : ℝ) (3 / 2)) :=
      integrableOn_const (hs := by simp)
    have hle := setIntegral_mono_on hc_int hint_sub measurableSet_Icc hc_min
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)] at hle
    norm_num at hle
    exact hle
  have hmono := setIntegral_mono_set hint_full hnonneg
    (Filter.Eventually.of_forall fun _ h ↦ hsub h)
  linarith

/-- Rescaled radial integral identity: for `b > 0`,
`∫_0^∞ r^j η(r b) dr = b ^ (-(j + 1 : ℤ)) * ejzBumpMoment j`. -/
theorem integral_Ioi_pow_mul_ejzBump_mul {j : ℕ} {b : ℝ} (hb : 0 < b) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ j * ejzBump (r * b) =
      b ^ (-(j + 1 : ℤ)) * ejzBumpMoment j := by
  have hsc := MeasureTheory.integral_comp_mul_right_Ioi (fun x : ℝ ↦ x ^ j * ejzBump x) 0 hb
  rw [zero_mul] at hsc
  have hpow_fn : (fun r : ℝ ↦ (r * b) ^ j * ejzBump (r * b)) =
      fun r ↦ b ^ j * (r ^ j * ejzBump (r * b)) := by
    ext r; rw [mul_pow]; ring
  rw [hpow_fn, MeasureTheory.integral_const_mul] at hsc
  have heq : ∫ x in Set.Ioi (0 : ℝ), x ^ j * ejzBump x = ejzBumpMoment j := by
    rw [ejzBumpMoment_def, intervalIntegral.integral_of_le (by norm_num)]
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1
          (intervalIntegrable_pow_mul_ejzBump j))
        (IntegrableOn.congr_fun integrableOn_zero (fun x hx ↦ by
          rw [ejzBump_eq_zero_of_not_mem (fun h ↦ not_lt_of_gt hx h.2), mul_zero])
          measurableSet_Ioi)]
    have hzero : ∫ x in Set.Ioi (2 : ℝ), x ^ j * ejzBump x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [ejzBump_eq_zero_of_not_mem (fun h ↦ not_lt_of_gt hx h.2), mul_zero]
    rw [hzero, add_zero]
  rw [heq] at hsc
  have hinv_z : b ^ (-(j + 1 : ℤ)) = b⁻¹ * (b ^ j)⁻¹ := by
    rw [zpow_neg, zpow_add₀ hb.ne', zpow_natCast, zpow_one, mul_inv]
    ring
  rw [hinv_z]
  have h1 := congrArg (fun z : ℝ ↦ (b ^ j)⁻¹ * z) hsc
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hb.ne'), one_mul, smul_eq_mul] at h1
  rw [h1]
  ring

/-- Integrability of `r ↦ r ^ j * ejzBump (r * b)` on `(0, ∞)` when `b > 0`. -/
theorem integrableOn_Ioi_pow_mul_ejzBump_mul {j : ℕ} {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun r : ℝ ↦ r ^ j * ejzBump (r * b)) (Set.Ioi 0) := by
  have hsub : IntegrableOn (fun r : ℝ ↦ r ^ j * ejzBump (r * b)) (Set.Ioc 0 (2 / b)) := by
    refine IntegrableOn.mono_set (hst := Set.Ioc_subset_Icc_self) ?_
    have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ r ^ j * ejzBump (r * b))
        (volume.restrict (Set.Icc 0 (2 / b))) :=
      ((continuous_pow j).measurable.mul
        (measurable_ejzBump.comp (measurable_id.mul_const b))).aestronglyMeasurable.restrict
    refine (integrableOn_const (C := (2 / b) ^ j) (hs := by simp)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.1 _),
      abs_of_nonneg (ejzBump_nonneg _)]
    calc r ^ j * ejzBump (r * b) ≤ r ^ j * 1 :=
          mul_le_mul_of_nonneg_left (ejzBump_le_one _) (pow_nonneg hr.1 _)
      _ = r ^ j := mul_one _
      _ ≤ (2 / b) ^ j := pow_le_pow_left₀ hr.1 hr.2 j
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ 2 / b)]
  refine hsub.union (IntegrableOn.congr_fun integrableOn_zero (fun r hr ↦ ?_) measurableSet_Ioi)
  have h2 : 2 < r * b := by
    calc 2 = (2 / b) * b := by field_simp [hb.ne']
      _ < r * b := mul_lt_mul_of_pos_right (Set.mem_Ioi.mp hr) hb
  rw [ejzBump_eq_zero_of_not_mem (fun h ↦ not_lt_of_gt h2 h.2), mul_zero]

/-- The EJZ Type I physical-domain kernel on `ℝ²`:
in polar coordinates `(r cos θ, r sin θ)` with `r > 0`, `K(x) = α(θ) η(r β(θ))`, and `0` at `0`. -/
noncomputable def ejzPhysicalKernel (α β : ℝ → ℝ) (x : Euc[2]) : ℝ :=
  if x = 0 then 0 else
    let r := ‖x‖
    let θ := Complex.arg (x 0 + x 1 * Complex.I)
    α θ * ejzBump (r * β θ)

/-- Definitional unfolding of `ejzPhysicalKernel`. -/
theorem ejzPhysicalKernel_def (α β : ℝ → ℝ) (x : Euc[2]) :
    ejzPhysicalKernel α β x = if x = 0 then 0 else
      α (Complex.arg (x 0 + x 1 * Complex.I)) *
        ejzBump (‖x‖ * β (Complex.arg (x 0 + x 1 * Complex.I))) := rfl

/-- Polar evaluation of `ejzPhysicalKernel` at `r > 0`, `θ ∈ (-π, π]`:
`K(r cos θ, r sin θ) = α(θ) η(r β(θ))`. -/
theorem ejzPhysicalKernel_polar {α β : ℝ → ℝ} {r θ : ℝ} (hr : 0 < r)
    (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) :
    ejzPhysicalKernel α β (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) =
      α θ * ejzBump (r * β θ) := by
  let x : Euc[2] := WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]
  have hx_norm : ‖x‖ = r := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hsq, Real.sqrt_sq hr.le]
  have hx_ne : x ≠ 0 := by
    intro h0
    have hn : ‖x‖ = 0 := by simp [h0]
    linarith [hx_norm, hr]
  have hx_arg : Complex.arg (x 0 + x 1 * Complex.I) = θ := by
    have hEq : (x 0 : ℂ) + (x 1 : ℂ) * Complex.I =
        (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul,
        Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rw [hEq]
    exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hθ1, hθ2⟩
  rw [ejzPhysicalKernel_def, ite_eq_right (fun h ↦ absurd h hx_ne), hx_norm, hx_arg]

private lemma ejzPhysicalKernel_polar_periodic {α β : ℝ → ℝ}
    (hα_per : Function.Periodic α (2 * Real.pi))
    (hβ_per : Function.Periodic β (2 * Real.pi)) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    ejzPhysicalKernel α β (WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ]) =
      α φ * ejzBump (r * β φ) := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨k, hk_mem, _⟩ := existsUnique_add_zsmul_mem_Ioc hp φ (-Real.pi)
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hpi] at hk_mem
  let ψ : ℝ := φ + k • (2 * Real.pi)
  have hcos : Real.cos φ = Real.cos ψ := (Real.cos_periodic.zsmul k φ).symm
  have hsin : Real.sin φ = Real.sin ψ := (Real.sin_periodic.zsmul k φ).symm
  have hα : α φ = α ψ := (hα_per.zsmul k φ).symm
  have hβ : β φ = β ψ := (hβ_per.zsmul k φ).symm
  rw [hcos, hsin, hα, hβ]
  exact ejzPhysicalKernel_polar hr hk_mem.1 hk_mem.2

/-- Exact hyperplane (line) integral of `ejzPhysicalKernel α β` along `(cos θ, sin θ)^⊥` in `ℝ²`
when `α, β` are `2π`-periodic and `0 < β`:
`∫ t : ℝ, K(-t sin θ, t cos θ) = (α(θ + π/2)/β(θ + π/2) + α(θ - π/2)/β(θ - π/2)) * m₀`. -/
theorem integral_line_ejzPhysical_eq {α β : ℝ → ℝ}
    (hα_per : Function.Periodic α (2 * Real.pi))
    (hβ_per : Function.Periodic β (2 * Real.pi))
    (hβ_pos : ∀ φ, 0 < β φ) (θ : ℝ) :
    ∫ t : ℝ, ejzPhysicalKernel α β
        (WithLp.toLp 2 ![t * (-Real.sin θ), t * Real.cos θ]) =
      (α (θ + Real.pi / 2) / β (θ + Real.pi / 2) +
        α (θ - Real.pi / 2) / β (θ - Real.pi / 2)) * ejzBumpMoment 0 := by
  let f : ℝ → ℝ := fun t ↦ ejzPhysicalKernel α β
    (WithLp.toLp 2 ![t * (-Real.sin θ), t * Real.cos θ])
  have hIoi : IntegrableOn f (Set.Ioi 0) := by
    have h1 := Integrable.const_mul (integrableOn_Ioi_pow_mul_ejzBump_mul (j := 0)
      (hβ_pos (θ + Real.pi / 2))) (α (θ + Real.pi / 2))
    refine IntegrableOn.congr_fun h1 (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp [f]
    rw [show -Real.sin θ = Real.cos (θ + Real.pi / 2) from (Real.cos_add_pi_div_two θ).symm,
      show Real.cos θ = Real.sin (θ + Real.pi / 2) from (Real.sin_add_pi_div_two θ).symm,
      ejzPhysicalKernel_polar_periodic hα_per hβ_per ht]
    simp [pow_zero]
  have hIio : IntegrableOn f (Set.Iio 0) := by
    have h1 := Integrable.const_mul (integrableOn_Ioi_pow_mul_ejzBump_mul (j := 0)
      (hβ_pos (θ - Real.pi / 2))) (α (θ - Real.pi / 2))
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding |>.2 h1
    rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) by ext x; simp] at hcomp
    refine IntegrableOn.congr_fun hcomp (fun t ht ↦ ?_) measurableSet_Iio
    have hneg_pos : 0 < -t := neg_pos.mpr (Set.mem_Iio.mp ht)
    dsimp [f]
    have hvec : WithLp.toLp 2 ![t * -Real.sin θ, t * Real.cos θ] =
        WithLp.toLp 2 ![(-t) * Real.cos (θ - Real.pi / 2), (-t) * Real.sin (θ - Real.pi / 2)] := by
      ext i; fin_cases i
      · simp [Real.cos_sub_pi_div_two]
      · simp [Real.sin_sub_pi_div_two]
    rw [hvec, ejzPhysicalKernel_polar_periodic hα_per hβ_per hneg_pos]
    simp [pow_zero]
  have hf_int : Integrable f := by
    have hIic : IntegrableOn f (Set.Iic 0) := hIio.congr_set_ae Iio_ae_eq_Iic.symm
    have hfull : (Set.Iic (0 : ℝ)) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
    rw [← integrableOn_univ, ← hfull]
    exact hIic.union hIoi
  have hsplit := integral_add_compl (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) hf_int
  have hpos_val : ∫ t in Set.Ioi (0 : ℝ), f t =
      α (θ + Real.pi / 2) / β (θ + Real.pi / 2) * ejzBumpMoment 0 := by
    have hcongr : Set.EqOn f
        (fun t ↦ α (θ + Real.pi / 2) * (t ^ 0 * ejzBump (t * β (θ + Real.pi / 2))))
        (Set.Ioi 0) := by
      intro t ht
      dsimp [f]
      rw [show -Real.sin θ = Real.cos (θ + Real.pi / 2) from (Real.cos_add_pi_div_two θ).symm,
        show Real.cos θ = Real.sin (θ + Real.pi / 2) from (Real.sin_add_pi_div_two θ).symm,
        ejzPhysicalKernel_polar_periodic hα_per hβ_per ht, pow_zero, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_pow_mul_ejzBump_mul (j := 0) (hβ_pos (θ + Real.pi / 2))]
    norm_num; ring
  have hneg_val : ∫ t in (Set.Ioi (0 : ℝ))ᶜ, f t =
      α (θ - Real.pi / 2) / β (θ - Real.pi / 2) * ejzBumpMoment 0 := by
    rw [compl_Ioi, show Set.Iic (0 : ℝ) = Set.Iic (-0) from by simp,
      ← integral_comp_neg_Ioi (0 : ℝ) f]
    have hcongr : Set.EqOn (fun t ↦ f (-t))
        (fun t ↦ α (θ - Real.pi / 2) * (t ^ 0 * ejzBump (t * β (θ - Real.pi / 2))))
        (Set.Ioi 0) := by
      intro t ht
      dsimp [f]
      have hvec : WithLp.toLp 2 ![-t * -Real.sin θ, -t * Real.cos θ] =
          WithLp.toLp 2 ![t * Real.cos (θ - Real.pi / 2), t * Real.sin (θ - Real.pi / 2)] := by
        ext i; fin_cases i
        · simp [Real.cos_sub_pi_div_two]
        · simp [Real.sin_sub_pi_div_two]
      rw [hvec, ejzPhysicalKernel_polar_periodic hα_per hβ_per ht, pow_zero, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_pow_mul_ejzBump_mul (j := 0) (hβ_pos (θ - Real.pi / 2))]
    norm_num; ring
  rw [← hsplit, hpos_val, hneg_val]
  ring

private noncomputable def euc2MeasEquivProdEJZ : Euc[2] ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_euc2MeasEquivProdEJZ :
    MeasurePreserving euc2MeasEquivProdEJZ volume (volume.prod volume) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma integral_euc2_eq_polarCoord {f : Euc[2] → ℝ} :
    ∫ x : Euc[2], f x =
      ∫ p in polarCoord.target,
        p.1 • f (WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2]) := by
  have hcomp := measurePreserving_euc2MeasEquivProdEJZ.integral_comp'
    (fun p : ℝ × ℝ ↦ f (WithLp.toLp 2 ![p.1, p.2]))
  have heq : (fun x : Euc[2] ↦ f (WithLp.toLp 2
      ![(euc2MeasEquivProdEJZ x).1, (euc2MeasEquivProdEJZ x).2])) = f := by
    ext x
    simp only [euc2MeasEquivProdEJZ, MeasurableEquiv.trans_apply,
      MeasurableEquiv.coe_toLp_symm, MeasurableEquiv.finTwoArrow_apply]
    congr 1
    ext i; fin_cases i <;> rfl
  change ∫ x : Euc[2], f x = _
  rw [← heq, hcomp]
  exact (integral_comp_polarCoord_symm (fun p : ℝ × ℝ ↦ f (WithLp.toLp 2 ![p.1, p.2]))).symm

/-- Exact 2D surface-tension polar integral for `ejzPhysicalKernel α β`:
`kernelSurfaceTension (ejzPhysicalKernel α β) (cos θ, sin θ) =
  (1 / 2) * ejzBumpMoment 2 * ∫ φ in (-π)..π, α φ * β φ ^ (-3) * |cos (φ - θ)|`. -/
theorem kernelSurfaceTension_ejzPhysical_eq {α β : ℝ → ℝ}
    (hα_meas : Measurable α) (hβ_meas : Measurable β)
    (hα_bd : ∃ M, ∀ φ, |α φ| ≤ M)
    (hβ_pos : ∃ b₀ > 0, ∀ φ, b₀ ≤ β φ) (θ : ℝ) :
    kernelSurfaceTension (ejzPhysicalKernel α β) (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) =
      (1 / 2 : ℝ) * ejzBumpMoment 2 *
        ∫ φ in (-Real.pi)..Real.pi, α φ * (β φ) ^ (-3 : ℤ) * |Real.cos (φ - θ)| := by
  obtain ⟨M, hM⟩ := hα_bd
  obtain ⟨b₀, hb₀, hb_ge⟩ := hβ_pos
  have hβ_pos' : ∀ φ, 0 < β φ := fun φ ↦ lt_of_lt_of_le hb₀ (hb_ge φ)
  rw [kernelSurfaceTension_def, integral_euc2_eq_polarCoord]
  have hset : ∫ p in polarCoord.target,
      p.1 • (|inner ℝ (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])
          (WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2])| *
        ejzPhysicalKernel α β (WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2])) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (p.1 ^ 2 * ejzBump (p.1 * β p.2)) * (α p.2 * |Real.cos (p.2 - θ)|) := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
    rcases hp with ⟨hr, hφ⟩
    have hr_pos : 0 < p.1 := Set.mem_Ioi.mp hr
    have hinner : inner ℝ (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])
        (WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2]) =
        p.1 * Real.cos (p.2 - θ) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      rw [Real.cos_sub]; ring
    rw [hinner, abs_mul, abs_of_pos hr_pos, ejzPhysicalKernel_polar hr_pos hφ.1 hφ.2.le,
      smul_eq_mul]
    ring
  rw [hset]
  have hprod_int : Integrable
      (fun p : ℝ × ℝ ↦ (p.1 ^ 2 * ejzBump (p.1 * β p.2)) * (α p.2 * |Real.cos (p.2 - θ)|))
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    have hdom_fn : Integrable
        (fun p : ℝ × ℝ ↦ (p.1 ^ 2 * (if p.1 ≤ 2 / b₀ then (1 : ℝ) else 0)) * M)
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      have h1 : Integrable (fun r : ℝ ↦ r ^ 2 * (if r ≤ 2 / b₀ then (1 : ℝ) else 0))
          (volume.restrict (Set.Ioi 0)) := by
        have hi : IntegrableOn (fun r : ℝ ↦ r ^ 2) (Set.Ioc 0 (2 / b₀)) :=
          (continuous_pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        rw [Integrable, ← Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ 2 / b₀)]
        refine (hi.congr_fun (fun r hr ↦ by simp [hr.2]) measurableSet_Ioc).union ?_
        refine IntegrableOn.congr_fun integrableOn_zero (fun r hr ↦ ?_) measurableSet_Ioi
        simp [not_le.mpr (Set.mem_Ioi.mp hr)]
      have h2 : Integrable (fun _ : ℝ ↦ M) (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
        integrableOn_const (hs := by simp)
      exact h1.mul_prod h2
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (p.1 ^ 2 * ejzBump (p.1 * β p.2)) * (α p.2 * |Real.cos (p.2 - θ)|))
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      refine Measurable.aestronglyMeasurable ?_
      refine ((measurable_fst.pow_const 2).mul
        (measurable_ejzBump.comp (measurable_fst.mul (hβ_meas.comp measurable_snd)))).mul ?_
      exact (hα_meas.comp measurable_snd).mul
        ((Real.continuous_cos.comp (continuous_snd.sub continuous_const)).abs.measurable)
    refine hdom_fn.mono' hmeas ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioi 0)).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))),
        p.1 ∈ Set.Ioi (0 : ℝ) ∧ p.2 ∈ Set.Ioo (-Real.pi) Real.pi := by
      have hprod_eq :
          (volume.restrict (Set.Ioi (0 : ℝ))).prod
            (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) =
          (volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
        Measure.prod_restrict (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)
      have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
      rw [hprod_eq, ← hvol]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)
    filter_upwards [hae] with p hp
    have hr_pos : 0 < p.1 := Set.mem_Ioi.mp hp.1
    have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p.1),
      abs_of_nonneg (ejzBump_nonneg _), abs_abs]
    have h_ind : ejzBump (p.1 * β p.2) ≤ if p.1 ≤ 2 / b₀ then (1 : ℝ) else 0 := by
      split_ifs with hle
      · exact ejzBump_le_one _
      · push Not at hle
        have h2 : 2 < p.1 * β p.2 := by
          calc 2 = (2 / b₀) * b₀ := by field_simp [hb₀.ne']
            _ < p.1 * b₀ := mul_lt_mul_of_pos_right hle hb₀
            _ ≤ p.1 * β p.2 := mul_le_mul_of_nonneg_left (hb_ge p.2) hr_pos.le
        rw [ejzBump_eq_zero_of_not_mem (fun h ↦ not_lt_of_gt h2 h.2)]
    have h_ang : |α p.2| * |Real.cos (p.2 - θ)| ≤ M := by
      calc |α p.2| * |Real.cos (p.2 - θ)| ≤ M * 1 :=
            mul_le_mul (hM p.2) (Real.abs_cos_le_one _) (abs_nonneg _) hM_nonneg
        _ = M := mul_one _
    exact mul_le_mul (mul_le_mul_of_nonneg_left h_ind (sq_nonneg _)) h_ang (by positivity)
      (by positivity)
  have hprod_eq :
      (volume : Measure (ℝ × ℝ)).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) =
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) :=
    (Measure.prod_restrict (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)).symm
  rw [show ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (p.1 ^ 2 * ejzBump (p.1 * β p.2)) * (α p.2 * |Real.cos (p.2 - θ)|) =
      ∫ p, (p.1 ^ 2 * ejzBump (p.1 * β p.2)) * (α p.2 * |Real.cos (p.2 - θ)|)
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) by
    rw [← hprod_eq], integral_prod_symm _ hprod_int]
  have hinner_eval : ∀ φ : ℝ,
      ∫ r in Set.Ioi (0 : ℝ), (r ^ 2 * ejzBump (r * β φ)) * (α φ * |Real.cos (φ - θ)|) =
        ejzBumpMoment 2 * (α φ * (β φ) ^ (-3 : ℤ) * |Real.cos (φ - θ)|) := fun φ ↦ by
    rw [integral_mul_const, integral_Ioi_pow_mul_ejzBump_mul (j := 2) (hβ_pos' φ)]
    norm_num
    ring
  simp_rw [hinner_eval, integral_const_mul]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hIoc_eq : Set.Ioo (-Real.pi) Real.pi =ᵐ[volume] Set.Ioc (-Real.pi) Real.pi :=
    Ioo_ae_eq_Ioc
  rw [setIntegral_congr_set hIoc_eq]
  have hcos : ∀ x : ℝ, |Real.cos (x - θ)| = |Real.cos (-θ + x)| := fun x ↦ by
    rw [sub_eq_neg_add]
  simp_rw [hcos]
  rw [mul_assoc]

/-- Surface tension recovery for `ejzPhysicalKernel α β`: if `γ` is `C²` and `π`-periodic,
`α, β` satisfy `α(φ) β(φ)⁻³ m₂ = 2 T⁻¹ γ(φ)` for all `φ`, then
`kernelSurfaceTension (ejzPhysicalKernel α β) (cos θ, sin θ) = γ θ`. -/
theorem kernelSurfaceTension_ejzPhysical_eq_gamma {α β γ : ℝ → ℝ}
    (hγc : ContDiff ℝ 2 γ) (hγp : Function.Periodic γ Real.pi)
    (hα_meas : Measurable α) (hβ_meas : Measurable β)
    (hα_bd : ∃ M, ∀ φ, |α φ| ≤ M)
    (hβ_pos : ∃ b₀ > 0, ∀ φ, b₀ ≤ β φ)
    (hmatch : ∀ φ, α φ * (β φ) ^ (-3 : ℤ) * ejzBumpMoment 2 = 2 * eeInvCosine2D γ φ)
    (θ : ℝ) :
    kernelSurfaceTension (ejzPhysicalKernel α β) (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) =
      γ θ := by
  rw [kernelSurfaceTension_ejzPhysical_eq hα_meas hβ_meas hα_bd hβ_pos θ]
  have hcongr : ∀ φ, α φ * (β φ) ^ (-3 : ℤ) * |Real.cos (φ - θ)| =
      (2 / ejzBumpMoment 2) * (eeInvCosine2D γ φ * |Real.cos (φ - θ)|) := fun φ ↦ by
    have hm2 : ejzBumpMoment 2 ≠ 0 := (ejzBumpMoment_pos 2).ne'
    calc α φ * (β φ) ^ (-3 : ℤ) * |Real.cos (φ - θ)|
        = (α φ * (β φ) ^ (-3 : ℤ) * ejzBumpMoment 2) / ejzBumpMoment 2 * |Real.cos (φ - θ)| := by
          field_simp [hm2]
      _ = (2 * eeInvCosine2D γ φ) / ejzBumpMoment 2 * |Real.cos (φ - θ)| := by rw [hmatch φ]
      _ = (2 / ejzBumpMoment 2) * (eeInvCosine2D γ φ * |Real.cos (φ - θ)|) := by ring
  have hint_eq : ∫ φ in (-Real.pi)..Real.pi, α φ * (β φ) ^ (-3 : ℤ) * |Real.cos (φ - θ)| =
      (2 / ejzBumpMoment 2) *
        ∫ φ in (-Real.pi)..Real.pi, eeInvCosine2D γ φ * |Real.cos (φ - θ)| := by
    simp_rw [hcongr]
    exact intervalIntegral.integral_const_mul _ _
  have hper : Function.Periodic (fun φ ↦ eeInvCosine2D γ φ * |Real.cos (φ - θ)|)
      (2 * Real.pi) := fun φ ↦ by
    have hp2 : Function.Periodic (eeInvCosine2D γ) (2 * Real.pi) := by
      simpa [two_mul] using (eeInvCosine2D_periodic hγp).nat_mul 2
    dsimp only
    rw [hp2 φ, show φ + 2 * Real.pi - θ = (φ - θ) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hshift' : ∫ φ in (-Real.pi)..Real.pi, eeInvCosine2D γ φ * |Real.cos (φ - θ)| =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), eeInvCosine2D γ φ * |Real.cos (φ - θ)| := by
    have hp := hper.intervalIntegral_add_eq (-Real.pi) Real.pi
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      show Real.pi + 2 * Real.pi = 2 * Real.pi + Real.pi by ring] at hp
    have hp2 := hper.intervalIntegral_add_eq 0 Real.pi
    rw [zero_add, add_comm Real.pi (2 * Real.pi)] at hp2
    exact hp.trans hp2.symm
  rw [hint_eq, hshift', eeInvCosine2D_cosine_transform hγc hγp θ]
  have hm2 : ejzBumpMoment 2 ≠ 0 := (ejzBumpMoment_pos 2).ne'
  field_simp [hm2]

/-- Source paper's `σ(θ) = μ(θ)(γ''(θ) + γ(θ))` for the EJZ Type I kernel. -/
noncomputable def ejzPhysicalSigma (γ μ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  μ θ * (deriv (deriv γ) θ + γ θ)

/-- Source paper's `α²(θ)` formula for the EJZ Type I kernel:
`m_2 / (32 m_0^3 μ(θ - π/2)^2 σ(θ - π/2))`. -/
noncomputable def ejzPhysicalAlphaSqPaper (γ μ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ejzBumpMoment 2 /
    (32 * ejzBumpMoment 0 ^ 3 * μ (θ - Real.pi / 2) ^ 2 * ejzPhysicalSigma γ μ (θ - Real.pi / 2))

/-- Source paper's `β²(θ)` formula for the EJZ Type I kernel:
`m_2 / (2 m_0 σ(θ - π/2))`. -/
noncomputable def ejzPhysicalBetaSqPaper (γ μ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ejzBumpMoment 2 / (2 * ejzBumpMoment 0 * ejzPhysicalSigma γ μ (θ - Real.pi / 2))

/-- Positive square root `α(θ)` for the EJZ Type I kernel. -/
noncomputable def ejzPhysicalAlphaPaper (γ μ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  Real.sqrt (ejzPhysicalAlphaSqPaper γ μ θ)

/-- Positive square root `β(θ)` for the EJZ Type I kernel. -/
noncomputable def ejzPhysicalBetaPaper (γ μ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  Real.sqrt (ejzPhysicalBetaSqPaper γ μ θ)

/-- Constant-factor analysis of the EJZ Type I parameter formulas on the unit isotropic benchmark
`γ ≡ 1, μ ≡ 1`: `(α / β) * m₀ = 1 / 4` and `α * β⁻³ * m₂ = 1 / 2`. Thus
`kernelSurfaceTension K (cos θ, sin θ) = 1` matches `γ`, while the line integral `∫_{n^⊥} K = 1 / 2`
gives `(∫_{n^⊥} K)⁻¹ = 2 ≠ 1 = μ` and `(2 ∫_{n^⊥} K)⁻¹ = 1`. -/
theorem ejzPhysical_paper_const_one (θ : ℝ) :
    ejzPhysicalAlphaPaper (fun _ ↦ 1) (fun _ ↦ 1) θ /
        ejzPhysicalBetaPaper (fun _ ↦ 1) (fun _ ↦ 1) θ * ejzBumpMoment 0 = 1 / 4 ∧
      ejzPhysicalAlphaPaper (fun _ ↦ 1) (fun _ ↦ 1) θ *
        (ejzPhysicalBetaPaper (fun _ ↦ 1) (fun _ ↦ 1) θ) ^ (-3 : ℤ) * ejzBumpMoment 2 = 1 / 2 := by
  have hm0 : 0 < ejzBumpMoment 0 := ejzBumpMoment_pos 0
  have hm2 : 0 < ejzBumpMoment 2 := ejzBumpMoment_pos 2
  have hsig : ejzPhysicalSigma (fun _ ↦ 1) (fun _ ↦ 1) (θ - Real.pi / 2) = 1 := by
    simp [ejzPhysicalSigma, deriv_const']
  have hα : ejzPhysicalAlphaSqPaper (fun _ ↦ 1) (fun _ ↦ 1) θ =
      ejzBumpMoment 2 / (32 * ejzBumpMoment 0 ^ 3) := by
    simp [ejzPhysicalAlphaSqPaper, hsig]
  have hβ : ejzPhysicalBetaSqPaper (fun _ ↦ 1) (fun _ ↦ 1) θ =
      ejzBumpMoment 2 / (2 * ejzBumpMoment 0) := by
    simp [ejzPhysicalBetaSqPaper, hsig]
  have hα_pos : 0 < ejzPhysicalAlphaSqPaper (fun _ ↦ 1) (fun _ ↦ 1) θ := by
    rw [hα]; positivity
  have hβ_pos : 0 < ejzPhysicalBetaSqPaper (fun _ ↦ 1) (fun _ ↦ 1) θ := by
    rw [hβ]; positivity
  constructor
  · have hsq : (ejzPhysicalAlphaPaper (fun _ ↦ 1) (fun _ ↦ 1) θ /
        ejzPhysicalBetaPaper (fun _ ↦ 1) (fun _ ↦ 1) θ * ejzBumpMoment 0) ^ 2 =
          (1 / 4 : ℝ) ^ 2 := by
      rw [mul_pow, div_pow, ejzPhysicalAlphaPaper, ejzPhysicalBetaPaper,
        Real.sq_sqrt hα_pos.le, Real.sq_sqrt hβ_pos.le, hα, hβ]
      field_simp [hm0.ne', hm2.ne']
      ring
    have hnonneg : 0 ≤ ejzPhysicalAlphaPaper (fun _ ↦ 1) (fun _ ↦ 1) θ /
        ejzPhysicalBetaPaper (fun _ ↦ 1) (fun _ ↦ 1) θ * ejzBumpMoment 0 := by
      unfold ejzPhysicalAlphaPaper ejzPhysicalBetaPaper
      positivity
    nlinarith
  · have hsq : (ejzPhysicalAlphaPaper (fun _ ↦ 1) (fun _ ↦ 1) θ *
        (ejzPhysicalBetaPaper (fun _ ↦ 1) (fun _ ↦ 1) θ) ^ (-3 : ℤ) *
          ejzBumpMoment 2) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, ejzPhysicalAlphaPaper, ejzPhysicalBetaPaper, Real.sq_sqrt hα_pos.le]
      have hsq3 : ((Real.sqrt (ejzPhysicalBetaSqPaper (fun _ ↦ 1) (fun _ ↦ 1) θ)) ^ (-3 : ℤ)) ^ 2 =
          (ejzPhysicalBetaSqPaper (fun _ ↦ 1) (fun _ ↦ 1) θ) ^ (-3 : ℤ) := by
        rw [zpow_neg, zpow_neg, inv_pow, zpow_ofNat, zpow_ofNat, ← pow_mul, mul_comm 3 2,
          pow_mul, Real.sq_sqrt hβ_pos.le]
      rw [hsq3, hα, hβ]
      have hz : (ejzBumpMoment 2 / (2 * ejzBumpMoment 0)) ^ (-3 : ℤ) =
          (2 * ejzBumpMoment 0) ^ 3 / ejzBumpMoment 2 ^ 3 := by
        rw [zpow_neg, zpow_ofNat, div_pow, inv_div]
      rw [hz]
      field_simp [hm0.ne', hm2.ne']
      ring
    have hnonneg : 0 ≤ ejzPhysicalAlphaPaper (fun _ ↦ 1) (fun _ ↦ 1) θ *
        (ejzPhysicalBetaPaper (fun _ ↦ 1) (fun _ ↦ 1) θ) ^ (-3 : ℤ) * ejzBumpMoment 2 := by
      unfold ejzPhysicalAlphaPaper ejzPhysicalBetaPaper
      positivity
    nlinarith

/-- Corrected `β²(θ)` for EJZ Type I realizing both `γ` and `(∫_{n^⊥} K)⁻¹ = μ`. -/
noncomputable def ejzPhysicalBetaSqExact (γ μ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ejzBumpMoment 2 / (4 * ejzBumpMoment 0 * μ (θ - Real.pi / 2) * eeInvCosine2D γ θ)

/-- Corrected `α²(θ)` for EJZ Type I realizing both `γ` and `(∫_{n^⊥} K)⁻¹ = μ`. -/
noncomputable def ejzPhysicalAlphaSqExact (γ μ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ejzBumpMoment 2 /
    (16 * ejzBumpMoment 0 ^ 3 * μ (θ - Real.pi / 2) ^ 3 * eeInvCosine2D γ θ)

/-- Positive square root `α_exact(θ)`. -/
noncomputable def ejzPhysicalAlphaExact (γ μ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  Real.sqrt (ejzPhysicalAlphaSqExact γ μ θ)

/-- Positive square root `β_exact(θ)`. -/
noncomputable def ejzPhysicalBetaExact (γ μ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  Real.sqrt (ejzPhysicalBetaSqExact γ μ θ)

/-- Algebraic verification that `ejzPhysicalAlphaExact`, `ejzPhysicalBetaExact` solve both the
surface-tension relation `α β⁻³ m₂ = 2 T⁻¹ γ` and the mobility relation
`2 (α / β) m₀ = μ(θ - π/2)⁻¹` whenever `0 < μ` and `0 < T⁻¹ γ`. -/
theorem ejzPhysicalExact_relations {γ μ : ℝ → ℝ} (θ : ℝ)
    (hμ : 0 < μ (θ - Real.pi / 2)) (hT : 0 < eeInvCosine2D γ θ) :
    ejzPhysicalAlphaExact γ μ θ / ejzPhysicalBetaExact γ μ θ * ejzBumpMoment 0 =
        (2 * μ (θ - Real.pi / 2))⁻¹ ∧
      ejzPhysicalAlphaExact γ μ θ * (ejzPhysicalBetaExact γ μ θ) ^ (-3 : ℤ) * ejzBumpMoment 2 =
        2 * eeInvCosine2D γ θ := by
  have hm0 : 0 < ejzBumpMoment 0 := ejzBumpMoment_pos 0
  have hm2 : 0 < ejzBumpMoment 2 := ejzBumpMoment_pos 2
  have hα_pos : 0 < ejzPhysicalAlphaSqExact γ μ θ := by
    unfold ejzPhysicalAlphaSqExact; positivity
  have hβ_pos : 0 < ejzPhysicalBetaSqExact γ μ θ := by
    unfold ejzPhysicalBetaSqExact; positivity
  constructor
  · have hsq : (ejzPhysicalAlphaExact γ μ θ / ejzPhysicalBetaExact γ μ θ * ejzBumpMoment 0) ^ 2 =
        ((2 * μ (θ - Real.pi / 2))⁻¹) ^ 2 := by
      rw [mul_pow, div_pow, ejzPhysicalAlphaExact, ejzPhysicalBetaExact,
        Real.sq_sqrt hα_pos.le, Real.sq_sqrt hβ_pos.le]
      unfold ejzPhysicalAlphaSqExact ejzPhysicalBetaSqExact
      field_simp [hm0.ne', hm2.ne', hμ.ne', hT.ne']
      ring
    have hn1 : 0 ≤ ejzPhysicalAlphaExact γ μ θ / ejzPhysicalBetaExact γ μ θ * ejzBumpMoment 0 := by
      unfold ejzPhysicalAlphaExact ejzPhysicalBetaExact; positivity
    have hn2 : 0 ≤ (2 * μ (θ - Real.pi / 2))⁻¹ := by positivity
    nlinarith
  · have hsq : (ejzPhysicalAlphaExact γ μ θ * (ejzPhysicalBetaExact γ μ θ) ^ (-3 : ℤ) *
        ejzBumpMoment 2) ^ 2 = (2 * eeInvCosine2D γ θ) ^ 2 := by
      rw [mul_pow, mul_pow, ejzPhysicalAlphaExact, ejzPhysicalBetaExact, Real.sq_sqrt hα_pos.le]
      have hsq3 : ((Real.sqrt (ejzPhysicalBetaSqExact γ μ θ)) ^ (-3 : ℤ)) ^ 2 =
          (ejzPhysicalBetaSqExact γ μ θ) ^ (-3 : ℤ) := by
        rw [zpow_neg, zpow_neg, inv_pow, zpow_ofNat, zpow_ofNat, ← pow_mul, mul_comm 3 2,
          pow_mul, Real.sq_sqrt hβ_pos.le]
      rw [hsq3]
      unfold ejzPhysicalAlphaSqExact ejzPhysicalBetaSqExact
      have hz : (ejzBumpMoment 2 / (4 * ejzBumpMoment 0 * μ (θ - Real.pi / 2) *
          eeInvCosine2D γ θ)) ^ (-3 : ℤ) =
          (4 * ejzBumpMoment 0 * μ (θ - Real.pi / 2) * eeInvCosine2D γ θ) ^ 3 /
            ejzBumpMoment 2 ^ 3 := by
        rw [zpow_neg, zpow_ofNat, div_pow, inv_div]
      rw [hz]
      have hμ' : μ ((θ * 2 - Real.pi) / 2) ≠ 0 := by
        convert hμ.ne' using 2; ring
      field_simp [hm0.ne', hm2.ne', hμ.ne', hμ', hT.ne']
      ring
    have hn1 : 0 ≤ ejzPhysicalAlphaExact γ μ θ * (ejzPhysicalBetaExact γ μ θ) ^ (-3 : ℤ) *
        ejzBumpMoment 2 := by
      unfold ejzPhysicalAlphaExact ejzPhysicalBetaExact; positivity
    nlinarith [hT]

private lemma continuous_eeInvCosine2D_ejz {γ : ℝ → ℝ} (hγc : ContDiff ℝ 2 γ) :
    Continuous (eeInvCosine2D γ) := by
  have h1 := (hγc.deriv' : ContDiff ℝ 1 (deriv γ)).continuous_deriv (by norm_num)
  have h0 := hγc.continuous
  change Continuous (fun θ ↦
    (1 / 4 : ℝ) * (deriv (deriv γ) (θ + Real.pi / 2) + γ (θ + Real.pi / 2)))
  fun_prop

private lemma continuous_ejzPhysicalBetaExact {γ μ : ℝ → ℝ} (hγc : ContDiff ℝ 2 γ)
    (hμc : Continuous μ) (hμ : ∀ θ, 0 < μ θ) (hT : ∀ θ, 0 < eeInvCosine2D γ θ) :
    Continuous (ejzPhysicalBetaExact γ μ) := by
  have hm0 : 0 < ejzBumpMoment 0 := ejzBumpMoment_pos 0
  have hTc := continuous_eeInvCosine2D_ejz hγc
  have hden : ∀ θ, 4 * ejzBumpMoment 0 * μ (θ - Real.pi / 2) * eeInvCosine2D γ θ ≠ 0 :=
    fun θ ↦ by have := hμ (θ - Real.pi / 2); have := hT θ; positivity
  unfold ejzPhysicalBetaExact ejzPhysicalBetaSqExact
  fun_prop (disch := assumption)

private lemma continuous_ejzPhysicalAlphaExact {γ μ : ℝ → ℝ} (hγc : ContDiff ℝ 2 γ)
    (hμc : Continuous μ) (hμ : ∀ θ, 0 < μ θ) (hT : ∀ θ, 0 < eeInvCosine2D γ θ) :
    Continuous (ejzPhysicalAlphaExact γ μ) := by
  have hm0 : 0 < ejzBumpMoment 0 := ejzBumpMoment_pos 0
  have hTc := continuous_eeInvCosine2D_ejz hγc
  have hden : ∀ θ,
      16 * ejzBumpMoment 0 ^ 3 * μ (θ - Real.pi / 2) ^ 3 * eeInvCosine2D γ θ ≠ 0 :=
    fun θ ↦ by have := hμ (θ - Real.pi / 2); have := hT θ; positivity
  unfold ejzPhysicalAlphaExact ejzPhysicalAlphaSqExact
  fun_prop (disch := assumption)

private lemma periodic_ejzPhysicalBetaExact {γ μ : ℝ → ℝ}
    (hγp : Function.Periodic γ Real.pi) (hμp : Function.Periodic μ Real.pi) :
    Function.Periodic (ejzPhysicalBetaExact γ μ) Real.pi := fun θ ↦ by
  have hTp := eeInvCosine2D_periodic hγp θ
  have hμ' : μ (θ + Real.pi - Real.pi / 2) = μ (θ - Real.pi / 2) := by
    rw [show θ + Real.pi - Real.pi / 2 = (θ - Real.pi / 2) + Real.pi by ring, hμp]
  simp only [ejzPhysicalBetaExact, ejzPhysicalBetaSqExact, hTp, hμ']

private lemma periodic_ejzPhysicalAlphaExact {γ μ : ℝ → ℝ}
    (hγp : Function.Periodic γ Real.pi) (hμp : Function.Periodic μ Real.pi) :
    Function.Periodic (ejzPhysicalAlphaExact γ μ) Real.pi := fun θ ↦ by
  have hTp := eeInvCosine2D_periodic hγp θ
  have hμ' : μ (θ + Real.pi - Real.pi / 2) = μ (θ - Real.pi / 2) := by
    rw [show θ + Real.pi - Real.pi / 2 = (θ - Real.pi / 2) + Real.pi by ring, hμp]
  simp only [ejzPhysicalAlphaExact, ejzPhysicalAlphaSqExact, hTp, hμ']

private lemma exists_bound_periodic {f : ℝ → ℝ} (hfc : Continuous f)
    (hfp : Function.Periodic f Real.pi) : ∃ M, ∀ φ, |f φ| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn
    hfc.continuousOn
  refine ⟨M, fun φ ↦ ?_⟩
  obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ioc Real.pi_pos φ 0
  rw [zero_add] at hk
  rw [← hfp.zsmul k φ]
  simpa [Real.norm_eq_abs] using hM (φ + k • Real.pi) ⟨hk.1.le, hk.2⟩

private lemma exists_pos_le_periodic {f : ℝ → ℝ} (hfc : Continuous f)
    (hfp : Function.Periodic f Real.pi) (hfpos : ∀ φ, 0 < f φ) :
    ∃ b₀ > 0, ∀ φ, b₀ ≤ f φ := by
  have hinv_c : Continuous (fun φ ↦ (f φ)⁻¹) := hfc.inv₀ (fun φ ↦ (hfpos φ).ne')
  have hinv_p : Function.Periodic (fun φ ↦ (f φ)⁻¹) Real.pi := fun φ ↦ by simp [hfp φ]
  obtain ⟨M, hM⟩ := exists_bound_periodic hinv_c hinv_p
  have hM_pos : 0 < M := lt_of_lt_of_le (inv_pos.mpr (hfpos 0))
    ((le_abs_self _).trans (hM 0))
  refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun φ ↦ ?_⟩
  have hle : (f φ)⁻¹ ≤ M := (le_abs_self _).trans (hM φ)
  have h1 := inv_anti₀ (inv_pos.mpr (hfpos φ)) hle
  rwa [inv_inv] at h1

private lemma ejzPhysicalBetaExact_pos {γ μ : ℝ → ℝ}
    (hμ : ∀ θ, 0 < μ θ) (hT : ∀ θ, 0 < eeInvCosine2D γ θ) (φ : ℝ) :
    0 < ejzPhysicalBetaExact γ μ φ := by
  have hm0 : 0 < ejzBumpMoment 0 := ejzBumpMoment_pos 0
  have hm2 : 0 < ejzBumpMoment 2 := ejzBumpMoment_pos 2
  have := hμ (φ - Real.pi / 2)
  have := hT φ
  unfold ejzPhysicalBetaExact ejzPhysicalBetaSqExact
  positivity

/-- **End-to-end EJZ Type I Surface-Tension Recovery (`§3.2`, `\eqref{ab1}`)**:
For any `C²`, `π`-periodic anisotropy `γ` with `0 < eeInvCosine2D γ` and continuous `π`-periodic
mobility `μ > 0`, the 2D EJZ Type I physical kernel built from `ejzPhysicalAlphaExact γ μ` and
`ejzPhysicalBetaExact γ μ` exactly recovers `kernelSurfaceTension K (cos θ, sin θ) = γ θ`. -/
theorem kernelSurfaceTension_ejzPhysicalExact_eq_gamma {γ μ : ℝ → ℝ}
    (hγc : ContDiff ℝ 2 γ) (hγp : Function.Periodic γ Real.pi)
    (hμc : Continuous μ) (hμp : Function.Periodic μ Real.pi)
    (hμ : ∀ θ, 0 < μ θ) (hT : ∀ θ, 0 < eeInvCosine2D γ θ) (θ : ℝ) :
    kernelSurfaceTension
        (ejzPhysicalKernel (ejzPhysicalAlphaExact γ μ) (ejzPhysicalBetaExact γ μ))
        (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) = γ θ :=
  kernelSurfaceTension_ejzPhysical_eq_gamma hγc hγp
    (continuous_ejzPhysicalAlphaExact hγc hμc hμ hT).measurable
    (continuous_ejzPhysicalBetaExact hγc hμc hμ hT).measurable
    (exists_bound_periodic (continuous_ejzPhysicalAlphaExact hγc hμc hμ hT)
      (periodic_ejzPhysicalAlphaExact hγp hμp))
    (exists_pos_le_periodic (continuous_ejzPhysicalBetaExact hγc hμc hμ hT)
      (periodic_ejzPhysicalBetaExact hγp hμp) (ejzPhysicalBetaExact_pos hμ hT))
    (fun φ ↦ (ejzPhysicalExact_relations φ (hμ _) (hT φ)).2) θ

/-- **End-to-end EJZ Type I Hyperplane Mobility Recovery (`§3.2`, `\eqref{ab1}`)**:
Under the same hypotheses, the 2D EJZ Type I physical kernel built from `ejzPhysicalAlphaExact γ μ`
and `ejzPhysicalBetaExact γ μ` recovers `(∫_{n(θ)^⊥} K)⁻¹ = μ θ`. -/
theorem inv_integral_line_ejzPhysicalExact_eq_mu {γ μ : ℝ → ℝ}
    (hγp : Function.Periodic γ Real.pi) (hμp : Function.Periodic μ Real.pi)
    (hμ : ∀ θ, 0 < μ θ) (hT : ∀ θ, 0 < eeInvCosine2D γ θ) (θ : ℝ) :
    (∫ t : ℝ, ejzPhysicalKernel (ejzPhysicalAlphaExact γ μ) (ejzPhysicalBetaExact γ μ)
        (WithLp.toLp 2 ![t * (-Real.sin θ), t * Real.cos θ]))⁻¹ = μ θ := by
  have hα2p : Function.Periodic (ejzPhysicalAlphaExact γ μ) (2 * Real.pi) := by
    simpa [two_mul] using (periodic_ejzPhysicalAlphaExact hγp hμp).nat_mul 2
  have hβ2p : Function.Periodic (ejzPhysicalBetaExact γ μ) (2 * Real.pi) := by
    simpa [two_mul] using (periodic_ejzPhysicalBetaExact hγp hμp).nat_mul 2
  rw [integral_line_ejzPhysical_eq hα2p hβ2p (ejzPhysicalBetaExact_pos hμ hT) θ]
  have hr1 := (ejzPhysicalExact_relations (θ + Real.pi / 2)
    (hμ _) (hT (θ + Real.pi / 2))).1
  have hr2 := (ejzPhysicalExact_relations (θ - Real.pi / 2)
    (hμ _) (hT (θ - Real.pi / 2))).1
  have hm0 : ejzBumpMoment 0 ≠ 0 := (ejzBumpMoment_pos 0).ne'
  have hq1 : ejzPhysicalAlphaExact γ μ (θ + Real.pi / 2) /
      ejzPhysicalBetaExact γ μ (θ + Real.pi / 2) * ejzBumpMoment 0 = (2 * μ θ)⁻¹ := by
    simpa [add_sub_cancel_right] using hr1
  have hq2 : ejzPhysicalAlphaExact γ μ (θ - Real.pi / 2) /
      ejzPhysicalBetaExact γ μ (θ - Real.pi / 2) * ejzBumpMoment 0 = (2 * μ θ)⁻¹ := by
    have hshift : θ - Real.pi / 2 - Real.pi / 2 + Real.pi = θ := by ring
    have hμeq : μ (θ - Real.pi / 2 - Real.pi / 2) = μ θ := by
      rw [← hμp (θ - Real.pi / 2 - Real.pi / 2), hshift]
    rwa [hμeq] at hr2
  have hsum : (ejzPhysicalAlphaExact γ μ (θ + Real.pi / 2) /
        ejzPhysicalBetaExact γ μ (θ + Real.pi / 2) +
      ejzPhysicalAlphaExact γ μ (θ - Real.pi / 2) /
        ejzPhysicalBetaExact γ μ (θ - Real.pi / 2)) * ejzBumpMoment 0 = (μ θ)⁻¹ := by
    rw [add_mul, hq1, hq2]
    have hμ0 : μ θ ≠ 0 := (hμ θ).ne'
    field_simp [hμ0]
    norm_num
  rw [hsum, inv_inv]

/-- **End-to-end EJZ Type I Admissibility (`§3.2`, `\eqref{eq:kernelassum}`)**:
When `γ` and `μ` are `π`-periodic (`γ` `C²`, `μ` continuous, `0 < μ`, `0 < eeInvCosine2D γ`) and
normalized to unit total mass `m₁ ∫_{-π}^{π} α(φ) β(φ)⁻² dφ = 1`, the resulting EJZ Type I kernel
`ejzPhysicalKernel (ejzPhysicalAlphaExact γ μ) (ejzPhysicalBetaExact γ μ)` satisfies
`IsAdmissibleKernel 2`. -/
theorem isAdmissibleKernel_ejzPhysicalExact {γ μ : ℝ → ℝ}
    (hγc : ContDiff ℝ 2 γ) (hγp : Function.Periodic γ Real.pi)
    (hμc : Continuous μ) (hμp : Function.Periodic μ Real.pi)
    (hμ : ∀ θ, 0 < μ θ) (hT : ∀ θ, 0 < eeInvCosine2D γ θ)
    (hmass : ejzBumpMoment 1 *
      ∫ φ in (-Real.pi)..Real.pi,
        ejzPhysicalAlphaExact γ μ φ * (ejzPhysicalBetaExact γ μ φ) ^ (-2 : ℤ) = 1) :
    IsAdmissibleKernel 2
      (ejzPhysicalKernel (ejzPhysicalAlphaExact γ μ) (ejzPhysicalBetaExact γ μ)) := by
  let α := ejzPhysicalAlphaExact γ μ
  let β := ejzPhysicalBetaExact γ μ
  have hα_meas : Measurable α := (continuous_ejzPhysicalAlphaExact hγc hμc hμ hT).measurable
  have hβ_meas : Measurable β := (continuous_ejzPhysicalBetaExact hγc hμc hμ hT).measurable
  have hα_per : Function.Periodic α Real.pi := periodic_ejzPhysicalAlphaExact hγp hμp
  have hβ_per : Function.Periodic β Real.pi := periodic_ejzPhysicalBetaExact hγp hμp
  have hα2p : Function.Periodic α (2 * Real.pi) := by
    simpa [two_mul] using hα_per.nat_mul 2
  have hβ2p : Function.Periodic β (2 * Real.pi) := by
    simpa [two_mul] using hβ_per.nat_mul 2
  obtain ⟨M, hM⟩ := exists_bound_periodic (continuous_ejzPhysicalAlphaExact hγc hμc hμ hT) hα_per
  obtain ⟨b₀, hb₀, hb_ge⟩ := exists_pos_le_periodic
    (continuous_ejzPhysicalBetaExact hγc hμc hμ hT) hβ_per (ejzPhysicalBetaExact_pos hμ hT)
  have hβ_pos : ∀ φ, 0 < β φ := ejzPhysicalBetaExact_pos hμ hT
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hpolar_int : ∀ (k : ℕ),
      Integrable (fun p : ℝ × ℝ ↦ (p.1 ^ (k + 1) * ejzBump (p.1 * β p.2)) * α p.2)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    intro k
    have hdom : Integrable
        (fun p : ℝ × ℝ ↦ (p.1 ^ (k + 1) * (if p.1 ≤ 2 / b₀ then (1 : ℝ) else 0)) * M)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      have h1 : Integrable (fun r : ℝ ↦ r ^ (k + 1) * (if r ≤ 2 / b₀ then (1 : ℝ) else 0))
          (volume.restrict (Set.Ioi 0)) := by
        have hi : IntegrableOn (fun r : ℝ ↦ r ^ (k + 1)) (Set.Ioc 0 (2 / b₀)) :=
          (continuous_pow (k + 1)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        rw [Integrable, ← Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ 2 / b₀)]
        refine (hi.congr_fun (fun r hr ↦ by simp [hr.2]) measurableSet_Ioc).union ?_
        refine IntegrableOn.congr_fun integrableOn_zero (fun r hr ↦ ?_) measurableSet_Ioi
        simp [not_le.mpr (Set.mem_Ioi.mp hr)]
      exact h1.mul_prod (integrableOn_const (hs := by simp))
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (p.1 ^ (k + 1) * ejzBump (p.1 * β p.2)) * α p.2)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) :=
      (((measurable_fst.pow_const (k + 1)).mul
        (measurable_ejzBump.comp (measurable_fst.mul (hβ_meas.comp measurable_snd)))).mul
        (hα_meas.comp measurable_snd)).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))),
        p.1 ∈ Set.Ioi (0 : ℝ) ∧ p.2 ∈ Set.Ioo (-Real.pi) Real.pi := by
      have hprod_eq :
          (volume.restrict (Set.Ioi (0 : ℝ))).prod
            (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) =
          (volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
        Measure.prod_restrict _ _
      have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
      rw [hprod_eq, ← hvol]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)
    filter_upwards [hae] with p hp
    have hr_pos : 0 < p.1 := Set.mem_Ioi.mp hp.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le _),
      abs_of_nonneg (ejzBump_nonneg _)]
    have h_ind : ejzBump (p.1 * β p.2) ≤ if p.1 ≤ 2 / b₀ then (1 : ℝ) else 0 := by
      split_ifs with hle
      · exact ejzBump_le_one _
      · push Not at hle
        have h2 : 2 < p.1 * β p.2 := by
          calc 2 = (2 / b₀) * b₀ := by field_simp [hb₀.ne']
            _ < p.1 * b₀ := mul_lt_mul_of_pos_right hle hb₀
            _ ≤ p.1 * β p.2 := mul_le_mul_of_nonneg_left (hb_ge p.2) hr_pos.le
        rw [ejzBump_eq_zero_of_not_mem (fun h ↦ not_lt_of_gt h2 h.2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h_ind (pow_nonneg hr_pos.le _)) (hM p.2)
      (abs_nonneg _) (by positivity)
  have hmeas_K : Measurable (ejzPhysicalKernel α β) := by
    unfold ejzPhysicalKernel
    have hc0 : Measurable (fun x : Euc[2] ↦ x 0) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable
    have hc1 : Measurable (fun x : Euc[2] ↦ x 1) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable
    have harg : Measurable (fun x : Euc[2] ↦ Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)) :=
      Complex.measurable_arg.comp
        ((Complex.measurable_ofReal.comp hc0).add
          ((Complex.measurable_ofReal.comp hc1).mul measurable_const))
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact (hα_meas.comp harg).mul
      (measurable_ejzBump.comp (continuous_norm.measurable.mul (hβ_meas.comp harg)))
  have hnorm_polar (k : ℕ) (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
      p.1 • (‖WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2]‖ ^ k *
        ‖ejzPhysicalKernel α β (WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2])‖) =
      ‖(p.1 ^ (k + 1) * ejzBump (p.1 * β p.2)) * α p.2‖ := by
    rcases hp with ⟨hr, hφ⟩
    have hr_pos : 0 < p.1 := Set.mem_Ioi.mp hr
    have hnorm : ‖WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2]‖ = p.1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hsq, Real.sqrt_sq hr_pos.le]
    rw [hnorm, ejzPhysicalKernel_polar hr_pos hφ.1 hφ.2.le, smul_eq_mul, Real.norm_eq_abs,
      Real.norm_eq_abs]
    simp only [abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le _),
      abs_of_nonneg (ejzBump_nonneg _), abs_of_nonneg hr_pos.le, pow_succ']
    ring
  have hlint_finite : ∀ (k : ℕ),
      (∫⁻ x : Euc[2], ‖‖x‖ ^ k * |ejzPhysicalKernel α β x|‖ₑ) < ⊤ := by
    intro k
    have hcomp := measurePreserving_euc2MeasEquivProdEJZ.lintegral_comp_emb
      euc2MeasEquivProdEJZ.measurableEmbedding
      (fun p : ℝ × ℝ ↦ ‖‖WithLp.toLp 2 ![p.1, p.2]‖ ^ k *
        |ejzPhysicalKernel α β (WithLp.toLp 2 ![p.1, p.2])|‖ₑ)
    have heq : (fun x : Euc[2] ↦ ‖‖WithLp.toLp 2 ![
        (euc2MeasEquivProdEJZ x).1, (euc2MeasEquivProdEJZ x).2]‖ ^ k *
        |ejzPhysicalKernel α β (WithLp.toLp 2 ![
          (euc2MeasEquivProdEJZ x).1, (euc2MeasEquivProdEJZ x).2])|‖ₑ) =
        fun x : Euc[2] ↦ ‖‖x‖ ^ k * |ejzPhysicalKernel α β x|‖ₑ := by
      ext x
      have hx : WithLp.toLp 2 ![(euc2MeasEquivProdEJZ x).1, (euc2MeasEquivProdEJZ x).2] = x := by
        simp only [euc2MeasEquivProdEJZ, MeasurableEquiv.trans_apply,
          MeasurableEquiv.coe_toLp_symm, MeasurableEquiv.finTwoArrow_apply]
        ext i; fin_cases i <;> rfl
      rw [hx]
    rw [← heq, hcomp]
    change (∫⁻ (b : ℝ × ℝ), ‖‖WithLp.toLp 2 ![b.1, b.2]‖ ^ k *
      |ejzPhysicalKernel α β (WithLp.toLp 2 ![b.1, b.2])|‖ₑ) < ⊤
    rw [← lintegral_comp_polarCoord_symm]
    simp only [polarCoord_symm_apply]
    have hcongr : ∀ p ∈ polarCoord.target,
        ENNReal.ofReal p.1 • ‖‖WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2]‖ ^ k *
          |ejzPhysicalKernel α β (WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2])|‖ₑ =
        ‖(p.1 ^ (k + 1) * ejzBump (p.1 * β p.2)) * α p.2‖ₑ := fun p hp ↦ by
      have hr_nn : 0 ≤ p.1 := (Set.mem_Ioi.mp hp.1).le
      rw [smul_eq_mul, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hr_nn,
        ← smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        ← Real.norm_eq_abs, hnorm_polar k p hp]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr]
    have hprod_eq :
        (volume : Measure (ℝ × ℝ)).restrict polarCoord.target =
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod
            (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) :=
      (Measure.prod_restrict _ _).symm
    rw [hprod_eq]
    exact (hpolar_int k).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨hmeas_K.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral] using hlint_finite 0
  · refine ⟨(continuous_norm.measurable.mul
      (continuous_abs.measurable.comp hmeas_K)).aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral] using hlint_finite 1
  · intro x
    by_cases hx : x = 0
    · simp [hx, ejzPhysicalKernel_def]
    · have hneg_ne : -x ≠ 0 := neg_ne_zero.mpr hx
      set z : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
      have hz_ne : z ≠ 0 := by
        intro hz
        apply hx
        ext i; fin_cases i
        · exact Complex.ofReal_eq_zero.mp (by simpa [z] using congrArg Complex.re hz)
        · exact Complex.ofReal_eq_zero.mp (by simpa [z] using congrArg Complex.im hz)
      have hneg_z : (((-x) 0 : ℂ) + ((-x) 1 : ℂ) * Complex.I) = -z := by
        simp only [z, PiLp.neg_apply, Complex.ofReal_neg]
        ring
      have harg_add :
          Complex.arg (-z) = Complex.arg z + Real.pi ∨
          Complex.arg (-z) = Complex.arg z - Real.pi := by
        rcases lt_trichotomy z.im 0 with him | him | him
        · left; exact Complex.arg_neg_eq_arg_add_pi_of_im_neg him
        · rcases lt_trichotomy z.re 0 with hre | hre | hre
          · right; exact Complex.arg_neg_eq_arg_sub_pi_iff.mpr (Or.inr ⟨him, hre⟩)
          · exact absurd (Complex.ext hre him) hz_ne
          · left; exact Complex.arg_neg_eq_arg_add_pi_iff.mpr (Or.inr ⟨him, hre⟩)
        · right; exact Complex.arg_neg_eq_arg_sub_pi_of_im_pos him
      rw [ejzPhysicalKernel_def, ite_eq_right (fun h ↦ absurd h hneg_ne),
        ejzPhysicalKernel_def, ite_eq_right (fun h ↦ absurd h hx), norm_neg, hneg_z]
      change α (-z).arg * ejzBump (‖x‖ * β (-z).arg) = α z.arg * ejzBump (‖x‖ * β z.arg)
      rcases harg_add with h1 | h2
      · rw [h1, hα_per, hβ_per]
      · have hα_sub : α (z.arg - Real.pi) = α z.arg := by
          simpa using (hα_per (z.arg - Real.pi)).symm
        have hβ_sub : β (z.arg - Real.pi) = β z.arg := by
          simpa using (hβ_per (z.arg - Real.pi)).symm
        rw [h2, hα_sub, hβ_sub]
  · rw [integral_euc2_eq_polarCoord]
    have hset : ∫ p in polarCoord.target,
        p.1 • ejzPhysicalKernel α β (WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2]) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (p.1 ^ (0 + 1) * ejzBump (p.1 * β p.2)) * α p.2 := by
      refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
      rcases hp with ⟨hr, hφ⟩
      have hr_pos : 0 < p.1 := Set.mem_Ioi.mp hr
      rw [ejzPhysicalKernel_polar hr_pos hφ.1 hφ.2.le, smul_eq_mul, zero_add, pow_one]
      ring
    rw [hset]
    have hprod_eq :
        (volume : Measure (ℝ × ℝ)).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) =
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod
            (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) :=
      (Measure.prod_restrict _ _).symm
    rw [show ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (p.1 ^ (0 + 1) * ejzBump (p.1 * β p.2)) * α p.2 =
        ∫ p, (p.1 ^ (0 + 1) * ejzBump (p.1 * β p.2)) * α p.2
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
            (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) by rw [← hprod_eq],
      integral_prod_symm _ (hpolar_int 0)]
    have hinner : ∀ φ : ℝ,
        ∫ r in Set.Ioi (0 : ℝ), (r ^ (0 + 1) * ejzBump (r * β φ)) * α φ =
          ejzBumpMoment 1 * (α φ * (β φ) ^ (-2 : ℤ)) := fun φ ↦ by
      rw [integral_mul_const, zero_add,
        integral_Ioi_pow_mul_ejzBump_mul (j := 1) (hβ_pos φ)]
      norm_num; ring
    simp_rw [hinner, integral_const_mul]
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact hmass

end Papers.arxiv_2105_13171
