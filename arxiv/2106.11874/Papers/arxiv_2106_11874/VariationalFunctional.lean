module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "Growth rate of a stochastic
   growth process driven by an exponential Ornstein-Uhlenbeck process", arXiv:2106.11874 (v1),
   https://arxiv.org/abs/2106.11874, DOI: https://doi.org/10.1063/5.0065342. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Variational Functional and Admissible Profiles

Defines the stationary and zero-initialized Ornstein–Uhlenbeck interaction kernels
$K(y,z) = \frac{1}{2a} e^{-a|y-z|}$ and $K_2(y,z) = \frac{1}{2a}(e^{-a|y-z|} - e^{-a(y+z)})$,
the rate/entropy function $I(x) = -\mathrm{binEntropy}(x) = x\log x + (1-x)\log(1-x)$, the
admissible profile class $\mathcal{G}$, the Landau variational functional $\Lambda[g]$, and its
supremum $\lambda$.

## Main declarations

* `Papers.arxiv_2106_11874.ouKernel1`, `Papers.arxiv_2106_11874.ouKernel2`
* `Papers.arxiv_2106_11874.ouEntropy`, `ouEntropy_eq`, `ouEntropy_convexOn`,
  `ouEntropy_ge_neg_log_two`, `ouEntropy_nonpos_on_Icc`
* `Papers.arxiv_2106_11874.IsAdmissibleProfile`, `isAdmissibleProfile_const_mul`,
  `isAdmissibleProfile_intervalIntegral`
* `Papers.arxiv_2106_11874.landauFunctional`, `lyapunovSup`,
  `bddAbove_landauFunctional_image`, `landauFunctional_const_mul`

## Source correspondence

* `paper.tex` (`arXiv:2106.11874v1`):
  - Section 3 (``, ``, ``, ``,
    ``)

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2106_11874

section Kernels

/-- Stationary Ornstein–Uhlenbeck interaction kernel
`K(y, z) = (2 * a)⁻¹ * exp (-a * |y - z|)`. -/
def ouKernel1 (a y z : ℝ) : ℝ :=
  (1 / (2 * a)) * Real.exp (-a * |y - z|)

theorem ouKernel1_def (a : ℝ) :
    ouKernel1 a = fun y z ↦ (1 / (2 * a)) * Real.exp (-a * |y - z|) := by
  unfold ouKernel1
  rfl

@[simp]
theorem ouKernel1_apply (a y z : ℝ) :
    ouKernel1 a y z = (1 / (2 * a)) * Real.exp (-a * |y - z|) := by
  unfold ouKernel1
  rfl

/-- Zero-initialized Ornstein–Uhlenbeck interaction kernel
`K₂(y, z) = (2 * a)⁻¹ * (exp (-a * |y - z|) - exp (-a * (y + z)))`. -/
def ouKernel2 (a y z : ℝ) : ℝ :=
  (1 / (2 * a)) * (Real.exp (-a * |y - z|) - Real.exp (-a * (y + z)))

theorem ouKernel2_def (a : ℝ) :
    ouKernel2 a =
      fun y z ↦ (1 / (2 * a)) * (Real.exp (-a * |y - z|) - Real.exp (-a * (y + z))) := by
  unfold ouKernel2
  rfl

@[simp]
theorem ouKernel2_apply (a y z : ℝ) :
    ouKernel2 a y z =
      (1 / (2 * a)) * (Real.exp (-a * |y - z|) - Real.exp (-a * (y + z))) := by
  unfold ouKernel2
  rfl

theorem ouKernel1_symm (a y z : ℝ) : ouKernel1 a y z = ouKernel1 a z y := by
  simp [ouKernel1_apply, abs_sub_comm]

theorem ouKernel2_symm (a y z : ℝ) : ouKernel2 a y z = ouKernel2 a z y := by
  simp [ouKernel2_apply, abs_sub_comm, add_comm]

theorem ouKernel1_nonneg {a : ℝ} (ha : 0 < a) (y z : ℝ) : 0 ≤ ouKernel1 a y z := by
  rw [ouKernel1_apply]
  exact mul_nonneg (by positivity) (Real.exp_pos _).le

theorem ouKernel1_pos {a : ℝ} (ha : 0 < a) (y z : ℝ) : 0 < ouKernel1 a y z := by
  rw [ouKernel1_apply]
  exact mul_pos (by positivity) (Real.exp_pos _)

theorem ouKernel2_nonneg {a y z : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ ouKernel2 a y z := by
  rw [ouKernel2_apply]
  refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
  refine Real.exp_le_exp.mpr ?_
  have habs : |y - z| ≤ y + z := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  nlinarith

theorem ouKernel2_le_ouKernel1 {a : ℝ} (ha : 0 < a) (y z : ℝ) :
    ouKernel2 a y z ≤ ouKernel1 a y z := by
  rw [ouKernel2_apply, ouKernel1_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [Real.exp_pos (-a * (y + z))]

@[fun_prop]
theorem continuous_ouKernel1 (a : ℝ) : Continuous (Function.uncurry (ouKernel1 a)) := by
  change Continuous fun p : ℝ × ℝ ↦ (1 / (2 * a)) * Real.exp (-a * |p.1 - p.2|)
  fun_prop

@[fun_prop]
theorem continuous_ouKernel2 (a : ℝ) : Continuous (Function.uncurry (ouKernel2 a)) := by
  change Continuous fun p : ℝ × ℝ ↦
    (1 / (2 * a)) * (Real.exp (-a * |p.1 - p.2|) - Real.exp (-a * (p.1 + p.2)))
  fun_prop

end Kernels

section Entropy

/-- Rate/entropy function `I(x) = -Real.binEntropy x = x * log x + (1 - x) * log (1 - x)`. -/
def ouEntropy (x : ℝ) : ℝ := -Real.binEntropy x

theorem ouEntropy_def : ouEntropy = fun x ↦ -Real.binEntropy x := by
  unfold ouEntropy
  rfl

@[simp]
theorem ouEntropy_apply (x : ℝ) : ouEntropy x = -Real.binEntropy x := by
  unfold ouEntropy
  rfl

/-- Explicit logarithmic formula for `ouEntropy` (using Lean's `Real.log 0 = 0`). -/
theorem ouEntropy_eq (x : ℝ) :
    ouEntropy x = x * Real.log x + (1 - x) * Real.log (1 - x) := by
  rw [ouEntropy_apply, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  ring

theorem ouEntropy_zero : ouEntropy 0 = 0 := by simp [ouEntropy_apply]

theorem ouEntropy_one : ouEntropy 1 = 0 := by simp [ouEntropy_apply]

theorem ouEntropy_one_sub (x : ℝ) : ouEntropy (1 - x) = ouEntropy x := by
  simp [ouEntropy_apply]

@[fun_prop]
theorem ouEntropy_continuous : Continuous ouEntropy := by
  rw [ouEntropy_def]
  exact Real.binEntropy_continuous.neg

theorem ouEntropy_convexOn : ConvexOn ℝ (Icc 0 1) ouEntropy := by
  rw [ouEntropy_def]
  exact Real.strictConcave_binEntropy.concaveOn.neg

theorem ouEntropy_ge_neg_log_two (x : ℝ) : -Real.log 2 ≤ ouEntropy x := by
  rw [ouEntropy_apply]
  linarith [Real.binEntropy_le_log_two (p := x)]

theorem ouEntropy_nonpos_on_Icc {x : ℝ} (hx : x ∈ Icc 0 1) : ouEntropy x ≤ 0 := by
  rw [ouEntropy_apply]
  linarith [Real.binEntropy_nonneg hx.1 hx.2]

end Entropy

section AdmissibleProfiles

/-- Admissible profile class `𝒢`: functions `g : ℝ → ℝ` with `g 0 = 0`, absolutely continuous on
`[0, 1]`, mapping `[0, 1]` into `[0, 1]`, and with derivative in `[0, 1]` a.e. on `[0, 1]`. -/
def IsAdmissibleProfile (g : ℝ → ℝ) : Prop :=
  g 0 = 0 ∧
  AbsolutelyContinuousOnInterval g 0 1 ∧
  (∀ x ∈ Icc (0 : ℝ) 1, g x ∈ Icc (0 : ℝ) 1) ∧
  (∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), deriv g x ∈ Icc (0 : ℝ) 1)

theorem isAdmissibleProfile_def (g : ℝ → ℝ) :
    IsAdmissibleProfile g = (g 0 = 0 ∧
      AbsolutelyContinuousOnInterval g 0 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, g x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), deriv g x ∈ Icc (0 : ℝ) 1)) := by
  unfold IsAdmissibleProfile
  rfl

theorem isAdmissibleProfile_iff (g : ℝ → ℝ) :
    IsAdmissibleProfile g ↔ g 0 = 0 ∧
      AbsolutelyContinuousOnInterval g 0 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, g x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), deriv g x ∈ Icc (0 : ℝ) 1) := by
  rw [isAdmissibleProfile_def]

theorem IsAdmissibleProfile.zero_val {g : ℝ → ℝ} (hg : IsAdmissibleProfile g) : g 0 = 0 :=
  ((isAdmissibleProfile_iff g).mp hg).1

theorem IsAdmissibleProfile.ac {g : ℝ → ℝ} (hg : IsAdmissibleProfile g) :
    AbsolutelyContinuousOnInterval g 0 1 :=
  ((isAdmissibleProfile_iff g).mp hg).2.1

theorem IsAdmissibleProfile.mapsTo {g : ℝ → ℝ} (hg : IsAdmissibleProfile g) :
    ∀ x ∈ Icc (0 : ℝ) 1, g x ∈ Icc (0 : ℝ) 1 :=
  ((isAdmissibleProfile_iff g).mp hg).2.2.1

theorem IsAdmissibleProfile.ae_deriv_mem {g : ℝ → ℝ} (hg : IsAdmissibleProfile g) :
    ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), deriv g x ∈ Icc (0 : ℝ) 1 :=
  ((isAdmissibleProfile_iff g).mp hg).2.2.2

theorem IsAdmissibleProfile.intervalIntegrable_deriv {g : ℝ → ℝ} (hg : IsAdmissibleProfile g) :
    IntervalIntegrable (deriv g) volume 0 1 :=
  hg.ac.intervalIntegrable_deriv

theorem IsAdmissibleProfile.integral_deriv_eq {g : ℝ → ℝ} (hg : IsAdmissibleProfile g)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, deriv g t = g x := by
  have hac : AbsolutelyContinuousOnInterval g 0 x :=
    hg.ac.mono (by rw [uIcc_of_le zero_le_one, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
  rw [hac.integral_deriv_eq_sub, hg.zero_val, sub_zero]

/-- Linear profiles `t ↦ x * t` for `x ∈ [0, 1]` belong to `𝒢`. -/
theorem isAdmissibleProfile_const_mul {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    IsAdmissibleProfile (fun t ↦ x * t) := by
  rw [isAdmissibleProfile_iff]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · have h : IntervalIntegrable (fun _ : ℝ ↦ x) volume 0 1 := intervalIntegrable_const
    have hac := h.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
    have heq : (fun t ↦ ∫ _ in (0 : ℝ)..t, x) = fun t ↦ x * t := by
      ext t
      simp [mul_comm]
    rwa [heq] at hac
  · intro t ht
    exact ⟨mul_nonneg hx.1 ht.1, (mul_le_of_le_one_left ht.1 hx.2).trans ht.2⟩
  · refine ae_of_all _ fun t ↦ ?_
    have hd : deriv (fun u ↦ x * u) t = x := by simp
    rwa [hd]

/-- An integrable density `f : ℝ → ℝ` taking values in `[0, 1]` a.e. on `[0, 1]` generates an
admissible profile `g(t) = ∫ u in 0..t, f u` whose derivative equals `f` a.e. on `[0, 1]`. -/
theorem isAdmissibleProfile_intervalIntegral {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume 0 1)
    (hf_range : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), f t ∈ Icc (0 : ℝ) 1) :
    IsAdmissibleProfile (fun t ↦ ∫ u in (0 : ℝ)..t, f u) ∧
      (∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
        deriv (fun x ↦ ∫ u in (0 : ℝ)..x, f u) t = f t) := by
  have hderiv : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      deriv (fun x ↦ ∫ u in (0 : ℝ)..x, f u) t = f t := by
    have hldt := hf_int.ae_hasDerivAt_integral
    rw [uIcc_of_le zero_le_one] at hldt
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hldt] with t ht htmem
    exact (ht htmem 0 (by simp)).deriv
  rw [isAdmissibleProfile_iff]
  refine ⟨⟨by simp, hf_int.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp),
      ?_, ?_⟩, hderiv⟩
  · intro x hx
    have hf_ae01 : ∀ᵐ t ∂(volume.restrict (Ioc 0 1)), f t ∈ Icc (0 : ℝ) 1 := by
      rwa [restrict_Ioc_eq_restrict_Icc]
    have hf_ae0x : ∀ᵐ t ∂(volume.restrict (Ioc 0 x)), f t ∈ Icc (0 : ℝ) 1 :=
      ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hx.2) le_rfl) hf_ae01
    have hf_int_0x : IntervalIntegrable f volume 0 x :=
      hf_int.mono_set (by
        rw [uIcc_of_le zero_le_one, uIcc_of_le hx.1]
        exact Icc_subset_Icc_right hx.2)
    have hf_intOn : IntegrableOn f (Ioc 0 x) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mp hf_int_0x
    have hlow : 0 ≤ ∫ u in (0 : ℝ)..x, f u := by
      rw [intervalIntegral.integral_of_le hx.1]
      exact integral_nonneg_of_ae (hf_ae0x.mono fun _ ht ↦ ht.1)
    have hhigh : ∫ u in (0 : ℝ)..x, f u ≤ 1 := by
      rw [intervalIntegral.integral_of_le hx.1]
      have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 x) volume :=
        integrableOn_const (hs := by simp [Real.volume_Ioc])
      calc ∫ u in Ioc 0 x, f u
          ≤ ∫ _ in Ioc 0 x, (1 : ℝ) :=
            integral_mono_ae hf_intOn h1 (hf_ae0x.mono fun _ ht ↦ ht.2)
        _ = x := by
            simp [Measure.real, Real.volume_Ioc, hx.1]
        _ ≤ 1 := hx.2
    exact ⟨hlow, hhigh⟩
  · filter_upwards [hderiv, hf_range] with t hdt hft
    rwa [hdt]

end AdmissibleProfiles

section VariationalFunctional

/-- The Landau variational functional `Λ[g]` evaluated with kernel `K`. -/
def landauFunctional (K : ℝ → ℝ → ℝ) (ρ β : ℝ) (g : ℝ → ℝ) : ℝ :=
  Real.log ρ * g 1 +
    β * (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, deriv g y * deriv g z * K y z) -
    ∫ x in (0 : ℝ)..1, ouEntropy (deriv g x)

theorem landauFunctional_def (K : ℝ → ℝ → ℝ) (ρ β : ℝ) (g : ℝ → ℝ) :
    landauFunctional K ρ β g =
      Real.log ρ * g 1 +
        β * (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, deriv g y * deriv g z * K y z) -
        ∫ x in (0 : ℝ)..1, ouEntropy (deriv g x) := by
  unfold landauFunctional
  rfl

/-- The asymptotic Lyapunov exponent `λ` defined as `sup_{g ∈ 𝒢} Λ[g]`. -/
def lyapunovSup (K : ℝ → ℝ → ℝ) (ρ β : ℝ) : ℝ :=
  sSup (landauFunctional K ρ β '' {g | IsAdmissibleProfile g})

theorem lyapunovSup_def (K : ℝ → ℝ → ℝ) (ρ β : ℝ) :
    lyapunovSup K ρ β = sSup (landauFunctional K ρ β '' {g | IsAdmissibleProfile g}) := by
  unfold lyapunovSup
  rfl

lemma integrableOn_ouEntropy_deriv {g : ℝ → ℝ} (hg : IsAdmissibleProfile g) :
    IntegrableOn (fun x ↦ ouEntropy (deriv g x)) (Ioc 0 1) volume := by
  have hae : AEStronglyMeasurable (fun x ↦ ouEntropy (deriv g x)) (volume.restrict (Ioc 0 1)) :=
    ouEntropy_continuous.comp_aestronglyMeasurable
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        hg.intervalIntegrable_deriv).aestronglyMeasurable
  refine ⟨hae, HasFiniteIntegral.of_bounded (C := Real.log 2) ?_⟩
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hae_icc : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), deriv g x ∈ Icc (0 : ℝ) 1 :=
    hg.ae_deriv_mem
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at hae_icc
  filter_upwards [hae_icc] with x hx hx_ioc
  have hmem := hx (Ioc_subset_Icc_self hx_ioc)
  rw [Real.norm_eq_abs, abs_of_nonpos (ouEntropy_nonpos_on_Icc hmem)]
  linarith [ouEntropy_ge_neg_log_two (deriv g x)]

lemma intervalIntegrable_ouEntropy_deriv {g : ℝ → ℝ} (hg : IsAdmissibleProfile g) :
    IntervalIntegrable (fun x ↦ ouEntropy (deriv g x)) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (integrableOn_ouEntropy_deriv hg)

lemma integrableOn_double_kernel {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K))
    {g₁ g₂ : ℝ → ℝ} (hg₁ : IsAdmissibleProfile g₁) (hg₂ : IsAdmissibleProfile g₂) :
    IntegrableOn (fun p : ℝ × ℝ ↦ deriv g₁ p.1 * deriv g₂ p.2 * K p.1 p.2)
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) (volume.prod volume) := by
  have hcont_K : ContinuousOn (Function.uncurry K) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hK.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_K
  have hmeas₁ : AEStronglyMeasurable (deriv g₁) (volume.restrict (Ioc 0 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      hg₁.intervalIntegrable_deriv |>.aestronglyMeasurable
  have hmeas₂ : AEStronglyMeasurable (deriv g₂) (volume.restrict (Ioc 0 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      hg₂.intervalIntegrable_deriv |>.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv g₁ p.1 * deriv g₂ p.2 * K p.1 p.2)
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) :=
    ((hmeas₁.comp_fst).mul (hmeas₂.comp_snd)).mul hK.aestronglyMeasurable
  have hbd₁ : ∀ᵐ y ∂(volume.restrict (Ioc 0 1)), deriv g₁ y ∈ Icc (0 : ℝ) 1 := by
    rw [restrict_Ioc_eq_restrict_Icc]; exact hg₁.ae_deriv_mem
  have hbd₂ : ∀ᵐ z ∂(volume.restrict (Ioc 0 1)), deriv g₂ z ∈ Icc (0 : ℝ) 1 := by
    rw [restrict_Ioc_eq_restrict_Icc]; exact hg₂.ae_deriv_mem
  have hbd_prod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))),
      p ∈ Ioc 0 1 ×ˢ Ioc 0 1 ∧ deriv g₁ p.1 ∈ Icc (0 : ℝ) 1 ∧ deriv g₂ p.2 ∈ Icc (0 : ℝ) 1 := by
    have h1 := ae_restrict_mem measurableSet_Ioc (μ := volume) (s := Ioc (0 : ℝ) 1)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h1.and hbd₁),
      Measure.quasiMeasurePreserving_snd.ae (h1.and hbd₂)] with p hp1 hp2
    exact ⟨⟨hp1.1, hp2.1⟩, hp1.2, hp2.2⟩
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ deriv g₁ p.1 * deriv g₂ p.2 * K p.1 p.2)
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) := by
    refine ⟨hmeas, HasFiniteIntegral.of_bounded (C := max M 0) ?_⟩
    filter_upwards [hbd_prod] with p ⟨hp_ioc, hp1, hp2⟩
    have hp_icc : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨Ioc_subset_Icc_self hp_ioc.1, Ioc_subset_Icc_self hp_ioc.2⟩
    have hKbd : ‖K p.1 p.2‖ ≤ M := hM p hp_icc
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hp1.1, abs_of_nonneg hp2.1]
    have h12 : deriv g₁ p.1 * deriv g₂ p.2 ≤ 1 :=
      (mul_le_of_le_one_left hp2.1 hp1.2).trans hp2.2
    have hKbd' : ‖K p.1 p.2‖ ≤ max M 0 := hKbd.trans (le_max_left _ _)
    calc deriv g₁ p.1 * deriv g₂ p.2 * ‖K p.1 p.2‖
        ≤ 1 * max M 0 := mul_le_mul h12 hKbd' (norm_nonneg _) zero_le_one
      _ = max M 0 := one_mul _
  rw [IntegrableOn, ← Measure.prod_restrict]
  exact hint_prod

/-- Boundedness above of `landauFunctional K ρ β` on `𝒢` for any continuous kernel `K`. -/
theorem bddAbove_landauFunctional_image {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K))
    (ρ β : ℝ) :
    BddAbove (landauFunctional K ρ β '' {g | IsAdmissibleProfile g}) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK.continuousOn
  refine ⟨|Real.log ρ| + |β| * max M 0 + Real.log 2, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have h1 : Real.log ρ * g 1 ≤ |Real.log ρ| := by
    have hg1 := hg.mapsTo 1 (by simp)
    calc Real.log ρ * g 1
        ≤ |Real.log ρ| * 1 := mul_le_mul (le_abs_self _) hg1.2 hg1.1 (abs_nonneg _)
      _ = |Real.log ρ| := mul_one _
  have hint_prod := integrableOn_double_kernel hK hg hg
  have h2 : β * ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, deriv g y * deriv g z * K y z ≤
      |β| * max M 0 := by
    have hbd_ae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))),
        |deriv g p.1 * deriv g p.2 * K p.1 p.2| ≤ max M 0 := by
      have h1_ae : ∀ᵐ y ∂(volume.restrict (Ioc 0 1)), deriv g y ∈ Icc (0 : ℝ) 1 := by
        rw [restrict_Ioc_eq_restrict_Icc]; exact hg.ae_deriv_mem
      have hmem := ae_restrict_mem measurableSet_Ioc (μ := volume) (s := Ioc (0 : ℝ) 1)
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hmem.and h1_ae),
        Measure.quasiMeasurePreserving_snd.ae (hmem.and h1_ae)] with p hp1 hp2
      have hp_icc : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
        ⟨Ioc_subset_Icc_self hp1.1, Ioc_subset_Icc_self hp2.1⟩
      have hKbd : |K p.1 p.2| ≤ max M 0 := (hM p hp_icc).trans (le_max_left _ _)
      rw [abs_mul, abs_mul, abs_of_nonneg hp1.2.1, abs_of_nonneg hp2.2.1]
      have h12 : deriv g p.1 * deriv g p.2 ≤ 1 :=
        (mul_le_of_le_one_left hp2.2.1 hp1.2.2).trans hp2.2.2
      calc deriv g p.1 * deriv g p.2 * |K p.1 p.2|
          ≤ 1 * max M 0 := mul_le_mul h12 hKbd (abs_nonneg _) zero_le_one
        _ = max M 0 := one_mul _
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_prod
    have hnorm_le : |∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, deriv g y * deriv g z * K y z| ≤
        max M 0 := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      rw [← integral_prod _ hint_prod]
      have hmeas_one : ((volume.restrict (Ioc (0 : ℝ) 1)).prod
          (volume.restrict (Ioc (0 : ℝ) 1))).real univ = 1 := by
        rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]
        simp [Real.volume_Ioc]
      calc |∫ p : ℝ × ℝ, deriv g p.1 * deriv g p.2 * K p.1 p.2
              ∂((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1)))|
          ≤ ∫ p : ℝ × ℝ, |deriv g p.1 * deriv g p.2 * K p.1 p.2|
              ∂((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) := by
            simp_rw [← Real.norm_eq_abs]
            exact norm_integral_le_integral_norm _
        _ ≤ ∫ _ : ℝ × ℝ, max M 0
              ∂((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) :=
            integral_mono_ae hint_prod.abs (integrable_const _) hbd_ae
        _ = max M 0 := by
            rw [integral_const, hmeas_one, one_smul]
    calc β * ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, deriv g y * deriv g z * K y z
        ≤ |β| * |∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, deriv g y * deriv g z * K y z| :=
          le_abs_self _ |>.trans (by rw [abs_mul])
      _ ≤ |β| * max M 0 := mul_le_mul_of_nonneg_left hnorm_le (abs_nonneg _)
  have h3 : -∫ x in (0 : ℝ)..1, ouEntropy (deriv g x) ≤ Real.log 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, neg_le]
    calc -Real.log 2
        = ∫ _ in Ioc (0 : ℝ) 1, (-Real.log 2 : ℝ) := by simp [Measure.real, Real.volume_Ioc]
      _ ≤ ∫ x in Ioc (0 : ℝ) 1, ouEntropy (deriv g x) :=
          integral_mono (integrableOn_const (hs := by simp [Real.volume_Ioc]))
            (integrableOn_ouEntropy_deriv hg) fun x ↦ ouEntropy_ge_neg_log_two _
  rw [landauFunctional_def]
  linarith

/-- Evaluation of `landauFunctional` on linear profiles `t ↦ x * t`. -/
theorem landauFunctional_const_mul (K : ℝ → ℝ → ℝ) (ρ β : ℝ) (x : ℝ) :
    landauFunctional K ρ β (fun t ↦ x * t) =
      Real.log ρ * x + β * x ^ 2 * (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, K y z) -
        ouEntropy x := by
  have hd : ∀ t : ℝ, deriv (fun u ↦ x * u) t = x := fun t ↦ by simp
  rw [landauFunctional_def]
  simp only [hd, mul_one]
  have hdouble : (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, x * x * K y z) =
      x ^ 2 * ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, K y z := by
    have hinner : ∀ y : ℝ, ∫ z in (0 : ℝ)..1, x * x * K y z = x ^ 2 * ∫ z in (0 : ℝ)..1, K y z :=
      fun y ↦ by
        simp_rw [← sq]
        exact intervalIntegral.integral_const_mul (x ^ 2) (K y)
    simp_rw [hinner]
    exact intervalIntegral.integral_const_mul (x ^ 2) _
  rw [hdouble, intervalIntegral.integral_const, sub_zero, one_smul]
  ring

/-- `landauFunctional` depends only on the a.e. derivative of an admissible profile on `[0, 1]`. -/
theorem landauFunctional_eq_of_ae_deriv {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K))
    (ρ β : ℝ) {g₁ g₂ : ℝ → ℝ} (hg₁ : IsAdmissibleProfile g₁) (hg₂ : IsAdmissibleProfile g₂)
    (hderiv : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), deriv g₁ x = deriv g₂ x) :
    landauFunctional K ρ β g₁ = landauFunctional K ρ β g₂ := by
  have hg_end : g₁ 1 = g₂ 1 := by
    rw [← hg₁.integral_deriv_eq (by simp), ← hg₂.integral_deriv_eq (by simp),
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_
    rwa [restrict_Ioc_eq_restrict_Icc]
  have hI : ∫ x in (0 : ℝ)..1, ouEntropy (deriv g₁ x) =
      ∫ x in (0 : ℝ)..1, ouEntropy (deriv g₂ x) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_
    rw [restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hderiv] with x hx
    rw [hx]
  have hK_eq : (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, deriv g₁ y * deriv g₁ z * K y z) =
      ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, deriv g₂ y * deriv g₂ z * K y z := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have hi₁ := integrableOn_double_kernel hK hg₁ hg₁
    have hi₂ := integrableOn_double_kernel hK hg₂ hg₂
    rw [IntegrableOn, ← Measure.prod_restrict] at hi₁ hi₂
    rw [← integral_prod _ hi₁, ← integral_prod _ hi₂]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), deriv g₁ x = deriv g₂ x := by
      rwa [restrict_Ioc_eq_restrict_Icc]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
      Measure.quasiMeasurePreserving_snd.ae hae] with p hp1 hp2
    rw [hp1, hp2]
  rw [landauFunctional_def, landauFunctional_def, hg_end, hI, hK_eq]

end VariationalFunctional

end Papers.arxiv_2106_11874
