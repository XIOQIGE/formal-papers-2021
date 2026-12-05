module

/-
Source paper attribution (adapted work):
Diego Berti, Andrea Corli, and Luisa Malaguti, "Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term", arXiv:2107.10530 (v1),
https://arxiv.org/abs/2107.10530. Copyright © 2021 Diego Berti, Andrea Corli, and Luisa
Malaguti. Adapted under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; there is no
endorsement by the original authors.
-/

public import Papers.arxiv_2107_10530.Reduction
public import PaperLib.Analysis.ODE.SingularFirstOrder.Threshold

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit Examples: Cubic-Quadratic Wavefront and Equal-Root Threshold Degeneracy

This module formalizes Example 2.1 (``) from Section 2 and part 1 (`α = γ = 1/2`)
of Example 6.1 (``) from Section 6 of Diego Berti, Andrea Corli, and Luisa
Malaguti, *Diffusion-convection reaction equations with sign-changing diffusivity and bistable
reaction term* (`arXiv:2107.10530v1`), together with shared piecewise-smoothness, inverse-branch,
and threshold-comparison helpers used across the explicit examples.

## Main declarations

All declarations live in `namespace Papers.arxiv_2107_10530`.

* **Section 2 cubic-quadratic explicit wavefront (``)**:
  `example1_isSignChangingBistableSystem`, `example1_isWavefront`,
  `example1_zero_mem_admissibleSpeedSet`.
* **Section 6 single-speed degeneracy (``, `α = γ = 1/2`)**:
  `ex2HalfD`, `ex2Halfg`, `ex2Halfh`, `ex2Halff`, `ex2Halfz`,
  `ex2Half_isSignChangingBistableSystem`, `ex2Half_isFirstOrderRedSol`,
  `ex2Half_thresholds_eq_zero`, `ex2Half_exists_wavefront`,
  `ex2Half_admissibleSpeedSet_eq_singleton_zero`.

## Source correspondence

* `BCM3_21_07_21.tex` (`arXiv:2107.10530v1`):
  - Section 2 (``, L386–399): `example1_isSignChangingBistableSystem`,
    `example1_isWavefront`, `example1_zero_mem_admissibleSpeedSet`.
  - Section 6 (``, L1720–1771): `ex2Half_*`.

## Formalization Notes

None for the results in this file (see `Papers/arxiv_2107_10530/ExamplesPart2.lean` and
`README.md#formalization-notes` for `α = 1/3 < γ = 2/3` in `Example \ref{ex:Jeqzero}` part 2).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2107_10530

/-! ### 1. Shared Calculus, Integrability, Inverse-Profile, and Gluing Helpers -/

section Helpers

/-- Piecewise-smooth derivative criterion at a gluing point `a` where values and derivatives
match. -/
theorem hasDerivAt_if_le {f₁ f₂ f₁' f₂' : ℝ → ℝ} {a : ℝ}
    (hf₁ : ∀ x, HasDerivAt f₁ (f₁' x) x) (hf₂ : ∀ x, HasDerivAt f₂ (f₂' x) x)
    (hval : f₁ a = f₂ a) (hder : f₁' a = f₂' a) (x : ℝ) :
    HasDerivAt (fun t ↦ if t ≤ a then f₁ t else f₂ t) (if x ≤ a then f₁' x else f₂' x) x := by
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · simp only [hlt.le, ↓reduceIte]
    exact (hf₁ x).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hlt) fun _ ht ↦ by simp only [ht.le, ↓reduceIte])
  · simp only [le_rfl, ↓reduceIte]
    have hL : HasDerivWithinAt (fun t ↦ if t ≤ x then f₁ t else f₂ t) (f₁' x) (Iic x) x :=
      (hf₁ x).hasDerivWithinAt.congr (fun _ (ht : _ ≤ x) ↦ by simp only [ht, ↓reduceIte])
        (by simp only [le_rfl, ↓reduceIte])
    have hR : HasDerivWithinAt (fun t ↦ if t ≤ x then f₁ t else f₂ t) (f₁' x) (Ici x) x := by
      rw [hder]
      refine (hf₂ x).hasDerivWithinAt.congr (fun t (ht : x ≤ t) ↦ ?_) (by simp [hval])
      by_cases htx : t ≤ x
      · rw [le_antisymm htx ht]; simp only [le_rfl, ↓reduceIte, hval]
      · simp only [htx, ↓reduceIte]
    simpa [Iic_union_Ici] using hL.union hR
  · simp only [not_le.mpr hgt, ↓reduceIte]
    exact (hf₂ x).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hgt) fun _ ht ↦ by simp only [not_le.mpr ht, ↓reduceIte])

/-- Antiderivative `φ ↦ ∫₀^φ h` of a continuous function `h` on `[0, 1]` satisfies
`IsConvectionFlux` with `derivWithin = h` on `[0, 1]`. -/
theorem isConvectionFlux_of_integral {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1)) :
    IsConvectionFlux (fun φ ↦ ∫ s in (0 : ℝ)..φ, h s) ∧
      ∀ φ ∈ Icc (0 : ℝ) 1,
        derivWithin (fun u ↦ ∫ s in (0 : ℝ)..u, h s) (Icc 0 1) φ = h φ := by
  have hd : ∀ φ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, h s) (h φ)
      (Icc 0 1) φ := fun φ hφ ↦ by
    have : Fact (φ ∈ Icc (0 : ℝ) 1) := ⟨hφ⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hh.mono (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) hφ)).intervalIntegrable)
      (hh.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc φ) (hh.continuousWithinAt hφ)
  have hdw : ∀ φ ∈ Icc (0 : ℝ) 1,
      derivWithin (fun u ↦ ∫ s in (0 : ℝ)..u, h s) (Icc 0 1) φ = h φ := fun φ hφ ↦
    (hd φ hφ).derivWithin ((uniqueDiffOn_Icc zero_lt_one) φ hφ)
  exact ⟨isConvectionFlux_iff.mpr
    ⟨(contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mpr
      ⟨fun φ hφ ↦ (hd φ hφ).differentiableWithinAt, hh.congr hdw⟩,
      intervalIntegral.integral_same⟩, hdw⟩

/-- Classical traveling-wave criterion on an open set `I` from flux derivative identity. -/
theorem isClassicalTWOn_of_flux_hasDerivAt {f D g φ φ' : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    (hf : IsConvectionFlux f) (hD : ContinuousOn D (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hI : IsOpen I) (hφm : ∀ ξ ∈ I, φ ξ ∈ Ioo (0 : ℝ) 1)
    (hφd : ∀ ξ ∈ I, HasDerivAt φ (φ' ξ) ξ) (hφ'c : ContinuousOn φ' I)
    (hflux : ∀ ξ ∈ I, HasDerivAt (fun t ↦ D (φ t) * φ' t)
      ((derivWithin f (Icc 0 1) (φ ξ) - c) * φ' ξ - g (φ ξ)) ξ) :
    IsClassicalTWOn f D g I c φ := by
  have hφc : ContinuousOn φ I := fun ξ hξ ↦ (hφd ξ hξ).continuousAt.continuousWithinAt
  have hφ_icc : ∀ ξ ∈ I, φ ξ ∈ Icc (0 : ℝ) 1 := fun ξ hξ ↦ Ioo_subset_Icc_self (hφm ξ hξ)
  let 𝒱 : ℝ → ℝ := fun t ↦ D (φ t) * φ' t
  let 𝒱' : ℝ → ℝ := fun t ↦ (derivWithin f (Icc 0 1) (φ t) - c) * φ' t - g (φ t)
  have h𝒱c : ContinuousOn 𝒱 I := (hD.comp hφc hφ_icc).mul hφ'c
  have h𝒱'c : ContinuousOn 𝒱' I :=
    (((hf.continuousOn_derivWithin.comp hφc hφ_icc).sub continuousOn_const).mul hφ'c).sub
      (hg.comp hφc hφ_icc)
  have hdeq : EqOn (deriv φ) φ' I := fun ξ hξ ↦ (hφd ξ hξ).deriv
  have hflux_eq : ∀ ξ ∈ I, HasDerivAt (fun t ↦ D (φ t) * deriv φ t) (𝒱' ξ) ξ := fun ξ hξ ↦
    (hflux ξ hξ).congr_of_eventuallyEq
      (eventually_of_mem (hI.mem_nhds hξ) fun t ht ↦ by simp [hdeq ht])
  have htw : IsTravelingWave f D g I c φ := by
    refine ⟨hI, hφc, hφ_icc,
      ae_restrict_of_forall_mem hI.measurableSet fun ξ hξ ↦ (hφd ξ hξ).differentiableAt,
      (h𝒱c.locallyIntegrableOn hI.measurableSet).congr
        (ae_restrict_of_forall_mem hI.measurableSet fun ξ hξ ↦ by simp [𝒱, hdeq hξ]),
      fun a _ b _ hab hsub ↦ ?_, fun ψ hψ hcs hsupp ↦ ?_⟩
    · rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦
          diffusivityPrimitive D (φ t)) (f' := 𝒱) (fun t ht ↦ by
            rw [uIcc_of_le hab] at ht
            exact (diffusivityPrimitive_hasDerivAt hD (hφm t (hsub ht))).comp t (hφd t (hsub ht)))
          ((h𝒱c.mono hsub).intervalIntegrable_of_Icc hab)]
      exact intervalIntegral.integral_congr fun ξ hξ ↦ by
        rw [uIcc_of_le hab] at hξ; simp [𝒱, hdeq (hsub hξ)]
    · classical
      let H : ℝ → ℝ := fun t ↦ 𝒱 t - f (φ t) + c * φ t
      let Kp : ℝ → ℝ := fun ξ ↦ if ξ ∈ I then H ξ * ψ ξ else 0
      let Kd : ℝ → ℝ := fun ξ ↦ if ξ ∈ I then H ξ * deriv ψ ξ - g (φ ξ) * ψ ξ else 0
      have hz0 : ∀ x ∉ tsupport ψ, ψ x = 0 ∧ deriv ψ x = 0 := fun x hx ↦
        ⟨image_eq_zero_of_notMem_tsupport hx,
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_deriv_subset h)⟩
      have hKp_d : ∀ ξ, HasDerivAt Kp (Kd ξ) ξ := fun ξ ↦ by
        by_cases hξ : ξ ∈ I
        · have hHd : HasDerivAt H (-g (φ ξ)) ξ :=
            (((hflux ξ hξ).sub ((hf.hasDerivAt (hφm ξ hξ)).comp ξ (hφd ξ hξ))).add
              ((hφd ξ hξ).const_mul c)).congr_deriv (by ring)
          refine ((hHd.mul (hψ.contDiffAt.differentiableAt (by simp)).hasDerivAt
            |>.congr_of_eventuallyEq (eventually_of_mem (hI.mem_nhds hξ) fun t ht ↦ by
              simp [Kp, ht])).congr_deriv ?_)
          simp only [Kd, hξ, ↓reduceIte]; ring
        · have hev : Kp =ᶠ[𝓝 ξ] 0 :=
            eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds fun h ↦ hξ (hsupp h))
              fun t ht ↦ by dsimp [Kp]; split_ifs <;> [simp [(hz0 t ht).1]; rfl]
          exact ((hasDerivAt_const ξ 0).congr_of_eventuallyEq hev).congr_deriv (by simp [Kd, hξ])
      have hKd_c : Continuous Kd := continuous_iff_continuousAt.mpr fun ξ ↦ by
        by_cases hξ : ξ ∈ I
        · have hHc : ContinuousOn H I :=
            (h𝒱c.sub (hf.continuousOn.comp hφc hφ_icc)).add
              ((continuousOn_const (c := c)).mul hφc)
          exact (((hHc.mul (hψ.continuous_deriv (by simp)).continuousOn).sub
            ((hg.comp hφc hφ_icc).mul hψ.continuous.continuousOn)).continuousAt
            (hI.mem_nhds hξ)).congr (eventually_of_mem (hI.mem_nhds hξ) fun t ht ↦ by
              simp [Kd, ht])
        · have hev : Kd =ᶠ[𝓝 ξ] fun _ : ℝ ↦ (0 : ℝ) :=
            eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds fun h ↦ hξ (hsupp h))
              fun t ht ↦ by dsimp [Kd]; split_ifs <;> [simp [(hz0 t ht).1, (hz0 t ht).2]; rfl]
          exact continuousAt_const.congr hev.symm
      obtain ⟨R, hR⟩ := hcs.isBounded.subset_ball 0
      let M := max R 1
      have hM : tsupport ψ ⊆ Ioo (-M) M := fun x hx ↦ by
        have hx' : |x| < R := by simpa [Metric.mem_ball, Real.dist_eq] using hR hx
        exact ⟨by dsimp [M]; linarith [(abs_lt.mp hx').1, le_max_left R 1],
          by dsimp [M]; linarith [(abs_lt.mp hx').2, le_max_left R 1]⟩
      have h0 : ∀ x, x ∉ Ioo (-M) M → Kp x = 0 ∧ Kd x = 0 := fun x hx ↦
        ⟨by dsimp [Kp]; split_ifs <;> simp [(hz0 x fun h ↦ hx (hM h)).1],
         by dsimp [Kd]; split_ifs <;>
           simp [(hz0 x fun h ↦ hx (hM h)).1, (hz0 x fun h ↦ hx (hM h)).2]⟩
      have hint0 : ∫ x, Kd x = 0 := by
        rw [show ∫ x, Kd x = ∫ x in (-M)..M, Kd x by
            rw [intervalIntegral.integral_of_le (by dsimp [M]; linarith [le_max_right R 1]),
              ← setIntegral_eq_integral_of_forall_compl_eq_zero]
            exact fun x hx ↦ (h0 x fun hm ↦ hx (mem_Ioc.mpr ⟨hm.1, hm.2.le⟩)).2,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hKp_d x)
            (hKd_c.intervalIntegrable (-M) M),
          (h0 M fun hm ↦ hm.2.ne rfl).1, (h0 (-M) fun hm ↦ hm.1.ne rfl).1, sub_self]
      rw [← hint0]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      by_cases hξ : ξ ∈ I
      · simp only [Kd, hξ, ↓reduceIte, H, 𝒱, hdeq hξ]
      · have hn := fun h ↦ hξ (hsupp h); simp [Kd, hξ, (hz0 ξ hn).1, (hz0 ξ hn).2]
  refine ⟨htw, fun ξ hξ ↦ (hφd ξ hξ).differentiableAt, fun a _ b _ hab hsub ↦ ?_, ?_⟩
  · have hint : IntervalIntegrable 𝒱' volume a b := (h𝒱'c.mono hsub).intervalIntegrable_of_Icc hab
    have heq : ∫ ξ in a..b, deriv (fun s ↦ D (φ s) * deriv φ s) ξ = ∫ ξ in a..b, 𝒱' ξ :=
      intervalIntegral.integral_congr fun ξ hξ ↦ by
        rw [uIcc_of_le hab] at hξ; exact (hflux_eq ξ (hsub hξ)).deriv
    exact ⟨heq ▸ (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
        rw [uIcc_of_le hab] at ht; exact hflux_eq t (hsub ht)) hint).symm,
      ⟨hint.1.congr_fun (fun ξ hξ ↦ ((hflux_eq ξ (hsub (Ioc_subset_Icc_self hξ))).deriv).symm)
        measurableSet_Ioc, by rw [Ioc_eq_empty hab.not_gt]; exact integrableOn_empty⟩⟩
  · refine ae_restrict_of_forall_mem hI.measurableSet fun ξ hξ ↦ ?_
    rw [(hflux_eq ξ hξ).deriv]; dsimp [𝒱']; rw [hdeq hξ]; ring

/-- Classical traveling-wave branch along `φ' = z(φ) / D(φ)`. -/
theorem isClassicalTWOn_of_z_branch {f D g z φ : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    (hf : IsConvectionFlux f) (hD : ContinuousOn D (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hz : ContinuousOn z (Icc 0 1)) (hI : IsOpen I) (hφm : ∀ ξ ∈ I, φ ξ ∈ Ioo (0 : ℝ) 1)
    (hD_ne : ∀ ξ ∈ I, D (φ ξ) ≠ 0) (hz_ne : ∀ ξ ∈ I, z (φ ξ) ≠ 0)
    (hφd : ∀ ξ ∈ I, HasDerivAt φ (z (φ ξ) / D (φ ξ)) ξ)
    (hz_ode : ∀ u ∈ Ioo (0 : ℝ) 1, D u ≠ 0 →
      HasDerivAt z (derivWithin f (Icc 0 1) u - c - D u * g u / z u) u) :
    IsClassicalTWOn f D g I c φ := by
  have hφc : ContinuousOn φ I := fun ξ hξ ↦ (hφd ξ hξ).continuousAt.continuousWithinAt
  have hφ_icc : ∀ ξ ∈ I, φ ξ ∈ Icc (0 : ℝ) 1 := fun ξ hξ ↦ Ioo_subset_Icc_self (hφm ξ hξ)
  refine isClassicalTWOn_of_flux_hasDerivAt hf hD hg hI hφm hφd
    ((hz.comp hφc hφ_icc).div (hD.comp hφc hφ_icc) hD_ne) fun ξ hξ ↦ ?_
  have hev : (fun t ↦ D (φ t) * (z (φ t) / D (φ t))) =ᶠ[𝓝 ξ] fun t ↦ z (φ t) :=
    eventually_of_mem (hI.mem_nhds hξ) fun t ht ↦ mul_div_cancel₀ _ (hD_ne t ht)
  refine (((hz_ode (φ ξ) (hφm ξ hξ) (hD_ne ξ hξ)).comp ξ (hφd ξ hξ)).congr_of_eventuallyEq
    hev).congr_deriv ?_
  have h1 := hD_ne ξ hξ; have h2 := hz_ne ξ hξ; field_simp [h1, h2]

/-- Interval integrability congruence on `Ioc a b` for `a ≤ b`. -/
theorem intervalIntegrable_congr_Ioc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : IntervalIntegrable f volume a b) (heq : ∀ x ∈ Ioc a b, f x = g x) :
    IntervalIntegrable g volume a b :=
  ⟨h.1.congr_fun heq measurableSet_Ioc,
    by rw [Ioc_eq_empty hab.not_gt]; exact integrableOn_empty⟩

/-- Interval integrability of `(s - a)^p * g s` on `[a, b]` for `p > -1` and continuous `g`. -/
theorem intervalIntegrable_left_rpow_mul {a b p : ℝ} (hab : a ≤ b) (hp : -1 < p)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun s ↦ (s - a) ^ p * g s) volume a b := by
  have hp0 : IntervalIntegrable (fun s ↦ (s - a) ^ p) volume a b := by
    simpa [zero_add, sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a) hp).comp_sub_right a
  rw [← uIcc_of_le hab] at hg
  exact intervalIntegrable_congr_Ioc hab (hp0.continuousOn_mul hg) fun _ _ ↦ mul_comm _ _

/-- Interval integrability of `(b - s)^q * g s` on `[a, b]` for `q > -1` and continuous `g`. -/
theorem intervalIntegrable_right_rpow_mul {a b q : ℝ} (hab : a ≤ b) (hq : -1 < q)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun s ↦ (b - s) ^ q * g s) volume a b := by
  have hq0 : IntervalIntegrable (fun s ↦ (b - s) ^ q) volume a b := by
    simpa [sub_zero, sub_sub_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a) hq).comp_sub_left b |>.symm
  rw [← uIcc_of_le hab] at hg
  exact intervalIntegrable_congr_Ioc hab (hq0.continuousOn_mul hg) fun _ _ ↦ mul_comm _ _

/-- Divergence to `-∞` of `∫_a^u ker` as `u → 1⁻` from a minorizing antiderivative `F`. -/
theorem tendsto_integral_atBot_of_le {ker f F : ℝ → ℝ} {a m : ℝ}
    (hm : m ∈ Ioo a 1) (hker_int : ∀ u ∈ Ico a 1, IntervalIntegrable ker volume a u)
    (hf_int : ∀ u ∈ Ico m 1, IntervalIntegrable f volume m u)
    (hle : ∀ s ∈ Ico m 1, ker s ≤ f s)
    (hF_eq : ∀ u ∈ Ico m 1, ∫ s in m..u, f s = F u - F m)
    (hF_bot : Tendsto F (𝓝[<] 1) atBot) :
    Tendsto (fun u ↦ ∫ s in a..u, ker s) (𝓝[<] 1) atBot := by
  have hbd : ∀ᶠ u in 𝓝[<] 1, ∫ s in a..u, ker s ≤ (∫ s in a..m, ker s) - F m + F u := by
    filter_upwards [Ico_mem_nhdsLT hm.2] with u hu
    have hmu : IntervalIntegrable ker volume m u := by
      refine (hker_int u ⟨hm.1.le.trans hu.1, hu.2⟩).mono_set ?_
      rw [uIcc_of_le hu.1, uIcc_of_le (hm.1.le.trans hu.1)]
      exact Icc_subset_Icc_left hm.1.le
    linarith [intervalIntegral.integral_add_adjacent_intervals (hker_int m (Ioo_subset_Ico_self hm))
      hmu, intervalIntegral.integral_mono_on hu.1 hmu (hf_int u hu)
        fun s hs ↦ hle s ⟨hs.1, hs.2.trans_lt hu.2⟩, hF_eq u hu]
  exact tendsto_atBot_mono' (𝓝[<] 1) hbd (tendsto_atBot.mpr fun M ↦
    (tendsto_atBot.mp hF_bot (M - ((∫ s in a..m, ker s) - F m))).mono fun _ hu ↦ by linarith)

/-- Continuous function differentiable on `(a, x₀) ∪ (x₀, b)` with matching punctured derivative
limit `L` is differentiable at `x₀` with derivative `L`. -/
theorem hasDerivAt_of_continuous_of_deriv_punctured {φ φ' : ℝ → ℝ} {a x₀ b L : ℝ}
    (ha : a < x₀) (hb : x₀ < b) (hφ_c : ContinuousOn φ (Icc a b))
    (hφ_d : ∀ x ∈ Ioo a x₀ ∪ Ioo x₀ b, HasDerivAt φ (φ' x) x)
    (hL : Tendsto φ' (𝓝[≠] x₀) (𝓝 L)) : HasDerivAt φ L x₀ := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ₀, hδ₀, hδ_sub⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL ε hε
  let δ := min δ₀ (min (x₀ - a) (b - x₀))
  refine ⟨δ, lt_min hδ₀ (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)), fun x hne hd ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hd
  have hδ0 : δ ≤ δ₀ := min_le_left _ _
  have hδ1 : δ ≤ x₀ - a := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ b - x₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hxa : a < x := by linarith [hd.1]
  have hxb : x < b := by linarith [hd.2]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
      (hφ_c.mono (Icc_subset_Icc hxa.le hb.le)) fun y hy ↦ hφ_d y (Or.inl ⟨hxa.trans hy.1, hy.2⟩)
    rw [slope_comm, slope_def_field, ← hs]
    exact hδ_sub hc.2.ne
      (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]; linarith [hc.1, hd.1])
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope φ φ' hgt
      (hφ_c.mono (Icc_subset_Icc ha.le hxb.le)) fun y hy ↦ hφ_d y (Or.inr ⟨hy.1, hy.2.trans hxb⟩)
    rw [slope_def_field, ← hs]
    exact hδ_sub hc.1.ne'
      (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]; linarith [hc.2, hd.2])

private lemma strictAntiOn_invFunOn {G : ℝ → ℝ} {J K : Set ℝ}
    (hJ : J.OrdConnected) (hG : StrictAntiOn G J) (hK : Convex ℝ K) (himg : K ⊆ G '' J) :
    ∃ ψ : ℝ → ℝ, (∀ ξ ∈ K, ψ ξ ∈ J ∧ G (ψ ξ) = ξ) ∧ (∀ u ∈ J, G u ∈ K → ψ (G u) = u) ∧
      StrictAntiOn ψ K ∧ ContinuousOn ψ K := by
  let ψ := Function.invFunOn G J
  have hmem : ∀ ξ ∈ K, ψ ξ ∈ J ∧ G (ψ ξ) = ξ := fun ξ hξ ↦
    ⟨Function.invFunOn_mem (himg hξ), Function.invFunOn_eq (himg hξ)⟩
  have hinv : ∀ u ∈ J, G u ∈ K → ψ (G u) = u := fun u hu hGu ↦
    hG.injOn (hmem (G u) hGu).1 hu (hmem (G u) hGu).2
  have hanti : StrictAntiOn ψ K := fun ξ₁ h₁ ξ₂ h₂ hlt ↦ by
    by_contra hle; have := hG.antitoneOn (hmem ξ₁ h₁).1 (hmem ξ₂ h₂).1 (not_lt.mp hle)
    rw [(hmem ξ₁ h₁).2, (hmem ξ₂ h₂).2] at this; linarith
  refine ⟨ψ, hmem, hinv, hanti, ?_⟩
  rw [hanti.antitoneOn.continuousOn_iff_isDarbouxOn hK]
  intro ξ₁ h₁ ξ₂ h₂ hle u hu; rw [uIcc_of_ge (hanti.antitoneOn h₁ h₂ hle)] at hu
  have huJ := hJ.out (hmem ξ₂ h₂).1 (hmem ξ₁ h₁).1 hu
  have h1 := hG.antitoneOn huJ (hmem ξ₁ h₁).1 hu.2
  have h2 := hG.antitoneOn (hmem ξ₂ h₂).1 huJ hu.1
  rw [(hmem ξ₁ h₁).2] at h1; rw [(hmem ξ₂ h₂).2] at h2
  exact ⟨G u, ⟨h1, h2⟩, hinv u huJ (hK.ordConnected.out h₁ h₂ ⟨h1, h2⟩)⟩

private lemma inv_hasDerivAt_of_ev {G G' ψ φ : ℝ → ℝ} {K : Set ℝ} {ξ : ℝ}
    (hψ_mem : ∀ y ∈ K, G (ψ y) = y) (hψ_c : ContinuousOn ψ K)
    (hGd : HasDerivAt G (G' (φ ξ)) (φ ξ)) (hGn : G' (φ ξ) < 0)
    (hK : K ∈ 𝓝 ξ) (hev : φ =ᶠ[𝓝 ξ] ψ) : HasDerivAt φ (1 / G' (φ ξ)) ξ := by
  have hφ_eq : φ ξ = ψ ξ := hev.eq_of_nhds
  have hd_ψ : HasDerivAt ψ (1 / G' (ψ ξ)) ξ :=
    ((hφ_eq ▸ hGd).of_local_left_inverse (hψ_c.continuousAt hK) (hφ_eq ▸ hGn.ne)
      (eventually_of_mem hK hψ_mem)).congr_deriv (one_div _).symm
  exact (hd_ψ.congr_of_eventuallyEq hev).congr_deriv (by rw [hφ_eq])

private lemma exists_antitone_inverse_on_Icc {G G' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hGc : ContinuousOn G (Icc a b)) (hGd : ∀ u ∈ Ioo a b, HasDerivAt G (G' u) u)
    (hGn : ∀ u ∈ Ioo a b, G' u < 0) :
    ∃ φ : ℝ → ℝ, G b < G a ∧ Continuous φ ∧ Antitone φ ∧ StrictAntiOn φ (Icc (G b) (G a)) ∧
      (∀ ξ, φ ξ ∈ Icc a b) ∧ (∀ ξ ≤ G b, φ ξ = b) ∧ (∀ ξ ≥ G a, φ ξ = a) ∧
      ∀ ξ ∈ Ioo (G b) (G a), φ ξ ∈ Ioo a b ∧ G (φ ξ) = ξ ∧ HasDerivAt φ (1 / G' (φ ξ)) ξ := by
  have hG_anti : StrictAntiOn G (Icc a b) := strictAntiOn_of_deriv_neg (convex_Icc a b) hGc
    fun u hu ↦ by rw [interior_Icc] at hu; rw [(hGd u hu).deriv]; exact hGn u hu
  have hGba : G b < G a := hG_anti (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  obtain ⟨ψ, hψ_mem, hψ_inv, hψ_anti, hψ_cont⟩ :=
    strictAntiOn_invFunOn (convex_Icc a b).ordConnected hG_anti (convex_Icc (G b) (G a))
      fun ξ hξ ↦ intermediate_value_Icc' hab.le hGc hξ
  let cl : ℝ → ℝ := fun ξ ↦ max (G b) (min (G a) ξ)
  have hcl : ∀ ξ, cl ξ ∈ Icc (G b) (G a) := fun ξ ↦
    ⟨le_max_left _ _, max_le hGba.le (min_le_left _ _)⟩
  let φ : ℝ → ℝ := fun ξ ↦ ψ (cl ξ)
  have hGb : G b ∈ Icc (G b) (G a) := left_mem_Icc.mpr hGba.le
  have hGa : G a ∈ Icc (G b) (G a) := right_mem_Icc.mpr hGba.le
  refine ⟨φ, hGba, hψ_cont.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) hcl,
    fun x y hxy ↦ hψ_anti.antitoneOn (hcl x) (hcl y) (max_le_max_left _ (min_le_min_left _ hxy)),
    hψ_anti.congr fun ξ hξ ↦ by dsimp [φ, cl]; rw [min_eq_right hξ.2, max_eq_right hξ.1],
    fun ξ ↦ (hψ_mem _ (hcl ξ)).1,
    fun ξ hξ ↦ (congrArg ψ (by dsimp [cl]; rw [min_eq_right (hξ.trans hGba.le),
      max_eq_left hξ])).trans (hψ_inv b (right_mem_Icc.mpr hab.le) hGb),
    fun ξ hξ ↦ (congrArg ψ (by dsimp [cl]; rw [min_eq_left hξ,
      max_eq_right hGba.le])).trans (hψ_inv a (left_mem_Icc.mpr hab.le) hGa),
    fun ξ hξ ↦ ?_⟩
  have hev : φ =ᶠ[𝓝 ξ] ψ := eventually_of_mem (Ioo_mem_nhds hξ.1 hξ.2) fun y hy ↦ by
    dsimp [φ, cl]; rw [min_eq_right hy.2.le, max_eq_right hy.1.le]
  have hu_oo : φ ξ ∈ Ioo a b := by
    rw [hev.eq_of_nhds]
    exact ⟨hψ_inv a (left_mem_Icc.mpr hab.le) hGa ▸ hψ_anti (Ioo_subset_Icc_self hξ) hGa hξ.2,
      hψ_inv b (right_mem_Icc.mpr hab.le) hGb ▸ hψ_anti hGb (Ioo_subset_Icc_self hξ) hξ.1⟩
  exact ⟨hu_oo, hev.eq_of_nhds ▸ (hψ_mem ξ (Ioo_subset_Icc_self hξ)).2,
    inv_hasDerivAt_of_ev (fun _ hy ↦ (hψ_mem _ hy).2) hψ_cont (hGd _ hu_oo) (hGn _ hu_oo)
      (Icc_mem_nhds hξ.1 hξ.2) hev⟩

private lemma exists_antitone_inverse_on_Ico {G G' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hGc : ContinuousOn G (Ico a b)) (hGd : ∀ u ∈ Ioo a b, HasDerivAt G (G' u) u)
    (hGn : ∀ u ∈ Ioo a b, G' u < 0) (hGbot : Tendsto G (𝓝[<] b) atBot) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ Antitone φ ∧ StrictAntiOn φ (Iic (G a)) ∧
      (∀ ξ, φ ξ ∈ Ico a b) ∧ (∀ ξ ≥ G a, φ ξ = a) ∧ Tendsto φ atBot (𝓝 b) ∧
      ∀ ξ < G a, φ ξ ∈ Ioo a b ∧ G (φ ξ) = ξ ∧ HasDerivAt φ (1 / G' (φ ξ)) ξ := by
  have hG_anti : StrictAntiOn G (Ico a b) := strictAntiOn_of_deriv_neg (convex_Ico a b) hGc
    fun u hu ↦ by rw [interior_Ico] at hu; rw [(hGd u hu).deriv]; exact hGn u hu
  have himg : Iic (G a) ⊆ G '' Ico a b := fun ξ hξ ↦ by
    obtain ⟨u₁, hlt, hu₁⟩ := ((hGbot.eventually (eventually_lt_atBot (ξ - 1))).and
      (Ioo_mem_nhdsLT hab)).exists
    obtain ⟨u, hu_cc, hu_eq⟩ := intermediate_value_Icc' hu₁.1.le
      (hGc.mono (Icc_subset_Ico_right hu₁.2)) ⟨by linarith, hξ⟩
    exact ⟨u, Icc_subset_Ico_right hu₁.2 hu_cc, hu_eq⟩
  obtain ⟨ψ, hψ_mem, hψ_inv, hψ_anti, hψ_cont⟩ := strictAntiOn_invFunOn
    (convex_Ico a b).ordConnected hG_anti (convex_Iic (G a)) himg
  let φ : ℝ → ℝ := fun ξ ↦ ψ (min (G a) ξ)
  have hφ_bot : Tendsto φ atBot (𝓝 b) := by
    rw [(nhds_basis_Ioo_pos b).tendsto_right_iff]; intro ε hε
    let u := max ((a + b) / 2) (b - ε / 2)
    have hu_oo : u ∈ Ioo a b := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
      max_lt (by linarith) (by linarith)⟩
    have hGu := hG_anti (left_mem_Ico.mpr hab) (Ioo_subset_Ico_self hu_oo) hu_oo.1
    refine eventually_atBot.mpr ⟨G u - 1, fun ξ hξ ↦ ?_⟩
    have hξ_ic : ξ ≤ G a := (by linarith : ξ < G u).le.trans hGu.le
    have hlt_u := hψ_inv u (Ioo_subset_Ico_self hu_oo) hGu.le ▸ hψ_anti hξ_ic hGu.le (by linarith)
    rw [show φ ξ = ψ ξ by dsimp [φ]; rw [min_eq_right hξ_ic]]
    exact ⟨by dsimp [u] at hlt_u; linarith [le_max_right ((a + b) / 2) (b - ε / 2)],
      (hψ_mem ξ hξ_ic).1.2.trans (by linarith)⟩
  refine ⟨φ, hψ_cont.comp_continuous (continuous_const.min continuous_id) fun _ ↦ min_le_left _ _,
    fun x y hxy ↦ hψ_anti.antitoneOn (min_le_left _ _) (min_le_left _ _) (min_le_min_left _ hxy),
    hψ_anti.congr fun ξ hξ ↦ by dsimp [φ]; rw [min_eq_right hξ],
    fun ξ ↦ (hψ_mem (min (G a) ξ) (min_le_left _ _)).1,
    fun ξ hξ ↦ (congrArg ψ (min_eq_left hξ)).trans (hψ_inv a (left_mem_Ico.mpr hab) le_rfl),
    hφ_bot, fun ξ hξ ↦ ?_⟩
  have hev : φ =ᶠ[𝓝 ξ] ψ := eventually_of_mem (Iio_mem_nhds hξ) fun y hy ↦ by
    dsimp [φ]; rw [min_eq_right hy.le]
  have hu_oo : φ ξ ∈ Ioo a b := by
    rw [hev.eq_of_nhds]
    exact ⟨hψ_inv a (left_mem_Ico.mpr hab) le_rfl ▸ hψ_anti hξ.le le_rfl hξ,
      (hψ_mem ξ hξ.le).1.2⟩
  exact ⟨hu_oo, hev.eq_of_nhds ▸ (hψ_mem ξ hξ.le).2,
    inv_hasDerivAt_of_ev (fun _ hy ↦ (hψ_mem _ hy).2) hψ_cont (hGd _ hu_oo) (hGn _ hu_oo)
      (Iic_mem_nhds hξ) hev⟩

private lemma upperRightDini_eq_top_of_tendsto_atTop {f : ℝ → ℝ} {x : ℝ}
    (h : Tendsto (fun y ↦ slope f x y) (𝓝[>] x) atTop) : Real.upperRightDini f x = ⊤ := by
  rw [Real.upperRightDini_def]; exact (EReal.tendsto_coe_atTop.comp h).limsup_eq

/-- Continuous reflection `reflFun f` on `[a, b]` from continuity of `f` on `[1 - b, 1 - a]`. -/
theorem reflFun_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc (1 - b) (1 - a))) : ContinuousOn (reflFun f) (Icc a b) :=
  hf.comp ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id)
    fun _ h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Continuous negated reflection `negReflFun f` on `[a, b]`. -/
theorem negReflFun_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc (1 - b) (1 - a))) : ContinuousOn (negReflFun f) (Icc a b) :=
  (reflFun_continuousOn hf).neg

/-- Reflection `reflFun z` transforms a negative solution on `(0, α)` into an
`IsSingularFirstOrderNegSol` on `(1 - α, 1)` with negated forcing and speed. -/
theorem reflFun_negSol_of_left {D g h z : ℝ → ℝ} {α c : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hz_cont : ContinuousOn z (Icc 0 α))
    (hz_neg : ∀ φ ∈ Ioo (0 : ℝ) α, z φ < 0)
    (hz_ode : ∀ φ ∈ Ioo (0 : ℝ) α, HasDerivAt z (h φ - c - D φ * g φ / z φ) φ) :
    ODE.IsSingularFirstOrderNegSol (negReflFun fun φ ↦ D φ * g φ) (negReflFun h)
      (1 - α) 1 (-c) (reflFun z) := by
  refine ODE.isSingularFirstOrderNegSol_iff.mpr ⟨by linarith [hα.1],
    reflFun_continuousOn (by simpa using hz_cont),
    fun ψ hψ ↦ hz_neg (1 - ψ) ⟨by linarith [hψ.2], by linarith [hψ.1]⟩, fun ψ hψ ↦ ?_⟩
  exact ((hz_ode (1 - ψ) ⟨by linarith [hψ.2], by linarith [hψ.1]⟩).comp ψ
    ((hasDerivAt_const ψ 1).sub (hasDerivAt_id ψ))).congr_deriv
    (by simp only [negReflFun_apply, reflFun_apply]; ring)

/-- Negated reflection `negReflFun z` transforms a positive solution on `(γ, 1)` into an
`IsSingularFirstOrderNegSol` on `(0, 1 - γ)`. -/
theorem negReflFun_negSol_of_right {D g h z : ℝ → ℝ} {γ c : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hz_cont : ContinuousOn z (Icc γ 1))
    (hz_pos : ∀ φ ∈ Ioo γ 1, 0 < z φ)
    (hz_ode : ∀ φ ∈ Ioo γ 1, HasDerivAt z (h φ - c - D φ * g φ / z φ) φ) :
    ODE.IsSingularFirstOrderNegSol (negReflFun fun φ ↦ D φ * g φ) (reflFun h)
      0 (1 - γ) c (negReflFun z) := by
  refine ODE.isSingularFirstOrderNegSol_iff.mpr ⟨by linarith [hγ.2],
    (reflFun_continuousOn (by simpa using hz_cont)).neg,
    fun ψ hψ ↦ neg_lt_zero.mpr (hz_pos (1 - ψ) ⟨by linarith [hψ.2], by linarith [hψ.1]⟩),
    fun ψ hψ ↦ ?_⟩
  exact (((hz_ode (1 - ψ) ⟨by linarith [hψ.2], by linarith [hψ.1]⟩).comp ψ
    ((hasDerivAt_const ψ 1).sub (hasDerivAt_id ψ))).neg).congr_deriv
    (by simp only [negReflFun_apply, reflFun_apply]; ring)

/-- Congruence of `ODE.shootingThreshold` under agreement of `(q, h)` on `(σ₁, σ₂)`. -/
theorem shootingThreshold_congr_qh {q₁ q₂ h₁ h₂ : ℝ → ℝ} {σ₁ σ₂ : ℝ} (hσ : σ₁ < σ₂)
    (hh₁ : ContinuousOn h₁ (Icc σ₁ σ₂)) (hh₂ : ContinuousOn h₂ (Icc σ₁ σ₂))
    (hq₁ : ContinuousOn q₁ (Icc σ₁ σ₂)) (hq₂ : ContinuousOn q₂ (Icc σ₁ σ₂))
    (hq₁p : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q₁ φ) (hq₂p : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q₂ φ)
    (hq_eq : EqOn q₁ q₂ (Ioo σ₁ σ₂)) (hh_eq : EqOn h₁ h₂ (Ioo σ₁ σ₂)) :
    ODE.shootingThreshold q₁ h₁ σ₁ σ₂ = ODE.shootingThreshold q₂ h₂ σ₁ σ₂ :=
  le_antisymm
    (ODE.shootingThreshold_mono_qh hσ hh₁ hh₂ hq₁ hq₂ hq₁p hq₂p
      (fun _ hφ ↦ (hq_eq hφ).le) (fun _ hφ ↦ (hh_eq hφ).le))
    (ODE.shootingThreshold_mono_qh hσ hh₂ hh₁ hq₂ hq₁ hq₂p hq₁p
      (fun _ hφ ↦ (hq_eq hφ).symm.le) (fun _ hφ ↦ (hh_eq hφ).symm.le))

/-- Odd signed power `x * |x| ^ (σ - 1)` equal to `x^σ` for `x > 0` and `-(-x)^σ` for `x < 0`. -/
def signedRpow (σ x : ℝ) : ℝ := x * |x| ^ (σ - 1)

theorem signedRpow_def (σ : ℝ) : signedRpow σ = fun x ↦ x * |x| ^ (σ - 1) := rfl

@[simp, grind =]
theorem signedRpow_apply (σ x : ℝ) : signedRpow σ x = x * |x| ^ (σ - 1) := rfl

/-- Piecewise formula for `signedRpow σ x` when `0 < σ`. -/
theorem signedRpow_eq_ite {σ x : ℝ} (hσ : 0 < σ) :
    signedRpow σ x = if x ≤ 0 then -((-x) ^ σ) else x ^ σ := by
  rw [signedRpow_apply]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [hx.le, ↓reduceIte, abs_of_neg hx]
    calc x * (-x) ^ (σ - 1) = -((-x) ^ (1 : ℝ) * (-x) ^ (σ - 1)) := by rw [Real.rpow_one]; ring
      _ = -((-x) ^ σ) := by rw [← Real.rpow_add (neg_pos.mpr hx)]; congr 2; ring
  · simp [Real.zero_rpow hσ.ne']
  · simp only [not_le.mpr hx, ↓reduceIte, abs_of_pos hx]
    calc x * x ^ (σ - 1) = x ^ (1 : ℝ) * x ^ (σ - 1) := by rw [Real.rpow_one]
      _ = x ^ σ := by rw [← Real.rpow_add hx]; congr 1; ring

/-- Continuity of `signedRpow σ` on `ℝ` for `0 < σ`. -/
theorem signedRpow_continuous {σ : ℝ} (hσ : 0 < σ) : Continuous (signedRpow σ) := by
  rw [show signedRpow σ = fun x ↦ if x ≤ 0 then -((-x) ^ σ) else x ^ σ from
    funext fun _ ↦ signedRpow_eq_ite hσ]
  exact Continuous.if_le ((continuous_id.neg.rpow_const fun _ ↦ Or.inr hσ.le).neg)
    (continuous_id.rpow_const fun _ ↦ Or.inr hσ.le) continuous_id continuous_const
    fun x hx ↦ by subst hx; simp [Real.zero_rpow hσ.ne']

/-- Derivative of `t ↦ |t| ^ p` away from `0`. -/
theorem abs_rpow_hasDerivAt {p x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ |t| ^ p) (p * |x| ^ p / x) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hnx : 0 < -x := neg_pos.mpr h
    refine (((Real.hasDerivAt_rpow_const (p := p) (Or.inl hnx.ne')).comp x
      (hasDerivAt_id' x).neg).congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds h)
        fun t (ht : t < 0) ↦ by simp [abs_of_neg ht])).congr_deriv ?_
    rw [abs_of_neg h,
      show (-x) ^ (p - 1) = (-x) ^ p / (-x) by rw [Real.rpow_sub hnx, Real.rpow_one]]
    ring
  · refine ((Real.hasDerivAt_rpow_const (p := p) (Or.inl h.ne')).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds h) fun t (ht : 0 < t) ↦ by
        simp [abs_of_pos ht])).congr_deriv ?_
    rw [abs_of_pos h, show x ^ (p - 1) = x ^ p / x by rw [Real.rpow_sub h, Real.rpow_one]]; ring

/-- Monotone inverse profile on a compact interval `[a, b]` from a negative integrable kernel. -/
theorem integral_inverse_on_Icc {ker : ℝ → ℝ} {a b m : ℝ} (hab : a < b) (hm : m ∈ Ioo a b)
    (hker_int : IntervalIntegrable ker volume a b) (hker_c : ContinuousOn ker (Ioo a b))
    (hker_neg : ∀ u ∈ Ioo a b, ker u < 0) :
    let G : ℝ → ℝ := fun u ↦ ∫ s in m..u, ker s
    ∃ φ : ℝ → ℝ, G b < G a ∧ Continuous φ ∧ Antitone φ ∧ StrictAntiOn φ (Icc (G b) (G a)) ∧
      (∀ ξ, φ ξ ∈ Icc a b) ∧ (∀ ξ ≤ G b, φ ξ = b) ∧ (∀ ξ ≥ G a, φ ξ = a) ∧
      ∀ ξ ∈ Ioo (G b) (G a), φ ξ ∈ Ioo a b ∧ G (φ ξ) = ξ ∧ HasDerivAt φ (1 / ker (φ ξ)) ξ := by
  intro G
  have hGc : ContinuousOn G (Icc a b) := by
    simpa [uIcc_of_le hab.le] using intervalIntegral.continuousOn_primitive_interval' hker_int
      (a := m) (b₁ := a) (b₂ := b) (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hm)
  have hGd : ∀ u ∈ Ioo a b, HasDerivAt G (ker u) u := fun u hu ↦
    intervalIntegral.integral_hasDerivAt_right
      (hker_int.mono_set ((uIcc_subset_Icc (Ioo_subset_Icc_self hm)
        (Ioo_subset_Icc_self hu)).trans_eq (uIcc_of_le hab.le).symm))
      (hker_c.stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (hker_c.continuousAt (isOpen_Ioo.mem_nhds hu))
  exact exists_antitone_inverse_on_Icc hab hGc hGd hker_neg

/-- Monotone inverse profile on `[a, b)` when `∫_a^u ker → -∞` as `u → b⁻`. -/
theorem integral_inverse_on_Ico {ker : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hker_int : ∀ u ∈ Ico a b, IntervalIntegrable ker volume a u)
    (hker_c : ContinuousOn ker (Ioo a b)) (hker_neg : ∀ u ∈ Ioo a b, ker u < 0)
    (hbot : Tendsto (fun u ↦ ∫ s in a..u, ker s) (𝓝[<] b) atBot) :
    let G : ℝ → ℝ := fun u ↦ ∫ s in a..u, ker s
    ∃ φ : ℝ → ℝ, Continuous φ ∧ Antitone φ ∧ StrictAntiOn φ (Iic 0) ∧
      (∀ ξ, φ ξ ∈ Ico a b) ∧ (∀ ξ ≥ 0, φ ξ = a) ∧ Tendsto φ atBot (𝓝 b) ∧
      ∀ ξ < 0, φ ξ ∈ Ioo a b ∧ G (φ ξ) = ξ ∧ HasDerivAt φ (1 / ker (φ ξ)) ξ := by
  intro G
  have hGc : ContinuousOn G (Ico a b) := fun u₀ hu₀ ↦ by
    let u₁ : ℝ := (u₀ + b) / 2
    have hu₁ : u₁ ∈ Ioo a b :=
      ⟨by dsimp [u₁]; linarith [hu₀.1, hu₀.2], by dsimp [u₁]; linarith [hu₀.2]⟩
    have hc := intervalIntegral.continuousOn_primitive_interval'
      (hker_int u₁ (Ioo_subset_Ico_self hu₁)) (a := a) (b₁ := a) (b₂ := u₁)
      (by rw [uIcc_of_le hu₁.1.le]; exact left_mem_Icc.mpr hu₁.1.le)
    rw [uIcc_of_le hu₁.1.le] at hc
    exact (hc u₀ ⟨hu₀.1, by dsimp [u₁]; linarith [hu₀.2]⟩).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (inter_mem_nhdsWithin (Ico a b)
        (Iio_mem_nhds (by dsimp [u₁]; linarith [hu₀.2]))) fun x hx ↦ ⟨hx.1.1, hx.2.le⟩))
  have hGd : ∀ u ∈ Ioo a b, HasDerivAt G (ker u) u := fun u hu ↦
    intervalIntegral.integral_hasDerivAt_right (hker_int u (Ioo_subset_Ico_self hu))
      (hker_c.stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (hker_c.continuousAt (isOpen_Ioo.mem_nhds hu))
  simpa [G] using exists_antitone_inverse_on_Ico hab hGc hGd hker_neg hbot

/-- Constant traveling-wave solution on `(-∞, a)` where `g v = 0`. -/
theorem isTravelingWave_const_on_Iio {f D g φ : ℝ → ℝ} {a v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (hgv : g v = 0) (hφ : ∀ ξ ≤ a, φ ξ = v) :
    IsTravelingWave f D g (Iio a) 0 φ ∧ ∀ ξ < a, D (φ ξ) * deriv φ ξ = 0 :=
  ⟨(isTravelingWave_const (f := f) (D := D) isOpen_Iio 0 hv hgv).congr_on
    fun ξ (hξ : ξ < a) ↦ (hφ ξ hξ.le).symm, fun ξ hξ ↦ by
      rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Iio.mem_nhds hξ)
        fun t (ht : t < a) ↦ hφ t ht.le), deriv_const, mul_zero]⟩

/-- Constant traveling-wave solution on `(b, ∞)` where `g v = 0`. -/
theorem isTravelingWave_const_on_Ioi {f D g φ : ℝ → ℝ} {b v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (hgv : g v = 0) (hφ : ∀ ξ ≥ b, φ ξ = v) :
    IsTravelingWave f D g (Ioi b) 0 φ ∧ ∀ ξ > b, D (φ ξ) * deriv φ ξ = 0 :=
  ⟨(isTravelingWave_const (f := f) (D := D) isOpen_Ioi 0 hv hgv).congr_on
    fun ξ (hξ : b < ξ) ↦ (hφ ξ hξ.le).symm, fun ξ hξ ↦ by
      rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Ioi.mem_nhds hξ)
        fun t (ht : b < t) ↦ hφ t ht.le), deriv_const, mul_zero]⟩

/-- Four-piece global traveling-wave gluing across three interface points `a < b < c`. -/
theorem isGlobalTW_four_pieces {f D g φ 𝒱 : ℝ → ℝ} {a b c : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hD : ContinuousOn D (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hab : a < b) (hbc : b < c)
    (hφ_c : Continuous φ) (hφ_mem : ∀ ξ, φ ξ ∈ Icc (0 : ℝ) 1)
    (h1 : IsTravelingWave f D g (Iio a) 0 φ) (h2 : IsTravelingWave f D g (Ioo a b) 0 φ)
    (h3 : IsTravelingWave f D g (Ioo b c) 0 φ) (h4 : IsTravelingWave f D g (Ioi c) 0 φ)
    (h𝒱_c : Continuous 𝒱) (h𝒱1 : ∀ ξ < a, 𝒱 ξ = D (φ ξ) * deriv φ ξ)
    (h𝒱2 : ∀ ξ ∈ Ioo a b, 𝒱 ξ = D (φ ξ) * deriv φ ξ)
    (h𝒱3 : ∀ ξ ∈ Ioo b c, 𝒱 ξ = D (φ ξ) * deriv φ ξ)
    (h𝒱4 : ∀ ξ > c, 𝒱 ξ = D (φ ξ) * deriv φ ξ) : IsGlobalTW f D g 0 φ := by
  let S : Finset ℝ := {a, b, c}
  have hunion : univ \ (S : Set ℝ) = ((Iio a ∪ Ioo a b) ∪ Ioo b c) ∪ Ioi c := by
    ext x; simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_sdiff, mem_univ,
      Set.mem_insert_iff, mem_singleton_iff, not_or, true_and, mem_union, mem_Iio, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨ha, hb, hc⟩
      rcases lt_or_gt_of_ne ha with h | h; · exact Or.inl (Or.inl (Or.inl h))
      rcases lt_or_gt_of_ne hb with h2 | h2; · exact Or.inl (Or.inl (Or.inr ⟨h, h2⟩))
      rcases lt_or_gt_of_ne hc with h3 | h3; · exact Or.inl (Or.inr ⟨h2, h3⟩)
      · exact Or.inr h3
    · rintro (((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h)
      · exact ⟨h.ne, (h.trans hab).ne, (h.trans (hab.trans hbc)).ne⟩
      · exact ⟨h1.ne', h2.ne, (h2.trans hbc).ne⟩
      · exact ⟨(hab.trans h1).ne', h1.ne', h2.ne⟩
      · exact ⟨((hab.trans hbc).trans h).ne', (hbc.trans h).ne', h.ne'⟩
  have htw_off : IsTravelingWave f D g (univ \ (S : Set ℝ)) 0 φ := by
    rw [hunion]
    have h12 := h1.disjoint_union hf hg h2
      (disjoint_left.mpr fun _ x y ↦ x.not_ge y.1.le)
    have h123 := h12.disjoint_union hf hg h3 (disjoint_left.mpr fun _ x y ↦ by
      rcases x with x | x
      · exact (x.trans hab).not_gt y.1
      · exact x.2.not_gt y.1)
    exact h123.disjoint_union hf hg h4 (disjoint_left.mpr fun _ x y ↦ by
      rcases x with (x | x) | x
      · exact (x.trans (hab.trans hbc)).not_gt y
      · exact (x.2.trans hbc).not_gt y
      · exact x.2.not_gt y)
  have h𝒱_ae : 𝒱 =ᵐ[volume] fun ξ ↦ D (φ ξ) * deriv φ ξ := by
    have hS0 : volume {ξ : ℝ | ¬ ξ ∉ (S : Set ℝ)} = 0 := by
      simpa only [not_not, Set.ofPred_mem_eq] using S.finite_toSet.measure_zero volume
    filter_upwards [ae_iff.mpr hS0] with ξ hξS
    have hm : ξ ∈ univ \ (S : Set ℝ) := ⟨mem_univ ξ, hξS⟩
    rw [hunion] at hm
    rcases hm with ((h | h) | h) | h
    · exact h𝒱1 ξ h
    · exact h𝒱2 ξ h
    · exact h𝒱3 ξ h
    · exact h𝒱4 ξ h
  exact isGlobalTW_of_piecewise_classical hf hD hg hφ_c hφ_mem htw_off h𝒱_c h𝒱_ae

/-- Three-piece gluing on `Iio c` across `a ≤ b < c`. -/
theorem isTravelingWave_Iio_three_pieces {f D g φ 𝒱 : ℝ → ℝ} {a b c : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hD : ContinuousOn D (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hab : a ≤ b) (hbc : b < c)
    (hφ_c : ContinuousOn φ (Iio c)) (hφ_mem : ∀ ξ < c, φ ξ ∈ Icc (0 : ℝ) 1)
    (h1 : IsTravelingWave f D g (Iio a) 0 φ) (h2 : IsTravelingWave f D g (Ioo a b) 0 φ)
    (h3 : IsTravelingWave f D g (Ioo b c) 0 φ) (h𝒱_c : ContinuousOn 𝒱 (Iio c))
    (h𝒱1 : ∀ ξ < a, 𝒱 ξ = D (φ ξ) * deriv φ ξ)
    (h𝒱2 : ∀ ξ ∈ Ioo a b, 𝒱 ξ = D (φ ξ) * deriv φ ξ)
    (h𝒱3 : ∀ ξ ∈ Ioo b c, 𝒱 ξ = D (φ ξ) * deriv φ ξ) :
    IsTravelingWave f D g (Iio c) 0 φ := by
  let S : Finset ℝ := {a, b}
  have hunion : Iio c \ (S : Set ℝ) = (Iio a ∪ Ioo a b) ∪ Ioo b c := by
    ext x; simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_sdiff, mem_Iio,
      Set.mem_insert_iff, mem_singleton_iff, not_or, mem_union, mem_Ioo]
    constructor
    · rintro ⟨hc, ha, hb⟩
      rcases lt_or_gt_of_ne ha with h | h; · exact Or.inl (Or.inl h)
      rcases lt_or_gt_of_ne hb with h2 | h2; · exact Or.inl (Or.inr ⟨h, h2⟩)
      · exact Or.inr ⟨h2, hc⟩
    · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact ⟨h.trans (hab.trans_lt hbc), h.ne, (h.trans_le hab).ne⟩
      · exact ⟨h2.trans hbc, h1.ne', h2.ne⟩
      · exact ⟨h2, (hab.trans_lt h1).ne', h1.ne'⟩
  have htw_off : IsTravelingWave f D g (Iio c \ (S : Set ℝ)) 0 φ := by
    rw [hunion]
    have h12 := h1.disjoint_union hf hg h2
      (disjoint_left.mpr fun _ x y ↦ x.not_ge y.1.le)
    exact h12.disjoint_union hf hg h3 (disjoint_left.mpr fun _ x y ↦ by
      rcases x with x | x
      · exact (x.trans_le hab).not_gt y.1
      · exact x.2.not_gt y.1)
  have h𝒱_ae : 𝒱 =ᵐ[volume.restrict (Iio c \ (S : Set ℝ))] fun ξ ↦ D (φ ξ) * deriv φ ξ := by
    refine ae_restrict_of_forall_mem (isOpen_Iio.sdiff S.finite_toSet.isClosed).measurableSet
      fun ξ hξ ↦ ?_
    rw [hunion] at hξ
    rcases hξ with (h | h) | h
    · exact h𝒱1 ξ h
    · exact h𝒱2 ξ h
    · exact h𝒱3 ξ h
  exact isTravelingWave_of_piecewise_classical hf hD hg isOpen_Iio hφ_c
    (fun ξ hξ ↦ hφ_mem ξ hξ) htw_off h𝒱_c h𝒱_ae

private lemma continuousOn_Icc_two {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) {F : ℝ → ℝ}
    (h1 : ContinuousOn F (Icc a m)) (h2 : ContinuousOn F (Icc m b)) :
    ContinuousOn F (Icc a b) := by
  rw [← Icc_union_Icc_eq_Icc ham hmb]; exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

/-- Three-interval continuity gluing on `[0, 1]` across `1/3` and `2/3`. -/
theorem continuousOn_Icc_three {F : ℝ → ℝ}
    (h1 : ContinuousOn F (Icc 0 (1 / 3))) (h2 : ContinuousOn F (Icc (1 / 3) (2 / 3)))
    (h3 : ContinuousOn F (Icc (2 / 3) 1)) : ContinuousOn F (Icc 0 1) :=
  continuousOn_Icc_two (by norm_num) (by norm_num)
    (continuousOn_Icc_two (by norm_num) (by norm_num) h1 h2) h3

/-- Shift invariance of `ODE.shootingThreshold` with interval congruence. -/
theorem shootingThreshold_eq_of_shift {q₁ h₁ q₂ h₂ : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hh₁ : ContinuousOn h₁ (Icc (a + d) (b + d))) (hh₂ : ContinuousOn h₂ (Icc a b))
    (hq₁ : ContinuousOn q₁ (Icc (a + d) (b + d))) (hq₂ : ContinuousOn q₂ (Icc a b))
    (hq₁p : ∀ φ ∈ Ioo (a + d) (b + d), 0 < q₁ φ) (hq₂p : ∀ φ ∈ Ioo a b, 0 < q₂ φ)
    (hq_eq : EqOn (fun φ ↦ q₁ (φ + d)) q₂ (Ioo a b))
    (hh_eq : EqOn (fun φ ↦ h₁ (φ + d)) h₂ (Ioo a b)) :
    ODE.shootingThreshold q₁ h₁ (a + d) (b + d) = ODE.shootingThreshold q₂ h₂ a b := by
  have hm : MapsTo (fun φ : ℝ ↦ φ + d) (Icc a b) (Icc (a + d) (b + d)) :=
    fun _ hφ ↦ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  rw [← ODE.shootingThreshold_shift (by linarith : a + d < b + d) hh₁ hq₁ hq₁p d,
    add_sub_cancel_right, add_sub_cancel_right]
  exact shootingThreshold_congr_qh hab (hh₁.comp (continuousOn_id.add continuousOn_const) hm) hh₂
    (hq₁.comp (continuousOn_id.add continuousOn_const) hm) hq₂
    (fun φ hφ ↦ hq₁p (φ + d) ⟨by linarith [hφ.1], by linarith [hφ.2]⟩) hq₂p hq_eq hh_eq

/-- Positivity of `negReflFun (D * g)` on `(1 - α, 1)` when `α ≤ γ`. -/
theorem negReflFun_q_pos_left {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α ≤ γ) :
    ∀ ψ ∈ Ioo (1 - α) 1, 0 < negReflFun (fun φ ↦ D φ * g φ) ψ := fun _ hψ ↦
  neg_pos.mpr (mul_neg_of_pos_of_neg
    (hs.diffusivity.pos_left ⟨by linarith [hψ.2], by linarith [hψ.1]⟩)
    (hs.reaction.neg_left ⟨by linarith [hψ.2], by linarith [hψ.1, hαγ]⟩))

/-- Positivity of `negReflFun (D * g)` on `(0, 1 - γ)` when `α ≤ γ`. -/
theorem negReflFun_q_pos_right {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α ≤ γ) :
    ∀ ψ ∈ Ioo 0 (1 - γ), 0 < negReflFun (fun φ ↦ D φ * g φ) ψ := fun _ hψ ↦
  neg_pos.mpr (mul_neg_of_neg_of_pos
    (hs.diffusivity.neg_right ⟨by linarith [hψ.2, hαγ], by linarith [hψ.1]⟩)
    (hs.reaction.pos_right ⟨by linarith [hψ.2], by linarith [hψ.1]⟩))

/-- Left-branch negative solution bound `-c ≥ shootingThreshold` when `α ≤ γ`. -/
theorem shootingThreshold_le_of_left_sol {f D g h z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α ≤ γ)
    (hh : ContinuousOn h (Icc 0 1)) (hz_c : ContinuousOn z (Icc 0 α))
    (hz_neg : ∀ φ ∈ Ioo (0 : ℝ) α, z φ < 0) (hz_α : z α = 0)
    (hz_ode : ∀ φ ∈ Ioo (0 : ℝ) α, HasDerivAt z (h φ - c - D φ * g φ / z φ) φ) :
    ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ) (negReflFun h) (1 - α) 1 ≤
      (-c : EReal) := by
  have hsub : Icc (1 - (1 : ℝ)) (1 - (1 - α)) ⊆ Icc 0 1 := by
    rw [sub_self, sub_sub_cancel]; exact Icc_subset_Icc_right hs.diffusivity.alpha_lt_one.le
  exact (ODE.exists_negSol_left_zero_iff (by linarith [hs.diffusivity.alpha_pos])
    (reflFun_continuousOn (hh.mono hsub)).neg
    (reflFun_continuousOn
      ((hs.diffusivity.continuousOn.mul hs.reaction.continuousOn).mono hsub)).neg
    (negReflFun_q_pos_left hs hαγ)).mp
      ⟨reflFun z, reflFun_negSol_of_left hs.diffusivity.alpha_mem hz_c hz_neg hz_ode,
        by rw [reflFun_apply, sub_sub_cancel, hz_α]⟩

/-- Right-branch positive solution bound `shootingThreshold ≤ c` when `α ≤ γ`. -/
theorem shootingThreshold_le_of_right_sol {f D g h z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α ≤ γ)
    (hh : ContinuousOn h (Icc 0 1)) (hz_c : ContinuousOn z (Icc γ 1))
    (hz_pos : ∀ φ ∈ Ioo γ 1, 0 < z φ) (hz_1 : z 1 = 0)
    (hz_ode : ∀ φ ∈ Ioo γ 1, HasDerivAt z (h φ - c - D φ * g φ / z φ) φ) :
    ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ) (reflFun h) 0 (1 - γ) ≤
      (c : EReal) := by
  have hsub : Icc (1 - (1 - γ)) (1 - (0 : ℝ)) ⊆ Icc 0 1 := by
    rw [sub_sub_cancel, sub_zero]; exact Icc_subset_Icc_left hs.reaction.gamma_pos.le
  exact (ODE.exists_negSol_left_zero_iff (by linarith [hs.reaction.gamma_lt_one])
    (reflFun_continuousOn (hh.mono hsub))
    (reflFun_continuousOn
      ((hs.diffusivity.continuousOn.mul hs.reaction.continuousOn).mono hsub)).neg
    (negReflFun_q_pos_right hs hαγ)).mp
      ⟨negReflFun z, negReflFun_negSol_of_right hs.reaction.gamma_mem hz_c hz_pos hz_ode,
        by rw [negReflFun_apply, sub_zero, hz_1, neg_zero]⟩

/-- Forces `c = 0` when both `c_{1.1}^* = 0` and `c_{3.2}^* = 0` for a reduced solution `z`. -/
theorem speed_eq_zero_of_thresholds_zero {f D g h z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α ≤ γ)
    (hh : ContinuousOn h (Icc 0 1))
    (hdw : ∀ φ ∈ Icc (0 : ℝ) 1, derivWithin f (Icc 0 1) φ = h φ)
    (hz : IsFirstOrderRedSolPrime f D g α γ c z)
    (hc11 : ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ) (negReflFun h) (1 - α) 1 = 0)
    (hc32 : ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ) (reflFun h) 0 (1 - γ) = 0) :
    c = 0 := by
  have hL := shootingThreshold_le_of_left_sol hs hαγ hh
    (hz.1.mono (Icc_subset_Icc_right hs.diffusivity.alpha_lt_one.le))
    hz.2.1 hz.2.2.2.2.1 fun u hu ↦ by
      have hne : u ≠ α ∧ u ≠ γ := ⟨hu.2.ne, (hu.2.trans_le hαγ).ne⟩
      have hode := hz.2.2.2.2.2.2 u ⟨⟨hu.1, hu.2.trans hs.diffusivity.alpha_lt_one⟩, by simp [hne]⟩
      rwa [hdw u ⟨hu.1.le, hu.2.le.trans hs.diffusivity.alpha_lt_one.le⟩] at hode
  have hR := shootingThreshold_le_of_right_sol hs hαγ hh
    (hz.1.mono (Icc_subset_Icc_left hs.reaction.gamma_pos.le))
    (fun φ hφ ↦ hz.2.2.1 φ (Or.inr hφ)) hz.2.2.2.2.2.1 fun u hu ↦ by
      have hne : u ≠ α ∧ u ≠ γ := ⟨(hαγ.trans_lt hu.1).ne', hu.1.ne'⟩
      have hode := hz.2.2.2.2.2.2 u ⟨⟨hs.reaction.gamma_pos.trans hu.1, hu.2⟩, by simp [hne]⟩
      rwa [hdw u ⟨hs.reaction.gamma_pos.le.trans hu.1.le, hu.2.le⟩] at hode
  rw [hc11] at hL; rw [hc32] at hR; norm_cast at hL hR; linarith

/-- Pinning `c_{3.2}^* = 0` when `h 1 = 0` and a `c = 0` positive right-branch solution exists. -/
theorem shootingThreshold_right_eq_zero_of_sol {f D g h z : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α ≤ γ)
    (hh : ContinuousOn h (Icc 0 1)) (hh1 : h 1 = 0)
    (hz_c : ContinuousOn z (Icc γ 1)) (hz_pos : ∀ φ ∈ Ioo γ 1, 0 < z φ) (hz_1 : z 1 = 0)
    (hz_ode : ∀ φ ∈ Ioo γ 1, HasDerivAt z (h φ - 0 - D φ * g φ / z φ) φ) :
    ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ) (reflFun h) 0 (1 - γ) = 0 := by
  have hsub : Icc (1 - (1 - γ)) (1 - (0 : ℝ)) ⊆ Icc 0 1 := by
    rw [sub_sub_cancel, sub_zero]; exact Icc_subset_Icc_left hs.reaction.gamma_pos.le
  have hge := ODE.coe_apply_left_le_shootingThreshold (by linarith [hs.reaction.gamma_lt_one])
    (reflFun_continuousOn (hh.mono hsub))
    (reflFun_continuousOn
      ((hs.diffusivity.continuousOn.mul hs.reaction.continuousOn).mono hsub)).neg
    (negReflFun_q_pos_right hs hαγ)
  rw [reflFun_apply, sub_zero, hh1, EReal.coe_zero] at hge
  exact le_antisymm (shootingThreshold_le_of_right_sol hs hαγ hh hz_c hz_pos hz_1 hz_ode) hge

end Helpers

/-! ### 2. Section 2 Cubic-Quadratic Explicit Wavefront (``) -/

section Example1

/-- Standing assumptions `(f)`, `(D)`, `(g)` hold for Example `\ref{example1}` (`L386–399`) for
all `α, γ ∈ (0, 1)`. -/
theorem example1_isSignChangingBistableSystem {α γ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    IsSignChangingBistableSystem
      (fun φ ↦ -φ ^ 3 + ((2 * α + 1) / 2) * φ ^ 2 + (γ - α) * φ)
      (fun φ ↦ α - φ) (fun φ ↦ φ * (1 - φ) * (φ - γ)) α γ :=
  isSignChangingBistableSystem_iff.mpr
    ⟨isConvectionFlux_iff.mpr ⟨(((contDiff_id.pow 3).neg.add
      (contDiff_const.mul (contDiff_id.pow 2))).add (contDiff_const.mul contDiff_id)).contDiffOn,
      by norm_num⟩,
    isSignChangingDiffusivity_iff.mpr ⟨hα, (contDiff_const.sub contDiff_id).contDiffOn,
      fun _ hρ ↦ by linarith [hρ.2], fun _ hρ ↦ by linarith [hρ.1]⟩,
    isBistableReaction_iff.mpr ⟨hγ,
      ((continuous_id.mul (continuous_const.sub continuous_id)).mul
        (continuous_id.sub continuous_const)).continuousOn,
      fun _ hρ ↦ mul_neg_of_pos_of_neg
        (mul_pos hρ.1 (sub_pos.mpr (hρ.2.trans hγ.2))) (sub_neg.mpr hρ.2),
      fun _ hρ ↦ mul_pos (mul_pos (hγ.1.trans hρ.1) (sub_pos.mpr hρ.2)) (sub_pos.mpr hρ.1),
      by norm_num, by norm_num, by norm_num⟩⟩

/-- Explicit strictly decreasing global classical wavefront `φ(ξ) = (e^ξ + 1)⁻¹` with wave speed
`c = 0` for Example `\ref{example1}` (`L386–399`). -/
theorem example1_isWavefront {α γ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    let f : ℝ → ℝ := fun φ ↦ -φ ^ 3 + ((2 * α + 1) / 2) * φ ^ 2 + (γ - α) * φ
    let D : ℝ → ℝ := fun φ ↦ α - φ
    let g : ℝ → ℝ := fun φ ↦ φ * (1 - φ) * (φ - γ)
    let φ : ℝ → ℝ := fun ξ ↦ (Real.exp ξ + 1)⁻¹
    IsWavefront f D g 0 φ ∧ IsClassicalTWOn f D g univ 0 φ ∧
      StrictAnti φ ∧ ∀ ξ : ℝ, deriv φ ξ < 0 := by
  intro f D g φ
  have hs := example1_isSignChangingBistableSystem hα hγ
  have hdp : ∀ ξ : ℝ, 0 < Real.exp ξ + 1 := fun ξ ↦ by linarith [Real.exp_pos ξ]
  have hφ_oo : ∀ ξ : ℝ, φ ξ ∈ Ioo (0 : ℝ) 1 := fun ξ ↦
    ⟨inv_pos.mpr (hdp ξ), inv_lt_one_iff₀.mpr (Or.inr (by linarith [Real.exp_pos ξ]))⟩
  have hφ_d : ∀ ξ : ℝ, HasDerivAt φ (-(φ ξ * (1 - φ ξ))) ξ := fun ξ ↦ by
    refine (((Real.hasDerivAt_exp ξ).add_const 1).inv (hdp ξ).ne').congr_deriv ?_
    have hne : Real.exp ξ + 1 ≠ 0 := (hdp ξ).ne'; dsimp [φ]; field_simp [hne]; ring
  have hdw : ∀ u ∈ Ioo (0 : ℝ) 1,
      derivWithin f (Icc 0 1) u = -3 * u ^ 2 + (2 * α + 1) * u + (γ - α) := fun u hu ↦ by
    have hd : HasDerivAt f (-3 * u ^ 2 + (2 * α + 1) * u + (γ - α)) u :=
      ((((hasDerivAt_id' u).pow 3).neg.add
        (((hasDerivAt_id' u).pow 2).const_mul ((2 * α + 1) / 2))).add
        ((hasDerivAt_id' u).const_mul (γ - α))).congr_deriv (by ring)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2), hd.deriv]
  have hφc : Continuous φ := (Real.continuous_exp.add continuous_const).inv₀ fun ξ ↦ (hdp ξ).ne'
  have hclass := isClassicalTWOn_of_flux_hasDerivAt (c := 0) hs.convection
    hs.diffusivity.continuousOn hs.reaction.continuousOn isOpen_univ (fun ξ _ ↦ hφ_oo ξ)
    (fun ξ _ ↦ hφ_d ξ) (hφc.mul (continuous_const.sub hφc)).neg.continuousOn fun ξ _ ↦ by
      have hD_d : HasDerivAt (fun t ↦ D (φ t)) (φ ξ * (1 - φ ξ)) ξ := by
        simpa using (hφ_d ξ).const_sub α
      have hp_d : HasDerivAt (fun t ↦ -(φ t * (1 - φ t)))
          (-(1 - 2 * φ ξ) * -(φ ξ * (1 - φ ξ))) ξ :=
        (((hφ_d ξ).mul ((hφ_d ξ).const_sub 1)).neg).congr_deriv (by ring)
      refine (hD_d.mul hp_d).congr_deriv ?_
      rw [hdw (φ ξ) (hφ_oo ξ)]; dsimp [D, g]; ring
  have hstrict : StrictAnti φ := strictAnti_of_deriv_neg fun ξ ↦ by
    rw [(hφ_d ξ).deriv]; have h := hφ_oo ξ; nlinarith [h.1, h.2]
  have hbot : Tendsto φ atBot (𝓝 1) := by
    simpa using (Real.tendsto_exp_atBot.add_const (1 : ℝ)).inv₀ (by norm_num)
  refine ⟨⟨hclass.1, hstrict.antitone, hbot,
    (Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop⟩, hclass, hstrict,
    fun ξ ↦ by rw [(hφ_d ξ).deriv]; have h := hφ_oo ξ; nlinarith [h.1, h.2]⟩

/-- `0` is an admissible wavefront speed in Example `\ref{example1}` (`L386–399`). -/
theorem example1_zero_mem_admissibleSpeedSet {α γ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    (0 : ℝ) ∈ admissibleSpeedSet
      (fun φ ↦ -φ ^ 3 + ((2 * α + 1) / 2) * φ ^ 2 + (γ - α) * φ)
      (fun φ ↦ α - φ) (fun φ ↦ φ * (1 - φ) * (φ - γ)) :=
  mem_admissibleSpeedSet.mpr ⟨_, (example1_isWavefront hα hγ).1⟩

end Example1

/-! ### 3. Section 6 Single-Speed Degeneracy (``, `α = γ = 1/2`) -/

section Example2Half

/-- Diffusivity `D` for Example `\ref{ex:Jeqzero}` part 1 (`α = γ = 1/2`, `L1727–1730`). -/
def ex2HalfD (φ : ℝ) : ℝ :=
  if φ ≤ 1 / 2 then (1 / 2 - φ) * φ else -((1 / 2 - (φ - 1 / 2)) * (φ - 1 / 2))

/-- Reaction `g` for Example `\ref{ex:Jeqzero}` part 1 (`α = γ = 1/2`, `L1727–1730`). -/
def ex2Halfg (φ : ℝ) : ℝ :=
  if φ ≤ 1 / 2 then -(φ ^ 2 * (1 / 2 - φ) ^ 2) else (φ - 1 / 2) ^ 2 * (1 - φ) ^ 2

/-- Convection derivative `h` for Example `\ref{ex:Jeqzero}` part 1 (`L1740–1743`). -/
def ex2Halfh (τ σ φ : ℝ) : ℝ :=
  let h0 : ℝ → ℝ := fun x ↦ x ^ τ * (1 / 2 - x) ^ σ *
    ((1 + σ) * x + x ^ (2 - 2 * τ) * (1 / 2 - x) ^ (2 - 2 * σ) - (1 + τ) * (1 / 2 - x))
  if φ ≤ 1 / 2 then h0 φ else -h0 (φ - 1 / 2)

/-- Convection flux `f(φ) = ∫₀^φ h` for Example `\ref{ex:Jeqzero}` part 1. -/
def ex2Halff (τ σ φ : ℝ) : ℝ := ∫ s in (0 : ℝ)..φ, ex2Halfh τ σ s

/-- Reduced flux profile `z` for Example `\ref{ex:Jeqzero}` part 1 (`L1749`). -/
def ex2Halfz (τ σ φ : ℝ) : ℝ :=
  if φ ≤ 1 / 2 then -(φ ^ (1 + τ) * (1 / 2 - φ) ^ (1 + σ))
  else (1 - φ) ^ (1 + σ) * (φ - 1 / 2) ^ (1 + τ)

private lemma ex2Halfh_eqOn_left {τ σ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    EqOn (ex2Halfh τ σ) (fun x ↦ (1 + σ) * x ^ (1 + τ) * (1 / 2 - x) ^ σ +
      x ^ (2 - τ) * (1 / 2 - x) ^ (2 - σ) - (1 + τ) * x ^ τ * (1 / 2 - x) ^ (1 + σ))
      (Icc 0 (1 / 2)) := by
  intro x hx; simp only [ex2Halfh, hx.2, ↓reduceIte]
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [hτ.1.ne', (by linarith [hτ.1] : 1 + τ ≠ 0), (by linarith [hτ.2] : 2 - τ ≠ 0)]
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · simp [hσ.1.ne', (by linarith [hσ.1] : 1 + σ ≠ 0), (by linarith [hσ.2] : 2 - σ ≠ 0)]
    · have h1 : 0 < 1 / 2 - x := sub_pos.mpr hx1
      rw [Real.rpow_add hx0, Real.rpow_one, Real.rpow_add h1, Real.rpow_one,
        show x ^ (2 - τ) = x ^ τ * x ^ (2 - 2 * τ) by rw [← Real.rpow_add hx0]; congr 1; ring,
        show (1 / 2 - x) ^ (2 - σ) = (1 / 2 - x) ^ σ * (1 / 2 - x) ^ (2 - 2 * σ) by
          rw [← Real.rpow_add h1]; congr 1; ring]
      ring

private lemma ex2Halfh_continuousOn {τ σ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) : ContinuousOn (ex2Halfh τ σ) (Icc 0 1) := by
  let p : ℝ → ℝ := fun x ↦ (1 + σ) * x ^ (1 + τ) * (1 / 2 - x) ^ σ +
    x ^ (2 - τ) * (1 / 2 - x) ^ (2 - σ) - (1 + τ) * x ^ τ * (1 / 2 - x) ^ (1 + σ)
  have hsub : Continuous fun x : ℝ ↦ 1 / 2 - x := continuous_const.sub continuous_id
  have hp : Continuous p :=
    (((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith [hτ.1]))).mul
      (hsub.rpow_const fun _ ↦ Or.inr hσ.1.le)).add
      ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith [hτ.2])).mul
        (hsub.rpow_const fun _ ↦ Or.inr (by linarith [hσ.2])))).sub
      ((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hτ.1.le)).mul
        (hsub.rpow_const fun _ ↦ Or.inr (by linarith [hσ.1])))
  have hR : EqOn (ex2Halfh τ σ) (fun φ ↦ -p (φ - 1 / 2)) (Icc (1 / 2) 1) := fun φ hφ ↦ by
    rcases eq_or_lt_of_le hφ.1 with rfl | hgt
    · have hp0 : p 0 = 0 := by
        dsimp [p]; simp [hτ.1.ne', (by linarith [hτ.1] : 1 + τ ≠ 0),
          (by linarith [hτ.2] : 2 - τ ≠ 0)]
      dsimp; simp [ex2Halfh, hσ.1.ne', hp0]
    · have h0 := ex2Halfh_eqOn_left hτ hσ
        (⟨by linarith [hgt], by linarith [hφ.2]⟩ : φ - 1 / 2 ∈ Icc 0 (1 / 2))
      simp only [ex2Halfh, show φ - 1 / 2 ≤ 1 / 2 by linarith [hφ.2], ↓reduceIte] at h0
      simp only [ex2Halfh, not_le.mpr hgt, ↓reduceIte]; dsimp [p] at h0 ⊢; linarith
  exact continuousOn_Icc_two (by norm_num) (by norm_num)
    (hp.continuousOn.congr (ex2Halfh_eqOn_left hτ hσ))
    ((hp.comp (continuous_id.sub continuous_const)).neg.continuousOn.congr hR)

private lemma ex2HalfD_contDiff : ContDiff ℝ 1 ex2HalfD := by
  rw [contDiff_one_iff_deriv]
  have hd : ∀ φ, HasDerivAt ex2HalfD (if φ ≤ 1 / 2 then 1 / 2 - 2 * φ else 2 * φ - 3 / 2) φ :=
    hasDerivAt_if_le
      (fun x ↦ (((hasDerivAt_id' x).const_sub (1 / 2 : ℝ)).mul
        (hasDerivAt_id' x)).congr_deriv (by ring))
      (fun x ↦ ((((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).const_sub (1 / 2 : ℝ)).mul
        ((hasDerivAt_id' x).sub_const (1 / 2 : ℝ))).neg.congr_deriv (by ring))
      (by norm_num) (by norm_num)
  refine ⟨fun φ ↦ (hd φ).differentiableAt, ?_⟩
  rw [show deriv ex2HalfD = fun φ ↦ if φ ≤ 1 / 2 then 1 / 2 - 2 * φ else 2 * φ - 3 / 2 from
    funext fun φ ↦ (hd φ).deriv]
  exact Continuous.if_le (continuous_const.sub (continuous_const.mul continuous_id))
    ((continuous_const.mul continuous_id).sub continuous_const) continuous_id continuous_const
    fun _ hx ↦ by linarith

private lemma ex2Halfg_continuous : Continuous ex2Halfg :=
  Continuous.if_le ((continuous_id.pow 2).mul ((continuous_const.sub continuous_id).pow 2)).neg
    (((continuous_id.sub continuous_const).pow 2).mul ((continuous_const.sub continuous_id).pow 2))
    continuous_id continuous_const fun _ hx ↦ by subst hx; norm_num

private lemma ex2Half_symm {τ σ : ℝ} {φ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    ex2HalfD (1 - φ) = -ex2HalfD φ ∧ ex2Halfg (1 - φ) = -ex2Halfg φ ∧
      (φ ∈ Ico (0 : ℝ) (1 / 2) → ex2Halfh τ σ (φ + 1 / 2) = -ex2Halfh τ σ φ) := by
  refine ⟨by dsimp [ex2HalfD]; split_ifs <;> nlinarith, ?_, fun hφ ↦ ?_⟩
  · rcases lt_trichotomy φ (1 / 2) with h | rfl | h
    · simp only [ex2Halfg, h.le, ↓reduceIte, not_le.mpr (by linarith : 1 / 2 < 1 - φ)]; ring
    · norm_num [ex2Halfg]
    · simp only [ex2Halfg, not_le.mpr h, ↓reduceIte, show 1 - φ ≤ 1 / 2 by linarith]; ring
  · rcases eq_or_lt_of_le hφ.1 with rfl | hpos
    · simp [ex2Halfh, hτ.1.ne', hσ.1.ne']
    · simp only [ex2Halfh, not_le.mpr (by linarith : 1 / 2 < φ + 1 / 2), ↓reduceIte,
        add_sub_cancel_right, hφ.2.le]

/-- Standing assumptions `(f)`, `(D)`, `(g)` hold for Example `\ref{ex:Jeqzero}` part 1
(`α = γ = 1/2`, `L1726–1743`) for all `τ, σ ∈ (0, 1)`. -/
theorem ex2Half_isSignChangingBistableSystem {τ σ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    IsSignChangingBistableSystem (ex2Halff τ σ) ex2HalfD ex2Halfg (1 / 2) (1 / 2) :=
  isSignChangingBistableSystem_iff.mpr
    ⟨(isConvectionFlux_of_integral (ex2Halfh_continuousOn hτ hσ)).1,
    isSignChangingDiffusivity_iff.mpr ⟨by norm_num, ex2HalfD_contDiff.contDiffOn,
      fun _ hρ ↦ by
        simp only [ex2HalfD, hρ.2.le, ↓reduceIte]; exact mul_pos (sub_pos.mpr hρ.2) hρ.1,
      fun _ hρ ↦ by
        simp only [ex2HalfD, not_le.mpr hρ.1, ↓reduceIte]
        linarith [mul_pos (sub_pos.mpr hρ.2) (sub_pos.mpr hρ.1)]⟩,
    isBistableReaction_iff.mpr ⟨by norm_num, ex2Halfg_continuous.continuousOn,
      fun _ hρ ↦ by
        simp only [ex2Halfg, hρ.2.le, ↓reduceIte]
        exact neg_lt_zero.mpr (mul_pos (pow_pos hρ.1 2) (pow_pos (sub_pos.mpr hρ.2) 2)),
      fun _ hρ ↦ by
        simp only [ex2Halfg, not_le.mpr hρ.1, ↓reduceIte]
        exact mul_pos (pow_pos (sub_pos.mpr hρ.1) 2) (pow_pos (sub_pos.mpr hρ.2) 2),
      by norm_num [ex2Halfg], by norm_num [ex2Halfg], by norm_num [ex2Halfg]⟩⟩

private lemma ex2Halfz_continuous {τ σ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) : Continuous (ex2Halfz τ σ) :=
  Continuous.if_le
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith [hτ.1] : 0 ≤ 1 + τ)).mul
      ((continuous_const.sub continuous_id).rpow_const
        fun _ ↦ Or.inr (by linarith [hσ.1] : 0 ≤ 1 + σ))).neg
    (((continuous_const.sub continuous_id).rpow_const
        fun _ ↦ Or.inr (by linarith [hσ.1] : 0 ≤ 1 + σ)).mul
      ((continuous_id.sub continuous_const).rpow_const
        fun _ ↦ Or.inr (by linarith [hτ.1] : 0 ≤ 1 + τ)))
    continuous_id continuous_const fun _ hx ↦ by
      subst hx; simp [(by linarith [hσ.1] : 1 + σ ≠ 0), (by linarith [hτ.1] : 1 + τ ≠ 0)]

private lemma ex2Halfz_hasDerivAt_left {τ σ φ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (hφ : φ ∈ Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt (ex2Halfz τ σ) (ex2Halfh τ σ φ - ex2HalfD φ * ex2Halfg φ / ex2Halfz τ σ φ) φ := by
  have h1 : 0 < 1 / 2 - φ := sub_pos.mpr hφ.2
  have hev : ex2Halfz τ σ =ᶠ[𝓝 φ] fun x ↦ -(x ^ (1 + τ) * (1 / 2 - x) ^ (1 + σ)) :=
    eventually_of_mem (Iio_mem_nhds hφ.2) fun x hx ↦ by simp only [ex2Halfz, hx.le, ↓reduceIte]
  have hd1 := (Real.hasDerivAt_rpow_const (x := φ) (p := 1 + τ) (Or.inl hφ.1.ne')).comp φ
    (hasDerivAt_id' φ)
  have hd2 := (Real.hasDerivAt_rpow_const (x := 1 / 2 - φ) (p := 1 + σ) (Or.inl h1.ne')).comp φ
    ((hasDerivAt_id' φ).const_sub (1 / 2 : ℝ))
  have hdiv : ex2HalfD φ * ex2Halfg φ / ex2Halfz τ σ φ = φ ^ (2 - τ) * (1 / 2 - φ) ^ (2 - σ) := by
    simp only [ex2HalfD, ex2Halfg, ex2Halfz, hφ.2.le, ↓reduceIte]
    rw [show φ ^ (2 - τ) = φ ^ (3 : ℕ) / φ ^ (1 + τ) by
        rw [← Real.rpow_natCast, ← Real.rpow_sub hφ.1]; congr 1; ring,
      show (1 / 2 - φ) ^ (2 - σ) = (1 / 2 - φ) ^ (3 : ℕ) / (1 / 2 - φ) ^ (1 + σ) by
        rw [← Real.rpow_natCast, ← Real.rpow_sub h1]; congr 1; ring]
    field_simp [(Real.rpow_pos_of_pos hφ.1 _).ne', (Real.rpow_pos_of_pos h1 _).ne']
  refine ((hd1.mul hd2).neg.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hdiv, ex2Halfh_eqOn_left hτ hσ (Ioo_subset_Icc_self hφ)]
  simp only [Function.comp_apply, show 1 + τ - 1 = τ by ring, show 1 + σ - 1 = σ by ring,
    Real.rpow_add hφ.1, Real.rpow_add h1, Real.rpow_one]; ring

private lemma ex2Halfz_hasDerivAt_right {τ σ φ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (hφ : φ ∈ Ioo (1 / 2 : ℝ) 1) :
    HasDerivAt (ex2Halfz τ σ) (ex2Halfh τ σ φ - ex2HalfD φ * ex2Halfg φ / ex2Halfz τ σ φ) φ := by
  have hu : φ - 1 / 2 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hev : ex2Halfz τ σ =ᶠ[𝓝 φ] fun x ↦ -ex2Halfz τ σ (x - 1 / 2) :=
    eventually_of_mem (Ioo_mem_nhds hφ.1 hφ.2) fun x hx ↦ by
      simp only [ex2Halfz, not_le.mpr hx.1, ↓reduceIte, show x - 1 / 2 ≤ 1 / 2 by linarith [hx.2]]
      rw [show 1 / 2 - (x - 1 / 2) = 1 - x by ring]; ring
  refine (((ex2Halfz_hasDerivAt_left hτ hσ hu).comp φ
    ((hasDerivAt_id' φ).sub_const (1 / 2 : ℝ))).neg.congr_of_eventuallyEq hev).congr_deriv ?_
  have hh := (ex2Half_symm hτ hσ (φ := φ - 1 / 2)).2.2 ⟨hu.1.le, hu.2⟩
  rw [sub_add_cancel] at hh
  have hD : ex2HalfD φ = -ex2HalfD (φ - 1 / 2) := by
    simp only [ex2HalfD, not_le.mpr hφ.1, ↓reduceIte, hu.2.le]
  have hg : ex2Halfg φ = -ex2Halfg (φ - 1 / 2) := by
    simp only [ex2Halfg, not_le.mpr hφ.1, ↓reduceIte, hu.2.le]
    rw [show 1 / 2 - (φ - 1 / 2) = 1 - φ by ring]; ring
  have hz : ex2Halfz τ σ φ = -ex2Halfz τ σ (φ - 1 / 2) := by
    simp only [ex2Halfz, not_le.mpr hφ.1, ↓reduceIte, hu.2.le]
    rw [show 1 / 2 - (φ - 1 / 2) = 1 - φ by ring]; ring
  rw [hh, hD, hg, hz]; ring

/-- The explicit function `ex2Halfz τ σ` solves the singular first-order problem `(3.6)` at speed
`c = 0` in Example `\ref{ex:Jeqzero}` part 1 (`α = γ = 1/2`, `L1749–1751`). -/
theorem ex2Half_isFirstOrderRedSol {τ σ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    IsFirstOrderRedSol (ex2Halff τ σ) ex2HalfD ex2Halfg (1 / 2) 0 (ex2Halfz τ σ) := by
  have hdw := (isConvectionFlux_of_integral (ex2Halfh_continuousOn hτ hσ)).2
  refine isFirstOrderRedSol_iff.mpr ⟨(ex2Halfz_continuous hτ hσ).continuousOn,
    (fun φ hφ ↦ by
      simp only [ex2Halfz, hφ.2.le, ↓reduceIte]
      exact neg_lt_zero.mpr (mul_pos (Real.rpow_pos_of_pos hφ.1 _)
        (Real.rpow_pos_of_pos (sub_pos.mpr hφ.2) _))),
    (fun φ hφ ↦ by
      simp only [ex2Halfz, not_le.mpr hφ.1, ↓reduceIte]
      exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hφ.2) _)
        (Real.rpow_pos_of_pos (sub_pos.mpr hφ.1) _)),
    by simp [ex2Halfz, (by linarith [hτ.1] : 1 + τ ≠ 0)],
    by simp [ex2Halfz, (by linarith [hσ.1] : 1 + σ ≠ 0)],
    by simp only [ex2Halfz, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, sub_self,
      Real.zero_rpow (by linarith [hσ.1] : 1 + σ ≠ 0), zero_mul],
    fun φ ⟨hφ, hne⟩ ↦ ?_⟩
  rw [show ex2Halff τ σ = fun u ↦ ∫ s in (0 : ℝ)..u, ex2Halfh τ σ s from rfl,
    hdw φ (Ioo_subset_Icc_self hφ), sub_zero]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ex2Halfz_hasDerivAt_left hτ hσ ⟨hφ.1, hlt⟩
  · exact ex2Halfz_hasDerivAt_right hτ hσ ⟨hgt, hφ.2⟩

/-- In Example `\ref{ex:Jeqzero}` part 1 (`α = γ = 1/2`, `L1745–1752`), both critical speed
thresholds vanish: `c_{3.2}^* = 0 = -c_{1.1}^*`. -/
theorem ex2Half_thresholds_eq_zero {τ σ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    let q : ℝ → ℝ := fun φ ↦ ex2HalfD φ * ex2Halfg φ
    let h : ℝ → ℝ := ex2Halfh τ σ
    ODE.shootingThreshold (negReflFun q) (reflFun h) 0 (1 / 2) = 0 ∧
      -ODE.shootingThreshold (negReflFun q) (negReflFun h) (1 / 2) 1 = 0 := by
  intro q h
  have hs := ex2Half_isSignChangingBistableSystem hτ hσ
  have hsol := ex2Half_isFirstOrderRedSol hτ hσ
  have hh := ex2Halfh_continuousOn hτ hσ
  have hdw := (isConvectionFlux_of_integral hh).2
  have hh1 : h 1 = 0 := by
    simp only [h, ex2Halfh, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
      show (1 / 2 : ℝ) - (1 - 1 / 2) = 0 by norm_num, Real.zero_rpow hσ.1.ne',
      mul_zero, zero_mul, neg_zero]
  have hc32 : ODE.shootingThreshold (negReflFun q) (reflFun h) 0 (1 / 2) = 0 := by
    have h0 := shootingThreshold_right_eq_zero_of_sol hs le_rfl hh hh1
      (hsol.1.mono (Icc_subset_Icc_left (by norm_num))) hsol.2.2.1 hsol.2.2.2.2.2.1 fun φ hφ ↦ by
        have hode := hsol.2.2.2.2.2.2 φ ⟨⟨by linarith [hφ.1], hφ.2⟩, hφ.1.ne'⟩
        rwa [show ex2Halff τ σ = fun u ↦ ∫ s in (0 : ℝ)..u, ex2Halfh τ σ s from rfl,
          hdw φ ⟨by linarith [hφ.1], hφ.2.le⟩] at hode
    rwa [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at h0
  have hsubL : Icc (1 - (1 / 2 + 1 / 2 : ℝ)) (1 - (0 + 1 / 2 : ℝ)) ⊆ Icc 0 1 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hsubR : Icc (1 - (1 / 2 : ℝ)) (1 - (0 : ℝ)) ⊆ Icc 0 1 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hq : ContinuousOn q (Icc 0 1) := hs.diffusivity.continuousOn.mul hs.reaction.continuousOn
  have hsh := shootingThreshold_eq_of_shift (d := 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (negReflFun_continuousOn (hh.mono hsubL)) (reflFun_continuousOn (hh.mono hsubR))
    (negReflFun_continuousOn (hq.mono hsubL)) (negReflFun_continuousOn (hq.mono hsubR))
    (fun ψ hψ ↦ negReflFun_q_pos_left hs le_rfl ψ ⟨by linarith [hψ.1], by linarith [hψ.2]⟩)
    (fun ψ hψ ↦ negReflFun_q_pos_right hs le_rfl ψ ⟨hψ.1, by linarith [hψ.2]⟩)
    (fun ψ hψ ↦ by
      simp only [negReflFun_apply, q]
      have h2 := ex2Half_symm hτ hσ (φ := ψ)
      have h3 : ex2HalfD (1 / 2 - ψ) = ex2HalfD ψ := by
        simp only [ex2HalfD, hψ.2.le, show 1 / 2 - ψ ≤ 1 / 2 by linarith [hψ.1], ↓reduceIte]; ring
      have h4 : ex2Halfg (1 / 2 - ψ) = ex2Halfg ψ := by
        simp only [ex2Halfg, hψ.2.le, show 1 / 2 - ψ ≤ 1 / 2 by linarith [hψ.1], ↓reduceIte]; ring
      rw [show 1 - (ψ + 1 / 2) = 1 / 2 - ψ by ring, h3, h4, h2.1, h2.2.1]; ring)
    (fun ψ hψ ↦ by
      simp only [negReflFun_apply, reflFun_apply]
      have h2 := (ex2Half_symm hτ hσ (φ := 1 / 2 - ψ)).2.2 ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
      rw [show 1 / 2 - ψ + 1 / 2 = 1 - ψ by ring] at h2
      rw [show 1 - (ψ + 1 / 2) = 1 / 2 - ψ by ring, h2])
  rw [show (0 : ℝ) + 1 / 2 = 1 / 2 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hsh
  exact ⟨hc32, by rw [hsh, hc32]; simp⟩

private lemma ex2Half_z_div_D {τ σ u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) :
    ex2Halfz τ σ u / ex2HalfD u = -(u ^ τ * (1 / 2 - u) ^ σ) ∧
      ex2Halfz τ σ (u + 1 / 2) / ex2HalfD (u + 1 / 2) = -(u ^ τ * (1 / 2 - u) ^ σ) := by
  have h1 : 0 < 1 / 2 - u := sub_pos.mpr hu.2
  have hp1 : u ^ (1 + τ) = u * u ^ τ := by rw [Real.rpow_add hu.1, Real.rpow_one]
  have hp2 : (1 / 2 - u) ^ (1 + σ) = (1 / 2 - u) * (1 / 2 - u) ^ σ := by
    rw [Real.rpow_add h1, Real.rpow_one]
  have h2u : 1 - 2 * u ≠ 0 := by linarith
  have h2u' : 1 - u * 2 ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · simp only [ex2Halfz, ex2HalfD, hu.2.le, ↓reduceIte]; rw [hp1, hp2]
    field_simp [hu.1.ne', h1.ne', h2u, h2u']
  · simp only [ex2Halfz, ex2HalfD, not_le.mpr (by linarith [hu.1] : 1 / 2 < u + 1 / 2),
      ↓reduceIte, show 1 - (u + 1 / 2) = 1 / 2 - u by ring, add_sub_cancel_right]
    rw [hp1, hp2]; field_simp [hu.1.ne', h1.ne', h2u, h2u']

/-- Explicit wavefront construction at `c = 0` for Example `\ref{ex:Jeqzero}` part 1
(`α = γ = 1/2`, `L1753–1771`). -/
theorem ex2Half_exists_wavefront {τ σ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    ∃ φ : ℝ → ℝ, IsWavefront (ex2Halff τ σ) ex2HalfD ex2Halfg 0 φ ∧
      ∃ ξ_star : ℝ, φ ξ_star = 1 / 2 := by
  have hs := ex2Half_isSignChangingBistableSystem hτ hσ
  have hsol := ex2Half_isFirstOrderRedSol hτ hσ
  let ker : ℝ → ℝ := fun s ↦ -((s ^ τ * (1 / 2 - s) ^ σ)⁻¹)
  have hker_int : IntervalIntegrable ker volume 0 (1 / 2) :=
    (intervalIntegrable_congr_Ioc (by norm_num) (intervalIntegrable_left_rpow_mul
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by linarith [hτ.2] : -1 < -τ)
      (((continuousOn_const (c := (1 / 2 : ℝ))).sub continuousOn_id).rpow_const
        fun s (hs : s ∈ Icc (0 : ℝ) (1 / 4)) ↦
          Or.inl (show (1 / 2 : ℝ) - s ≠ 0 by linarith [hs.2])).neg) fun s hs ↦ by
        dsimp [ker]
        rw [sub_zero, Real.rpow_neg hs.1.le, Real.rpow_neg (by linarith [hs.2] : 0 ≤ 1 / 2 - s),
          mul_inv]; ring).trans
      (intervalIntegrable_congr_Ioc (by norm_num) (intervalIntegrable_right_rpow_mul
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) (by linarith [hσ.2] : -1 < -σ)
        (continuousOn_id.rpow_const fun s (hs : s ∈ Icc (1 / 4 : ℝ) (1 / 2)) ↦
          Or.inl (show s ≠ 0 by linarith [hs.1])).neg) fun s hs ↦ by
          dsimp [ker]
          rw [Real.rpow_neg (by linarith [hs.1] : 0 ≤ s),
            Real.rpow_neg (by linarith [hs.2] : 0 ≤ 1 / 2 - s), mul_inv]; ring)
  have hker_c : ContinuousOn ker (Ioo 0 (1 / 2)) :=
    ((continuousOn_id.rpow_const fun s (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) ↦
        Or.inl (show s ≠ 0 from hs.1.ne')).mul
      (((continuousOn_const (c := (1 / 2 : ℝ))).sub continuousOn_id).rpow_const
        fun s (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) ↦
          Or.inl (show (1 / 2 : ℝ) - s ≠ 0 from (sub_pos.mpr hs.2).ne'))).inv₀
      (fun _ hs ↦ mul_ne_zero (Real.rpow_pos_of_pos hs.1 _).ne'
        (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).ne') |>.neg
  have hker_n : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), ker u < 0 := fun _ hu ↦
    neg_neg_of_pos (inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos hu.1 _)
      (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)))
  obtain ⟨φL, hGba, hφL_c, hφL_anti, _, hφL_bnd, hφL_le, hφL_ge, hφL_d⟩ :=
    integral_inverse_on_Icc (by norm_num : (0 : ℝ) < 1 / 2)
      (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Ioo 0 (1 / 2)) hker_int hker_c hker_n
  let ξ_star : ℝ := ∫ s in (1 / 4 : ℝ)..(1 / 2), ker s
  let ξ₀ : ℝ := ∫ s in (1 / 4 : ℝ)..0, ker s
  let ξ₁ : ℝ := 2 * ξ_star - ξ₀
  have hξ_ord : ξ₁ < ξ_star ∧ ξ_star < ξ₀ := ⟨by dsimp [ξ₁]; linarith, hGba⟩
  let φ : ℝ → ℝ := fun ξ ↦ if ξ ≤ ξ_star then φL (ξ + (ξ₀ - ξ_star)) + 1 / 2 else φL ξ
  have hφ_mem : ∀ ξ, φ ξ ∈ Icc (0 : ℝ) 1 := fun ξ ↦ by
    dsimp [φ]; split_ifs
    · have hb := hφL_bnd (ξ + (ξ₀ - ξ_star)); exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · have hb := hφL_bnd ξ; exact ⟨hb.1, hb.2.trans (by norm_num)⟩
  have hφ_cont : Continuous φ :=
    Continuous.if_le ((hφL_c.comp (continuous_id.add continuous_const)).add continuous_const)
      hφL_c continuous_id continuous_const fun _ hx ↦ by
        subst hx; rw [show ξ_star + (ξ₀ - ξ_star) = ξ₀ by ring,
          hφL_ge ξ₀ le_rfl, hφL_le ξ_star le_rfl]; norm_num
  have hφ_anti : Antitone φ := fun x y hxy ↦ by
    dsimp [φ]; split_ifs with hx hy hy
    · linarith [hφL_anti (by linarith : x + (ξ₀ - ξ_star) ≤ y + (ξ₀ - ξ_star))]
    · linarith
    · linarith [(hφL_bnd (x + (ξ₀ - ξ_star))).1, (hφL_bnd y).2]
    · exact hφL_anti hxy
  have hφ_1 : ∀ ξ ≤ ξ₁, φ ξ = 1 := fun ξ hξ ↦ by
    simp only [φ, hξ.trans hξ_ord.1.le, ↓reduceIte]
    rw [hφL_le _ (by dsimp [ξ₁] at hξ; linarith)]; norm_num
  have hφ_0 : ∀ ξ ≥ ξ₀, φ ξ = 0 := fun ξ hξ ↦ by
    simp [φ, not_le.mpr (hξ_ord.2.trans_le hξ), hφL_ge ξ hξ]
  have hz_ode : ∀ u ∈ Ioo (0 : ℝ) 1, ex2HalfD u ≠ 0 → HasDerivAt (ex2Halfz τ σ)
      (derivWithin (ex2Halff τ σ) (Icc 0 1) u - 0 - ex2HalfD u * ex2Halfg u / ex2Halfz τ σ u) u :=
    fun u hu hDu ↦ hsol.2.2.2.2.2.2 u ⟨hu, fun heq ↦ hDu (by subst heq; simp [ex2HalfD])⟩
  have hφd_M : ∀ ξ ∈ Ioo ξ_star ξ₀, HasDerivAt φ (ex2Halfz τ σ (φ ξ) / ex2HalfD (φ ξ)) ξ :=
    fun ξ hξ ↦ by
      obtain ⟨hm, _, hd⟩ := hφL_d ξ hξ
      refine (hd.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hξ.1)
        fun t ht ↦ by simp [φ, not_le.mpr ht])).congr_deriv ?_
      simp only [φ, not_le.mpr hξ.1, ↓reduceIte]; dsimp [ker]
      rw [(ex2Half_z_div_D hm).1, one_div, inv_neg, inv_inv]
  have hφd_L : ∀ ξ ∈ Ioo ξ₁ ξ_star, HasDerivAt φ (ex2Halfz τ σ (φ ξ) / ex2HalfD (φ ξ)) ξ :=
    fun ξ hξ ↦ by
      obtain ⟨hm, _, hd⟩ := hφL_d (ξ + (ξ₀ - ξ_star))
        ⟨by dsimp [ξ₁] at hξ; linarith [hξ.1], by linarith [hξ.2]⟩
      refine (((hd.comp ξ ((hasDerivAt_id ξ).add_const (ξ₀ - ξ_star))).add_const
        (1 / 2)).congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hξ.2)
          fun t ht ↦ by simp [φ, ht.le])).congr_deriv ?_
      simp only [φ, hξ.2.le, ↓reduceIte, mul_one]; dsimp [ker]
      rw [(ex2Half_z_div_D hm).2, one_div, inv_neg, inv_inv]
  have hD_M : ∀ ξ ∈ Ioo ξ_star ξ₀, ex2HalfD (φ ξ) ≠ 0 := fun ξ hξ ↦ by
    simp only [φ, not_le.mpr hξ.1]; exact (hs.diffusivity.pos_left (hφL_d ξ hξ).1).ne'
  have hD_L : ∀ ξ ∈ Ioo ξ₁ ξ_star, ex2HalfD (φ ξ) ≠ 0 := fun ξ hξ ↦ by
    have h1 := (hφL_d (ξ + (ξ₀ - ξ_star))
      ⟨by dsimp [ξ₁] at hξ; linarith [hξ.1], by linarith [hξ.2]⟩).1
    simp only [φ, hξ.2.le, ↓reduceIte]
    exact (hs.diffusivity.neg_right ⟨by linarith [h1.1], by linarith [h1.2]⟩).ne
  have hc1 := isTravelingWave_const_on_Iio (f := ex2Halff τ σ) (D := ex2HalfD)
    (right_mem_Icc.mpr zero_le_one) hs.reaction.map_one hφ_1
  have hc0 := isTravelingWave_const_on_Ioi (f := ex2Halff τ σ) (D := ex2HalfD)
    (left_mem_Icc.mpr zero_le_one) hs.reaction.map_zero hφ_0
  have hbr_M := isClassicalTWOn_of_z_branch hs.convection hs.diffusivity.continuousOn
    hs.reaction.continuousOn hsol.1 isOpen_Ioo
    (fun ξ hξ ↦ by
      have h1 := (hφL_d ξ hξ).1; simp only [φ, not_le.mpr hξ.1]
      exact ⟨h1.1, h1.2.trans (by norm_num)⟩)
    hD_M (fun ξ hξ ↦ by simp only [φ, not_le.mpr hξ.1]; exact (hsol.2.1 _ (hφL_d ξ hξ).1).ne)
    hφd_M hz_ode
  have hbr_L := isClassicalTWOn_of_z_branch hs.convection hs.diffusivity.continuousOn
    hs.reaction.continuousOn hsol.1 isOpen_Ioo
    (fun ξ hξ ↦ by
      have h1 := (hφL_d (ξ + (ξ₀ - ξ_star))
        ⟨by dsimp [ξ₁] at hξ; linarith [hξ.1], by linarith [hξ.2]⟩).1
      simp only [φ, hξ.2.le, ↓reduceIte]; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    hD_L (fun ξ hξ ↦ by
      have h1 := (hφL_d (ξ + (ξ₀ - ξ_star))
        ⟨by dsimp [ξ₁] at hξ; linarith [hξ.1], by linarith [hξ.2]⟩).1
      simp only [φ, hξ.2.le, ↓reduceIte]
      exact (hsol.2.2.1 _ ⟨by linarith [h1.1], by linarith [h1.2]⟩).ne') hφd_L hz_ode
  have hgtw := isGlobalTW_four_pieces hs.convection.continuousOn hs.diffusivity.continuousOn
    hs.reaction.continuousOn hξ_ord.1 hξ_ord.2 hφ_cont hφ_mem hc1.1 hbr_L.1 hbr_M.1 hc0.1
    ((ex2Halfz_continuous hτ hσ).comp hφ_cont)
    (fun ξ hξ ↦ by dsimp; rw [hc1.2 ξ hξ, hφ_1 ξ hξ.le, hsol.2.2.2.2.2.1])
    (fun ξ hξ ↦ by dsimp; rw [(hφd_L ξ hξ).deriv, mul_div_cancel₀ _ (hD_L ξ hξ)])
    (fun ξ hξ ↦ by dsimp; rw [(hφd_M ξ hξ).deriv, mul_div_cancel₀ _ (hD_M ξ hξ)])
    (fun ξ hξ ↦ by dsimp; rw [hc0.2 ξ hξ, hφ_0 ξ hξ.le, hsol.2.2.2.1])
  exact ⟨φ, ⟨hgtw, hφ_anti,
    tendsto_const_nhds.congr' (eventually_le_atBot ξ₁ |>.mono fun ξ hξ ↦ (hφ_1 ξ hξ).symm),
    tendsto_const_nhds.congr' (eventually_ge_atTop ξ₀ |>.mono fun ξ hξ ↦ (hφ_0 ξ hξ).symm)⟩,
    ξ_star, by simp [φ, show ξ_star + (ξ₀ - ξ_star) = ξ₀ by ring, hφL_ge ξ₀ le_rfl]⟩

/-- The set of admissible wavefront speeds for Example `\ref{ex:Jeqzero}` part 1
(`α = γ = 1/2`, `L1770`) is the singleton `{0}`. -/
theorem ex2Half_admissibleSpeedSet_eq_singleton_zero {τ σ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    admissibleSpeedSet (ex2Halff τ σ) ex2HalfD ex2Halfg = {0} := by
  ext c; rw [mem_admissibleSpeedSet, mem_singleton_iff]; constructor
  · rintro ⟨φ, hwf⟩
    have hs := ex2Half_isSignChangingBistableSystem hτ hσ
    obtain ⟨z, hz, _⟩ := exists_firstOrderRedSol_of_wavefront_ge hs le_rfl hwf
    have hh := ex2Halfh_continuousOn hτ hσ
    have hthr := ex2Half_thresholds_eq_zero hτ hσ
    have h0 : ODE.shootingThreshold (negReflFun fun φ ↦ ex2HalfD φ * ex2Halfg φ)
        (negReflFun (ex2Halfh τ σ)) (1 - 1 / 2) 1 = 0 := by
      have h2 : -ODE.shootingThreshold (negReflFun fun φ ↦ ex2HalfD φ * ex2Halfg φ)
          (negReflFun (ex2Halfh τ σ)) (1 - 1 / 2) 1 = 0 := by convert hthr.2 using 3; norm_num
      rw [← neg_neg (ODE.shootingThreshold _ _ (1 - 1 / 2) 1), h2, neg_zero]
    exact speed_eq_zero_of_thresholds_zero hs le_rfl hh (isConvectionFlux_of_integral hh).2
      (hz.toPrime hs.reaction.gamma_mem le_rfl) h0 (by convert hthr.1 using 2; norm_num)
  · rintro rfl; obtain ⟨φ, hwf, _⟩ := ex2Half_exists_wavefront hτ hσ; exact ⟨φ, hwf⟩

end Example2Half

end Papers.arxiv_2107_10530

end
