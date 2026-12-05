module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Self-Similar Solutions to the Curvature Flow and its Inverse on the 2-dimensional Light
   Cone", arXiv:2109.03677, https://arxiv.org/abs/2109.03677, DOI:
   https://doi.org/10.1007/s10231-022-01240-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03677.FlowDuality

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Homothety Flows and Closed Ancient Ellipses

This module formalizes Theorems `c3t1` and `c3t1I`, classifying homothety solutions to the
curvature flow (CF) and inverse curvature flow (ICF) on $Q_+^2$, together with Corollary `closed`
showing that periodic ellipses are the unique closed homothety solutions.

## Main declarations

- `thm_c3t1`, `thm_c3t1_maximal`: classification and maximal intervals of homothety CF evolutions.
- `thm_c3t1I`, `thm_c3t1I_maximal`: classification and maximal intervals of homothety ICF
  evolutions.
- `not_periodic_of_isParabolaOn`: non-existence of closed parabolas on $Q_+^2$.
- `periodicEllipse`, `periodicEllipse_properties`: explicit closed periodic unit-speed ellipses.
- `cor_closed`: closed curves evolving by homotheties under CF or ICF are ancient ellipses.

## Source correspondence

- `Self_similar_cone2021.tex` Section 1 (`Theorem 1.2`, `Theorem 1.3`, `Corollary 1.4`,
  lines 146–188) and Section 2 (proofs, lines 264–278; the collapse time for CF is
  $t = -1/(2k)$ as stated in `Theorem 1.2`).
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2109_03677

private lemma homothety_to_selfSimilar {Xhat : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ}
    {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ} (hhe : IsHomothetyEvolution Xhat f X I J) :
    IsSelfSimilarEvolution Xhat f (fun _ ↦ 1) X I J := by
  obtain ⟨h1, h2, h3, h4⟩ := (isHomothetyEvolution_iff Xhat f X I J).mp hhe
  exact IsSelfSimilarEvolution.mk h1 h2 h3 (fun _ _ ↦ contDiffOn_const)
    (fun _ _ ↦ isPosLightConeIsometry_one) rfl fun u hu t ht ↦ by
      simpa only [o13_one_apply] using h4 u hu t ht

/-! ### 1. Homothety Classification for Curvature Flow (`Theorem c3t1`) -/

/-- **Theorem `c3t1`** (`\label{c3t1}`, lines 146–162): a homothety evolution
$\hat{X}(s, t) = f(t) X(s)$ of a spacelike curve with non-identically-zero curvature solves the CF
if and only if $k \equiv k_0 \neq 0$ is constant, $f(t) = \sqrt{2 k_0 t + 1}$, and
$\hat{k}(s, t) = k_0 / (2 k_0 t + 1)$, with ancient collapse to $0$ at $-1/(2k_0)$ when $k_0 < 0$
and $J \subseteq (-1/(2k_0), \infty)$ when $k_0 > 0$ (generalizing the arc-length-parametrized
statement). -/
theorem thm_c3t1 {Xhat : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {X : ℝ → Fin 3 → ℝ}
    {I J : Set ℝ} (hX : IsSpacelikeCurveOn X I)
    (hk_nontriv : ∃ s₀ ∈ I, curvature X s₀ ≠ 0)
    (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    (hhe : IsHomothetyEvolution Xhat f X I J) :
    IsCurvatureFlow Xhat X I J ↔
      ∃ k₀ : ℝ, k₀ ≠ 0 ∧ (∀ s ∈ I, curvature X s = k₀) ∧
        (∀ t ∈ J, 0 < 2 * k₀ * t + 1 ∧ f t = Real.sqrt (2 * k₀ * t + 1)) ∧
        (∀ s ∈ I, ∀ t ∈ J, curvature (fun u ↦ Xhat u t) s = k₀ / (2 * k₀ * t + 1)) ∧
        (k₀ < 0 → IsEllipseOn X I ∧ J ⊆ Iio (-(1 / (2 * k₀))) ∧
          ∀ s ∈ I, Tendsto (fun t ↦ Real.sqrt (2 * k₀ * t + 1) • X s)
            (𝓝 (-(1 / (2 * k₀)))) (𝓝 0)) ∧
        (0 < k₀ → IsHyperbolaOn X I ∧ J ⊆ Ioi (-(1 / (2 * k₀)))) := by
  obtain ⟨hf_cont, hf_pos, hf0, hXhat_eq⟩ := (isHomothetyEvolution_iff _ _ _ _ _).mp hhe
  have hss := homothety_to_selfSimilar hhe
  constructor
  · intro hCF
    have hderiv_f : ∀ t ∈ J, HasDerivAt f (deriv f t) t := fun t ht ↦
      ((hf_cont.differentiableOn (by simp) t ht).differentiableAt (hJ_open.mem_nhds ht)).hasDerivAt
    have hprod : ∀ s ∈ I, ∀ t ∈ J, deriv f t * f t = curvature X s := fun s hs t ht ↦ by
      have heq_t : Xhat s =ᶠ[𝓝 t] fun τ ↦ f τ • X s := by
        filter_upwards [hJ_open.mem_nhds ht] with τ hτ; exact hXhat_eq s hs τ hτ
      have hderiv_Xhat : deriv (Xhat s) t = deriv f t • X s := by
        rw [heq_t.deriv_eq]; exact ((hderiv_f t ht).smul_const (X s)).deriv
      obtain ⟨_, hYhat, hkhat⟩ := prop_c3p1 hX hss hs ht
      simp only [o13_one_apply] at hYhat
      have hcf := hCF.eq hs ht
      rw [hderiv_Xhat, hYhat, hkhat, minkowski3Inner_smul_left, minkowski3Inner_smul_right,
        minkowski3Inner_X_assocCurve hX hs, mul_one] at hcf
      have hft_ne : f t ≠ 0 := (hf_pos t ht).ne'
      field_simp [hft_ne] at hcf ⊢
      linarith
    obtain ⟨s₀, hs₀, hk_ne⟩ := hk_nontriv
    let k₀ := curvature X s₀
    have hk_const : ∀ s ∈ I, curvature X s = k₀ := fun s hs ↦ by
      have h1 := hprod s hs 0 h0J
      have h2 := hprod s₀ hs₀ 0 h0J
      linarith
    have hk0_ne : k₀ ≠ 0 := hk_ne
    have hfsq_deriv : ∀ t ∈ J, HasDerivAt (fun τ ↦ f τ ^ 2 - (2 * k₀ * τ + 1)) 0 t :=
      fun t ht ↦ by
      have h1 : HasDerivAt (fun τ ↦ f τ ^ 2) (2 * f t ^ (2 - 1) * deriv f t) t :=
        (hderiv_f t ht).fun_pow 2
      have h2 : HasDerivAt (fun τ ↦ 2 * k₀ * τ + 1) (2 * k₀) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * k₀)).add_const 1
      refine (h1.sub h2).congr_deriv ?_
      have hp := hprod s₀ hs₀ t ht
      simp only [Nat.add_one_sub_one, pow_one]
      linarith
    have hfsq : ∀ t ∈ J, f t ^ 2 = 2 * k₀ * t + 1 := fun t ht ↦ by
      have heq := eq_const_of_hasDerivAt_zero_on hJ_ord h0J hfsq_deriv t ht
      rw [hf0] at heq
      linarith
    have hf_form : ∀ t ∈ J, 0 < 2 * k₀ * t + 1 ∧ f t = Real.sqrt (2 * k₀ * t + 1) :=
      fun t ht ↦ by
      have hsq := hfsq t ht
      have hpos : 0 < 2 * k₀ * t + 1 := by rw [← hsq]; exact sq_pos_of_pos (hf_pos t ht)
      refine ⟨hpos, ?_⟩
      rw [← hsq, Real.sqrt_sq (hf_pos t ht).le]
    have hkhat_form : ∀ s ∈ I, ∀ t ∈ J,
        curvature (fun u ↦ Xhat u t) s = k₀ / (2 * k₀ * t + 1) := fun s hs t ht ↦ by
      obtain ⟨_, _, hkhat⟩ := prop_c3p1 hX hss hs ht
      rw [hkhat, hk_const s hs, hfsq t ht]
    refine ⟨k₀, hk0_ne, hk_const, hf_form, hkhat_form, ?_, ?_⟩
    · intro hkneg
      refine ⟨isEllipseOn_iff.mpr ⟨hX, k₀, hkneg, hk_const⟩, fun t ht ↦ ?_, fun s _ ↦ ?_⟩
      · have hp := (hf_form t ht).1
        rw [mem_Iio]
        have h2k : 2 * k₀ < 0 := by linarith
        nlinarith [div_mul_cancel₀ (1 : ℝ) h2k.ne]
      · have hzero : 2 * k₀ * -(1 / (2 * k₀)) + 1 = 0 := by
          field_simp [hkneg.ne]; ring
        have htend : Tendsto (fun t ↦ Real.sqrt (2 * k₀ * t + 1))
            (𝓝 (-(1 / (2 * k₀)))) (𝓝 0) := by
          have hc : Continuous fun t : ℝ ↦ Real.sqrt (2 * k₀ * t + 1) :=
            ((continuous_const.mul continuous_id).add continuous_const).sqrt
          have hev := hc.tendsto (-(1 / (2 * k₀)))
          rwa [hzero, Real.sqrt_zero] at hev
        simpa using htend.smul_const (X s)
    · intro hkpos
      refine ⟨isHyperbolaOn_iff.mpr ⟨hX, k₀, hkpos, hk_const⟩, fun t ht ↦ ?_⟩
      have hp := (hf_form t ht).1
      rw [mem_Ioi]
      have h2k : 0 < 2 * k₀ := by linarith
      nlinarith [div_mul_cancel₀ (1 : ℝ) h2k.ne']
  · rintro ⟨k₀, _, hk_const, hf_form, _, _, _⟩
    refine IsCurvatureFlow.mk hX.isOpen hX.ordConnected hX.nonempty hJ_open hJ_ord h0J ?_ ?_ ?_ ?_
    · intro t ht
      have hsp := isSpacelikeCurveOn_smul_o13 hX (hf_pos t ht) isPosLightConeIsometry_one
      refine IsSpacelikeCurveOn.mk hX.isOpen hX.ordConnected hX.nonempty ?_ ?_ ?_
      · exact hsp.contDiffOn.congr fun u hu ↦ by simpa using hXhat_eq u hu t ht
      · intro u hu; rw [hXhat_eq u hu t ht]; simpa using hsp.mem_posLightCone hu
      · intro u hu
        have heq : (fun v ↦ Xhat v t) =ᶠ[𝓝 u] fun v ↦ f t • X v := by
          filter_upwards [hX.isOpen.mem_nhds hu] with v hv; exact hXhat_eq v hv t ht
        rw [heq.deriv_eq]; simpa using hsp.inner_deriv_pos hu
    · intro u hu; rw [hXhat_eq u hu 0 h0J, hf0, one_smul]
    · intro u hu t ht
      have hdf : DifferentiableAt ℝ f t :=
        (hf_cont.differentiableOn (by simp) t ht).differentiableAt (hJ_open.mem_nhds ht)
      have heq : Xhat u =ᶠ[𝓝 t] fun τ ↦ f τ • X u := by
        filter_upwards [hJ_open.mem_nhds ht] with τ hτ; exact hXhat_eq u hu τ hτ
      exact (hdf.smul_const (X u)).congr_of_eventuallyEq heq
    · intro u hu t ht
      have hdf : HasDerivAt f (k₀ / Real.sqrt (2 * k₀ * t + 1)) t := by
        have hpos := (hf_form t ht).1
        have heq : f =ᶠ[𝓝 t] fun τ ↦ Real.sqrt (2 * k₀ * τ + 1) := by
          filter_upwards [hJ_open.mem_nhds ht] with τ hτ; exact (hf_form τ hτ).2
        have hg : HasDerivAt (fun τ ↦ 2 * k₀ * τ + 1) (2 * k₀) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 * k₀)).add_const 1
        refine (hg.sqrt hpos.ne').congr_of_eventuallyEq heq |>.congr_deriv ?_
        have hsne : Real.sqrt (2 * k₀ * t + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        field_simp [hsne]
      have heq_t : Xhat u =ᶠ[𝓝 t] fun τ ↦ f τ • X u := by
        filter_upwards [hJ_open.mem_nhds ht] with τ hτ; exact hXhat_eq u hu τ hτ
      have hdx : deriv (Xhat u) t = (k₀ / Real.sqrt (2 * k₀ * t + 1)) • X u := by
        rw [heq_t.deriv_eq]; exact (hdf.smul_const (X u)).deriv
      obtain ⟨_, hYhat, hkhat⟩ := prop_c3p1 hX hss hu ht
      simp only [o13_one_apply] at hYhat
      rw [hdx, hYhat, hkhat, hk_const u hu, (hf_form t ht).2,
        Real.sq_sqrt (hf_form t ht).1.le, minkowski3Inner_smul_left, minkowski3Inner_smul_right,
        minkowski3Inner_X_assocCurve hX hu, mul_one]
      have hsq : Real.sqrt (2 * k₀ * t + 1) ^ 2 = 2 * k₀ * t + 1 :=
        Real.sq_sqrt (hf_form t ht).1.le
      calc (k₀ / Real.sqrt (2 * k₀ * t + 1)) * (Real.sqrt (2 * k₀ * t + 1))⁻¹
          = k₀ / Real.sqrt (2 * k₀ * t + 1) ^ 2 := by ring
        _ = k₀ / (2 * k₀ * t + 1) := by rw [hsq]

/-- **Maximal-interval realization for Theorem `c3t1`**: every constant-curvature curve
`k ≡ k₀ ≠ 0` admits a homothety CF on `J = (-∞, -1/(2k₀))` (`k₀ < 0`) or `(-1/(2k₀), ∞)`
(`k₀ > 0`). -/
theorem thm_c3t1_maximal {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} {k₀ : ℝ}
    (hX : IsSpacelikeCurveOn X I) (hk0 : k₀ ≠ 0)
    (hk_const : ∀ s ∈ I, curvature X s = k₀) :
    let J : Set ℝ := {t | 0 < 2 * k₀ * t + 1}
    let f : ℝ → ℝ := fun t ↦ Real.sqrt (2 * k₀ * t + 1)
    let Xhat : ℝ → ℝ → Fin 3 → ℝ := fun u t ↦ f t • X u
    IsHomothetyEvolution Xhat f X I J ∧ IsCurvatureFlow Xhat X I J := by
  intro J f Xhat
  have hJ_open : IsOpen J := isOpen_lt continuous_const
    ((continuous_const.mul continuous_id).add continuous_const)
  have hJ_ord : J.OrdConnected := ⟨fun t₁ ht₁ t₂ ht₂ t ht ↦ by
    have h1 : 0 < 2 * k₀ * t₁ + 1 := ht₁
    have h2 : 0 < 2 * k₀ * t₂ + 1 := ht₂
    change 0 < 2 * k₀ * t + 1
    rcases le_or_gt k₀ 0 with hk | hk <;> nlinarith [ht.1, ht.2]⟩
  have h0J : (0 : ℝ) ∈ J := by simp [J]
  have hf_smooth : ContDiffOn ℝ ∞ f J :=
    ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).sqrt fun t ht ↦
      (show 0 < 2 * k₀ * t + 1 from ht).ne'
  have hhe : IsHomothetyEvolution Xhat f X I J := (isHomothetyEvolution_iff _ _ _ _ _).mpr
    ⟨hf_smooth, fun t ht ↦ Real.sqrt_pos.mpr ht, by simp [f], fun _ _ _ _ ↦ rfl⟩
  have hss := homothety_to_selfSimilar hhe
  refine ⟨hhe, ?_⟩
  obtain ⟨s₀, hs₀⟩ := hX.nonempty
  have hiff := thm_c3t1 hX ⟨s₀, hs₀, by rw [hk_const s₀ hs₀]; exact hk0⟩
    hJ_open hJ_ord h0J hhe
  refine hiff.mpr ⟨k₀, hk0, hk_const, fun t ht ↦ ⟨ht, rfl⟩, ?_, ?_, ?_⟩
  · intro s hs t ht
    obtain ⟨_, _, hkhat⟩ := prop_c3p1 hX hss hs ht
    rw [hkhat, hk_const s hs, Real.sq_sqrt (show (0 : ℝ) ≤ 2 * k₀ * t + 1 from ht.le)]
  · intro hkneg
    refine ⟨isEllipseOn_iff.mpr ⟨hX, k₀, hkneg, hk_const⟩, fun t ht ↦ ?_, fun s _ ↦ ?_⟩
    · have h2k : 2 * k₀ < 0 := by linarith
      have hp : 0 < 2 * k₀ * t + 1 := ht
      rw [mem_Iio]
      have hzero : 2 * k₀ * -(1 / (2 * k₀)) + 1 = 0 := by field_simp [hkneg.ne]; ring
      nlinarith
    · have hzero : 2 * k₀ * -(1 / (2 * k₀)) + 1 = 0 := by field_simp [hkneg.ne]; ring
      have hc : Continuous f := ((continuous_const.mul continuous_id).add continuous_const).sqrt
      have hev := hc.continuousAt.tendsto (x := -(1 / (2 * k₀)))
      rw [show f (-(1 / (2 * k₀))) = 0 by dsimp only [f]; rw [hzero, Real.sqrt_zero]] at hev
      simpa using hev.smul_const (X s)
  · intro hkpos
    refine ⟨isHyperbolaOn_iff.mpr ⟨hX, k₀, hkpos, hk_const⟩, fun t ht ↦ ?_⟩
    have h2k : 0 < 2 * k₀ := by linarith
    have hp : 0 < 2 * k₀ * t + 1 := ht
    have hzero : 2 * k₀ * -(1 / (2 * k₀)) + 1 = 0 := by field_simp [hkpos.ne']; ring
    rw [mem_Ioi]; nlinarith

/-! ### 2. Homothety Classification for Inverse Curvature Flow (`Theorem c3t1I`) -/

/-- **Theorem `c3t1I`** (`\label{c3t1I}`, lines 167–184): a homothety evolution
$\hat{X}(s, t) = f(t) X(s)$ of a spacelike curve with nonvanishing curvature solves the ICF if and
only if $k \equiv k_0 \neq 0$ is constant, $f(t) = 1/\sqrt{2t/k_0 + 1}$, and
$\hat{k}(s, t) = 2t + k_0$, with ancient expansion from $0$ as $t \to -\infty$ when $k_0 < 0$
and $J \subseteq (-k_0/2, \infty)$ when $k_0 > 0$ (generalizing the arc-length-parametrized
statement). -/
theorem thm_c3t1I {Xhat : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {X : ℝ → Fin 3 → ℝ}
    {I J : Set ℝ} (hX : IsSpacelikeCurveOn X I)
    (hk_nonzero : ∀ s ∈ I, curvature X s ≠ 0)
    (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    (hhe : IsHomothetyEvolution Xhat f X I J) :
    IsInverseCurvatureFlow Xhat X I J ↔
      ∃ k₀ : ℝ, k₀ ≠ 0 ∧ (∀ s ∈ I, curvature X s = k₀) ∧
        (∀ t ∈ J, 0 < 2 * t / k₀ + 1 ∧ f t = (Real.sqrt (2 * t / k₀ + 1))⁻¹) ∧
        (∀ s ∈ I, ∀ t ∈ J, curvature (fun u ↦ Xhat u t) s = 2 * t + k₀) ∧
        (k₀ < 0 → IsEllipseOn X I ∧ J ⊆ Iio (-(k₀ / 2)) ∧
          ∀ s ∈ I, Tendsto (fun t ↦ (Real.sqrt (2 * t / k₀ + 1))⁻¹ • X s) atBot (𝓝 0)) ∧
        (0 < k₀ → IsHyperbolaOn X I ∧ J ⊆ Ioi (-(k₀ / 2))) := by
  obtain ⟨hf_cont, hf_pos, hf0, hXhat_eq⟩ := (isHomothetyEvolution_iff _ _ _ _ _).mp hhe
  have hss := homothety_to_selfSimilar hhe
  constructor
  · intro hICF
    have hderiv_f : ∀ t ∈ J, HasDerivAt f (deriv f t) t := fun t ht ↦
      ((hf_cont.differentiableOn (by simp) t ht).differentiableAt (hJ_open.mem_nhds ht)).hasDerivAt
    have hinv_eq : ∀ s ∈ I, ∀ t ∈ J, deriv f t / f t ^ 3 = -(curvature X s)⁻¹ := fun s hs t ht ↦ by
      have heq_t : Xhat s =ᶠ[𝓝 t] fun τ ↦ f τ • X s := by
        filter_upwards [hJ_open.mem_nhds ht] with τ hτ; exact hXhat_eq s hs τ hτ
      have hderiv_Xhat : deriv (Xhat s) t = deriv f t • X s := by
        rw [heq_t.deriv_eq]; exact ((hderiv_f t ht).smul_const (X s)).deriv
      obtain ⟨_, hYhat, hkhat⟩ := prop_c3p1 hX hss hs ht
      simp only [o13_one_apply] at hYhat
      have hicf := hICF.eq hs ht
      rw [hderiv_Xhat, hYhat, hkhat, minkowski3Inner_smul_left, minkowski3Inner_smul_right,
        minkowski3Inner_X_assocCurve hX hs, mul_one] at hicf
      have hft_ne : f t ≠ 0 := (hf_pos t ht).ne'
      have hks_ne : curvature X s ≠ 0 := hk_nonzero s hs
      field_simp [hft_ne, hks_ne] at hicf ⊢
      linarith
    obtain ⟨s₀, hs₀⟩ := hX.nonempty
    let k₀ := curvature X s₀
    have hk0_ne : k₀ ≠ 0 := hk_nonzero s₀ hs₀
    have hk_const : ∀ s ∈ I, curvature X s = k₀ := fun s hs ↦ by
      have h1 := hinv_eq s hs 0 h0J
      have h2 := hinv_eq s₀ hs₀ 0 h0J
      exact inv_inj.mp (by linarith)
    have hginv_deriv : ∀ t ∈ J, HasDerivAt (fun τ ↦ (f τ)⁻¹ ^ 2 - (2 * τ / k₀ + 1)) 0 t :=
      fun t ht ↦ by
      have hft_ne : f t ≠ 0 := (hf_pos t ht).ne'
      have hinv_d : HasDerivAt (fun τ ↦ (f τ)⁻¹) (-(deriv f t) / f t ^ 2) t :=
        (hderiv_f t ht).inv hft_ne
      have hsq_d : HasDerivAt (fun τ ↦ (f τ)⁻¹ ^ 2)
          (2 * (f t)⁻¹ ^ (2 - 1) * (-(deriv f t) / f t ^ 2)) t :=
        hinv_d.fun_pow 2
      have hlin_d : HasDerivAt (fun τ ↦ 2 * τ / k₀ + 1) (2 / k₀) t := by
        have h := ((hasDerivAt_id t).const_mul (2 : ℝ)).div_const k₀ |>.add_const 1
        simpa using h
      refine (hsq_d.sub hlin_d).congr_deriv ?_
      have hi := hinv_eq s₀ hs₀ t ht
      dsimp only [k₀] at hi ⊢
      simp only [Nat.add_one_sub_one, pow_one]
      field_simp [hft_ne, hk0_ne] at hi ⊢
      linarith
    have hginv : ∀ t ∈ J, (f t)⁻¹ ^ 2 = 2 * t / k₀ + 1 := fun t ht ↦ by
      have heq := eq_const_of_hasDerivAt_zero_on hJ_ord h0J hginv_deriv t ht
      rw [hf0, inv_one, one_pow, mul_zero, zero_div, zero_add, sub_self] at heq
      exact eq_of_sub_eq_zero heq
    have hf_form : ∀ t ∈ J, 0 < 2 * t / k₀ + 1 ∧ f t = (Real.sqrt (2 * t / k₀ + 1))⁻¹ :=
      fun t ht ↦ by
      have hsq := hginv t ht
      have hpos : 0 < 2 * t / k₀ + 1 := by
        rw [← hsq]; exact sq_pos_of_pos (inv_pos.mpr (hf_pos t ht))
      refine ⟨hpos, ?_⟩
      have hinv : (f t)⁻¹ = Real.sqrt (2 * t / k₀ + 1) := by
        rw [← hsq, Real.sqrt_sq (inv_pos.mpr (hf_pos t ht)).le]
      rw [← hinv, inv_inv]
    have hkhat_form : ∀ s ∈ I, ∀ t ∈ J,
        curvature (fun u ↦ Xhat u t) s = 2 * t + k₀ := fun s hs t ht ↦ by
      obtain ⟨_, _, hkhat⟩ := prop_c3p1 hX hss hs ht
      have hf2 : (f t ^ 2)⁻¹ = 2 * t / k₀ + 1 := by rw [← hginv t ht, inv_pow]
      rw [hkhat, hk_const s hs, div_eq_mul_inv, hf2, mul_add,
        mul_div_cancel₀ _ hk0_ne, mul_one]
    refine ⟨k₀, hk0_ne, hk_const, hf_form, hkhat_form, ?_, ?_⟩
    · intro hkneg
      refine ⟨isEllipseOn_iff.mpr ⟨hX, k₀, hkneg, hk_const⟩, fun t ht ↦ ?_, fun s _ ↦ ?_⟩
      · have hp := (hf_form t ht).1
        rw [mem_Iio]
        have hlt : 0 < (2 * t + k₀) / k₀ := by
          field_simp [hkneg.ne] at hp ⊢; exact hp
        have := mul_lt_mul_of_neg_right hlt hkneg
        rw [zero_mul, div_mul_cancel₀ _ hkneg.ne] at this
        linarith
      · have hzero : Tendsto (fun t ↦ 2 * t / k₀ + 1) atBot atTop := by
          rw [show (fun t ↦ 2 * t / k₀ + 1) = fun t ↦ (2 / k₀) * t + 1 by ext t; ring]
          have hneg : 2 / k₀ < 0 := div_neg_of_pos_of_neg two_pos hkneg
          exact Tendsto.atTop_add
            ((Filter.tendsto_const_mul_atTop_of_neg hneg).mpr tendsto_id)
            tendsto_const_nhds
        have hsqrt : Tendsto (fun t ↦ Real.sqrt (2 * t / k₀ + 1)) atBot atTop :=
          Real.tendsto_sqrt_atTop.comp hzero
        have hinv : Tendsto (fun t ↦ (Real.sqrt (2 * t / k₀ + 1))⁻¹) atBot (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hsqrt
        simpa using hinv.smul_const (X s)
    · intro hkpos
      refine ⟨isHyperbolaOn_iff.mpr ⟨hX, k₀, hkpos, hk_const⟩, fun t ht ↦ ?_⟩
      have hp := (hf_form t ht).1
      rw [mem_Ioi]
      have hlt : 0 < (2 * t + k₀) / k₀ := by
        field_simp [hkpos.ne'] at hp ⊢; exact hp
      have := mul_lt_mul_of_pos_right hlt hkpos
      rw [zero_mul, div_mul_cancel₀ _ hkpos.ne'] at this
      linarith
  · rintro ⟨k₀, hk0_ne, hk_const, hf_form, _, _, _⟩
    refine IsInverseCurvatureFlow.mk hX.isOpen hX.ordConnected hX.nonempty
      hJ_open hJ_ord h0J ?_ ?_ ?_ ?_ ?_
    · intro t ht
      have hsp := isSpacelikeCurveOn_smul_o13 hX (hf_pos t ht) isPosLightConeIsometry_one
      refine IsSpacelikeCurveOn.mk hX.isOpen hX.ordConnected hX.nonempty ?_ ?_ ?_
      · exact hsp.contDiffOn.congr fun u hu ↦ by simpa using hXhat_eq u hu t ht
      · intro u hu; rw [hXhat_eq u hu t ht]; simpa using hsp.mem_posLightCone hu
      · intro u hu
        have heq : (fun v ↦ Xhat v t) =ᶠ[𝓝 u] fun v ↦ f t • X v := by
          filter_upwards [hX.isOpen.mem_nhds hu] with v hv; exact hXhat_eq v hv t ht
        rw [heq.deriv_eq]; simpa using hsp.inner_deriv_pos hu
    · intro u hu t ht
      obtain ⟨_, _, hkhat⟩ := prop_c3p1 hX hss hu ht
      rw [hkhat]
      exact div_ne_zero (hk_nonzero u hu) (pow_ne_zero 2 (hf_pos t ht).ne')
    · intro u hu; rw [hXhat_eq u hu 0 h0J, hf0, one_smul]
    · intro u hu t ht
      have hdf : DifferentiableAt ℝ f t :=
        (hf_cont.differentiableOn (by simp) t ht).differentiableAt (hJ_open.mem_nhds ht)
      have heq : Xhat u =ᶠ[𝓝 t] fun τ ↦ f τ • X u := by
        filter_upwards [hJ_open.mem_nhds ht] with τ hτ; exact hXhat_eq u hu τ hτ
      exact (hdf.smul_const (X u)).congr_of_eventuallyEq heq
    · intro u hu t ht
      have hpos := (hf_form t ht).1
      have hsqrt_pos : 0 < Real.sqrt (2 * t / k₀ + 1) := Real.sqrt_pos.mpr hpos
      have hg : HasDerivAt (fun τ ↦ 2 * τ / k₀ + 1) (2 / k₀) t := by
        have h := ((hasDerivAt_id t).const_mul (2 : ℝ)).div_const k₀ |>.add_const 1
        simpa using h
      have hsqrt_d : HasDerivAt (fun τ ↦ Real.sqrt (2 * τ / k₀ + 1))
          ((2 / k₀) / (2 * Real.sqrt (2 * t / k₀ + 1))) t :=
        hg.sqrt hpos.ne'
      have hfinv_d : HasDerivAt (fun τ ↦ (Real.sqrt (2 * τ / k₀ + 1))⁻¹)
          (-((2 / k₀) / (2 * Real.sqrt (2 * t / k₀ + 1))) /
            (Real.sqrt (2 * t / k₀ + 1)) ^ 2) t :=
        hsqrt_d.inv hsqrt_pos.ne'
      have heq_f : f =ᶠ[𝓝 t] fun τ ↦ (Real.sqrt (2 * τ / k₀ + 1))⁻¹ := by
        filter_upwards [hJ_open.mem_nhds ht] with τ hτ; exact (hf_form τ hτ).2
      have hdf : HasDerivAt f
          (-(k₀⁻¹ * (Real.sqrt (2 * t / k₀ + 1))⁻¹ / (2 * t / k₀ + 1))) t := by
        refine (hfinv_d.congr_of_eventuallyEq heq_f).congr_deriv ?_
        rw [Real.sq_sqrt hpos.le]
        field_simp [hk0_ne, hsqrt_pos.ne', hpos.ne']
      have heq_t : Xhat u =ᶠ[𝓝 t] fun τ ↦ f τ • X u := by
        filter_upwards [hJ_open.mem_nhds ht] with τ hτ; exact hXhat_eq u hu τ hτ
      have hdx : deriv (Xhat u) t =
          (-(k₀⁻¹ * (Real.sqrt (2 * t / k₀ + 1))⁻¹ / (2 * t / k₀ + 1))) • X u := by
        rw [heq_t.deriv_eq]; exact (hdf.smul_const (X u)).deriv
      obtain ⟨_, hYhat, hkhat⟩ := prop_c3p1 hX hss hu ht
      simp only [o13_one_apply] at hYhat
      rw [hdx, hYhat, hkhat, hk_const u hu, (hf_form t ht).2, inv_pow,
        Real.sq_sqrt hpos.le, minkowski3Inner_smul_left, minkowski3Inner_smul_right,
        minkowski3Inner_X_assocCurve hX hu, mul_one, inv_inv, neg_mul]
      congr 1
      rw [div_mul_eq_mul_div, mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', mul_one]
      field_simp [hk0_ne, hpos.ne']

/-- **Maximal-interval realization for Theorem `c3t1I`**: every constant-curvature curve
`k ≡ k₀ ≠ 0` admits a homothety ICF on `J = (-∞, -k₀/2)` (`k₀ < 0`) or `(-k₀/2, ∞)`
(`k₀ > 0`). -/
theorem thm_c3t1I_maximal {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} {k₀ : ℝ}
    (hX : IsSpacelikeCurveOn X I) (hk0 : k₀ ≠ 0)
    (hk_const : ∀ s ∈ I, curvature X s = k₀) :
    let J : Set ℝ := {t | 0 < 2 * t / k₀ + 1}
    let f : ℝ → ℝ := fun t ↦ (Real.sqrt (2 * t / k₀ + 1))⁻¹
    let Xhat : ℝ → ℝ → Fin 3 → ℝ := fun u t ↦ f t • X u
    IsHomothetyEvolution Xhat f X I J ∧ IsInverseCurvatureFlow Xhat X I J := by
  intro J f Xhat
  have hJ_open : IsOpen J := isOpen_lt continuous_const
    (((continuous_const.mul continuous_id).div_const k₀).add continuous_const)
  have hJ_ord : J.OrdConnected := ⟨fun t₁ ht₁ t₂ ht₂ t ht ↦ by
    rcases lt_or_gt_of_ne hk0 with hk | hk
    · have ht₁' : 2 * t₁ + k₀ < 0 := by
        have h : 0 < 2 * t₁ / k₀ + 1 := ht₁
        have hm := mul_lt_mul_of_neg_right h hk
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hk.ne, one_mul] at hm; exact hm
      have ht₂' : 2 * t₂ + k₀ < 0 := by
        have h : 0 < 2 * t₂ / k₀ + 1 := ht₂
        have hm := mul_lt_mul_of_neg_right h hk
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hk.ne, one_mul] at hm; exact hm
      have hm : 2 * t + k₀ < 0 := by linarith [ht.1, ht.2]
      change 0 < 2 * t / k₀ + 1
      rw [show 2 * t / k₀ + 1 = (2 * t + k₀) / k₀ by field_simp [hk.ne]]
      exact div_pos_of_neg_of_neg hm hk
    · have ht₁' : 0 < 2 * t₁ + k₀ := by
        have h : 0 < 2 * t₁ / k₀ + 1 := ht₁
        have hm := mul_lt_mul_of_pos_right h hk
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hk.ne', one_mul] at hm; exact hm
      have ht₂' : 0 < 2 * t₂ + k₀ := by
        have h : 0 < 2 * t₂ / k₀ + 1 := ht₂
        have hm := mul_lt_mul_of_pos_right h hk
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hk.ne', one_mul] at hm; exact hm
      have hm : 0 < 2 * t + k₀ := by linarith [ht.1, ht.2]
      change 0 < 2 * t / k₀ + 1
      rw [show 2 * t / k₀ + 1 = (2 * t + k₀) / k₀ by field_simp [hk.ne']]
      exact div_pos hm hk⟩
  have h0J : (0 : ℝ) ∈ J := by simp [J]
  have hf_smooth : ContDiffOn ℝ ∞ f J :=
    ((((contDiffOn_const.mul contDiffOn_id).div_const k₀).add contDiffOn_const).sqrt
      fun t ht ↦ (show 0 < 2 * t / k₀ + 1 from ht).ne').inv
      fun t ht ↦ (Real.sqrt_pos.mpr ht).ne'
  have hhe : IsHomothetyEvolution Xhat f X I J := (isHomothetyEvolution_iff _ _ _ _ _).mpr
    ⟨hf_smooth, fun t ht ↦ inv_pos.mpr (Real.sqrt_pos.mpr ht), by simp [f],
      fun _ _ _ _ ↦ rfl⟩
  have hss := homothety_to_selfSimilar hhe
  refine ⟨hhe, ?_⟩
  have hiff := thm_c3t1I hX (fun s hs ↦ by rw [hk_const s hs]; exact hk0)
    hJ_open hJ_ord h0J hhe
  refine hiff.mpr ⟨k₀, hk0, hk_const, fun t ht ↦ ⟨ht, rfl⟩, ?_, ?_, ?_⟩
  · intro s hs t ht
    obtain ⟨_, _, hkhat⟩ := prop_c3p1 hX hss hs ht
    rw [hkhat, hk_const s hs]
    simp only [f, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 * t / k₀ + 1 from ht.le)]
    field_simp [hk0]
  · intro hkneg
    refine ⟨isEllipseOn_iff.mpr ⟨hX, k₀, hkneg, hk_const⟩, fun t ht ↦ ?_, fun s _ ↦ ?_⟩
    · have h : 0 < 2 * t / k₀ + 1 := ht
      have hm := mul_lt_mul_of_neg_right h hkneg
      rw [zero_mul, add_mul, div_mul_cancel₀ _ hkneg.ne, one_mul] at hm
      rw [mem_Iio]; linarith
    · have hzero : Tendsto (fun t ↦ 2 * t / k₀ + 1) atBot atTop := by
        rw [show (fun t ↦ 2 * t / k₀ + 1) = fun t ↦ (2 / k₀) * t + 1 by ext t; ring]
        exact Tendsto.atTop_add
          ((Filter.tendsto_const_mul_atTop_of_neg (div_neg_of_pos_of_neg two_pos hkneg)).mpr
            tendsto_id)
          tendsto_const_nhds
      simpa [f] using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hzero)).smul_const
        (X s)
  · intro hkpos
    refine ⟨isHyperbolaOn_iff.mpr ⟨hX, k₀, hkpos, hk_const⟩, fun t ht ↦ ?_⟩
    have h : 0 < 2 * t / k₀ + 1 := ht
    have hm := mul_lt_mul_of_pos_right h hkpos
    rw [zero_mul, add_mul, div_mul_cancel₀ _ hkpos.ne', one_mul] at hm
    rw [mem_Ioi]; linarith

/-! ### 3. Closed Homothety Solutions Are Ancient Ellipses (`Corollary closed`) -/

/-- No periodic unit-speed spacelike curve on $Q_+^2$ is a parabola (`k ≡ 0`). -/
theorem not_periodic_of_isParabolaOn {X : ℝ → Fin 3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hX : IsParabolaOn X Set.univ) (hU : IsUnitSpeedOn X Set.univ)
    (hper : Function.Periodic X L) : False := by
  obtain ⟨hXs, hcurv⟩ := isParabolaOn_iff.mp hX
  let y₀ := assocCurve X 0
  have hy_const : ∀ s : ℝ, assocCurve X s = y₀ := fun s ↦ by
    have hd : ∀ t : ℝ, HasDerivAt (assocCurve X) 0 t := fun t ↦ by
      have h := hasDerivAt_assocCurve_of_unitSpeed hXs hU (mem_univ t)
      rw [hcurv t (mem_univ t), neg_zero, zero_smul] at h
      exact h
    exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) s 0
  have hT_dd : ∀ s : ℝ, HasDerivAt (deriv X) (-y₀) s := fun s ↦ by
    have hd := hasDerivAt_unitTangent_of_unitSpeed hXs hU (mem_univ s)
    have heq : unitTangent X = deriv X :=
      funext fun t ↦ unitTangent_eq_deriv_of_unitSpeed hU (mem_univ t)
    rw [heq, hcurv s (mem_univ s), zero_smul, zero_sub, hy_const s] at hd
    exact hd
  have hT_aff : ∀ s : ℝ, deriv X s = deriv X 0 - s • y₀ := fun s ↦ by
    have hd : ∀ t : ℝ, HasDerivAt (fun r ↦ deriv X r + r • y₀) 0 t := fun t ↦ by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      have h1 := (hasDerivAt_pi.mp (hT_dd t)) i
      have h2 := ((hasDerivAt_id t).smul_const (y₀ i))
      simpa using h1.fun_add h2
    have heq := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) s 0
    simp only [zero_smul, add_zero] at heq
    exact eq_sub_of_add_eq heq
  have harg : HasDerivAt (fun t : ℝ ↦ t + L) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).add_const L
  have hper_eq : (fun t ↦ X (t + L)) = X := funext hper
  have hd_shift : HasDerivAt (fun t ↦ X (t + L)) (deriv X (0 + L)) 0 := by
    simpa [Function.comp_def] using (hXs.hasDerivAt_X (mem_univ (0 + L))).scomp 0 harg
  have hderiv_L : deriv X L = deriv X 0 := by
    have h1 := hd_shift.deriv
    rw [zero_add, hper_eq] at h1
    exact h1.symm
  have hy0_zero : y₀ = 0 := by
    have h := hT_aff L
    rw [hderiv_L] at h
    have hsl : L • y₀ = 0 := by
      have hsub := sub_eq_zero.mpr h.symm
      simpa [sub_self] using hsub
    exact (smul_eq_zero.mp hsl).resolve_left hL.ne'
  have h1 := minkowski3Inner_X_assocCurve hXs (mem_univ (0 : ℝ))
  change minkowski3Inner (X 0) y₀ = 1 at h1
  rw [hy0_zero, minkowski3Inner_zero_right] at h1
  norm_num at h1

/-- Explicit periodic unit-speed ellipse on $Q_+^2$ with constant curvature `k₀ < 0`. -/
noncomputable def periodicEllipse (k₀ : ℝ) (s : ℝ) : Fin 3 → ℝ :=
  let w := Real.sqrt (-2 * k₀)
  let a := w⁻¹
  ![a, a * Real.cos (w * s), a * Real.sin (w * s)]

lemma periodicEllipse_properties {k₀ : ℝ} (hk0 : k₀ < 0) :
    let X := periodicEllipse k₀
    let w := Real.sqrt (-2 * k₀)
    IsEllipseOn X Set.univ ∧ (∀ s ∈ Set.univ, curvature X s = k₀) ∧ IsUnitSpeedOn X Set.univ ∧
      Function.Periodic X (2 * Real.pi / w) ∧ 0 < 2 * Real.pi / w := by
  intro X w
  have hwpos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hwsq : w ^ 2 = -2 * k₀ := Real.sq_sqrt (by linarith)
  have ha : 0 < w⁻¹ := inv_pos.mpr hwpos
  have hd1 : ∀ s : ℝ, HasDerivAt X ![0, -Real.sin (w * s), Real.cos (w * s)] s := fun s ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ w * t) w s := by
      simpa using (hasDerivAt_id s).const_mul w
    fin_cases i
    · simpa [X, periodicEllipse, neg_mul] using hasDerivAt_const s (Real.sqrt (-2 * k₀))⁻¹
    · have hc := (hlin.cos.const_mul w⁻¹)
      refine hc.congr_deriv ?_
      dsimp
      change w⁻¹ * (-Real.sin (w * s) * w) = -Real.sin (w * s)
      field_simp [hwpos.ne']
    · have hs := (hlin.sin.const_mul w⁻¹)
      refine hs.congr_deriv ?_
      dsimp
      change w⁻¹ * (Real.cos (w * s) * w) = Real.cos (w * s)
      field_simp [hwpos.ne']
  have hd2 : ∀ s : ℝ, HasDerivAt (deriv X)
      ![0, -(w * Real.cos (w * s)), -(w * Real.sin (w * s))] s := fun s ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ w * t) w s := by
      simpa using (hasDerivAt_id s).const_mul w
    have heq_pi : deriv X = fun t ↦ ![0, -Real.sin (w * t), Real.cos (w * t)] :=
      funext fun t ↦ (hd1 t).deriv
    rw [heq_pi]
    fin_cases i
    · simpa using hasDerivAt_const s (0 : ℝ)
    · have hs := hlin.sin.neg
      refine hs.congr_deriv ?_
      dsimp; ring
    · have hc := hlin.cos
      refine hc.congr_deriv ?_
      dsimp; ring
  have hXsmooth : ContDiffOn ℝ ∞ X Set.univ := by
    rw [contDiffOn_univ, contDiff_pi]
    intro i; fin_cases i
    · exact contDiff_const
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hXsp : IsSpacelikeCurveOn X Set.univ := by
    refine IsSpacelikeCurveOn.mk isOpen_univ ordConnected_univ ⟨0, mem_univ _⟩ hXsmooth
      (fun s _ ↦ ?_) (fun s _ ↦ ?_)
    · rw [posLightCone_eq_coord]
      refine ⟨ha, ?_⟩
      simp only [X, periodicEllipse, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    · rw [(hd1 s).deriv, minkowski3Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, neg_zero, zero_mul, zero_add, neg_mul, mul_neg, neg_neg]
      have hc := Real.sin_sq_add_cos_sq (w * s)
      linarith [sq (Real.sin (w * s)), sq (Real.cos (w * s))]
  have hU : IsUnitSpeedOn X Set.univ := isUnitSpeedOn_iff.mpr fun s _ ↦ by
    rw [(hd1 s).deriv, minkowski3Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, neg_zero, zero_mul, zero_add, neg_mul, mul_neg, neg_neg]
    have hc := Real.sin_sq_add_cos_sq (w * s)
    linarith [sq (Real.sin (w * s)), sq (Real.cos (w * s))]
  have hcurv : ∀ s ∈ Set.univ, curvature X s = k₀ := fun s _ ↦ by
    rw [curvature_eq_c1e5 hXsp (mem_univ s), isUnitSpeedOn_iff.mp hU s (mem_univ s)]
    have hq : minkowski3Inner (deriv X s) (deriv (deriv X) s) = 0 := by
      rw [(hd1 s).deriv, (hd2 s).deriv, minkowski3Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    have hdd : minkowski3Inner (deriv (deriv X) s) (deriv (deriv X) s) = w ^ 2 := by
      rw [(hd2 s).deriv, minkowski3Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      have hc := Real.cos_sq_add_sin_sq (w * s)
      linear_combination w ^ 2 * hc
    rw [hq, hdd, hwsq]
    norm_num
  have hper : Function.Periodic X (2 * Real.pi / w) := fun s ↦ by
    have harg : w * (s + 2 * Real.pi / w) = w * s + 2 * Real.pi := by
      field_simp [hwpos.ne']
    ext i; fin_cases i
    · rfl
    · dsimp [X, periodicEllipse]; rw [harg, Real.cos_add_two_pi]
    · dsimp [X, periodicEllipse]; rw [harg, Real.sin_add_two_pi]
  exact ⟨isEllipseOn_iff.mpr ⟨hXsp, k₀, hk0, hcurv⟩, hcurv, hU, hper, div_pos Real.two_pi_pos hwpos⟩

private lemma not_homothety_cf_and_icf {Xhat : ℝ → ℝ → Fin 3 → ℝ} {f : ℝ → ℝ}
    {X : ℝ → Fin 3 → ℝ} {I J : Set ℝ} (hX : IsSpacelikeCurveOn X I)
    (hk_nonzero : ∀ s ∈ I, curvature X s ≠ 0) (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected)
    (h0J : (0 : ℝ) ∈ J) (hhe : IsHomothetyEvolution Xhat f X I J)
    (hCF : IsCurvatureFlow Xhat X I J) (hICF : IsInverseCurvatureFlow Xhat X I J) : False := by
  obtain ⟨s₀, hs₀⟩ := hX.nonempty
  obtain ⟨k₀, hk0, hk_const, hf_form, _, _, _⟩ :=
    (thm_c3t1 hX ⟨s₀, hs₀, hk_nonzero s₀ hs₀⟩ hJ_open hJ_ord h0J hhe).mp hCF
  obtain ⟨k₁, _, hk₁, hf_form', _, _, _⟩ :=
    (thm_c3t1I hX hk_nonzero hJ_open hJ_ord h0J hhe).mp hICF
  have hk_eq : k₁ = k₀ := (hk₁ s₀ hs₀).symm.trans (hk_const s₀ hs₀)
  subst hk_eq
  have hsq_eq : ∀ t ∈ J, (2 * k₁ * t + 1) * (2 * t / k₁ + 1) = 1 := fun t ht ↦ by
    have h1 : f t ^ 2 = 2 * k₁ * t + 1 := by
      rw [(hf_form t ht).2, Real.sq_sqrt (hf_form t ht).1.le]
    have h2 : f t ^ 2 = (2 * t / k₁ + 1)⁻¹ := by
      rw [(hf_form' t ht).2, inv_pow, Real.sq_sqrt (hf_form' t ht).1.le]
    have hp : 0 < 2 * t / k₁ + 1 := (hf_form' t ht).1
    rw [← h1, h2, inv_mul_cancel₀ hp.ne']
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
  have ht₁J : r / 3 ∈ J := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
    linarith)
  have ht₂J : r / 2 ∈ J := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
    linarith)
  have heq₁ : 4 * (r / 3) + (2 * k₁ + 2 / k₁) = 0 := by
    have h := hsq_eq (r / 3) ht₁J
    field_simp [hk0] at h
    have hsq : (4 * (r / 3) + (2 * k₁ + 2 / k₁)) * (r / 3) = 0 := by
      field_simp [hk0]; linarith
    exact (mul_eq_zero.mp hsq).resolve_right (by positivity)
  have heq₂ : 4 * (r / 2) + (2 * k₁ + 2 / k₁) = 0 := by
    have h := hsq_eq (r / 2) ht₂J
    field_simp [hk0] at h
    have hsq : (4 * (r / 2) + (2 * k₁ + 2 / k₁)) * (r / 2) = 0 := by
      field_simp [hk0]; linarith
    exact (mul_eq_zero.mp hsq).resolve_right (by positivity)
  linarith

/-- **Corollary `closed`** (`\label{closed}`, lines 186–188): every closed unit-speed curve on
$Q_+^2$ evolving by homotheties under CF or ICF is an ellipse (`k ≡ k₀ < 0`), is ancient,
collapses to $0$ at $-1/(2k_0)$ under CF and evolves from $0$ as $t \to -\infty$ under ICF; and
every $k_0 < 0$ is realized by a closed periodic ellipse. -/
theorem cor_closed {X : ℝ → Fin 3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hX : IsSpacelikeCurveOn X Set.univ) (hU : IsUnitSpeedOn X Set.univ)
    (hper : Function.Periodic X L) :
    (∀ {Xhat f J}, IsOpen J → J.OrdConnected → (0 : ℝ) ∈ J →
      IsHomothetyEvolution Xhat f X Set.univ J →
      (IsCurvatureFlow Xhat X Set.univ J ∨ IsInverseCurvatureFlow Xhat X Set.univ J) →
      IsEllipseOn X Set.univ ∧
        (IsCurvatureFlow Xhat X Set.univ J → ∃ k₀ < 0,
          J ⊆ Iio (-(1 / (2 * k₀))) ∧ ∀ s, Tendsto (fun t ↦ f t • X s)
            (𝓝[J] (-(1 / (2 * k₀)))) (𝓝 0)) ∧
        (IsInverseCurvatureFlow Xhat X Set.univ J → ∃ k₀ < 0,
          J ⊆ Iio (-(k₀ / 2)) ∧
            (J = {t | 0 < 2 * t / k₀ + 1} →
              ∀ s, Tendsto (fun t ↦ f t • X s) atBot (𝓝 0)))) ∧
    (∀ k₀ < 0, ∃ (E : ℝ → Fin 3 → ℝ) (P : ℝ), 0 < P ∧ Function.Periodic E P ∧
      IsEllipseOn E Set.univ ∧ IsUnitSpeedOn E Set.univ ∧
      IsCurvatureFlow (fun u t ↦ Real.sqrt (2 * k₀ * t + 1) • E u) E Set.univ
        {t | 0 < 2 * k₀ * t + 1} ∧
      IsInverseCurvatureFlow (fun u t ↦ (Real.sqrt (2 * t / k₀ + 1))⁻¹ • E u) E Set.univ
        {t | 0 < 2 * t / k₀ + 1}) := by
  refine ⟨?_, ?_⟩
  · intro Xhat f J hJ_open hJ_ord h0J hhe hflow
    obtain ⟨_, _, hf0, _⟩ := (isHomothetyEvolution_iff _ _ _ _ _).mp hhe
    have hss := homothety_to_selfSimilar hhe
    have hk_ne_empty : ∃ s₀ ∈ (Set.univ : Set ℝ), curvature X s₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact not_periodic_of_isParabolaOn hL (isParabolaOn_iff.mpr ⟨hX, hnone⟩) hU hper
    rcases hflow with hCF | hICF
    · obtain ⟨k₀, hk0, hk_const, hf_form, _, hell, _⟩ :=
        (thm_c3t1 hX hk_ne_empty hJ_open hJ_ord h0J hhe).mp hCF
      have hk_neg : k₀ < 0 := by
        rcases lt_or_gt_of_ne hk0 with hn | hp
        · exact hn
        · exfalso
          exact not_periodic_of_isHyperbolaOn hL
            (isHyperbolaOn_iff.mpr ⟨hX, k₀, hp, hk_const⟩) hU hper
      obtain ⟨hE, hsub, hlim⟩ := hell hk_neg
      refine ⟨hE, fun _ ↦ ⟨k₀, hk_neg, hsub, fun s ↦ ?_⟩, fun hICF' ↦ False.elim ?_⟩
      · have hev : (fun t ↦ f t • X s) =ᶠ[𝓝[J] (-(1 / (2 * k₀)))]
            fun t ↦ Real.sqrt (2 * k₀ * t + 1) • X s := by
          filter_upwards [self_mem_nhdsWithin] with t ht; rw [(hf_form t ht).2]
        exact (hlim s (mem_univ s)).mono_left nhdsWithin_le_nhds |>.congr' hev.symm
      · exact not_homothety_cf_and_icf hX (fun s hs ↦ by rw [hk_const s hs]; exact hk0)
          hJ_open hJ_ord h0J hhe hCF hICF'
    · have hk_nonzero : ∀ s ∈ (Set.univ : Set ℝ), curvature X s ≠ 0 := fun s hs ↦ by
        obtain ⟨_, _, hk0⟩ := prop_c3p1 hX hss hs h0J
        have hk0' := hICF.curvature_ne_zero hs h0J
        rw [hk0, hf0, one_pow, div_one] at hk0'
        exact hk0'
      obtain ⟨k₀, hk0, hk_const, hf_form, _, hell, _⟩ :=
        (thm_c3t1I hX hk_nonzero hJ_open hJ_ord h0J hhe).mp hICF
      have hk_neg : k₀ < 0 := by
        rcases lt_or_gt_of_ne hk0 with hn | hp
        · exact hn
        · exfalso
          exact not_periodic_of_isHyperbolaOn hL
            (isHyperbolaOn_iff.mpr ⟨hX, k₀, hp, hk_const⟩) hU hper
      obtain ⟨hE, hsub, hlim⟩ := hell hk_neg
      refine ⟨hE, fun hCF' ↦ False.elim
          (not_homothety_cf_and_icf hX hk_nonzero hJ_open hJ_ord h0J hhe hCF' hICF),
        fun _ ↦ ⟨k₀, hk_neg, hsub, fun hJeq s ↦ ?_⟩⟩
      subst hJeq
      have hev : (fun t ↦ f t • X s) =ᶠ[atBot]
          fun t ↦ (Real.sqrt (2 * t / k₀ + 1))⁻¹ • X s := by
        filter_upwards [Iio_mem_atBot (-(k₀ / 2))] with t ht
        have hpos : 0 < 2 * t / k₀ + 1 := by
          have hm : 2 * t + k₀ < 0 := by linarith [mem_Iio.mp ht]
          rw [show 2 * t / k₀ + 1 = (2 * t + k₀) / k₀ by field_simp [hk_neg.ne]]
          exact div_pos_of_neg_of_neg hm hk_neg
        rw [(hf_form t hpos).2]
      exact (hlim s (mem_univ s)).congr' hev.symm
  · intro k₀ hk0
    obtain ⟨hE, hk_const, hU_E, hper_E, hPpos⟩ := periodicEllipse_properties hk0
    have hEsp := (isEllipseOn_iff.mp hE).1
    obtain ⟨_, hCF⟩ := thm_c3t1_maximal hEsp hk0.ne hk_const
    obtain ⟨_, hICF⟩ := thm_c3t1I_maximal hEsp hk0.ne hk_const
    exact ⟨periodicEllipse k₀, 2 * Real.pi / Real.sqrt (-2 * k₀), hPpos, hper_E, hE, hU_E, hCF,
      hICF⟩

end Papers.arxiv_2109_03677
