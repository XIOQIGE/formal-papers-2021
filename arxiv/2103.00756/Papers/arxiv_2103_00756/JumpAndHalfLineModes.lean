module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizhum Rahman, Robert Marangell, Dietmar
   Oelz, "Classification and stability analysis of polarising and depolarising travelling wave
   solutions for a model of collective cell migration", arXiv:2103.00756v1,
   https://arxiv.org/abs/2103.00756, DOI: https://doi.org/10.1016/j.amc.2022.126954. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2103_00756.AsymptoticSpectra

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Distributional Jump Condition and Positive Half-Line S1 Eigenmodes

This module formalizes under standard Lean axioms the Appendix A distributional jump derivation
across $z = 0$ and the Section 5.3 closed-form positive half-line eigenmodes and asymptotic
eigenvector $v_2$ for the S1 wave from Nizhum Rahman, Robert Marangell, and Dietmar Oelz,
*Classification and stability analysis of polarising and depolarising travelling wave solutions for
a model of collective cell migration* (`arXiv:2103.00756v1`). Negative half-line S2 modes and the
`\eqref{equ_XY_2}` repair live in `Papers.arxiv_2103_00756.HalfLineModesS2`; spectral contours
$C_1, C_2$ and the Argument Principle zero-counting bridge live in
`Papers.arxiv_2103_00756.SpectralContours`.

## Main declarations

- **Appendix A integrating factor & nascent-delta concentration across $z = 0$**:
  `integratingFactor_sub_eq_integral`, `tendsto_integral_motilityApprox_mul_deriv`,
  `tendsto_integral_motilityApprox_mul`, `tendsto_iterated_integral_motilityApprox_mul`,
  `tendsto_iterated_integral_motilityApprox_mul_of_pos`,
  `tendsto_iterated_integral_motilityApprox_mul_of_neg`, `jumpVector`, `jumpVector_of_pos`,
  `jumpVector_of_neg`.
- **Section 5.3 positive half-line closed-form S1 modes & asymptotic eigenvector $v_2$**:
  `constDensityMatrix`, `posBlock2x2`, `posMode2VecS1`, `posHalfLineSolS1`,
  `hasDerivAt_posHalfLineSolS1`, `posHalfLineSolS1_zero`, `tendsto_posHalfLineSolS1_zero_right`,
  `exists_exp_decay_posHalfLineSolS1`, `memLp_two_posHalfLineSolS1`, `evansVecXPlusS1`,
  `evansVecYPlusS1`, `posHalfLineSolS1_sub_jumpVector_eq`, `differentiableOn_evansVecYPlusS1`,
  `asymptoticEigvecS1`, `asymptoticEigvecS1_eq_nonsingular`,
  `asymptoticMatrixMinus_mulVec_asymptoticEigvecS1`, `differentiableOn_asymptoticEigvecS1`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2103.00756v1`):
- Section 5.3 (`lines 503–612`): `\eqref{eqevan1}`–`\eqref{equ_XY}` and eigenvector $v_2$.
- Appendix A (``, `lines 687–726`): integrating factor and nascent-delta limit.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Interval Real

namespace Papers.arxiv_2103_00756

/-! ### 1. Appendix A: Integrating Factor and Nascent-Delta Concentration Across `z = 0` -/

/-- Integrating-factor identity for the first-order linear ODE $\delta\rho' - C(z)\delta\rho = D(z)$
on $[-\varepsilon, \varepsilon]$: if $\Phi' = C$ and $\delta\rho' = C \delta\rho + D$ on
$[-\varepsilon, \varepsilon]$, and $D e^{-\Phi}$ is continuous on $[-\varepsilon, \varepsilon]$,
then
$$
  e^{-\Phi(\varepsilon)}\delta\rho(\varepsilon) - e^{-\Phi(-\varepsilon)}\delta\rho(-\varepsilon)
  = \int_{-\varepsilon}^{\varepsilon} D(u) e^{-\Phi(u)} \, du.
$$
-/
theorem integratingFactor_sub_eq_integral {C D δρ Φ : ℝ → ℂ} {ε : ℝ}
    (hcont : ContinuousOn (fun u ↦ D u * Complex.exp (-Φ u)) (Set.uIcc (-ε) ε))
    (hderiv : ∀ u ∈ Set.uIcc (-ε) ε,
      HasDerivAt Φ (C u) u ∧ HasDerivAt δρ (C u * δρ u + D u) u) :
    Complex.exp (-Φ ε) * δρ ε - Complex.exp (-Φ (-ε)) * δρ (-ε) =
      ∫ u in (-ε)..ε, D u * Complex.exp (-Φ u) := by
  have hprod : ∀ u ∈ Set.uIcc (-ε) ε,
      HasDerivAt (fun t ↦ Complex.exp (-Φ t) * δρ t) (D u * Complex.exp (-Φ u)) u := by
    intro u hu
    obtain ⟨hΦ, hδ⟩ := hderiv u hu
    have hexp : HasDerivAt (fun t ↦ Complex.exp (-Φ t)) (Complex.exp (-Φ u) * (-C u)) u :=
      (Complex.hasDerivAt_exp (-Φ u)).comp u hΦ.neg
    convert hexp.mul hδ using 1
    ring
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hprod hcont.intervalIntegrable

private lemma exists_strictMono_or_strictAnti_on_Icc {A : ℝ → ℝ} (hA : ContDiff ℝ 1 A)
    (hA'0 : deriv A 0 ≠ 0) :
    ∃ ε₀ > 0, (0 < deriv A 0 ∧ StrictMonoOn A (Set.Icc (-ε₀) ε₀)) ∨
      (deriv A 0 < 0 ∧ StrictAntiOn A (Set.Icc (-ε₀) ε₀)) := by
  have hcont : Continuous (deriv A) := hA.continuous_deriv le_rfl
  rcases lt_or_gt_of_ne hA'0 with hneg | hpos
  · obtain ⟨δ, hδ, hlt⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (-deriv A 0 / 2)
      (by linarith)
    refine ⟨δ / 2, by linarith, Or.inr ⟨hneg, ?_⟩⟩
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hA.continuous.continuousOn fun x hx ↦ ?_
    have hx' : |x - 0| < δ := by
      rw [sub_zero, abs_lt]
      have hxIcc := interior_subset hx
      exact ⟨by linarith [hxIcc.1], by linarith [hxIcc.2]⟩
    have hd := (Real.dist_eq _ _ ▸ hlt hx')
    linarith [abs_lt.mp hd |>.2]
  · obtain ⟨δ, hδ, hlt⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (deriv A 0 / 2)
      (by linarith)
    refine ⟨δ / 2, by linarith, Or.inl ⟨hpos, ?_⟩⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hA.continuous.continuousOn fun x hx ↦ ?_
    have hx' : |x - 0| < δ := by
      rw [sub_zero, abs_lt]
      have hxIcc := interior_subset hx
      exact ⟨by linarith [hxIcc.1], by linarith [hxIcc.2]⟩
    have hd := (Real.dist_eq _ _ ▸ hlt hx')
    linarith [abs_lt.mp hd |>.1]

private lemma integral_motilityApprox_mul_deriv_eq {A : ℝ → ℝ} {a b : ℝ}
    (hA : ContDiff ℝ 1 A) {M : ℝ → ℝ} (hM : ContDiff ℝ 1 M) :
    ∫ u in a..b, ((deriv M (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ) =
      ((M (A b) - M (A a) : ℝ) : ℂ) := by
  have hAdiff : ∀ u, HasDerivAt A (deriv A u) u := fun u ↦
    (hA.differentiable one_ne_zero u).hasDerivAt
  have hcomp_deriv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ M (A t)) (deriv M (A u) * deriv A u) u := fun u _ ↦
    (hM.differentiable one_ne_zero (A u)).hasDerivAt.comp u (hAdiff u)
  have hcomp_cont : ContinuousOn (fun u ↦ deriv M (A u) * deriv A u) (Set.uIcc a b) :=
    ((hM.continuous_deriv le_rfl).comp hA.continuous).mul (hA.continuous_deriv le_rfl)
      |>.continuousOn
  have hreal : ∫ u in a..b, deriv M (A u) * deriv A u = M (A b) - M (A a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hcomp_cont.intervalIntegrable
  have hcast :
      (fun u ↦ ((deriv M (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ)) =
        fun u ↦ ((deriv M (A u) * deriv A u : ℝ) : ℂ) := by
    ext u; push_cast; rfl
  rw [hcast, intervalIntegral.integral_ofReal, hreal]

/-- Change-of-variables concentration limit for a sequence of $C^1$ motility regularizations $M_n$
concentrating at threshold $\alpha = A(0)$ on a fixed interval $[-\varepsilon, \varepsilon]$:
$$
  \int_{-\varepsilon}^{\varepsilon} M_n'(A(u)) A'(u) \, du = M_n(A(\varepsilon)) -
  M_n(A(-\varepsilon)) \to \mathrm{sgn}(A'(0)) \in \{+1, -1\}
$$
as $n \to \infty$. -/
theorem tendsto_integral_motilityApprox_mul_deriv {A : ℝ → ℝ} {α ε : ℝ} (hε : 0 < ε)
    (hA : ContDiff ℝ 1 A) (hA0 : A 0 = α)
    (hmono : StrictMonoOn A (Set.Icc (-ε) ε) ∨ StrictAntiOn A (Set.Icc (-ε) ε))
    {M : ℕ → ℝ → ℝ} (hM : ∀ n, ContDiff ℝ 1 (M n))
    (hM_right : ∀ b, α < b → Tendsto (fun n ↦ M n b) atTop (𝓝 1))
    (hM_left : ∀ b, b < α → Tendsto (fun n ↦ M n b) atTop (𝓝 0)) :
    (∀ n, ∫ u in (-ε)..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ) =
      ((M n (A ε) - M n (A (-ε)) : ℝ) : ℂ)) ∧
    ((0 < deriv A 0 →
      Tendsto (fun n ↦ ∫ u in (-ε)..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ))
        atTop (𝓝 1)) ∧
    (deriv A 0 < 0 →
      Tendsto (fun n ↦ ∫ u in (-ε)..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ))
        atTop (𝓝 (-1)))) := by
  have hint_eq : ∀ n,
      ∫ u in (-ε)..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ) =
        ((M n (A ε) - M n (A (-ε)) : ℝ) : ℂ) := fun n ↦
    integral_motilityApprox_mul_deriv_eq hA (hM n)
  refine ⟨hint_eq, ?_, ?_⟩
  · intro hpos
    have hst : StrictMonoOn A (Set.Icc (-ε) ε) := by
      rcases hmono with hm | ha
      · exact hm
      · exfalso
        have hanti : AntitoneOn A (Set.Icc (-ε) ε) := ha.antitoneOn
        have hmem0 : (0 : ℝ) ∈ Set.Icc (-ε) ε := ⟨by linarith, by linarith⟩
        have hle : ∀ᶠ t in 𝓝[>] 0, slope A 0 t ≤ 0 := by
          filter_upwards [Ioo_mem_nhdsGT hε] with t ht
          have hmemt : t ∈ Set.Icc (-ε) ε := ⟨by linarith [ht.1], ht.2.le⟩
          rw [slope_def_field]
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti hmem0 hmemt ht.1.le))
            (by linarith [ht.1])
        have hslope' : Tendsto (slope A 0) (𝓝[>] 0) (𝓝 (deriv A 0)) := by
          have hdw := (hA.differentiable one_ne_zero 0).hasDerivAt.hasDerivWithinAt (s := Set.Ioi 0)
          exact (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hdw
        have hnonpos : deriv A 0 ≤ 0 := le_of_tendsto hslope' hle
        linarith
    have hlt : A (-ε) < α := by
      rw [← hA0]
      exact hst ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hgt : α < A ε := by
      rw [← hA0]
      exact hst ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hlim : Tendsto (fun n ↦ ((M n (A ε) - M n (A (-ε)) : ℝ) : ℂ)) atTop (𝓝 1) := by
      have hr : Tendsto (fun n ↦ M n (A ε) - M n (A (-ε))) atTop (𝓝 (1 - 0)) :=
        (hM_right (A ε) hgt).sub (hM_left (A (-ε)) hlt)
      rw [sub_zero] at hr
      simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr)
    exact hlim.congr fun n ↦ (hint_eq n).symm
  · intro hneg
    have hst : StrictAntiOn A (Set.Icc (-ε) ε) := by
      rcases hmono with hm | ha
      · exfalso
        have hmon : MonotoneOn A (Set.Icc (-ε) ε) := hm.monotoneOn
        have hmem0 : (0 : ℝ) ∈ Set.Icc (-ε) ε := ⟨by linarith, by linarith⟩
        have hge : ∀ᶠ t in 𝓝[>] 0, 0 ≤ slope A 0 t := by
          filter_upwards [Ioo_mem_nhdsGT hε] with t ht
          have hmemt : t ∈ Set.Icc (-ε) ε := ⟨by linarith [ht.1], ht.2.le⟩
          rw [slope_def_field]
          exact div_nonneg (sub_nonneg.mpr (hmon hmem0 hmemt ht.1.le)) (by linarith [ht.1])
        have hslope' : Tendsto (slope A 0) (𝓝[>] 0) (𝓝 (deriv A 0)) := by
          have hdw := (hA.differentiable one_ne_zero 0).hasDerivAt.hasDerivWithinAt (s := Set.Ioi 0)
          exact (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hdw
        have hnonneg : 0 ≤ deriv A 0 := ge_of_tendsto hslope' hge
        linarith
      · exact ha
    have hgt : α < A (-ε) := by
      rw [← hA0]
      exact hst ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hlt : A ε < α := by
      rw [← hA0]
      exact hst ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hlim : Tendsto (fun n ↦ ((M n (A ε) - M n (A (-ε)) : ℝ) : ℂ)) atTop (𝓝 (-1)) := by
      have hr : Tendsto (fun n ↦ M n (A ε) - M n (A (-ε))) atTop (𝓝 (0 - 1)) :=
        (hM_left (A ε) hlt).sub (hM_right (A (-ε)) hgt)
      rw [zero_sub] at hr
      simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr)
    exact hlim.congr fun n ↦ (hint_eq n).symm

/-- Fixed-$\varepsilon$ nascent-delta concentration limit for a sequence of monotone $C^1$ motility
regularizations $M_n$ across $z = 0$: for any $g : \mathbb{R} \to \mathbb{C}$ continuous at $0$ and
almost everywhere strongly measurable near $0$, and any $C^1$ profile $A$ with $A(0) = \alpha$ and
$A'(0) \neq 0$, for every sufficiently small $\varepsilon > 0$ we have
$$
  \lim_{n \to \infty} \int_{-\varepsilon}^{\varepsilon} M_n'(A(u)) g(u) \, du
  = \frac{g(0)}{|A'(0)|}.
$$
-/
theorem tendsto_integral_motilityApprox_mul {A : ℝ → ℝ} {g : ℝ → ℂ} {α : ℝ}
    (hA : ContDiff ℝ 1 A) (hA0 : A 0 = α) (hA'0 : deriv A 0 ≠ 0)
    (hg : ContinuousAt g 0)
    (hg_meas : ∃ r > 0, AEStronglyMeasurable g (volume.restrict (Set.Icc (-r) r)))
    {M : ℕ → ℝ → ℝ} (hM : ∀ n, ContDiff ℝ 1 (M n))
    (hM_nonneg : ∀ n a, 0 ≤ deriv (M n) a)
    (hM_right : ∀ b, α < b → Tendsto (fun n ↦ M n b) atTop (𝓝 1))
    (hM_left : ∀ b, b < α → Tendsto (fun n ↦ M n b) atTop (𝓝 0)) :
    ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ u in (-ε)..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * g u)
      atTop (𝓝 (g 0 / ((|deriv A 0| : ℝ) : ℂ))) := by
  obtain ⟨r₁, hr₁, hg_aesm⟩ := hg_meas
  obtain ⟨r₂, hr₂, hg_bnd⟩ : ∃ r₂ > 0, ∀ u ∈ Set.Icc (-r₂) r₂, ‖g u‖ ≤ ‖g 0‖ + 1 := by
    obtain ⟨δ, hδ, hlt⟩ := Metric.continuousAt_iff.mp hg 1 zero_lt_one
    refine ⟨δ / 2, by linarith, fun u hu ↦ ?_⟩
    have hu' : dist u 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h1 := norm_sub_norm_le (g u) (g 0)
    have h2 : ‖g u - g 0‖ < 1 := dist_eq_norm (g u) (g 0) ▸ hlt hu'
    linarith
  obtain ⟨ε₀, hε₀, hmono₀⟩ := exists_strictMono_or_strictAnti_on_Icc hA hA'0
  have hcont_deriv : Continuous (deriv A) := hA.continuous_deriv le_rfl
  obtain ⟨ε₁, hε₁, hderiv_lb, hsame_sign⟩ :
      ∃ ε₁ > 0, (∀ u ∈ Set.Icc (-ε₁) ε₁, |deriv A 0| / 2 ≤ |deriv A u|) ∧
        (∀ u ∈ Set.Icc (-ε₁) ε₁, 0 < deriv A 0 * deriv A u) := by
    obtain ⟨η, hη, hη_lt⟩ := Metric.continuousAt_iff.mp hcont_deriv.continuousAt (|deriv A 0| / 2)
      (half_pos (abs_pos.mpr hA'0))
    refine ⟨η / 2, by linarith, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · have hu' : |u - 0| < η := by
        rw [sub_zero, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hd : |deriv A u - deriv A 0| < |deriv A 0| / 2 := Real.dist_eq _ _ ▸ hη_lt hu'
      have htri := abs_sub_abs_le_abs_sub (deriv A 0) (deriv A u)
      rw [abs_sub_comm] at htri
      linarith
    · have hu' : |u - 0| < η := by
        rw [sub_zero, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hd : |deriv A u - deriv A 0| < |deriv A 0| / 2 := Real.dist_eq _ _ ▸ hη_lt hu'
      rcases lt_or_gt_of_ne hA'0 with hneg | hpos
      · rw [abs_of_neg hneg] at hd
        have hdu : deriv A u < 0 := by linarith [abs_lt.mp hd |>.2]
        exact mul_pos_of_neg_of_neg hneg hdu
      · rw [abs_of_pos hpos] at hd
        have hdu : 0 < deriv A u := by linarith [abs_lt.mp hd |>.1]
        exact mul_pos hpos hdu
  let r₀ := min r₁ (min r₂ (min ε₀ ε₁))
  have hr₀ : 0 < r₀ := lt_min hr₁ (lt_min hr₂ (lt_min hε₀ hε₁))
  filter_upwards [Ioo_mem_nhdsGT hr₀] with ε ⟨hε, hε_lt⟩
  have hε_r₁ : ε ≤ r₁ := hε_lt.le.trans (min_le_left _ _)
  have hε_r₂ : ε ≤ r₂ := hε_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_ε₀ : ε ≤ ε₀ := hε_lt.le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_ε₁ : ε ≤ ε₁ := hε_lt.le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hIcc_r₁ : Set.Icc (-ε) ε ⊆ Set.Icc (-r₁) r₁ := fun u hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hIcc_r₂ : Set.Icc (-ε) ε ⊆ Set.Icc (-r₂) r₂ := fun u hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hIcc_ε₀ : Set.Icc (-ε) ε ⊆ Set.Icc (-ε₀) ε₀ := fun u hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hIcc_ε₁ : Set.Icc (-ε) ε ⊆ Set.Icc (-ε₁) ε₁ := fun u hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hint_fn : ∀ {a b : ℝ}, -ε ≤ a → a ≤ b → b ≤ ε → ∀ n,
      IntervalIntegrable (fun u ↦ ((deriv (M n) (A u) : ℝ) : ℂ) * g u) volume a b := by
    intro a b ha hab hb n
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hsub : Set.Ioc a b ⊆ Set.Icc (-ε) ε := fun u hu ↦
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have haesm_M : AEStronglyMeasurable
        (fun u ↦ ((deriv (M n) (A u) : ℝ) : ℂ)) (volume.restrict (Set.Ioc a b)) :=
      (Complex.continuous_ofReal.comp
        (((hM n).continuous_deriv le_rfl).comp hA.continuous)).aestronglyMeasurable.restrict
    have haesm_g : AEStronglyMeasurable g (volume.restrict (Set.Ioc a b)) :=
      hg_aesm.mono_measure (Measure.restrict_mono (hsub.trans hIcc_r₁) le_rfl)
    have hM_cont : Continuous (fun u ↦ ‖((deriv (M n) (A u) : ℝ) : ℂ)‖) :=
      ((Complex.continuous_ofReal.comp
        (((hM n).continuous_deriv le_rfl).comp hA.continuous)).norm)
    obtain ⟨C_M, hC_M⟩ := (isCompact_Icc (a := -ε) (b := ε)).exists_bound_of_continuousOn
      hM_cont.continuousOn
    refine IntegrableOn.mono_set (t := Set.Ioc a b) ?_ le_rfl
    refine Integrable.of_bound (haesm_M.mul haesm_g) (C_M * (‖g 0‖ + 1)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have huε : u ∈ Set.Icc (-ε) ε := hsub hu
    rw [norm_mul]
    have h1 : ‖((deriv (M n) (A u) : ℝ) : ℂ)‖ ≤ C_M := by
      simpa using hC_M u huε
    have h2 : ‖g u‖ ≤ ‖g 0‖ + 1 := hg_bnd u (hIcc_r₂ huε)
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  have hreal_abs_eq : ∀ {a b : ℝ}, -ε ≤ a → a ≤ b → b ≤ ε → ∀ n,
      ∫ u in a..b, deriv (M n) (A u) * |deriv A u| = |M n (A b) - M n (A a)| := by
    intro a b ha hab hb n
    have hint_real : ∫ u in a..b, deriv (M n) (A u) * deriv A u = M n (A b) - M n (A a) := by
      have hcomp_deriv : ∀ u ∈ Set.uIcc a b,
          HasDerivAt (fun t ↦ M n (A t)) (deriv (M n) (A u) * deriv A u) u := fun u _ ↦
        ((hM n).differentiable one_ne_zero (A u)).hasDerivAt.comp u
          ((hA.differentiable one_ne_zero u).hasDerivAt)
      have hcomp_cont : ContinuousOn (fun u ↦ deriv (M n) (A u) * deriv A u) (Set.uIcc a b) :=
        (((hM n).continuous_deriv le_rfl).comp hA.continuous).mul hcont_deriv |>.continuousOn
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hcomp_cont.intervalIntegrable
    rcases lt_or_gt_of_ne hA'0 with hneg | hpos
    · have habs_eq : ∀ u ∈ Set.uIoc a b,
          deriv (M n) (A u) * |deriv A u| = -(deriv (M n) (A u) * deriv A u) := by
        intro u hu
        rw [Set.uIoc_of_le hab] at hu
        have hu1 : u ∈ Set.Icc (-ε₁) ε₁ := hIcc_ε₁ ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hdu : deriv A u < 0 := by nlinarith [hsame_sign u hu1]
        rw [abs_of_neg hdu]; ring
      have hval : ∫ u in a..b, deriv (M n) (A u) * |deriv A u| = -(M n (A b) - M n (A a)) := by
        rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ habs_eq u hu),
          intervalIntegral.integral_neg, hint_real]
      have hnn : 0 ≤ -(M n (A b) - M n (A a)) := by
        rw [← hval]
        exact intervalIntegral.integral_nonneg hab fun u _ ↦
          mul_nonneg (hM_nonneg n (A u)) (abs_nonneg _)
      rw [hval, abs_of_nonpos (by linarith)]
    · have habs_eq : ∀ u ∈ Set.uIoc a b,
          deriv (M n) (A u) * |deriv A u| = deriv (M n) (A u) * deriv A u := by
        intro u hu
        rw [Set.uIoc_of_le hab] at hu
        have hu1 : u ∈ Set.Icc (-ε₁) ε₁ := hIcc_ε₁ ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hdu : 0 < deriv A u := by nlinarith [hsame_sign u hu1]
        rw [abs_of_pos hdu]
      have hval : ∫ u in a..b, deriv (M n) (A u) * |deriv A u| = M n (A b) - M n (A a) := by
        rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ habs_eq u hu), hint_real]
      have hnn : 0 ≤ M n (A b) - M n (A a) := by
        rw [← hval]
        exact intervalIntegral.integral_nonneg hab fun u _ ↦
          mul_nonneg (hM_nonneg n (A u)) (abs_nonneg _)
      rw [hval, abs_of_nonneg hnn]
  have htail_bound : ∀ {a b : ℝ}, -ε ≤ a → a ≤ b → b ≤ ε → ∀ n,
      ‖∫ u in a..b, ((deriv (M n) (A u) : ℝ) : ℂ) * g u‖ ≤
        ((‖g 0‖ + 1) / (|deriv A 0| / 2)) * |M n (A b) - M n (A a)| := by
    intro a b ha hab hb n
    let C : ℝ := (‖g 0‖ + 1) / (|deriv A 0| / 2)
    have hnorm_u : ∀ u ∈ Set.Ioc a b,
        ‖((deriv (M n) (A u) : ℝ) : ℂ) * g u‖ ≤ C * (deriv (M n) (A u) * |deriv A u|) := by
      intro u hu
      have huε : u ∈ Set.Icc (-ε) ε := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hgu : ‖g u‖ ≤ ‖g 0‖ + 1 := hg_bnd u (hIcc_r₂ huε)
      have hAu : |deriv A 0| / 2 ≤ |deriv A u| := hderiv_lb u (hIcc_ε₁ huε)
      have hhalf : 0 < |deriv A 0| / 2 := half_pos (abs_pos.mpr hA'0)
      have hdiv : ‖g u‖ ≤ C * |deriv A u| := by
        have hmul : ‖g u‖ * (|deriv A 0| / 2) ≤ (‖g 0‖ + 1) * |deriv A u| :=
          mul_le_mul hgu hAu (by positivity) (by positivity)
        rw [show C * |deriv A u| = (‖g 0‖ + 1) * |deriv A u| / (|deriv A 0| / 2) by
          simp only [C]; ring]
        exact (le_div_iff₀ hhalf).mpr hmul
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hM_nonneg n (A u))]
      calc
        deriv (M n) (A u) * ‖g u‖ ≤ deriv (M n) (A u) * (C * |deriv A u|) :=
          mul_le_mul_of_nonneg_left hdiv (hM_nonneg n (A u))
        _ = C * (deriv (M n) (A u) * |deriv A u|) := by ring
    have hint_rhs : IntervalIntegrable (fun u ↦ C * (deriv (M n) (A u) * |deriv A u|)) volume a b :=
      (((((hM n).continuous_deriv le_rfl).comp hA.continuous).mul
        hcont_deriv.abs).const_mul C).intervalIntegrable a b
    calc
      ‖∫ u in a..b, ((deriv (M n) (A u) : ℝ) : ℂ) * g u‖
        ≤ ∫ u in a..b, C * (deriv (M n) (A u) * |deriv A u|) :=
            intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ hnorm_u) hint_rhs
      _ = C * |M n (A b) - M n (A a)| := by
            rw [intervalIntegral.integral_const_mul, hreal_abs_eq ha hab hb n]
  rw [Metric.tendsto_atTop]
  intro η hη
  have hquo_cont : ContinuousAt (fun u ↦ g u / ((deriv A u : ℝ) : ℂ)) 0 :=
    hg.div (Complex.continuous_ofReal.continuousAt.comp hcont_deriv.continuousAt)
      (Complex.ofReal_ne_zero.mpr hA'0)
  obtain ⟨δ₀, hδ₀, hδ₀_lt⟩ := Metric.continuousAt_iff.mp hquo_cont (η / 8) (by linarith)
  let δ := min (ε / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hmono_δ : StrictMonoOn A (Set.Icc (-δ) δ) ∨ StrictAntiOn A (Set.Icc (-δ) δ) := by
    have hsub : Set.Icc (-δ) δ ⊆ Set.Icc (-ε₀) ε₀ := fun u hu ↦
      ⟨by linarith [hu.1, hδ_lt_ε, hε_ε₀], by linarith [hu.2, hδ_lt_ε, hε_ε₀]⟩
    rcases hmono₀ with ⟨_, hm⟩ | ⟨_, ha⟩
    · exact Or.inl (hm.mono hsub)
    · exact Or.inr (ha.mono hsub)
  have hmono_ε : StrictMonoOn A (Set.Icc (-ε) ε) ∨ StrictAntiOn A (Set.Icc (-ε) ε) := by
    rcases hmono₀ with ⟨_, hm⟩ | ⟨_, ha⟩
    · exact Or.inl (hm.mono hIcc_ε₀)
    · exact Or.inr (ha.mono hIcc_ε₀)
  have hlim_neg_tail : Tendsto (fun n ↦ M n (A (-δ)) - M n (A (-ε))) atTop (𝓝 0) := by
    rcases hmono_ε with hm | ha
    · have h1 : A (-ε) < α := by
        rw [← hA0]
        exact hm ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have h2 : A (-δ) < α := by
        rw [← hA0]
        exact hm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      simpa using (hM_left (A (-δ)) h2).sub (hM_left (A (-ε)) h1)
    · have h1 : α < A (-ε) := by
        rw [← hA0]
        exact ha ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have h2 : α < A (-δ) := by
        rw [← hA0]
        exact ha ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      simpa using (hM_right (A (-δ)) h2).sub (hM_right (A (-ε)) h1)
  have hlim_pos_tail : Tendsto (fun n ↦ M n (A ε) - M n (A δ)) atTop (𝓝 0) := by
    rcases hmono_ε with hm | ha
    · have h1 : α < A ε := by
        rw [← hA0]
        exact hm ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ hε
      have h2 : α < A δ := by
        rw [← hA0]
        exact hm ⟨by linarith, by linarith⟩ ⟨by linarith, hδ_lt_ε.le⟩ hδ_pos
      simpa using (hM_right (A ε) h1).sub (hM_right (A δ) h2)
    · have h1 : A ε < α := by
        rw [← hA0]
        exact ha ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ hε
      have h2 : A δ < α := by
        rw [← hA0]
        exact ha ⟨by linarith, by linarith⟩ ⟨by linarith, hδ_lt_ε.le⟩ hδ_pos
      simpa using (hM_left (A ε) h1).sub (hM_left (A δ) h2)
  let sgn : ℂ := if 0 < deriv A 0 then 1 else -1
  have hlim_mid_deriv : Tendsto
      (fun n ↦ ∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ))
      atTop (𝓝 sgn) := by
    have htd := (tendsto_integral_motilityApprox_mul_deriv hδ_pos hA hA0 hmono_δ hM hM_right
      hM_left).2
    rcases lt_or_gt_of_ne hA'0 with hneg | hpos
    · simpa [sgn, not_lt.mpr hneg.le] using htd.2 hneg
    · simpa [sgn, hpos] using htd.1 hpos
  have hlim_mid_abs : Tendsto (fun n ↦ |M n (A δ) - M n (A (-δ))|) atTop (𝓝 1) := by
    have hnorm : Tendsto
        (fun n ↦ ‖∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ)‖)
        atTop (𝓝 ‖sgn‖) := hlim_mid_deriv.norm
    have hsgn1 : ‖sgn‖ = 1 := by simp only [sgn]; split_ifs <;> simp
    rw [hsgn1] at hnorm
    refine hnorm.congr fun n ↦ ?_
    rw [(tendsto_integral_motilityApprox_mul_deriv hδ_pos hA hA0 hmono_δ hM hM_right hM_left).1 n,
      Complex.norm_real, Real.norm_eq_abs]
  let C : ℝ := (‖g 0‖ + 1) / (|deriv A 0| / 2)
  have hev1 : ∀ᶠ n in atTop, C * |M n (A (-δ)) - M n (A (-ε))| < η / 4 := by
    have htd : Tendsto (fun n ↦ C * |M n (A (-δ)) - M n (A (-ε))|) atTop (𝓝 0) := by
      simpa using (hlim_neg_tail.abs.const_mul C)
    exact htd.eventually (gt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ n in atTop, C * |M n (A ε) - M n (A δ)| < η / 4 := by
    have htd : Tendsto (fun n ↦ C * |M n (A ε) - M n (A δ)|) atTop (𝓝 0) := by
      simpa using (hlim_pos_tail.abs.const_mul C)
    exact htd.eventually (gt_mem_nhds (by linarith))
  have hev3 : ∀ᶠ n in atTop, |M n (A δ) - M n (A (-δ))| < 2 :=
    hlim_mid_abs.eventually (gt_mem_nhds one_lt_two)
  have htarget_eq : (g 0 / ((deriv A 0 : ℝ) : ℂ)) * sgn = g 0 / ((|deriv A 0| : ℝ) : ℂ) := by
    rcases lt_or_gt_of_ne hA'0 with hneg | hpos
    · simp only [sgn, ite_eq_right (not_lt.mpr hneg.le), abs_of_neg hneg]
      push_cast; ring
    · simp only [sgn, ite_eq_left hpos, abs_of_pos hpos]
      ring
  have hev4 : ∀ᶠ n in atTop,
      ‖(g 0 / ((deriv A 0 : ℝ) : ℂ)) *
          (∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ)) -
        g 0 / ((|deriv A 0| : ℝ) : ℂ)‖ < η / 4 := by
    have htd : Tendsto
        (fun n ↦ (g 0 / ((deriv A 0 : ℝ) : ℂ)) *
          (∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ)))
        atTop (𝓝 (g 0 / ((|deriv A 0| : ℝ) : ℂ))) := by
      rw [← htarget_eq]
      exact hlim_mid_deriv.const_mul _
    rw [Metric.tendsto_atTop] at htd
    obtain ⟨N₀, hN₀⟩ := htd (η / 4) (by linarith)
    exact eventually_atTop.mpr ⟨N₀, fun n hn ↦ by simpa [dist_eq_norm] using hN₀ n hn⟩
  obtain ⟨N, hN⟩ := (hev1.and (hev2.and (hev3.and hev4))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hN n hn
  have hsplit1 :
      (∫ u in (-ε)..(-δ), ((deriv (M n) (A u) : ℝ) : ℂ) * g u) +
          (∫ u in (-δ)..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * g u) =
        ∫ u in (-ε)..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * g u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint_fn le_rfl (by linarith) (by linarith) n)
      (hint_fn (by linarith) (by linarith) le_rfl n)
  have hsplit2 :
      (∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * g u) +
          (∫ u in δ..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * g u) =
        ∫ u in (-δ)..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * g u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint_fn (by linarith) (by linarith) (by linarith) n)
      (hint_fn (by linarith) hδ_lt_ε.le le_rfl n)
  have hmid_diff :
      ‖(∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * g u) -
          (g 0 / ((deriv A 0 : ℝ) : ℂ)) *
            (∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ))‖ ≤
        (η / 8) * |M n (A δ) - M n (A (-δ))| := by
    have hcont_d : ContinuousOn
        (fun u ↦ ((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ))
        (Set.uIcc (-δ) δ) :=
      ((Complex.continuous_ofReal.comp
        (((hM n).continuous_deriv le_rfl).comp hA.continuous)).mul
        (Complex.continuous_ofReal.comp hcont_deriv)).continuousOn
    have hint_d : IntervalIntegrable
        (fun u ↦ (g 0 / ((deriv A 0 : ℝ) : ℂ)) *
          (((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ)))
        volume (-δ) δ :=
      (hcont_d.const_mul _).intervalIntegrable
    have hsub_eq :
        (∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * g u) -
            (g 0 / ((deriv A 0 : ℝ) : ℂ)) *
              (∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ)) =
          ∫ u in (-δ)..δ, (((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ)) *
            (g u / ((deriv A u : ℝ) : ℂ) - g 0 / ((deriv A 0 : ℝ) : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hint_fn (by linarith) (by linarith) (by linarith) n)
          hint_d]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hu
      have hu1 : u ∈ Set.Icc (-ε₁) ε₁ := hIcc_ε₁
        ⟨by linarith [hu.1, hδ_lt_ε], by linarith [hu.2, hδ_lt_ε]⟩
      have hs := hsame_sign u hu1
      have hdu_real : deriv A u ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hs; exact hs.false
      have hdu : ((deriv A u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdu_real
      field_simp [hdu]
    rw [hsub_eq]
    have hnorm_mid : ∀ u ∈ Set.Ioc (-δ) δ,
        ‖(((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ)) *
            (g u / ((deriv A u : ℝ) : ℂ) - g 0 / ((deriv A 0 : ℝ) : ℂ))‖ ≤
          (η / 8) * (deriv (M n) (A u) * |deriv A u|) := by
      intro u hu
      have hu_lt : dist u 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hu.1, min_le_right (ε / 2) (δ₀ / 2)],
          by linarith [hu.2, min_le_right (ε / 2) (δ₀ / 2)]⟩
      have hq : ‖g u / ((deriv A u : ℝ) : ℂ) - g 0 / ((deriv A 0 : ℝ) : ℂ)‖ ≤ η / 8 := by
        have hdt := hδ₀_lt hu_lt
        rw [dist_eq_norm] at hdt
        exact hdt.le
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (hM_nonneg n (A u))]
      calc
        deriv (M n) (A u) * |deriv A u| *
            ‖g u / ((deriv A u : ℝ) : ℂ) - g 0 / ((deriv A 0 : ℝ) : ℂ)‖
          ≤ deriv (M n) (A u) * |deriv A u| * (η / 8) :=
            mul_le_mul_of_nonneg_left hq (mul_nonneg (hM_nonneg n (A u)) (abs_nonneg _))
        _ = (η / 8) * (deriv (M n) (A u) * |deriv A u|) := by ring
    have hint_rhs : IntervalIntegrable (fun u ↦ (η / 8) * (deriv (M n) (A u) * |deriv A u|))
        volume (-δ) δ :=
      (((((hM n).continuous_deriv le_rfl).comp hA.continuous).mul
        hcont_deriv.abs).const_mul (η / 8)).intervalIntegrable (-δ) δ
    calc
      ‖∫ u in (-δ)..δ, (((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ)) *
            (g u / ((deriv A u : ℝ) : ℂ) - g 0 / ((deriv A 0 : ℝ) : ℂ))‖
        ≤ ∫ u in (-δ)..δ, (η / 8) * (deriv (M n) (A u) * |deriv A u|) :=
            intervalIntegral.norm_integral_le_of_norm_le (by linarith) (ae_of_all _ hnorm_mid)
              hint_rhs
      _ = (η / 8) * |M n (A δ) - M n (A (-δ))| := by
            rw [intervalIntegral.integral_const_mul,
              hreal_abs_eq (by linarith) (by linarith) (by linarith) n]
  have hb1 : ‖∫ u in (-ε)..(-δ), ((deriv (M n) (A u) : ℝ) : ℂ) * g u‖ < η / 4 :=
    (htail_bound le_rfl (by linarith) (by linarith) n).trans_lt h1
  have hb2 : ‖∫ u in δ..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * g u‖ < η / 4 :=
    (htail_bound (by linarith) hδ_lt_ε.le le_rfl n).trans_lt h2
  have hb3 : ‖(∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * g u) -
      (g 0 / ((deriv A 0 : ℝ) : ℂ)) *
        (∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ))‖ < η / 4 := by
    have := hmid_diff.trans_lt (mul_lt_mul_of_pos_left h3 (by linarith))
    linarith
  rw [dist_eq_norm, ← hsplit1, ← hsplit2]
  have hrearr :
      (∫ u in (-ε)..(-δ), ((deriv (M n) (A u) : ℝ) : ℂ) * g u) +
          ((∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * g u) +
            (∫ u in δ..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * g u)) -
          g 0 / ((|deriv A 0| : ℝ) : ℂ) =
        (∫ u in (-ε)..(-δ), ((deriv (M n) (A u) : ℝ) : ℂ) * g u) +
          (∫ u in δ..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * g u) +
          ((∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * g u) -
            (g 0 / ((deriv A 0 : ℝ) : ℂ)) *
              (∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ))) +
          ((g 0 / ((deriv A 0 : ℝ) : ℂ)) *
            (∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ)) -
            g 0 / ((|deriv A 0| : ℝ) : ℂ)) := by ring
  rw [hrearr]
  have hn1 := norm_add_le
    ((∫ u in (-ε)..(-δ), ((deriv (M n) (A u) : ℝ) : ℂ) * g u) +
      (∫ u in δ..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * g u) +
      ((∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * g u) -
        (g 0 / ((deriv A 0 : ℝ) : ℂ)) *
          (∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ))))
    ((g 0 / ((deriv A 0 : ℝ) : ℂ)) *
      (∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ)) -
      g 0 / ((|deriv A 0| : ℝ) : ℂ))
  have hn2 := norm_add_le
    ((∫ u in (-ε)..(-δ), ((deriv (M n) (A u) : ℝ) : ℂ) * g u) +
      (∫ u in δ..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * g u))
    ((∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * g u) -
      (g 0 / ((deriv A 0 : ℝ) : ℂ)) *
        (∫ u in (-δ)..δ, ((deriv (M n) (A u) : ℝ) : ℂ) * ((deriv A u : ℝ) : ℂ)))
  have hn3 := norm_add_le
    (∫ u in (-ε)..(-δ), ((deriv (M n) (A u) : ℝ) : ℂ) * g u)
    (∫ u in δ..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * g u)
  linarith

/-- Iterated concentration limit for a sequence of monotone $C^1$ motility regularizations $M_n$
across $z = 0$:
$$
  \lim_{\varepsilon \to 0^+} \lim_{n \to \infty}
    \int_{-\varepsilon}^{\varepsilon} M_n'(A(u)) g(u) \, du = \frac{g(0)}{|A'(0)|}.
$$
-/
theorem tendsto_iterated_integral_motilityApprox_mul {A : ℝ → ℝ} {g : ℝ → ℂ} {α : ℝ}
    (hA : ContDiff ℝ 1 A) (hA0 : A 0 = α) (hA'0 : deriv A 0 ≠ 0)
    (hg : ContinuousAt g 0)
    (hg_meas : ∃ r > 0, AEStronglyMeasurable g (volume.restrict (Set.Icc (-r) r)))
    {M : ℕ → ℝ → ℝ} (hM : ∀ n, ContDiff ℝ 1 (M n))
    (hM_nonneg : ∀ n a, 0 ≤ deriv (M n) a)
    (hM_right : ∀ b, α < b → Tendsto (fun n ↦ M n b) atTop (𝓝 1))
    (hM_left : ∀ b, b < α → Tendsto (fun n ↦ M n b) atTop (𝓝 0)) :
    Tendsto
      (fun ε ↦ limUnder atTop (fun n ↦ ∫ u in (-ε)..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * g u))
      (𝓝[>] 0) (𝓝 (g 0 / ((|deriv A 0| : ℝ) : ℂ))) := by
  have hev := tendsto_integral_motilityApprox_mul hA hA0 hA'0 hg hg_meas hM hM_nonneg hM_right
    hM_left
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with ε hε
  exact hε.limUnder_eq.symm

/-- Iterated concentration limit when $A'(0) > 0$ (Appendix A), yielding $g(0) / A'(0)$. -/
theorem tendsto_iterated_integral_motilityApprox_mul_of_pos {A : ℝ → ℝ} {g : ℝ → ℂ} {α : ℝ}
    (hA : ContDiff ℝ 1 A) (hA0 : A 0 = α) (hA'0 : 0 < deriv A 0)
    (hg : ContinuousAt g 0)
    (hg_meas : ∃ r > 0, AEStronglyMeasurable g (volume.restrict (Set.Icc (-r) r)))
    {M : ℕ → ℝ → ℝ} (hM : ∀ n, ContDiff ℝ 1 (M n))
    (hM_nonneg : ∀ n a, 0 ≤ deriv (M n) a)
    (hM_right : ∀ b, α < b → Tendsto (fun n ↦ M n b) atTop (𝓝 1))
    (hM_left : ∀ b, b < α → Tendsto (fun n ↦ M n b) atTop (𝓝 0)) :
    Tendsto
      (fun ε ↦ limUnder atTop (fun n ↦ ∫ u in (-ε)..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * g u))
      (𝓝[>] 0) (𝓝 (g 0 / ((deriv A 0 : ℝ) : ℂ))) := by
  simpa [abs_of_pos hA'0] using
    tendsto_iterated_integral_motilityApprox_mul hA hA0 hA'0.ne' hg hg_meas hM hM_nonneg
      hM_right hM_left

/-- Iterated concentration limit when $A'(0) < 0$ (Appendix B), yielding $-g(0) / A'(0)$. -/
theorem tendsto_iterated_integral_motilityApprox_mul_of_neg {A : ℝ → ℝ} {g : ℝ → ℂ} {α : ℝ}
    (hA : ContDiff ℝ 1 A) (hA0 : A 0 = α) (hA'0 : deriv A 0 < 0)
    (hg : ContinuousAt g 0)
    (hg_meas : ∃ r > 0, AEStronglyMeasurable g (volume.restrict (Set.Icc (-r) r)))
    {M : ℕ → ℝ → ℝ} (hM : ∀ n, ContDiff ℝ 1 (M n))
    (hM_nonneg : ∀ n a, 0 ≤ deriv (M n) a)
    (hM_right : ∀ b, α < b → Tendsto (fun n ↦ M n b) atTop (𝓝 1))
    (hM_left : ∀ b, b < α → Tendsto (fun n ↦ M n b) atTop (𝓝 0)) :
    Tendsto
      (fun ε ↦ limUnder atTop (fun n ↦ ∫ u in (-ε)..ε, ((deriv (M n) (A u) : ℝ) : ℂ) * g u))
      (𝓝[>] 0) (𝓝 (-g 0 / ((deriv A 0 : ℝ) : ℂ))) := by
  have h := tendsto_iterated_integral_motilityApprox_mul hA hA0 hA'0.ne hg hg_meas hM hM_nonneg
    hM_right hM_left
  rwa [abs_of_neg hA'0, Complex.ofReal_neg, div_neg, ← neg_div] at h

/-- Distributional jump vector at $z = 0$ across the active motility threshold $a = \alpha$:
$(\delta a(0) / (\kappa |A'(0)|)) \cdot (R(0)^3, R(0) s, 0)^T$. -/
noncomputable def jumpVector (s κ R0 A'0 : ℝ) (da0 : ℂ) : Fin 3 → ℂ :=
  (da0 / ((κ : ℂ) * ((|A'0| : ℝ) : ℂ))) • ![(R0 : ℂ) ^ 3, ((R0 * s : ℝ) : ℂ), 0]

theorem jumpVector_def (s κ R0 A'0 : ℝ) (da0 : ℂ) :
    jumpVector s κ R0 A'0 da0 =
      (da0 / ((κ : ℂ) * ((|A'0| : ℝ) : ℂ))) • ![(R0 : ℂ) ^ 3, ((R0 * s : ℝ) : ℂ), 0] := by rfl

/-- When $A'(0) > 0$ (such as S1), `jumpVector` simplifies to $(\delta a(0) / (\kappa A'(0)))
\cdot (R(0)^3, R(0) s, 0)^T$. -/
theorem jumpVector_of_pos {s κ R0 A'0 : ℝ} (hA'0 : 0 < A'0) (da0 : ℂ) :
    jumpVector s κ R0 A'0 da0 =
      (da0 / ((κ : ℂ) * (A'0 : ℂ))) • ![(R0 : ℂ) ^ 3, ((R0 * s : ℝ) : ℂ), 0] := by
  rw [jumpVector_def, abs_of_pos hA'0]

/-- When $A'(0) < 0$ (such as S2), `jumpVector` simplifies to $(-\delta a(0) / (\kappa A'(0)))
\cdot (R(0)^3, R(0) s, 0)^T$. -/
theorem jumpVector_of_neg {s κ R0 A'0 : ℝ} (hA'0 : A'0 < 0) (da0 : ℂ) :
    jumpVector s κ R0 A'0 da0 =
      (-da0 / ((κ : ℂ) * (A'0 : ℂ))) • ![(R0 : ℂ) ^ 3, ((R0 * s : ℝ) : ℂ), 0] := by
  rw [jumpVector_def, abs_of_neg hA'0, Complex.ofReal_neg, mul_neg, div_neg, ← neg_div]

/-! ### 2. Section 5.3: Positive Half-Line S1 Solutions and Asymptotic Eigenvector `v₂` -/

/-- Constant-density region matrix $A(z, \zeta)$ (`\eqref{eqevan1}`), valid on $z > 0$ for S1 ($s
< 0$) and on $z < 0$ for S2 ($1 < s$). -/
noncomputable def constDensityMatrix (α s κ : ℝ) (ζ : ℂ) (z : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -(s : ℂ) ^ 3 / ((κ : ℂ) * ((s : ℂ) - 1) ^ 3), 0;
     (1 / (s : ℂ) - 1) * ζ, (s : ℂ) ^ 2 / ((κ : ℂ) * (1 - (s : ℂ))), 0;
     0, (((α - 1) / (s - 1) * Real.exp (z / (s - 1)) - 1 : ℝ) : ℂ) / ((s : ℂ) - 1),
       (ζ + 1) / ((s : ℂ) - 1)]

theorem constDensityMatrix_def (α s κ : ℝ) (ζ : ℂ) (z : ℝ) :
    constDensityMatrix α s κ ζ z =
      !![0, -(s : ℂ) ^ 3 / ((κ : ℂ) * ((s : ℂ) - 1) ^ 3), 0;
         (1 / (s : ℂ) - 1) * ζ, (s : ℂ) ^ 2 / ((κ : ℂ) * (1 - (s : ℂ))), 0;
         0, (((α - 1) / (s - 1) * Real.exp (z / (s - 1)) - 1 : ℝ) : ℂ) / ((s : ℂ) - 1),
           (ζ + 1) / ((s : ℂ) - 1)] := by rfl

/-- Upper-left `2 × 2` constant-coefficient block of `constDensityMatrix` (`\eqref{eqevan2}`). -/
noncomputable def posBlock2x2 (s κ : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -(s : ℂ) ^ 3 / ((κ : ℂ) * ((s : ℂ) - 1) ^ 3);
     (1 / (s : ℂ) - 1) * ζ, (s : ℂ) ^ 2 / ((κ : ℂ) * (1 - (s : ℂ)))]

theorem posBlock2x2_def (s κ : ℝ) (ζ : ℂ) :
    posBlock2x2 s κ ζ =
      !![0, -(s : ℂ) ^ 3 / ((κ : ℂ) * ((s : ℂ) - 1) ^ 3);
         (1 / (s : ℂ) - 1) * ζ, (s : ℂ) ^ 2 / ((κ : ℂ) * (1 - (s : ℂ)))] := by rfl

/-- Stable `2`-vector mode of `posBlock2x2` corresponding to $\mu_3^+$ (`\eqref{eqevan3}`). -/
noncomputable def posMode2VecS1 (s κ : ℝ) (ζ : ℂ) : Fin 2 → ℂ :=
  ![(s : ℂ) ^ 2 * (-(s : ℂ) + principalSqrt (spectralDisc s κ ζ)) /
      (((s : ℂ) - 1) ^ 2 * (κ : ℂ)),
    2 * ζ]

theorem posMode2VecS1_def (s κ : ℝ) (ζ : ℂ) :
    posMode2VecS1 s κ ζ =
      ![(s : ℂ) ^ 2 * (-(s : ℂ) + principalSqrt (spectralDisc s κ ζ)) /
          (((s : ℂ) - 1) ^ 2 * (κ : ℂ)), 2 * ζ] := by rfl

/-- `posMode2VecS1 s κ ζ` is an eigenvector of `posBlock2x2 s κ ζ` with eigenvalue
`spatialEigPlus3 s κ ζ`. -/
theorem posBlock2x2_mulVec_posMode2VecS1 {s κ : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hκ : κ ≠ 0)
    (ζ : ℂ) :
    Matrix.mulVec (posBlock2x2 s κ ζ) (posMode2VecS1 s κ ζ) =
      spatialEigPlus3 s κ ζ • posMode2VecS1 s κ ζ := by
  have hs0c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have hs1c : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs1)
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hsq : (principalSqrt (spectralDisc s κ ζ)) ^ 2 = (s : ℂ) ^ 2 + 4 * (κ : ℂ) * ζ := by
    rw [sq_principalSqrt, spectralDisc_def]
  ext i
  rw [posBlock2x2_def, posMode2VecS1_def, spatialEigPlus3_def]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      zero_mul, zero_add]
    rw [show 1 - (s : ℂ) = -((s : ℂ) - 1) by ring]
    field_simp [hs1c, hκc]
    have hmul :
        ((s : ℂ) + principalSqrt (spectralDisc s κ ζ)) *
            (-(s : ℂ) + principalSqrt (spectralDisc s κ ζ)) =
          (principalSqrt (spectralDisc s κ ζ)) ^ 2 - (s : ℂ) ^ 2 := by ring
    rw [hmul, hsq]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    rw [show 1 - (s : ℂ) = -((s : ℂ) - 1) by ring]
    field_simp [hs0c, hs1c, hκc]
    ring

/-- Explicit positive half-line solution $y(z)$ on $z > 0$ of $y' = A(z, \zeta) y$ for S1. -/
noncomputable def posHalfLineSolS1 (α s κ : ℝ) (ζ C₁ C₃ : ℂ) (z : ℝ) : Fin 3 → ℂ :=
  ![C₃ * posMode2VecS1 s κ ζ 0 * Complex.exp (spatialEigPlus3 s κ ζ * (z : ℂ)),
    C₃ * (2 * ζ) * Complex.exp (spatialEigPlus3 s κ ζ * (z : ℂ)),
    C₁ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) +
      (2 * ζ / ((s : ℂ) - 1)) * C₃ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
        ∫ u in (0 : ℝ)..z, Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
            ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))]

theorem posHalfLineSolS1_def (α s κ : ℝ) (ζ C₁ C₃ : ℂ) (z : ℝ) :
    posHalfLineSolS1 α s κ ζ C₁ C₃ z =
      ![C₃ * posMode2VecS1 s κ ζ 0 * Complex.exp (spatialEigPlus3 s κ ζ * (z : ℂ)),
        C₃ * (2 * ζ) * Complex.exp (spatialEigPlus3 s κ ζ * (z : ℂ)),
        C₁ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) +
          (2 * ζ / ((s : ℂ) - 1)) * C₃ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
            ∫ u in (0 : ℝ)..z,
              Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))] := by rfl

theorem hasDerivAt_complex_exp_mul (c : ℂ) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (z : ℂ))) z := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c z := by
    have hid := (hasDerivAt_id z).ofReal_comp
    simpa using hid.const_mul c
  have hcomp := (Complex.hasDerivAt_exp (c * (z : ℂ))).comp z hlin
  simpa [Function.comp_def, mul_comm] using hcomp

/-- Global ODE verification: `posHalfLineSolS1 α s κ ζ C₁ C₃` solves $y' = A(z, \zeta) y$ on all
of $\mathbb{R}$ whenever $s \neq 0, s \neq 1, \kappa \neq 0$. -/
theorem hasDerivAt_posHalfLineSolS1 {α s κ : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hκ : κ ≠ 0)
    (ζ C₁ C₃ : ℂ) (z : ℝ) :
    HasDerivAt (posHalfLineSolS1 α s κ ζ C₁ C₃)
      (Matrix.mulVec (constDensityMatrix α s κ ζ z) (posHalfLineSolS1 α s κ ζ C₁ C₃ z)) z := by
  have hvec := posBlock2x2_mulVec_posMode2VecS1 hs0 hs1 hκ ζ
  have hrow0 := congrFun hvec 0
  have hrow1 := congrFun hvec 1
  simp only [posBlock2x2_def, posMode2VecS1_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul] at hrow0 hrow1
  have hd0 : HasDerivAt (fun t ↦ posHalfLineSolS1 α s κ ζ C₁ C₃ t 0)
      ((Matrix.mulVec (constDensityMatrix α s κ ζ z) (posHalfLineSolS1 α s κ ζ C₁ C₃ z)) 0) z := by
    have hraw := (hasDerivAt_complex_exp_mul (spatialEigPlus3 s κ ζ) z).const_mul
      (C₃ * posMode2VecS1 s κ ζ 0)
    refine hraw.congr_deriv ?_
    rw [constDensityMatrix_def, posHalfLineSolS1_def, posMode2VecS1_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.sum_univ_three, zero_mul, zero_add, add_zero]
    have h0eq :
        -(s : ℂ) ^ 3 / ((κ : ℂ) * ((s : ℂ) - 1) ^ 3) *
            (C₃ * (2 * ζ) * Complex.exp (spatialEigPlus3 s κ ζ * (z : ℂ))) =
          C₃ * ((spatialEigPlus3 s κ ζ) *
            ((s : ℂ) ^ 2 * (-(s : ℂ) + principalSqrt (spectralDisc s κ ζ)) /
              (((s : ℂ) - 1) ^ 2 * (κ : ℂ)))) *
            Complex.exp (spatialEigPlus3 s κ ζ * (z : ℂ)) := by
      rw [← hrow0]
      ring
    simpa [posMode2VecS1_def, mul_assoc, mul_left_comm, mul_comm] using h0eq.symm
  have hd1 : HasDerivAt (fun t ↦ posHalfLineSolS1 α s κ ζ C₁ C₃ t 1)
      ((Matrix.mulVec (constDensityMatrix α s κ ζ z) (posHalfLineSolS1 α s κ ζ C₁ C₃ z)) 1) z := by
    have hraw := (hasDerivAt_complex_exp_mul (spatialEigPlus3 s κ ζ) z).const_mul (C₃ * (2 * ζ))
    refine hraw.congr_deriv ?_
    rw [constDensityMatrix_def, posHalfLineSolS1_def, posMode2VecS1_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.sum_univ_three, zero_mul, add_zero]
    have h1eq :
        (1 / (s : ℂ) - 1) * ζ *
              (C₃ *
                ((s : ℂ) ^ 2 * (-(s : ℂ) + principalSqrt (spectralDisc s κ ζ)) /
                  (((s : ℂ) - 1) ^ 2 * (κ : ℂ))) *
                Complex.exp (spatialEigPlus3 s κ ζ * (z : ℂ))) +
            (s : ℂ) ^ 2 / ((κ : ℂ) * (1 - (s : ℂ))) *
              (C₃ * (2 * ζ) * Complex.exp (spatialEigPlus3 s κ ζ * (z : ℂ))) =
          C₃ * (spatialEigPlus3 s κ ζ * (2 * ζ)) *
            Complex.exp (spatialEigPlus3 s κ ζ * (z : ℂ)) := by
      calc
        _ = C₃ * (((1 / (s : ℂ) - 1) * ζ *
              ((s : ℂ) ^ 2 * (-(s : ℂ) + principalSqrt (spectralDisc s κ ζ)) /
                (((s : ℂ) - 1) ^ 2 * (κ : ℂ))) +
              (s : ℂ) ^ 2 / ((κ : ℂ) * (1 - (s : ℂ))) * (2 * ζ))) *
            Complex.exp (spatialEigPlus3 s κ ζ * (z : ℂ)) := by ring
        _ = C₃ * (spatialEigPlus3 s κ ζ * (2 * ζ)) *
            Complex.exp (spatialEigPlus3 s κ ζ * (z : ℂ)) := by rw [hrow1]
    simpa [mul_assoc, mul_left_comm, mul_comm] using h1eq.symm
  have hd2 : HasDerivAt (fun t ↦ posHalfLineSolS1 α s κ ζ C₁ C₃ t 2)
      ((Matrix.mulVec (constDensityMatrix α s κ ζ z) (posHalfLineSolS1 α s κ ζ C₁ C₃ z)) 2) z := by
    let g_int : ℝ → ℂ := fun u ↦
      Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
        ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))
    have hg_cont : Continuous g_int := by
      refine Continuous.mul ?_ (Complex.continuous_ofReal.comp ?_)
      · fun_prop
      · fun_prop
    have hint_g : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, g_int u) (g_int z) z :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 z)
        hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    have hexp1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (spatialEigPlus1 s ζ * (t : ℂ)))
        (spatialEigPlus1 s ζ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ))) z :=
      hasDerivAt_complex_exp_mul (spatialEigPlus1 s ζ) z
    have hprod := (hexp1.const_mul ((2 * ζ / ((s : ℂ) - 1)) * C₃)).mul hint_g
    have hsum := (hexp1.const_mul C₁).add hprod
    have hexp_sum :
        Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
            Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (z : ℂ)) =
          Complex.exp (spatialEigPlus3 s κ ζ * (z : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have hlin : (ζ + 1) / ((s : ℂ) - 1) = spatialEigPlus1 s ζ := (spatialEigPlus1_def s ζ).symm
    refine hsum.congr_deriv ?_
    rw [constDensityMatrix_def, posHalfLineSolS1_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.sum_univ_three, zero_mul, zero_add]
    rw [hlin]
    dsimp only [g_int]
    have hterm :
        2 * ζ / ((s : ℂ) - 1) * C₃ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
            (Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (z : ℂ)) *
              ((((α - 1) / (s - 1) * Real.exp (z / (s - 1)) - 1 : ℝ) : ℂ))) =
          2 * ζ / ((s : ℂ) - 1) * C₃ * Complex.exp (spatialEigPlus3 s κ ζ * (z : ℂ)) *
            ((((α - 1) / (s - 1) * Real.exp (z / (s - 1)) - 1 : ℝ) : ℂ)) := by
      rw [← mul_assoc (2 * ζ / ((s : ℂ) - 1) * C₃ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ))),
        mul_assoc (2 * ζ / ((s : ℂ) - 1) * C₃), hexp_sum]
    rw [hterm]
    ring
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hd0
  · exact hd1
  · exact hd2

/-- Value of `posHalfLineSolS1` at $z = 0$ (`main.tex` lines 544–552). -/
theorem posHalfLineSolS1_zero (α s κ : ℝ) (ζ C₁ C₃ : ℂ) :
    posHalfLineSolS1 α s κ ζ C₁ C₃ 0 = ![C₃ * posMode2VecS1 s κ ζ 0, C₃ * (2 * ζ), C₁] := by
  ext i
  rw [posHalfLineSolS1_def]
  fin_cases i <;> simp

/-- Right limit of `posHalfLineSolS1` as $z \to 0^+$ (`main.tex` lines 544–552). -/
theorem tendsto_posHalfLineSolS1_zero_right {α s κ : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hκ : κ ≠ 0)
    (ζ C₁ C₃ : ℂ) :
    Tendsto (posHalfLineSolS1 α s κ ζ C₁ C₃) (𝓝[>] 0)
      (𝓝 ![C₃ * posMode2VecS1 s κ ζ 0, C₃ * (2 * ζ), C₁]) := by
  rw [← posHalfLineSolS1_zero α s κ ζ C₁ C₃]
  exact (hasDerivAt_posHalfLineSolS1 hs0 hs1 hκ ζ C₁ C₃ 0).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds

theorem norm_exp_mul_ofReal (w : ℂ) (u : ℝ) :
    ‖Complex.exp (w * (u : ℂ))‖ = Real.exp (w.re * u) := by
  rw [Complex.norm_exp]
  congr 1
  simp

theorem norm_exp_integral_bound {a b : ℝ} (hab_ne : a ≠ b) :
    ∃ C > 0, ∀ z ≥ 0,
      Real.exp (b * z) * ∫ u in (0 : ℝ)..z, Real.exp ((a - b) * u) ≤
        C * Real.exp (max a b * z) := by
  have hab : a - b ≠ 0 := sub_ne_zero.mpr hab_ne
  refine ⟨1 / |a - b| + 1, by positivity, fun z hz ↦ ?_⟩
  have hval : ∫ u in (0 : ℝ)..z, Real.exp ((a - b) * u) =
      (Real.exp ((a - b) * z) - 1) / (a - b) := by
    have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := z) (c := ((a - b : ℝ) : ℂ))
      (Complex.ofReal_ne_zero.mpr hab)
    have heq : (∫ u in (0 : ℝ)..z, Complex.exp (((a - b : ℝ) : ℂ) * (u : ℂ))) =
        ((∫ u in (0 : ℝ)..z, Real.exp ((a - b) * u) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [← Complex.ofReal_mul, Complex.ofReal_exp]
    rw [heq, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
    have h' : ((∫ u in (0 : ℝ)..z, Real.exp ((a - b) * u) : ℝ) : ℂ) =
        (((Real.exp ((a - b) * z) - 1) / (a - b) : ℝ) : ℂ) := by
      rw [h, ← Complex.ofReal_mul, ← Complex.ofReal_exp]; push_cast; rfl
    exact Complex.ofReal_injective h'
  rw [hval]
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · have hsub_neg : a - b < 0 := sub_neg.mpr hlt
    have hexp_le : Real.exp ((a - b) * z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hsub_neg.le hz)
    have hdiv_le : (Real.exp ((a - b) * z) - 1) / (a - b) ≤ 1 / |a - b| := by
      rw [abs_of_neg hsub_neg, div_eq_mul_inv, div_eq_mul_inv, one_mul]
      have hpos : -(Real.exp ((a - b) * z) - 1) ≤ 1 := by linarith [Real.exp_pos ((a - b) * z)]
      have hinv : 0 ≤ (-(a - b))⁻¹ := inv_nonneg.mpr (by linarith)
      have hmul : -(Real.exp ((a - b) * z) - 1) * (-(a - b))⁻¹ ≤ 1 * (-(a - b))⁻¹ :=
        mul_le_mul_of_nonneg_right hpos hinv
      have hinv_eq : (a - b)⁻¹ = -(-(a - b))⁻¹ := by rw [neg_inv, neg_neg]
      calc (Real.exp ((a - b) * z) - 1) * (a - b)⁻¹
          = -(Real.exp ((a - b) * z) - 1) * (-(a - b))⁻¹ := by rw [hinv_eq]; ring
        _ ≤ 1 * (-(a - b))⁻¹ := hmul
        _ = (-(a - b))⁻¹ := one_mul _
    rw [max_eq_right hlt.le]
    calc Real.exp (b * z) * ((Real.exp ((a - b) * z) - 1) / (a - b))
        ≤ Real.exp (b * z) * (1 / |a - b|) := mul_le_mul_of_nonneg_left hdiv_le (Real.exp_pos _).le
      _ ≤ Real.exp (b * z) * (1 / |a - b| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = (1 / |a - b| + 1) * Real.exp (b * z) := by ring
  · have hsub_pos : 0 < a - b := sub_pos.mpr hgt
    have hexp_ge : 1 ≤ Real.exp ((a - b) * z) := Real.one_le_exp (mul_nonneg hsub_pos.le hz)
    have hdiv_le : (Real.exp ((a - b) * z) - 1) / (a - b) ≤ Real.exp ((a - b) * z) / |a - b| := by
      rw [abs_of_pos hsub_pos]; exact div_le_div_of_nonneg_right (by linarith) hsub_pos.le
    have hprod_eq : Real.exp (b * z) * (Real.exp ((a - b) * z) / |a - b|) =
        (1 / |a - b|) * Real.exp (a * z) := by
      rw [mul_div_assoc', ← Real.exp_add]
      have : b * z + (a - b) * z = a * z := by ring
      rw [this]; ring
    rw [max_eq_left hgt.le]
    calc Real.exp (b * z) * ((Real.exp ((a - b) * z) - 1) / (a - b))
        ≤ Real.exp (b * z) * (Real.exp ((a - b) * z) / |a - b|) :=
          mul_le_mul_of_nonneg_left hdiv_le (Real.exp_pos _).le
      _ = (1 / |a - b|) * Real.exp (a * z) := hprod_eq
      _ ≤ (1 / |a - b| + 1) * Real.exp (a * z) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Exponential decay of `posHalfLineSolS1 α s κ ζ C₁ C₃` as $z \to +\infty$ when $s < 0$, $0 <
\kappa$, and $0 < \mathrm{Re}(\zeta)$. -/
theorem exists_exp_decay_posHalfLineSolS1 {α s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) (C₁ C₃ : ℂ) :
    ∃ c > 0, ∃ M ≥ 0, ∀ z ≥ 0, ‖posHalfLineSolS1 α s κ ζ C₁ C₃ z‖ ≤ M * Real.exp (-c * z) := by
  have hmu1 : (spatialEigPlus1 s ζ).re < 0 := re_spatialEigPlus1_neg_of_s1 hs hζ
  have hmu3 : (spatialEigPlus3 s κ ζ).re < 0 := re_spatialEigPlus3_neg_of_s1 hs hκ hζ
  have hs1_neg : s - 1 < 0 := by linarith
  have h_e1 : 1 / (s - 1) < 0 := one_div_neg.mpr hs1_neg
  let c : ℝ := min (-(spatialEigPlus1 s ζ).re / 2)
    (min (-(spatialEigPlus3 s κ ζ).re / 2) (-1 / (2 * (s - 1))))
  have hc : 0 < c := lt_min (by linarith) (lt_min (by linarith) (by
    rw [div_pos_iff]; right; exact ⟨by norm_num, by linarith⟩))
  have hc_mu1 : c ≤ -(spatialEigPlus1 s ζ).re :=
    (min_le_left _ _).trans (by linarith)
  have hc_mu3 : c ≤ -(spatialEigPlus3 s κ ζ).re :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
  have hc_s1 : c ≤ -(spatialEigPlus3 s κ ζ).re - 1 / (s - 1) := by
    have : c ≤ -(spatialEigPlus3 s κ ζ).re := hc_mu3
    linarith [h_e1]
  let A_coeff : ℝ := |((α - 1) / (s - 1))| + 1
  have hA_nn : 0 ≤ A_coeff := by positivity
  have hbound_coeff : ∀ u : ℝ, 0 ≤ u →
      ‖((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖ ≤ A_coeff := by
    intro u hu
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hexp_le : Real.exp (u / (s - 1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonneg_of_nonpos hu hs1_neg.le)
    have h1 : |(α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1| ≤
        |(α - 1) / (s - 1) * Real.exp (u / (s - 1))| + |(-1 : ℝ)| := by
      simpa [sub_eq_add_neg] using abs_add_le ((α - 1) / (s - 1) * Real.exp (u / (s - 1))) (-1)
    have h2 : |(α - 1) / (s - 1) * Real.exp (u / (s - 1))| ≤ |(α - 1) / (s - 1)| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) hexp_le
    simpa [A_coeff] using h1.trans (by linarith [show |(-1 : ℝ)| = 1 by norm_num])
  have hmu_gap : ∃ K > 0, ∀ z : ℝ, 0 ≤ z →
      ‖Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
        ∫ u in (0 : ℝ)..z, Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
            ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖ ≤
        K * Real.exp (-c * z) := by
    let b := (spatialEigPlus1 s ζ).re
    let a := (spatialEigPlus3 s κ ζ).re
    have hnorm_int : ∀ z ≥ 0,
        ‖∫ u in (0 : ℝ)..z, Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
            ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖ ≤
          A_coeff * ∫ u in (0 : ℝ)..z, Real.exp ((a - b) * u) := by
      intro z hz
      have hle_u : ∀ u ∈ Set.Ioc 0 z,
          ‖Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
            ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖ ≤
            A_coeff * Real.exp ((a - b) * u) := by
        intro u hu
        rw [norm_mul, norm_exp_mul_ofReal, Complex.sub_re]
        calc
          Real.exp ((a - b) * u) * ‖((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖
            ≤ Real.exp ((a - b) * u) * A_coeff :=
              mul_le_mul_of_nonneg_left (hbound_coeff u hu.1.le) (Real.exp_pos _).le
          _ = A_coeff * Real.exp ((a - b) * u) := by ring
      have hint_rhs : IntervalIntegrable (fun u ↦ A_coeff * Real.exp ((a - b) * u)) volume 0 z :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          A_coeff).intervalIntegrable 0 z
      calc
        ‖∫ u in (0 : ℝ)..z, Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
              ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖
          ≤ ∫ u in (0 : ℝ)..z, A_coeff * Real.exp ((a - b) * u) :=
              intervalIntegral.norm_integral_le_of_norm_le hz (ae_of_all _ hle_u) hint_rhs
        _ = A_coeff * ∫ u in (0 : ℝ)..z, Real.exp ((a - b) * u) :=
              intervalIntegral.integral_const_mul _ _
    by_cases hab : a = b
    · have hpos_b : 0 < -(b / 2) := by linarith
      refine ⟨A_coeff * (1 / (-(b / 2)) + 1), by positivity, fun z hz ↦ ?_⟩
      have hval : ∫ u in (0 : ℝ)..z, Real.exp ((a - b) * u) = z := by
        simp [hab]
      have hz_bound : z * Real.exp (b * z) ≤ (1 / (-(b / 2))) * Real.exp ((b / 2) * z) := by
        have hle_exp : (-(b / 2)) * z ≤ Real.exp ((-(b / 2)) * z) := by
          linarith [Real.add_one_le_exp ((-(b / 2)) * z)]
        have hz_le : z ≤ (1 / (-(b / 2))) * Real.exp ((-(b / 2)) * z) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hpos_b]
          linarith
        calc
          z * Real.exp (b * z)
            ≤ ((1 / (-(b / 2))) * Real.exp ((-(b / 2)) * z)) * Real.exp (b * z) :=
              mul_le_mul_of_nonneg_right hz_le (Real.exp_pos _).le
          _ = (1 / (-(b / 2))) * (Real.exp ((-(b / 2)) * z) * Real.exp (b * z)) := by ring
          _ = (1 / (-(b / 2))) * Real.exp ((b / 2) * z) := by
              rw [← Real.exp_add]; congr 2; ring
      have hc_half : -c * z ≥ (b / 2) * z := by
        have : c ≤ -b / 2 := min_le_left _ _
        nlinarith
      calc
        ‖Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
            ∫ u in (0 : ℝ)..z,
              Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖
          = Real.exp (b * z) * ‖∫ u in (0 : ℝ)..z,
              Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖ := by
              rw [norm_mul, norm_exp_mul_ofReal]
        _ ≤ Real.exp (b * z) * (A_coeff * z) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              calc
                ‖∫ u in (0 : ℝ)..z,
                    Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                      ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖
                  ≤ A_coeff * ∫ u in (0 : ℝ)..z, Real.exp ((a - b) * u) := hnorm_int z hz
                _ = A_coeff * z := by rw [hval]
        _ = A_coeff * (z * Real.exp (b * z)) := by ring
        _ ≤ A_coeff * ((1 / (-(b / 2))) * Real.exp ((b / 2) * z)) :=
              mul_le_mul_of_nonneg_left hz_bound hA_nn
        _ ≤ A_coeff * ((1 / (-(b / 2)) + 1) * Real.exp (-c * z)) := by
              refine mul_le_mul_of_nonneg_left ?_ hA_nn
              have h1 : Real.exp ((b / 2) * z) ≤ Real.exp (-c * z) :=
                Real.exp_le_exp.mpr hc_half
              nlinarith [show 0 < 1 / (-(b / 2)) by positivity, Real.exp_pos (-c * z)]
        _ = (A_coeff * (1 / (-(b / 2)) + 1)) * Real.exp (-c * z) := by ring
    · obtain ⟨C, hC, hC_bnd⟩ := norm_exp_integral_bound hab
      refine ⟨A_coeff * C + 1, by positivity, fun z hz ↦ ?_⟩
      have hmax_le : max a b * z ≤ -c * z := by
        have hmax : max a b ≤ -c := max_le (by linarith) (by linarith)
        nlinarith
      calc
        ‖Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
            ∫ u in (0 : ℝ)..z,
              Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖
          = Real.exp (b * z) * ‖∫ u in (0 : ℝ)..z,
              Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖ := by
              rw [norm_mul, norm_exp_mul_ofReal]
        _ ≤ Real.exp (b * z) * (A_coeff * ∫ u in (0 : ℝ)..z, Real.exp ((a - b) * u)) :=
              mul_le_mul_of_nonneg_left (hnorm_int z hz) (Real.exp_pos _).le
        _ = A_coeff * (Real.exp (b * z) * ∫ u in (0 : ℝ)..z, Real.exp ((a - b) * u)) := by ring
        _ ≤ A_coeff * (C * Real.exp (max a b * z)) :=
              mul_le_mul_of_nonneg_left (hC_bnd z hz) hA_nn
        _ ≤ A_coeff * (C * Real.exp (-c * z)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmax_le) hC.le) hA_nn
        _ ≤ (A_coeff * C + 1) * Real.exp (-c * z) := by
              nlinarith [Real.exp_pos (-c * z)]
  obtain ⟨K, hK, hK_bnd⟩ := hmu_gap
  let M : ℝ := max (‖C₃ * posMode2VecS1 s κ ζ 0‖)
    (max (‖C₃ * (2 * ζ)‖) (‖C₁‖ + ‖2 * ζ / ((s : ℂ) - 1) * C₃‖ * K))
  refine ⟨c, hc, M, le_trans (norm_nonneg _) (le_max_left _ _), fun z hz ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))
    (Real.exp_pos _).le)]
  intro i
  rw [posHalfLineSolS1_def]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [norm_mul, norm_exp_mul_ofReal]
    have hexp : Real.exp ((spatialEigPlus3 s κ ζ).re * z) ≤ Real.exp (-c * z) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      ‖C₃ * posMode2VecS1 s κ ζ 0‖ * Real.exp ((spatialEigPlus3 s κ ζ).re * z)
        ≤ M * Real.exp ((spatialEigPlus3 s κ ζ).re * z) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ M * Real.exp (-c * z) :=
          mul_le_mul_of_nonneg_left hexp (le_trans (norm_nonneg _) (le_max_left _ _))
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [norm_mul, norm_exp_mul_ofReal]
    have hexp : Real.exp ((spatialEigPlus3 s κ ζ).re * z) ≤ Real.exp (-c * z) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      ‖C₃ * (2 * ζ)‖ * Real.exp ((spatialEigPlus3 s κ ζ).re * z)
        ≤ M * Real.exp ((spatialEigPlus3 s κ ζ).re * z) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
            (Real.exp_pos _).le
      _ ≤ M * Real.exp (-c * z) :=
          mul_le_mul_of_nonneg_left hexp (le_trans (norm_nonneg _) (le_max_left _ _))
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have htri := norm_add_le (C₁ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)))
      ((2 * ζ / ((s : ℂ) - 1)) * C₃ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
        ∫ u in (0 : ℝ)..z, Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
            ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ)))
    have h1 : ‖C₁ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ))‖ ≤ ‖C₁‖ * Real.exp (-c * z) := by
      rw [norm_mul, norm_exp_mul_ofReal]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
    have h2 :
        ‖(2 * ζ / ((s : ℂ) - 1)) * C₃ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
            ∫ u in (0 : ℝ)..z,
              Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖ ≤
          (‖2 * ζ / ((s : ℂ) - 1) * C₃‖ * K) * Real.exp (-c * z) := by
      rw [mul_assoc, norm_mul]
      calc
        ‖2 * ζ / ((s : ℂ) - 1) * C₃‖ *
            ‖Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
              ∫ u in (0 : ℝ)..z,
                Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                  ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖
          ≤ ‖2 * ζ / ((s : ℂ) - 1) * C₃‖ * (K * Real.exp (-c * z)) :=
            mul_le_mul_of_nonneg_left (hK_bnd z hz) (norm_nonneg _)
        _ = (‖2 * ζ / ((s : ℂ) - 1) * C₃‖ * K) * Real.exp (-c * z) := by ring
    have hM3 : ‖C₁‖ + ‖2 * ζ / ((s : ℂ) - 1) * C₃‖ * K ≤ M :=
      (le_max_right _ _).trans (le_max_right _ _)
    calc
      ‖C₁ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) +
          2 * ζ / ((s : ℂ) - 1) * C₃ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
            ∫ u in (0 : ℝ)..z,
              Complex.exp ((spatialEigPlus3 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖
        ≤ (‖C₁‖ + ‖2 * ζ / ((s : ℂ) - 1) * C₃‖ * K) * Real.exp (-c * z) := by linarith
      _ ≤ M * Real.exp (-c * z) := mul_le_mul_of_nonneg_right hM3 (Real.exp_pos _).le

/-- Square-integrability on $(0, \infty)$ of `posHalfLineSolS1 α s κ ζ C₁ C₃` when $s < 0$, $0 <
\kappa$, and $0 < \mathrm{Re}(\zeta)$. -/
theorem memLp_two_posHalfLineSolS1 {α s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) {ζ : ℂ} (hζ : 0 < ζ.re)
    (C₁ C₃ : ℂ) :
    MemLp (posHalfLineSolS1 α s κ ζ C₁ C₃) 2 (volume.restrict (Set.Ioi 0)) := by
  have hs0 : s ≠ 0 := hs.ne
  have hs1 : s ≠ 1 := by linarith
  have hcont : Continuous (posHalfLineSolS1 α s κ ζ C₁ C₃) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (hasDerivAt_posHalfLineSolS1 hs0 hs1 hκ.ne' ζ C₁ C₃ z).continuousAt
  obtain ⟨c, hc, M, hM_nn, hbound⟩ :=
    exists_exp_decay_posHalfLineSolS1 (α := α) hs hκ hζ C₁ C₃
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable.restrict]
  have hint_exp : IntegrableOn (fun z : ℝ ↦ M ^ 2 * Real.exp ((-2 * c) * z)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -2 * c < 0) 0).const_mul (M ^ 2)
  refine hint_exp.mono' (hcont.norm.pow 2).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
  have hnz : ‖posHalfLineSolS1 α s κ ζ C₁ C₃ z‖ ≤ M * Real.exp (-c * z) := hbound z hz.le
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖posHalfLineSolS1 α s κ ζ C₁ C₃ z‖ ^ 2
      ≤ (M * Real.exp (-c * z)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnz 2
    _ = M ^ 2 * Real.exp ((-2 * c) * z) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- First closed-form S1 mode $X^+(0, \lambda)$ at $z = 0^-$ (`\eqref{equ_XY}`). -/
noncomputable def evansVecXPlusS1 (α s κ : ℝ) : Fin 3 → ℂ :=
  ![-(s : ℂ) ^ 3 / (((s : ℂ) - 1) ^ 2 * ((α : ℂ) - 1) * (κ : ℂ)),
    -(s : ℂ) ^ 2 / (((α : ℂ) - 1) * (κ : ℂ)), 1]

theorem evansVecXPlusS1_def (α s κ : ℝ) :
    evansVecXPlusS1 α s κ = ![-(s : ℂ) ^ 3 / (((s : ℂ) - 1) ^ 2 * ((α : ℂ) - 1) * (κ : ℂ)),
      -(s : ℂ) ^ 2 / (((α : ℂ) - 1) * (κ : ℂ)), 1] := by rfl

/-- Second closed-form S1 mode $Y^+(0, \lambda)$ at $z = 0^-$ (`\eqref{equ_XY}`). -/
noncomputable def evansVecYPlusS1 (s κ : ℝ) (ζ : ℂ) : Fin 3 → ℂ :=
  ![(s : ℂ) ^ 2 * (-(s : ℂ) + principalSqrt (spectralDisc s κ ζ)) / (((s : ℂ) - 1) ^ 2 * (κ : ℂ)),
    2 * ζ, 0]

theorem evansVecYPlusS1_def (s κ : ℝ) (ζ : ℂ) :
    evansVecYPlusS1 s κ ζ = ![(s : ℂ) ^ 2 * (-(s : ℂ) + principalSqrt (spectralDisc s κ ζ)) /
      (((s : ℂ) - 1) ^ 2 * (κ : ℂ)), 2 * ζ, 0] := by rfl

/-- Exact jump decomposition at $z = 0$ for S1 (`main.tex` lines 555–578): subtracting the jump
vector `jumpVector s κ (s / (s - 1)) ((α - 1) / (s - 1)) C₁` from `posHalfLineSolS1 ... 0` yields
`C₃ • evansVecYPlusS1 s κ ζ + C₁ • evansVecXPlusS1 α s κ`. -/
theorem posHalfLineSolS1_sub_jumpVector_eq {α s κ : ℝ} (hα₁ : α < 1) (hs : s < 0) (hκ : 0 < κ)
    (ζ C₁ C₃ : ℂ) :
    posHalfLineSolS1 α s κ ζ C₁ C₃ 0 -
        jumpVector s κ (s / (s - 1)) ((α - 1) / (s - 1)) C₁ =
      C₃ • evansVecYPlusS1 s κ ζ + C₁ • evansVecXPlusS1 α s κ := by
  have hA'0_pos : 0 < (α - 1) / (s - 1) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hs1c : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by linarith : s ≠ 1))
  have hα1c : (α : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by linarith : α ≠ 1))
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  rw [posHalfLineSolS1_zero, jumpVector_of_pos hA'0_pos]
  ext i
  rw [posMode2VecS1_def, evansVecYPlusS1_def, evansVecXPlusS1_def]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [hs1c, hα1c, hκc]; ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [hs1c, hα1c, hκc]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_eq_mul, mul_zero, sub_zero,
      zero_add, mul_one]

/-- Holomorphicity of each coordinate of `evansVecYPlusS1 s κ` on `evansDomain s κ` for $\kappa >
0$. -/
theorem differentiableOn_evansVecYPlusS1 {s κ : ℝ} (hκ : 0 < κ) (i : Fin 3) :
    DifferentiableOn ℂ (fun ζ ↦ evansVecYPlusS1 s κ ζ i) (evansDomain s κ) := by
  intro ζ hζ
  apply DifferentiableAt.differentiableWithinAt
  have hslit := spectralDisc_mem_slitPlane_of_mem_evansDomain hκ hζ
  have hsqrt : DifferentiableAt ℂ (fun w ↦ principalSqrt (spectralDisc s κ w)) ζ :=
    (differentiableAt_principalSqrt hslit).comp ζ (differentiableAt_spectralDisc s κ ζ)
  rw [funext fun w ↦ congrFun (evansVecYPlusS1_def s κ w) i]
  fin_cases i
  · exact (((differentiableAt_const _).mul ((differentiableAt_const _).add hsqrt)).div_const _)
  · exact (differentiableAt_const (2 : ℂ)).mul differentiableAt_id
  · exact differentiableAt_const 0

/-- Asymptotic eigenvector $v_2$ of $A^-(\zeta)$ corresponding to $\mu_2^-(\zeta)$ (`main.tex`
lines 598–607). -/
noncomputable def asymptoticEigvecS1 (s κ : ℝ) (ζ : ℂ) : Fin 3 → ℂ :=
  if ζ = 0 then
    ![1 / (s : ℂ), 1, (κ : ℂ) / ((s : ℂ) ^ 2 + (κ : ℂ))]
  else
    ![(-(s : ℂ) ^ 2 + principalSqrt ((s : ℂ) ^ 4 + 4 * (s : ℂ) ^ 2 * (κ : ℂ) * ζ)) /
        (2 * ζ * (s : ℂ) * (κ : ℂ)), 1,
      2 * (κ : ℂ) /
        ((s : ℂ) ^ 2 + 2 * (κ : ℂ) * (1 + ζ) +
          principalSqrt ((s : ℂ) ^ 4 + 4 * (s : ℂ) ^ 2 * (κ : ℂ) * ζ))]

theorem asymptoticEigvecS1_def (s κ : ℝ) (ζ : ℂ) :
    asymptoticEigvecS1 s κ ζ =
      if ζ = 0 then
        ![1 / (s : ℂ), 1, (κ : ℂ) / ((s : ℂ) ^ 2 + (κ : ℂ))]
      else
        ![(-(s : ℂ) ^ 2 + principalSqrt ((s : ℂ) ^ 4 + 4 * (s : ℂ) ^ 2 * (κ : ℂ) * ζ)) /
            (2 * ζ * (s : ℂ) * (κ : ℂ)), 1,
          2 * (κ : ℂ) /
            ((s : ℂ) ^ 2 + 2 * (κ : ℂ) * (1 + ζ) +
              principalSqrt ((s : ℂ) ^ 4 + 4 * (s : ℂ) ^ 2 * (κ : ℂ) * ζ))] := by rfl

theorem principalSqrt_ofReal_sq_mul {r : ℝ} (hr : 0 < r) (w : ℂ) :
    principalSqrt ((r : ℂ) ^ 2 * w) = (r : ℂ) * principalSqrt w := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [principalSqrt_def, principalSqrt_def]
    have hlog_add : Complex.log ((r : ℂ) ^ 2 * w) = Complex.log ((r : ℂ) ^ 2) + Complex.log w := by
      have hr2_pos : (0 : ℝ) < r ^ 2 := sq_pos_of_pos hr
      have harg_r2 : ((r : ℂ) ^ 2).arg = 0 := by
        rw [show ((r : ℂ) ^ 2) = (((r ^ 2 : ℝ) : ℂ)) by push_cast; rfl]
        exact Complex.arg_ofReal_of_nonneg hr2_pos.le
      apply Complex.log_mul (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne')) hw
      rw [harg_r2, zero_add]
      exact ⟨Complex.neg_pi_lt_arg w, Complex.arg_le_pi w⟩
    have hr2_ne : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne')
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr2_ne hw),
      Complex.cpow_def_of_ne_zero hw, hlog_add, add_mul, Complex.exp_add]
    have hexp_r : Complex.exp (Complex.log ((r : ℂ) ^ 2) * ((1 / 2 : ℝ) : ℂ)) = (r : ℂ) := by
      rw [← Complex.cpow_def_of_ne_zero hr2_ne,
        show ((r : ℂ) ^ 2) = (((r ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
        ← Complex.ofReal_cpow (sq_nonneg r), ← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le]
    rw [hexp_r]

private lemma spatialEigMinus2_ne_zero_of_s1 {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) (ζ : ℂ) :
    spatialEigMinus2 s κ ζ ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  rw [Complex.zero_re] at hre
  exact (re_spatialEigMinus2_pos_of_s1 hs hκ ζ).ne' hre

private lemma spatialEigMinus2_denom3_ne_zero {s κ : ℝ} (hs : s < 0) {ζ : ℂ}
    (hζ : ζ ∈ evansDomain s κ) :
    ζ + 1 - (s : ℂ) * spatialEigMinus2 s κ ζ ≠ 0 := by
  intro h0
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne
  have h1 : (ζ + 1) / (s : ℂ) = spatialEigMinus2 s κ ζ := by
    rw [div_eq_iff hs_ne]
    linear_combination h0
  have hre := congrArg Complex.re h1
  rw [← spatialEigMinus1_def s ζ] at hre
  rw [mem_evansDomain_iff, max_lt_iff] at hζ
  linarith [hζ.1]

private lemma spatialEigMinus2_denom3_zero {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) :
    (0 : ℂ) + 1 - (s : ℂ) * spatialEigMinus2 s κ 0 ≠ 0 :=
  spatialEigMinus2_denom3_ne_zero hs (zero_mem_evansDomain hs hκ)

/-- Nonsingular rational identity for $v_2$ for $s < 0, 0 < \kappa$, and all $\zeta \in
\mathbb{C}$: `asymptoticEigvecS1 s κ ζ = ![-1 / (κ * μ₂⁻(ζ)), 1, 1 / (ζ + 1 - s * μ₂⁻(ζ))]`. -/
theorem asymptoticEigvecS1_eq_nonsingular {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) (ζ : ℂ) :
    asymptoticEigvecS1 s κ ζ =
      ![-1 / ((κ : ℂ) * spatialEigMinus2 s κ ζ), 1,
        1 / (ζ + 1 - (s : ℂ) * spatialEigMinus2 s κ ζ)] := by
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne
  have hmu2_nz := spatialEigMinus2_ne_zero_of_s1 hs hκ ζ
  have hdisc_eq : (s : ℂ) ^ 4 + 4 * (s : ℂ) ^ 2 * (κ : ℂ) * ζ =
      ((-s : ℝ) : ℂ) ^ 2 * spectralDisc s κ ζ := by
    rw [spectralDisc_def, Complex.ofReal_neg]
    ring
  have hsqrt_eq : principalSqrt ((s : ℂ) ^ 4 + 4 * (s : ℂ) ^ 2 * (κ : ℂ) * ζ) =
      -(s : ℂ) * principalSqrt (spectralDisc s κ ζ) := by
    rw [hdisc_eq, principalSqrt_ofReal_sq_mul (neg_pos.mpr hs), Complex.ofReal_neg]
  have hquad : spatialEigMinus2 s κ ζ * ((s : ℂ) + (κ : ℂ) * spatialEigMinus2 s κ ζ) = ζ := by
    rw [spatialEigMinus2_def]
    have hsq : (principalSqrt (spectralDisc s κ ζ)) ^ 2 = (s : ℂ) ^ 2 + 4 * (κ : ℂ) * ζ := by
      rw [sq_principalSqrt, spectralDisc_def]
    field_simp [hκc]
    linear_combination hsq
  by_cases hζ : ζ = 0
  · subst hζ
    have hmu2_val : spatialEigMinus2 s κ 0 = -(s : ℂ) / (κ : ℂ) := by
      rw [spatialEigMinus2_def, principalSqrt_spectralDisc_zero, abs_of_neg hs, Complex.ofReal_neg]
      ring
    have hs2k : (s : ℂ) ^ 2 + (κ : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.zero_re, sq, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero] at hre
      nlinarith
    rw [asymptoticEigvecS1_def, ite_eq_left rfl, hmu2_val]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      field_simp [hκc, hsc]
    · rfl
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hdenom_z : (0 : ℂ) + 1 - (s : ℂ) * (-(s : ℂ) / (κ : ℂ)) ≠ 0 := by
        intro h0
        apply hs2k
        field_simp [hκc] at h0
        linear_combination h0
      rw [show (κ : ℂ) / ((s : ℂ) ^ 2 + (κ : ℂ)) =
          1 / ((0 : ℂ) + 1 - (s : ℂ) * (-(s : ℂ) / (κ : ℂ))) by
        field_simp [hκc, hs2k, hdenom_z]
        rw [eq_div_iff (by intro h0; apply hs2k; linear_combination h0)]
        ring]
  · rw [asymptoticEigvecS1_def, ite_eq_right hζ, hsqrt_eq]
    have hdenom1 : (s : ℂ) ^ 2 + 2 * (κ : ℂ) * (1 + ζ) +
        -(s : ℂ) * principalSqrt (spectralDisc s κ ζ) =
        2 * (κ : ℂ) * (ζ + 1 - (s : ℂ) * spatialEigMinus2 s κ ζ) := by
      rw [spatialEigMinus2_def]
      field_simp [hκc]; ring
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      have hnum : -(s : ℂ) ^ 2 + -(s : ℂ) * principalSqrt (spectralDisc s κ ζ) =
          -(2 * (s : ℂ) * (κ : ℂ)) * (spatialEigMinus2 s κ ζ + (s : ℂ) / (κ : ℂ)) := by
        rw [spatialEigMinus2_def]
        field_simp [hκc]; ring
      rw [hnum]
      have hleft :
          -(2 * (s : ℂ) * (κ : ℂ)) * (spatialEigMinus2 s κ ζ + (s : ℂ) / (κ : ℂ)) /
              (2 * ζ * (s : ℂ) * (κ : ℂ)) =
            -((spatialEigMinus2 s κ ζ + (s : ℂ) / (κ : ℂ)) / ζ) := by
        field_simp [hζ, hsc, hκc]
      rw [hleft, eq_comm, show -1 / ((κ : ℂ) * spatialEigMinus2 s κ ζ) =
          -(1 / ((κ : ℂ) * spatialEigMinus2 s κ ζ)) by ring]
      congr 1
      rw [div_eq_div_iff (mul_ne_zero hκc hmu2_nz) hζ]
      field_simp [hκc]
      linear_combination -hquad
    · rfl
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [hdenom1]
      field_simp [hκc]

/-- `asymptoticEigvecS1 s κ ζ` is an eigenvector of `asymptoticMatrixMinus s κ ζ` with eigenvalue
`spatialEigMinus2 s κ ζ` for all $\zeta \in \mathrm{evansDomain}\ s\ \kappa$ (including $\zeta =
0$). -/
theorem asymptoticMatrixMinus_mulVec_asymptoticEigvecS1 {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ)
    {ζ : ℂ} (hζ : ζ ∈ evansDomain s κ) :
    Matrix.mulVec (asymptoticMatrixMinus s κ ζ) (asymptoticEigvecS1 s κ ζ) =
      spatialEigMinus2 s κ ζ • asymptoticEigvecS1 s κ ζ := by
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne
  have hmu2_nz := spatialEigMinus2_ne_zero_of_s1 hs hκ ζ
  have hd3_nz := spatialEigMinus2_denom3_ne_zero hs hζ
  have hquad : spatialEigMinus2 s κ ζ * ((s : ℂ) + (κ : ℂ) * spatialEigMinus2 s κ ζ) = ζ := by
    rw [spatialEigMinus2_def]
    have hsq : (principalSqrt (spectralDisc s κ ζ)) ^ 2 = (s : ℂ) ^ 2 + 4 * (κ : ℂ) * ζ := by
      rw [sq_principalSqrt, spectralDisc_def]
    field_simp [hκc]
    linear_combination hsq
  rw [asymptoticEigvecS1_eq_nonsingular hs hκ ζ, asymptoticMatrixMinus_def]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, zero_mul, zero_add,
      add_zero, mul_one]
    field_simp [hκc, hmu2_nz]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, mul_one]
    field_simp [hκc, hmu2_nz]
    linear_combination -hquad
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, zero_mul, zero_add, mul_one]
    field_simp [hsc, hd3_nz]
    ring

/-- Holomorphicity of every entry of `asymptoticEigvecS1 s κ` on `evansDomain s κ` for $s < 0,
\kappa > 0$. -/
theorem differentiableOn_asymptoticEigvecS1 {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) (i : Fin 3) :
    DifferentiableOn ℂ (fun ζ ↦ asymptoticEigvecS1 s κ ζ i) (evansDomain s κ) := by
  have hcongr : Set.EqOn (fun ζ ↦ asymptoticEigvecS1 s κ ζ i)
      (fun ζ ↦ (![-1 / ((κ : ℂ) * spatialEigMinus2 s κ ζ),
        1, 1 / (ζ + 1 - (s : ℂ) * spatialEigMinus2 s κ ζ)] : Fin 3 → ℂ) i)
      (evansDomain s κ) := fun ζ _ ↦ congrFun (asymptoticEigvecS1_eq_nonsingular hs hκ ζ) i
  refine DifferentiableOn.congr ?_ hcongr
  intro ζ hζ
  have hmu2_diff : DifferentiableAt ℂ (spatialEigMinus2 s κ) ζ :=
    (differentiableOn_spatialEigMinus2_evansDomain hκ).differentiableAt
      ((isOpen_evansDomain s κ).mem_nhds hζ)
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  fin_cases i
  · exact ((differentiableAt_const (-1 : ℂ)).div ((differentiableAt_const _).mul hmu2_diff)
      (mul_ne_zero hκc (spatialEigMinus2_ne_zero_of_s1 hs hκ ζ))).differentiableWithinAt
  · exact (differentiableAt_const (1 : ℂ)).differentiableWithinAt
  · exact ((differentiableAt_const (1 : ℂ)).div
      ((differentiableAt_id.add (differentiableAt_const 1)).sub
        ((differentiableAt_const _).mul hmu2_diff))
      (spatialEigMinus2_denom3_ne_zero hs hζ)).differentiableWithinAt

end Papers.arxiv_2103_00756
