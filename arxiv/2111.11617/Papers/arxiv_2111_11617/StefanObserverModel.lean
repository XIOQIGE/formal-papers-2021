module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "State
   Estimation of the Stefan PDE: A Tutorial on Design and Applications to Polar Ice and
   Batteries", arXiv:2111.11617 (v1), https://arxiv.org/abs/2111.11617. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Backstepping.BesselKernel
public import PaperLib.Analysis.PDE.OnePhaseStefan.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.PDE.Backstepping.EnergyEstimates
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3.1.1–3.1.2 & 3.2: Stefan Observer Model, Fixed-Domain Design, and Error Reduction

Formalizes Sections 3.1.1–3.1.2 and 3.2 of Koga and Krstic (`arXiv:2111.11617v1`) under standard
Lean axioms: observer gains `p₁`, `p₂`; fixed-domain kernels `P`, `Q` and target PDE equivalence;
moving-boundary observer, error reduction, and Section 3.2 single-boundary observer witness.

## Source correspondence

* `root.tex` (`arXiv:2111.11617v1`), Section 3:
  `\label{ch34-observer}` (`\eqref{practical-observerPDE}`–`\eqref{practical-p2x}`),
  `\eqref{ch3-errorPDE2}`–`\eqref{ch3-errorBC22}`, `\eqref{ch34-DBST}`–`\eqref{ch34-gain2}`,
  lines 414–427, and Sec. 3.2 (`\eqref{challenge-observerPDE}`–`\eqref{challenge-observerODE}`).

## Formalization Notes

* `root.tex` line 438 repeats `p₁(x, s(t))` with `(x - s(t))` and denominator `z` instead of
  `(s(t) - x)` and `z²` (`stefanObserverGainP1Prose`; Theorem 1 at `\eqref{practical-p1x}` holds).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open PDE.Backstepping PDE

namespace Papers.arxiv_2111_11617

/-! ### 1. Observer Gains and Prose Discrepancy Reference -/

/-- Domain observer injection gain `p₁(x, Y₁)` from Theorem 1, expressed via `normalizedBesselI 2`
so that it extends smoothly across `x = 0` and `x = Y₁`. -/
def stefanObserverGainP1 (α lam x Y₁ : ℝ) : ℝ :=
  (lam ^ 2 / α) * Y₁ * (Y₁ - x) *
    normalizedBesselI 2 ((lam / α) * (Y₁ ^ 2 - (x - Y₁) ^ 2))

/-- Definitional unfolding of `stefanObserverGainP1`. -/
theorem stefanObserverGainP1_def (α lam x Y₁ : ℝ) :
    stefanObserverGainP1 α lam x Y₁ = (lam ^ 2 / α) * Y₁ * (Y₁ - x) *
      normalizedBesselI 2 ((lam / α) * (Y₁ ^ 2 - (x - Y₁) ^ 2)) := by rfl

/-- Boundary observer injection gain `p₂(Y₁) = -(λ / (2 α)) Y₁` from Theorem 1. -/
def stefanObserverGainP2 (α lam Y₁ : ℝ) : ℝ := -(lam / (2 * α)) * Y₁

/-- Definitional unfolding of `stefanObserverGainP2`. -/
theorem stefanObserverGainP2_def (α lam Y₁ : ℝ) :
    stefanObserverGainP2 α lam Y₁ = -(lam / (2 * α)) * Y₁ := by rfl

/-- Exact match between `stefanObserverGainP1` and `\eqref{practical-p1x}` whenever
`0 < α`, `0 < lam`, and `0 < Y₁² - (x - Y₁)²`. -/
theorem stefanObserverGainP1_eq_besselI
    {α lam x Y₁ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (harg : 0 < Y₁ ^ 2 - (x - Y₁) ^ 2) :
    stefanObserverGainP1 α lam x Y₁ = lam * Y₁ * (Y₁ - x) *
      (Real.besselI 2 (Real.sqrt ((lam / α) * (Y₁ ^ 2 - (x - Y₁) ^ 2))) /
        (Y₁ ^ 2 - (x - Y₁) ^ 2)) := by
  rw [stefanObserverGainP1_def]
  set ζ : ℝ := (lam / α) * (Y₁ ^ 2 - (x - Y₁) ^ 2)
  have hζ : 0 < ζ := mul_pos (div_pos hlam hα) harg
  have hnb : normalizedBesselI 2 ζ = Real.besselI 2 (Real.sqrt ζ) / ζ := by
    have h1 := normalizedBesselI_sq_eq_besselI_div 2 (Real.sqrt_pos.mpr hζ)
    rwa [Real.sq_sqrt hζ.le] at h1
  rw [hnb]; simp only [ζ]; field_simp [hα.ne', hlam.ne', harg.ne']

/-- Prose repeat of `p₁(x, s)` printed in Section 3.1.3 of the source paper, carrying `(x - s)`
and denominator `√((λ / α) (s² - (x - s)²))`. -/
def stefanObserverGainP1Prose (α lam x s : ℝ) : ℝ :=
  (lam ^ 2 / α) * s * (x - s) *
    (Real.besselI 2 (Real.sqrt ((lam / α) * (s ^ 2 - (x - s) ^ 2))) /
      Real.sqrt ((lam / α) * (s ^ 2 - (x - s) ^ 2)))

/-- Definitional unfolding of `stefanObserverGainP1Prose`. -/
theorem stefanObserverGainP1Prose_def (α lam x s : ℝ) :
    stefanObserverGainP1Prose α lam x s = (lam ^ 2 / α) * s * (x - s) *
      (Real.besselI 2 (Real.sqrt ((lam / α) * (s ^ 2 - (x - s) ^ 2))) /
        Real.sqrt ((lam / α) * (s ^ 2 - (x - s) ^ 2))) := by rfl

/-! ### 2. Fixed-Domain Backstepping Kernels and Conditions -/

/-- Direct fixed-domain backstepping kernel `P(x, y) = K(λ / α, D - x, D - y)`. -/
def fixedDomainKernelP (α lam D x y : ℝ) : ℝ := goursatKernel (lam / α) (D - x) (D - y)

/-- Definitional unfolding of `fixedDomainKernelP`. -/
theorem fixedDomainKernelP_def (α lam D x y : ℝ) :
    fixedDomainKernelP α lam D x y = goursatKernel (lam / α) (D - x) (D - y) := by rfl

/-- Inverse fixed-domain backstepping kernel `Q(x, y) = K(-(λ / α), D - x, D - y)`. -/
def fixedDomainKernelQ (α lam D x y : ℝ) : ℝ := goursatKernel (-(lam / α)) (D - x) (D - y)

/-- Definitional unfolding of `fixedDomainKernelQ`. -/
theorem fixedDomainKernelQ_def (α lam D x y : ℝ) :
    fixedDomainKernelQ α lam D x y = goursatKernel (-(lam / α)) (D - x) (D - y) := by rfl

private lemma deriv_sub_comp {f : ℝ → ℝ} {f' D x : ℝ} (h : HasDerivAt f f' (D - x)) :
    deriv (fun ξ ↦ f (D - ξ)) x = -f' :=
  (h.comp x (by simpa using (hasDerivAt_id x).const_sub D)).deriv.trans (by ring)

private lemma deriv_neg_sub_comp {f : ℝ → ℝ} {f' D x : ℝ} (h : HasDerivAt f f' (D - x)) :
    deriv (fun ξ ↦ -f (D - ξ)) x = f' :=
  (h.comp x (by simpa using (hasDerivAt_id x).const_sub D)).fun_neg.deriv.trans (by ring)

private lemma goursat_shift_pde (σ D x y : ℝ) :
    deriv (fun ξ ↦ deriv (fun ζ ↦ goursatKernel σ (D - ζ) (D - y)) ξ) x -
      deriv (fun η ↦ deriv (fun ζ ↦ goursatKernel σ (D - x) (D - ζ)) η) y =
      -σ * goursatKernel σ (D - x) (D - y) := by
  have hdx : (fun ξ ↦ deriv (fun ζ ↦ goursatKernel σ (D - ζ) (D - y)) ξ) =
      fun ξ ↦ -goursatKernelDu σ (D - ξ) (D - y) :=
    funext fun ξ ↦ deriv_sub_comp (hasDerivAt_goursatKernel_fst _ _ _)
  have hdy : (fun η ↦ deriv (fun ζ ↦ goursatKernel σ (D - x) (D - ζ)) η) =
      fun η ↦ -goursatKernelDv σ (D - x) (D - η) :=
    funext fun η ↦ deriv_sub_comp (hasDerivAt_goursatKernel_snd _ _ _)
  rw [hdx, hdy, deriv_neg_sub_comp (hasDerivAt_goursatKernelDu_fst _ _ _),
    deriv_neg_sub_comp (hasDerivAt_goursatKernelDv_snd _ _ _), goursatKernel_goursat_pde]

/-- Goursat PDE for `P`: `P_{xx}(x, y) - P_{yy}(x, y) = -(λ / α) P(x, y)`. -/
theorem fixedDomainKernelP_goursat_pde (α lam D x y : ℝ) :
    deriv (fun ξ ↦ deriv (fun ζ ↦ fixedDomainKernelP α lam D ζ y) ξ) x -
      deriv (fun η ↦ deriv (fun ζ ↦ fixedDomainKernelP α lam D x ζ) η) y =
      -(lam / α) * fixedDomainKernelP α lam D x y := goursat_shift_pde (lam / α) D x y

/-- Diagonal condition for `P`: `P(x, x) = -(λ / (2 α)) (x - D)`. -/
theorem fixedDomainKernelP_diag (α lam D x : ℝ) :
    fixedDomainKernelP α lam D x x = -(lam / (2 * α)) * (x - D) := by
  rw [fixedDomainKernelP_def, goursatKernel_diag]; ring

/-- Right boundary condition for `P`: `P(D, y) = 0`. -/
theorem fixedDomainKernelP_boundary (α lam D y : ℝ) : fixedDomainKernelP α lam D D y = 0 := by
  rw [fixedDomainKernelP_def, sub_self, goursatKernel_zero_left]

/-- Domain observer gain formula `-α P_y(x, 0) = p₁(x, D)` for `α ≠ 0`. -/
theorem fixedDomainKernelP_gain1 {α : ℝ} (hα : α ≠ 0) (lam D x : ℝ) :
    -α * deriv (fixedDomainKernelP α lam D x) 0 = stefanObserverGainP1 α lam x D := by
  change -α * deriv (fun y ↦ goursatKernel (lam / α) (D - x) (D - y)) 0 = _
  rw [deriv_sub_comp (hasDerivAt_goursatKernel_snd _ _ _), sub_zero, goursatKernelDv_def,
    stefanObserverGainP1_def, show D ^ 2 - (D - x) ^ 2 = D ^ 2 - (x - D) ^ 2 by ring]
  field_simp [hα]

/-- Boundary observer gain formula `-P(0, 0) = p₂(D)`. -/
theorem fixedDomainKernelP_gain2 (α lam D : ℝ) :
    -fixedDomainKernelP α lam D 0 0 = stefanObserverGainP2 α lam D := by
  rw [fixedDomainKernelP_def, sub_zero, goursatKernel_diag, stefanObserverGainP2_def]; ring

/-- Goursat PDE for `Q`: `Q_{xx}(x, y) - Q_{yy}(x, y) = (λ / α) Q(x, y)`. -/
theorem fixedDomainKernelQ_goursat_pde (α lam D x y : ℝ) :
    deriv (fun ξ ↦ deriv (fun ζ ↦ fixedDomainKernelQ α lam D ζ y) ξ) x -
      deriv (fun η ↦ deriv (fun ζ ↦ fixedDomainKernelQ α lam D x ζ) η) y =
      (lam / α) * fixedDomainKernelQ α lam D x y := by
  simpa only [fixedDomainKernelQ_def, neg_neg] using goursat_shift_pde (-(lam / α)) D x y

/-- Diagonal condition for `Q`: `Q(x, x) = (λ / (2 α)) (x - D)`. -/
theorem fixedDomainKernelQ_diag (α lam D x : ℝ) :
    fixedDomainKernelQ α lam D x x = (lam / (2 * α)) * (x - D) := by
  rw [fixedDomainKernelQ_def, goursatKernel_diag]; ring

/-- Right boundary condition for `Q`: `Q(D, y) = 0`. -/
theorem fixedDomainKernelQ_boundary (α lam D y : ℝ) : fixedDomainKernelQ α lam D D y = 0 := by
  rw [fixedDomainKernelQ_def, sub_self, goursatKernel_zero_left]

/-- Exact Volterra invertibility of the fixed-domain backstepping pair `(P, Q)` on `[0, D]`. -/
theorem fixedDomainKernel_volterra_inv
    {α lam D : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.uIcc 0 D))
    {x : ℝ} (hx : x ∈ Set.uIcc 0 D) :
    ((f x + ∫ z in (0 : ℝ)..x, fixedDomainKernelP α lam D x z * f z) +
      ∫ y in (0 : ℝ)..x, fixedDomainKernelQ α lam D x y *
        (f y + ∫ z in (0 : ℝ)..y, fixedDomainKernelP α lam D y z * f z) = f x) ∧
    ((f x + ∫ z in (0 : ℝ)..x, fixedDomainKernelQ α lam D x z * f z) +
      ∫ y in (0 : ℝ)..x, fixedDomainKernelP α lam D x y *
        (f y + ∫ z in (0 : ℝ)..y, fixedDomainKernelQ α lam D y z * f z) = f x) := by
  simp only [fixedDomainKernelP_def, fixedDomainKernelQ_def]
  exact ⟨volterra_lower_shifted_inv (σ := lam / α) hf hx,
    by simpa only [neg_neg] using volterra_lower_shifted_inv (σ := -(lam / α)) hf hx⟩

/-! ### 3. Private Calculus Helpers -/

private lemma ibp_twice_interval {a b : ℝ} (hab : a ≤ b) {k k' k'' u u' u'' : ℝ → ℝ}
    (hk : ContinuousOn k (Set.Icc a b)) (hk' : ContinuousOn k' (Set.Icc a b))
    (hk'' : ContinuousOn k'' (Set.Icc a b)) (hu : ContinuousOn u (Set.Icc a b))
    (hu' : ContinuousOn u' (Set.Icc a b)) (hu'' : ContinuousOn u'' (Set.Icc a b))
    (hdk : ∀ y ∈ Set.Ioo a b, HasDerivAt k (k' y) y)
    (hdk' : ∀ y ∈ Set.Ioo a b, HasDerivAt k' (k'' y) y)
    (hdu : ∀ y ∈ Set.Ioo a b, HasDerivAt u (u' y) y)
    (hdu' : ∀ y ∈ Set.Ioo a b, HasDerivAt u' (u'' y) y) :
    ∫ y in a..b, k y * u'' y =
      (k b * u' b - k a * u' a) - (k' b * u b - k' a * u a) + ∫ y in a..b, k'' y * u y := by
  have hi1 : IntervalIntegrable (fun y ↦ k' y * u' y) volume a b :=
    (hk'.mul hu').intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun y ↦ k y * u'' y) volume a b :=
    (hk.mul hu'').intervalIntegrable_of_Icc hab
  have hi3 : IntervalIntegrable (fun y ↦ k'' y * u y) volume a b :=
    (hk''.mul hu).intervalIntegrable_of_Icc hab
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hk.mul hu')
    (fun y hy ↦ (hdk y hy).mul (hdu' y hy)) (hi1.add hi2)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hk'.mul hu)
    (fun y hy ↦ (hdk' y hy).mul (hdu y hy)) (hi3.add hi1)
  rw [intervalIntegral.integral_add hi1 hi2] at h1
  rw [intervalIntegral.integral_add hi3 hi1] at h2
  simp only [Pi.mul_apply] at h1 h2; linarith

private lemma hasDerivWithinAt_integral_Ici_zero {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 b)) :
    HasDerivWithinAt (fun x ↦ ∫ y in (0 : ℝ)..x, g y) (g 0) (Set.Ici 0) 0 := by
  let gt : ℝ → ℝ := fun y ↦ g (min (max y 0) b)
  have hgt : Continuous gt := hg.comp_continuous ((continuous_id.max continuous_const).min
    continuous_const) fun y ↦ ⟨le_min (le_max_right y 0) hb.le, min_le_right _ _⟩
  have hderiv := (intervalIntegral.integral_hasDerivAt_right (hgt.intervalIntegrable 0 0)
    hgt.stronglyMeasurable.stronglyMeasurableAtFilter hgt.continuousAt).hasDerivWithinAt
    (s := Set.Ici 0)
  rw [show gt 0 = g 0 by simp [gt, hb.le]] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_ (by simp)
  filter_upwards [Ico_mem_nhdsGE hb] with x hx
  exact intervalIntegral.integral_congr fun y hy ↦ by
    rw [Set.uIcc_of_le hx.1] at hy; simp [gt, max_eq_left hy.1, min_eq_left (hy.2.trans hx.2.le)]

private lemma hasDerivWithinAt_zero_of_hasDerivAt_Ioo {b : ℝ} (hb : 0 < b) {f fx : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 b)) (hfx : ContinuousOn fx (Set.Icc 0 b))
    (hd : ∀ y ∈ Set.Ioo 0 b, HasDerivAt f (fx y) y) :
    HasDerivWithinAt f (fx 0) (Set.Ici 0) 0 := by
  refine ((hasDerivWithinAt_integral_Ici_zero hb hfx).const_add (f 0)).congr_of_eventuallyEq
    ?_ (by simp)
  filter_upwards [Ico_mem_nhdsGE hb] with x hx
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hf.mono (Set.Icc_subset_Icc_right hx.2.le))
    (fun y hy ↦ hd y ⟨hy.1, lt_of_lt_of_le hy.2 hx.2.le⟩)
    ((hfx.mono (Set.Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1)
  linarith

private lemma hasDerivWithinAt_volterra_zero {D : ℝ} (hD : 0 < D) {Φ : ℝ → ℝ → ℝ}
    (hΦ : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (Set.Icc 0 D ×ˢ Set.Icc 0 D)) :
    HasDerivWithinAt (fun x ↦ ∫ y in (0 : ℝ)..x, Φ x y) (Φ 0 0) (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
    (hΦ (0, 0) ⟨⟨le_rfl, hD.le⟩, ⟨le_rfl, hD.le⟩⟩) (ε / 2) (half_pos hε)
  refine ⟨min δ D, lt_min hδ_pos hD, fun x hx hdist ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx.2)
  rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hdist
  obtain ⟨hx_δ, hx_D⟩ := lt_min_iff.mp hdist
  have hint_le : ‖∫ y in (0 : ℝ)..x, (Φ x y - Φ 0 0)‖ ≤ (ε / 2) * |x - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
      rw [Set.uIoc_of_le hx_pos.le] at hy
      have hd : dist (x, y) (0, 0) < δ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
          abs_of_pos hx_pos, abs_of_nonneg hy.1.le]; exact ⟨hx_δ, lt_of_le_of_lt hy.2 hx_δ⟩
      exact (Real.dist_eq _ _ ▸ hδ ⟨⟨hx_pos.le, hx_D.le⟩, ⟨hy.1.le, hy.2.trans hx_D.le⟩⟩ hd).le
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hx_pos] at hint_le
  have hi1 : IntervalIntegrable (fun y ↦ Φ x y) volume 0 x :=
    (hΦ.comp (continuousOn_const.prodMk continuousOn_id) fun y (hy : y ∈ Set.Icc 0 x) ↦
      ⟨⟨hx_pos.le, hx_D.le⟩, ⟨hy.1, hy.2.trans hx_D.le⟩⟩).intervalIntegrable_of_Icc hx_pos.le
  have heq : slope (fun ξ ↦ ∫ y in (0 : ℝ)..ξ, Φ ξ y) 0 x - Φ 0 0 =
      x⁻¹ * ∫ y in (0 : ℝ)..x, (Φ x y - Φ 0 0) := by
    rw [slope_def_field, intervalIntegral.integral_same, sub_zero, sub_zero,
      intervalIntegral.integral_sub hi1 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]; field_simp [hx_pos.ne']
  rw [Real.dist_eq, heq, abs_mul, abs_of_pos (inv_pos.mpr hx_pos)]
  have hmul := mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hx_pos).le
  rw [mul_left_comm, inv_mul_cancel₀ hx_pos.ne', mul_one] at hmul; linarith

private lemma hasDerivAt_time_at_zero_fixed {D : ℝ} (hD : 0 < D) {f ft : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc 0 D ×ˢ Set.Ici 0))
    (hft : ContinuousOn (fun p : ℝ × ℝ ↦ ft p.1 p.2) (Set.Icc 0 D ×ˢ Set.Ioi 0))
    (hderiv : ∀ t > 0, ∀ x ∈ Set.Ioo 0 D, HasDerivAt (fun τ ↦ f x τ) (ft x t) t)
    {t₀ : ℝ} (ht₀ : 0 < t₀) : HasDerivAt (fun τ ↦ f 0 τ) (ft 0 t₀) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousWithinAt_iff.mp
    (hft (0, t₀) ⟨⟨le_rfl, hD.le⟩, ht₀⟩) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (min (t₀ / 2) D), lt_min hδ₁ (lt_min (half_pos ht₀) hD), fun t ht_ne hd ↦ ?_⟩
  have htp : 0 < t := by
    have h1 := lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at h1; linarith
  have hct : ∀ {s : ℝ}, 0 ≤ s → Tendsto (fun x ↦ f x s) (𝓝[>] 0) (𝓝 (f 0 s)) := fun hs ↦
    ((hf.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩
      ).continuousWithinAt ⟨le_rfl, hD.le⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hD) fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩))
  have htend : Tendsto (fun x ↦ slope (fun τ ↦ f x τ) t₀ t) (𝓝[>] 0)
      (𝓝 (slope (fun τ ↦ f 0 τ) t₀ t)) := by
    simp only [slope_def_field]; exact ((hct htp.le).sub (hct ht₀.le)).div_const (t - t₀)
  have hmvt : ∀ {a b x : ℝ}, 0 < a → a < b → x ∈ Set.Ioo 0 D →
      ∃ ξ ∈ Set.Ioo a b, ft x ξ = (f x b - f x a) / (b - a) := fun {a b x} ha hab hx ↦
    exists_hasDerivAt_eq_slope (fun τ ↦ f x τ) (ft x) hab
      (fun τ hτ ↦ (hderiv τ (ha.trans_le hτ.1) x hx).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ hderiv τ (ha.trans hτ.1) x hx)
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), |slope (fun τ ↦ f x τ) t₀ t - ft 0 t₀| ≤ ε / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁ (lt_min (half_pos ht₀) hD))] with x hx
    have hxD : x ∈ Set.Ioo 0 D :=
      ⟨hx.1, lt_of_lt_of_le hx.2 ((min_le_right _ _).trans (min_le_right _ _))⟩
    obtain ⟨ξ, hξp, hξa, hξe⟩ :
        ∃ ξ, 0 < ξ ∧ |ξ - t₀| < |t - t₀| ∧ slope (fun τ ↦ f x τ) t₀ t = ft x ξ := by
      rcases lt_or_gt_of_ne (Ne.symm ht_ne) with hlt | hgt
      · obtain ⟨ξ, h1, h2⟩ := hmvt ht₀ hlt hxD
        exact ⟨ξ, ht₀.trans h1.1, abs_lt.mpr ⟨by linarith [h1.1, abs_nonneg (t - t₀)],
          by linarith [h1.2, le_abs_self (t - t₀)]⟩, by rw [slope_def_field, h2]⟩
      · obtain ⟨ξ, h1, h2⟩ := hmvt htp hgt hxD
        exact ⟨ξ, htp.trans h1.1, abs_lt.mpr ⟨by linarith [h1.1, neg_abs_le (t - t₀)],
          by linarith [h1.2, abs_nonneg (t - t₀)]⟩, by rw [slope_comm, slope_def_field, h2]⟩
    have hξd : dist (x, ξ) (0, t₀) < δ₁ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact ⟨lt_of_lt_of_le hx.2 (min_le_left _ _),
        lt_trans hξa (lt_of_lt_of_le (Real.dist_eq t t₀ ▸ hd) (min_le_left _ _))⟩
    rw [hξe]; exact (Real.dist_eq _ _ ▸ hball ⟨⟨hxD.1.le, hxD.2.le⟩, Set.mem_Ioi.mpr hξp⟩ hξd).le
  have hne0 : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  rw [Real.dist_eq]; linarith [le_of_tendsto (htend.sub_const (ft 0 t₀)).abs hev]

private lemma hasDerivAt_volterra_shift_x {K K1 : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {S x : ℝ}
    (hx : x ∈ Set.Ioo 0 S) (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hK1 : Continuous (fun p : ℝ × ℝ ↦ K1 p.1 p.2))
    (hKd : ∀ u v : ℝ, HasDerivAt (fun ξ ↦ K ξ v) (K1 u v) u) (hf : ContinuousOn f (Set.Icc 0 S)) :
    HasDerivAt (fun ξ ↦ ∫ y in (0 : ℝ)..ξ, K (S - ξ) (S - y) * f y)
      (K (S - x) (S - x) * f x - ∫ y in (0 : ℝ)..x, K1 (S - x) (S - y) * f y) x := by
  set δ : ℝ := min (x / 2) ((S - x) / 2)
  have hδ_le : δ ≤ (S - x) / 2 := min_le_right _ _
  have hf_R : ContinuousOn (fun p : ℝ × ℝ ↦ f p.2)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (x - δ) (x + δ) ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1} :=
    hf.comp continuousOn_snd fun _ hp ↦ ⟨hp.2.1, hp.2.2.trans (by linarith [hp.1.2, hδ_le, hx.2])⟩
  have hsub : Continuous (fun p : ℝ × ℝ ↦ (S - p.1, S - p.2)) :=
    (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
  exact (hasDerivAt_integral_upper_self (a := 0) (x₀ := x) (δ := δ)
    (G := fun ξ y ↦ K (S - ξ) (S - y) * f y) (Gx := fun ξ y ↦ -K1 (S - ξ) (S - y) * f y)
    (lt_min (half_pos hx.1) (half_pos (sub_pos.mpr hx.2))) hx.1
    ((hK.comp hsub).continuousOn.mul hf_R) ((hK1.comp hsub).neg.continuousOn.mul hf_R)
    fun ξ y _ _ _ ↦ (((hKd (S - ξ) (S - y)).comp ξ
      (by simpa using (hasDerivAt_id ξ).const_sub S)).mul_const (f y)).congr_deriv (by ring)
    ).congr_deriv (by simp only [neg_mul, intervalIntegral.integral_neg]; ring)

/-! ### 4. Fixed-Domain Error System and Backstepping Equivalence -/

/-- Classical `C^{2,1}` fixed-domain estimation error system on `(0, D)`:
`u_t = α u_{xx} - p₁(x, D) u(0, t)`, `u_x(0, t) = -p₂(D) u(0, t)`, `u(D, t) = 0`. -/
def IsFixedDomainStefanError (α lam D : ℝ) (u ux uxx ut : ℝ → ℝ → ℝ) : Prop :=
  0 < D ∧ ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.Icc 0 D ×ˢ Set.Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ ux p.1 p.2) (Set.Icc 0 D ×ˢ Set.Ioi 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ uxx p.1 p.2) (Set.Icc 0 D ×ˢ Set.Ioi 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ ut p.1 p.2) (Set.Icc 0 D ×ˢ Set.Ioi 0) ∧
    (∀ t > 0, ∀ x ∈ Set.Ioo 0 D, HasDerivAt (fun y ↦ u y t) (ux x t) x) ∧
    (∀ t > 0, ∀ x ∈ Set.Ioo 0 D, HasDerivAt (fun y ↦ ux y t) (uxx x t) x) ∧
    (∀ t > 0, ∀ x ∈ Set.Ioo 0 D, HasDerivAt (fun τ ↦ u x τ) (ut x t) t) ∧
    (∀ t > 0, ∀ x ∈ Set.Ioo 0 D, ut x t = α * uxx x t - stefanObserverGainP1 α lam x D * u 0 t) ∧
    (∀ t > 0, ux 0 t = -stefanObserverGainP2 α lam D * u 0 t) ∧ (∀ t ≥ 0, u D t = 0)

/-- Definitional unfolding of `IsFixedDomainStefanError`. -/
theorem isFixedDomainStefanError_def (α lam D : ℝ) (u ux uxx ut : ℝ → ℝ → ℝ) :
    IsFixedDomainStefanError α lam D u ux uxx ut = (0 < D ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.Icc 0 D ×ˢ Set.Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ux p.1 p.2) (Set.Icc 0 D ×ˢ Set.Ioi 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ uxx p.1 p.2) (Set.Icc 0 D ×ˢ Set.Ioi 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ut p.1 p.2) (Set.Icc 0 D ×ˢ Set.Ioi 0) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 D, HasDerivAt (fun y ↦ u y t) (ux x t) x) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 D, HasDerivAt (fun y ↦ ux y t) (uxx x t) x) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 D, HasDerivAt (fun τ ↦ u x τ) (ut x t) t) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 D,
        ut x t = α * uxx x t - stefanObserverGainP1 α lam x D * u 0 t) ∧
      (∀ t > 0, ux 0 t = -stefanObserverGainP2 α lam D * u 0 t) ∧ (∀ t ≥ 0, u D t = 0)) := by rfl

/-- Characterization of `IsFixedDomainStefanError`. -/
@[simp]
theorem isFixedDomainStefanError_iff {α lam D : ℝ} {u ux uxx ut : ℝ → ℝ → ℝ} :
    IsFixedDomainStefanError α lam D u ux uxx ut ↔ 0 < D ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.Icc 0 D ×ˢ Set.Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ux p.1 p.2) (Set.Icc 0 D ×ˢ Set.Ioi 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ uxx p.1 p.2) (Set.Icc 0 D ×ˢ Set.Ioi 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ut p.1 p.2) (Set.Icc 0 D ×ˢ Set.Ioi 0) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 D, HasDerivAt (fun y ↦ u y t) (ux x t) x) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 D, HasDerivAt (fun y ↦ ux y t) (uxx x t) x) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 D, HasDerivAt (fun τ ↦ u x τ) (ut x t) t) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 D,
        ut x t = α * uxx x t - stefanObserverGainP1 α lam x D * u 0 t) ∧
      (∀ t > 0, ux 0 t = -stefanObserverGainP2 α lam D * u 0 t) ∧ (∀ t ≥ 0, u D t = 0) := by rfl

/-- Fixed-domain backstepping target transformation
`w(x, t) = u(x, t) + ∫₀ˣ Q(x, y) u(y, t) dy`. -/
def fixedDomainTargetW (α lam D : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u x t + ∫ y in (0 : ℝ)..x, fixedDomainKernelQ α lam D x y * u y t

/-- Definitional unfolding of `fixedDomainTargetW`. -/
theorem fixedDomainTargetW_def (α lam D : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    fixedDomainTargetW α lam D u x t =
      u x t + ∫ y in (0 : ℝ)..x, fixedDomainKernelQ α lam D x y * u y t := by rfl

/-- Exact Volterra inverse of `fixedDomainTargetW` on `[0, D]`:
`u(x, t) = w(x, t) + ∫₀ˣ P(x, y) w(y, t) dy`. -/
theorem fixedDomainTargetW_inv {α lam D : ℝ} {u : ℝ → ℝ → ℝ} {t : ℝ} (hD : 0 ≤ D)
    (hu : ContinuousOn (fun y ↦ u y t) (Set.Icc 0 D)) {x : ℝ} (hx : x ∈ Set.Icc 0 D) :
    u x t = fixedDomainTargetW α lam D u x t +
      ∫ y in (0 : ℝ)..x, fixedDomainKernelP α lam D x y * fixedDomainTargetW α lam D u y t := by
  simp only [fixedDomainTargetW_def]
  exact ((fixedDomainKernel_volterra_inv (α := α) (lam := lam) (D := D)
    (by rwa [Set.uIcc_of_le hD]) (by rwa [Set.uIcc_of_le hD])).2).symm

private lemma fixedDomainTargetW_hasDerivAt_x {α lam D : ℝ} {u ux uxx ut : ℝ → ℝ → ℝ}
    (herr : IsFixedDomainStefanError α lam D u ux uxx ut) {t : ℝ} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 D) :
    HasDerivAt (fun ξ ↦ fixedDomainTargetW α lam D u ξ t)
      (ux x t - (lam / (2 * α)) * (D - x) * u x t -
        ∫ y in (0 : ℝ)..x, goursatKernelDu (-(lam / α)) (D - x) (D - y) * u y t) x := by
  rcases herr with ⟨_, hu_c, _, _, _, h_ux, _⟩
  have hu_Icc : ContinuousOn (fun y ↦ u y t) (Set.Icc 0 D) :=
    hu_c.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, ht.le⟩
  have hint := hasDerivAt_volterra_shift_x hx (continuous_goursatKernel (-(lam / α)))
    (continuous_goursatKernelDu (-(lam / α))) (hasDerivAt_goursatKernel_fst (-(lam / α))) hu_Icc
  exact ((h_ux t ht x hx).add hint).congr_deriv (by rw [goursatKernel_diag]; ring)

private lemma fixedDomainTargetW_pde_alg {α lam D : ℝ} (hα : α ≠ 0) {u ux uxx ut : ℝ → ℝ → ℝ}
    (herr : IsFixedDomainStefanError α lam D u ux uxx ut) {t : ℝ} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 D) :
    ut x t + ∫ y in (0 : ℝ)..x, fixedDomainKernelQ α lam D x y * ut y t =
      α * (uxx x t - (lam / (2 * α)) * (D - x) * ux x t +
        (lam / (2 * α) - goursatKernelDu (-(lam / α)) (D - x) (D - x)) * u x t +
        ∫ y in (0 : ℝ)..x, goursatKernelDuu (-(lam / α)) (D - x) (D - y) * u y t) -
        lam * fixedDomainTargetW α lam D u x t := by
  rcases herr with ⟨_, hu_c, hux_c, huxx_c, hut_c, h_ux, h_uxx, _, hpde, hbc0, _⟩
  set σ : ℝ := -(lam / α); let Qy : ℝ → ℝ := fun y ↦ goursatKernel σ (D - x) (D - y)
  have hslice : ∀ {f : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc 0 D ×ˢ Set.Ioi 0) →
      ContinuousOn (fun y ↦ f y t) (Set.Icc 0 x) := fun hf ↦
    hf.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦
      ⟨⟨hy.1, hy.2.trans hx.2.le⟩, ht⟩
  have hu_Icc := hslice (hu_c.mono (Set.prod_mono_right Set.Ioi_subset_Ici_self))
  have hux_Icc := hslice hux_c; have huxx_Icc := hslice huxx_c; have hut_Icc := hslice hut_c
  have hp1_cont : Continuous (fun y ↦ stefanObserverGainP1 α lam y D) := by
    simp only [stefanObserverGainP1_def]; have := continuous_normalizedBesselI 2; fun_prop
  have hcK : ∀ {K : ℝ → ℝ → ℝ}, Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2) →
      Continuous (fun y ↦ K (D - x) (D - y)) :=
    fun hK ↦ hK.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
  have hK_y := hcK (continuous_goursatKernel σ)
  have h_ut_eq : ∀ y ∈ Set.Icc 0 x,
      ut y t = α * uxx y t - stefanObserverGainP1 α lam y D * u 0 t := fun y hy ↦
    have hne : (𝓝[Set.Ioo 0 x] y).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hx.1.ne]; exact hy)
    tendsto_nhds_unique (((hut_Icc.continuousWithinAt hy).mono_left
        (nhdsWithin_mono y Set.Ioo_subset_Icc_self)).congr'
      (eventually_nhdsWithin_of_forall fun z (hz : z ∈ Set.Ioo 0 x) ↦
        hpde t ht z ⟨hz.1, hz.2.trans hx.2⟩))
      ((((continuousOn_const.mul huxx_Icc).sub (hp1_cont.continuousOn.mul
        continuousOn_const)).continuousWithinAt hy).mono_left
        (nhdsWithin_mono y Set.Ioo_subset_Icc_self))
  have h_sub_ut : ∫ y in (0 : ℝ)..x, Qy y * ut y t = α * (∫ y in (0 : ℝ)..x, Qy y * uxx y t) -
      u 0 t * ∫ y in (0 : ℝ)..x, Qy y * stefanObserverGainP1 α lam y D := by
    have hi1 : IntervalIntegrable (fun y ↦ Qy y * uxx y t) volume 0 x :=
      (hK_y.continuousOn.mul huxx_Icc).intervalIntegrable_of_Icc hx.1.le
    have hi2 : IntervalIntegrable (fun y ↦ Qy y * stefanObserverGainP1 α lam y D) volume 0 x :=
      (hK_y.mul hp1_cont).intervalIntegrable 0 x
    rw [intervalIntegral.integral_congr fun y hy ↦ show Qy y * ut y t =
        α * (Qy y * uxx y t) - u 0 t * (Qy y * stefanObserverGainP1 α lam y D) by
        rw [Set.uIcc_of_le hx.1.le] at hy; rw [h_ut_eq y hy]; ring,
      intervalIntegral.integral_sub (hi1.const_mul α) (hi2.const_mul (u 0 t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hibp := ibp_twice_interval hx.1.le hK_y.continuousOn
    (show ContinuousOn (fun y ↦ -goursatKernelDv σ (D - x) (D - y)) (Set.Icc 0 x) from
      (hcK (continuous_goursatKernelDv σ)).neg.continuousOn)
    (hcK (continuous_goursatKernelDvv σ)).continuousOn hu_Icc hux_Icc huxx_Icc
    (fun y _ ↦ ((hasDerivAt_goursatKernel_snd σ (D - x) (D - y)).comp y
      (by simpa using (hasDerivAt_id y).const_sub D)).congr_deriv (by ring))
    (fun y _ ↦ (((hasDerivAt_goursatKernelDv_snd σ (D - x) (D - y)).comp y
      (by simpa using (hasDerivAt_id y).const_sub D)).fun_neg).congr_deriv (by ring))
    (fun y hy ↦ h_ux t ht y ⟨hy.1, hy.2.trans hx.2⟩)
    (fun y hy ↦ h_uxx t ht y ⟨hy.1, hy.2.trans hx.2⟩)
  simp only [sub_zero] at hibp
  have hp1_eq : ∀ y : ℝ,
      stefanObserverGainP1 α lam y D = α * goursatKernelDv (lam / α) (D - y) D := fun y ↦ by
    rw [stefanObserverGainP1_def, goursatKernelDv_def,
      show D ^ 2 - (y - D) ^ 2 = D ^ 2 - (D - y) ^ 2 by ring]; field_simp [hα]
  have hres_int : ∫ y in (0 : ℝ)..x, Qy y * stefanObserverGainP1 α lam y D =
      α * ∫ v in (D - x)..D, goursatKernel σ (D - x) v * goursatKernelDv (lam / α) v D := by
    rw [intervalIntegral.integral_congr fun y _ ↦ show Qy y * stefanObserverGainP1 α lam y D =
        α * (Qy y * goursatKernelDv (lam / α) (D - y) D) by rw [hp1_eq y]; ring,
      intervalIntegral.integral_const_mul]
    congr 1; simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left
      (fun v ↦ goursatKernel σ (D - x) v * goursatKernelDv (lam / α) v D) D (a := 0) (b := x)
  have hint_goursat : α * (∫ y in (0 : ℝ)..x, goursatKernelDvv σ (D - x) (D - y) * u y t) =
      α * (∫ y in (0 : ℝ)..x, goursatKernelDuu σ (D - x) (D - y) * u y t) -
        lam * ∫ y in (0 : ℝ)..x, Qy y * u y t := by
    have hi_uu : IntervalIntegrable (fun y ↦ goursatKernelDuu σ (D - x) (D - y) * u y t)
        volume 0 x :=
      ((hcK (continuous_goursatKernelDuu σ)).continuousOn.mul hu_Icc).intervalIntegrable_of_Icc
        hx.1.le
    have hi_K : IntervalIntegrable (fun y ↦ Qy y * u y t) volume 0 x :=
      (hK_y.continuousOn.mul hu_Icc).intervalIntegrable_of_Icc hx.1.le
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi_uu.const_mul α) (hi_K.const_mul lam)]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hαp : α * (goursatKernelDuu σ (D - x) (D - y) -
        goursatKernelDvv σ (D - x) (D - y)) = lam * Qy y := by
      rw [goursatKernel_goursat_pde]; dsimp only [Qy, σ]; field_simp [hα]
    linear_combination -u y t * hαp
  have hmul_diag : α * (goursatKernelDu σ (D - x) (D - x) + goursatKernelDv σ (D - x) (D - x)) =
      -(lam / 2) := by rw [goursatKernelDu_add_Dv_diag]; dsimp only [σ]; field_simp [hα]
  have h1 : α * (lam / (2 * α)) = lam / 2 := by field_simp [hα]
  have h2 : α * (σ / 2) = -(lam / 2) := by dsimp only [σ]; field_simp [hα]
  simp only [fixedDomainKernelQ_def, fixedDomainTargetW_def]
  dsimp only [Qy] at h_sub_ut hres_int hint_goursat
  rw [hpde t ht x hx, h_sub_ut, hibp, hres_int, hbc0 t ht, stefanObserverGainP2_def, hp1_eq x,
    show -(-(lam / (2 * α)) * D) = goursatKernel (lam / α) D D by rw [goursatKernel_diag]; ring,
    goursatKernel_diag]
  linear_combination hint_goursat -
    α * u 0 t * goursatKernel_resolvent_deriv_snd (lam / α) (D - x) D +
    u x t * hmul_diag + (D - x) * ux x t * (h2 + h1) - u x t * h1

/-- Fixed-domain backstepping equivalence (`\eqref{ch34-DBST}`–`(416)`): if `u` solves
`IsFixedDomainStefanError α lam D u ux uxx ut` and `α ≠ 0`, then
`w = fixedDomainTargetW α lam D u` satisfies `w_t = α w_{xx} - λ w` in `(0, D) × (0, ∞)`,
`w_x(0, t) = 0`, and `w(D, t) = 0`. -/
theorem fixedDomainTargetW_pde {α lam D : ℝ} (hα : α ≠ 0) {u ux uxx ut : ℝ → ℝ → ℝ}
    (herr : IsFixedDomainStefanError α lam D u ux uxx ut) :
    (∀ t > 0, ∀ x ∈ Set.Ioo 0 D,
      DifferentiableAt ℝ (fun y ↦ fixedDomainTargetW α lam D u y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ fixedDomainTargetW α lam D u y t)) x ∧
      HasDerivAt (fun τ ↦ fixedDomainTargetW α lam D u x τ)
        (α * deriv (deriv (fun y ↦ fixedDomainTargetW α lam D u y t)) x -
          lam * fixedDomainTargetW α lam D u x t) t) ∧
    (∀ t > 0, HasDerivWithinAt (fun x ↦ fixedDomainTargetW α lam D u x t) 0 (Set.Ici 0) 0) ∧
    (∀ t ≥ 0, fixedDomainTargetW α lam D u D t = 0) := by
  have herr' := herr
  rcases herr with ⟨hD, hu_c, hux_c, _, hut_c, h_ux, h_uxx, h_ut, _, hbc0, hbcD⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x hx
    have hu_Icc : ContinuousOn (fun y ↦ u y t) (Set.Icc 0 D) :=
      hu_c.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, ht.le⟩
    have hwx := fixedDomainTargetW_hasDerivAt_x herr' ht hx
    have hwxx : HasDerivAt (fun ξ ↦ ux ξ t - (lam / (2 * α)) * (D - ξ) * u ξ t -
        ∫ y in (0 : ℝ)..ξ, goursatKernelDu (-(lam / α)) (D - ξ) (D - y) * u y t)
        (uxx x t - (lam / (2 * α)) * (D - x) * ux x t +
          (lam / (2 * α) - goursatKernelDu (-(lam / α)) (D - x) (D - x)) * u x t +
          ∫ y in (0 : ℝ)..x, goursatKernelDuu (-(lam / α)) (D - x) (D - y) * u y t) x :=
      (((h_uxx t ht x hx).sub ((((hasDerivAt_id' x).const_sub D).const_mul (lam / (2 * α))).mul
        (h_ux t ht x hx))).sub (hasDerivAt_volterra_shift_x hx (continuous_goursatKernelDu _)
        (continuous_goursatKernelDuu _) (hasDerivAt_goursatKernelDu_fst _) hu_Icc)).congr_deriv
        (by ring)
    have hwxx_deriv := hwxx.congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with ξ hξ
      exact (fixedDomainTargetW_hasDerivAt_x herr' ht hξ).deriv
    refine ⟨hwx.differentiableAt, hwxx_deriv.differentiableAt, ?_⟩
    have hQ : Continuous (fun p : ℝ × ℝ ↦ fixedDomainKernelQ α lam D x p.1) := by
      simp only [fixedDomainKernelQ_def]
      exact (continuous_goursatKernel _).comp
        (continuous_const.prodMk (continuous_const.sub continuous_fst))
    have hwt := (h_ut t ht x hx).add (hasDerivAt_integral_param_const
      (F := fun y τ ↦ fixedDomainKernelQ α lam D x y * u y τ)
      (Ft := fun y τ ↦ fixedDomainKernelQ α lam D x y * ut y τ) hx.1.le (half_pos ht)
      (hQ.continuousOn.mul (hu_c.mono fun _ hp ↦ ⟨⟨hp.1.1, hp.1.2.trans hx.2.le⟩,
        Set.mem_Ici.mpr (by linarith [hp.2.1])⟩))
      (hQ.continuousOn.mul (hut_c.mono fun _ hp ↦ ⟨⟨hp.1.1, hp.1.2.trans hx.2.le⟩,
        Set.mem_Ioi.mpr (by linarith [hp.2.1])⟩))
      fun y hy τ hτ ↦ by
        have hτp : 0 < τ := by linarith [hτ.1]
        rcases hy.1.eq_or_lt with rfl | hy_pos
        · exact (hasDerivAt_time_at_zero_fixed hD hu_c hut_c h_ut hτp).const_mul _
        · exact (h_ut τ hτp y ⟨hy_pos, lt_of_le_of_lt hy.2 hx.2⟩).const_mul _)
    rw [hwxx_deriv.deriv]; exact hwt.congr_deriv (fixedDomainTargetW_pde_alg hα herr' ht hx)
  · intro t ht
    have hu_Icc : ContinuousOn (fun y ↦ u y t) (Set.Icc 0 D) :=
      hu_c.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, ht.le⟩
    have hux_Icc : ContinuousOn (fun y ↦ ux y t) (Set.Icc 0 D) :=
      hux_c.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, ht⟩
    have hK : Continuous (fun p : ℝ × ℝ ↦ fixedDomainKernelQ α lam D p.1 p.2) := by
      simp only [fixedDomainKernelQ_def]
      exact (continuous_goursatKernel _).comp
        ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))
    refine ((hasDerivWithinAt_zero_of_hasDerivAt_Ioo hD hu_Icc hux_Icc (h_ux t ht)).add
      (hasDerivWithinAt_volterra_zero (Φ := fun x y ↦ fixedDomainKernelQ α lam D x y * u y t) hD
        (hK.continuousOn.mul (hu_Icc.comp continuousOn_snd fun _ hp ↦ hp.2)))).congr_deriv ?_
    rw [hbc0 t ht, stefanObserverGainP2_def, fixedDomainKernelQ_diag]; ring
  · intro t ht
    rw [fixedDomainTargetW_def, hbcD t ht, zero_add, intervalIntegral.integral_congr fun y _ ↦ by
        rw [fixedDomainKernelQ_boundary, zero_mul], intervalIntegral.integral_zero]

/-- Stationary eigenmode non-vacuity witness for `IsFixedDomainStefanError` on
`(α, λ, D) = (1, 1, 1)` with `u(x, t) = exp(-μ t) (w(x) + ∫₀ˣ P(x, y) w(y) dy)`, where
`w(x) = cos(π x / 2)` and `μ = (π / 2)² + 1`, satisfying `u(0, 0) = 1 ≠ 0`. -/
theorem exists_nontrivial_isFixedDomainStefanError :
    ∃ (u ux uxx ut : ℝ → ℝ → ℝ),
      IsFixedDomainStefanError 1 1 1 u ux uxx ut ∧ u 0 0 ≠ 0 := by
  set kw : ℝ := Real.pi / 2
  set μ : ℝ := kw ^ 2 + 1
  let φ : ℝ → ℝ := fun x ↦ Real.cos (kw * x)
  let φ' : ℝ → ℝ := fun x ↦ -kw * Real.sin (kw * x)
  let φ'' : ℝ → ℝ := fun x ↦ -(kw ^ 2) * Real.cos (kw * x)
  let ψ : ℝ → ℝ := fun x ↦ φ x + ∫ y in (0 : ℝ)..x, goursatKernel 1 (1 - x) (1 - y) * φ y
  let ψ' : ℝ → ℝ := fun x ↦ φ' x + goursatKernel 1 (1 - x) (1 - x) * φ x -
    ∫ y in (0 : ℝ)..x, goursatKernelDu 1 (1 - x) (1 - y) * φ y
  let ψ'' : ℝ → ℝ := fun x ↦ φ'' x + (-(1 / 2 : ℝ) - goursatKernelDu 1 (1 - x) (1 - x)) * φ x +
    goursatKernel 1 (1 - x) (1 - x) * φ' x +
    ∫ y in (0 : ℝ)..x, goursatKernelDuu 1 (1 - x) (1 - y) * φ y
  have hφ_c : Continuous φ := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hφ'_c : Continuous φ' :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hφ''_c : Continuous φ'' :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hφ_d : ∀ x, HasDerivAt φ (φ' x) x := fun x ↦
    ((Real.hasDerivAt_cos (kw * x)).comp x ((hasDerivAt_id' x).const_mul kw)).congr_deriv
      (by simp only [φ']; ring)
  have hφ'_d : ∀ x, HasDerivAt φ' (φ'' x) x := fun x ↦
    (((Real.hasDerivAt_sin (kw * x)).comp x ((hasDerivAt_id' x).const_mul kw)).const_mul
      (-kw)).congr_deriv (by simp only [φ'']; ring)
  have hshift : Continuous (fun p : ℝ × ℝ ↦ (1 - p.1, 1 - p.2)) :=
    (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
  have hdiagK : Continuous (fun x ↦ goursatKernel 1 (1 - x) (1 - x)) :=
    (continuous_goursatKernel 1).comp
      ((continuous_const.sub continuous_id).prodMk (continuous_const.sub continuous_id))
  have hdiagDu : Continuous (fun x ↦ goursatKernelDu 1 (1 - x) (1 - x)) :=
    (continuous_goursatKernelDu 1).comp
      ((continuous_const.sub continuous_id).prodMk (continuous_const.sub continuous_id))
  have hψ_c : Continuous ψ := hφ_c.add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (((continuous_goursatKernel 1).comp hshift).mul (hφ_c.comp continuous_snd)) continuous_id)
  have hψ'_c : Continuous ψ' := (hφ'_c.add (hdiagK.mul hφ_c)).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (((continuous_goursatKernelDu 1).comp hshift).mul (hφ_c.comp continuous_snd)) continuous_id)
  have hψ''_c : Continuous ψ'' :=
    ((hφ''_c.add ((continuous_const.sub hdiagDu).mul hφ_c)).add (hdiagK.mul hφ'_c)).add
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (((continuous_goursatKernelDuu 1).comp hshift).mul (hφ_c.comp continuous_snd))
        continuous_id)
  have hψ_d : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' x) x := fun x hx ↦
    ((hφ_d x).add (hasDerivAt_volterra_shift_x hx (continuous_goursatKernel 1)
      (continuous_goursatKernelDu 1) (hasDerivAt_goursatKernel_fst 1)
      hφ_c.continuousOn)).congr_deriv (by simp only [ψ']; ring)
  have hψ'_d : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ' (ψ'' x) x := fun x hx ↦ by
    have hdiag : HasDerivAt (fun ξ ↦ goursatKernel 1 (1 - ξ) (1 - ξ)) (-(1 / 2 : ℝ)) x := by
      rw [show (fun ξ ↦ goursatKernel 1 (1 - ξ) (1 - ξ)) = fun ξ ↦ (1 / 2 : ℝ) * (1 - ξ) from
        funext fun ξ ↦ goursatKernel_diag 1 (1 - ξ)]
      exact (((hasDerivAt_id' x).const_sub 1).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    exact (((hφ'_d x).add (hdiag.fun_mul (hφ_d x))).sub
      (hasDerivAt_volterra_shift_x hx (continuous_goursatKernelDu 1)
        (continuous_goursatKernelDuu 1) (hasDerivAt_goursatKernelDu_fst 1)
        hφ_c.continuousOn)).congr_deriv (by simp only [ψ'']; ring)
  have hψ0 : ψ 0 = 1 := by simp [ψ, φ]
  have hψ1 : ψ 1 = 0 := by
    simp only [ψ, φ, kw, mul_one, Real.cos_pi_div_two, sub_self, zero_add]
    rw [show (fun y ↦ goursatKernel 1 0 (1 - y) * Real.cos (Real.pi / 2 * y)) = fun _ ↦ 0 from
      funext fun y ↦ by rw [goursatKernel_zero_left, zero_mul], intervalIntegral.integral_zero]
  have hψ'0 : ψ' 0 = (1 / 2 : ℝ) * ψ 0 := by
    simp only [ψ', ψ, φ', φ, sub_zero, intervalIntegral.integral_same, add_zero, mul_zero,
      Real.sin_zero, Real.cos_zero, mul_one, zero_add, goursatKernel_diag]
  have hψ_ode : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ψ'' x - stefanObserverGainP1 1 1 x 1 * ψ 0 = -μ * ψ x := fun x hx ↦ by
    have hK_snd : ∀ {K : ℝ → ℝ → ℝ}, Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2) →
        Continuous (fun y ↦ K (1 - x) (1 - y)) :=
      fun hK ↦ hK.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
    have hibp := ibp_twice_interval hx.1.le
      (hK_snd (continuous_goursatKernel 1)).continuousOn
      (hK_snd (continuous_goursatKernelDv 1)).neg.continuousOn
      (hK_snd (continuous_goursatKernelDvv 1)).continuousOn
      hφ_c.continuousOn hφ'_c.continuousOn hφ''_c.continuousOn
      (fun y _ ↦ ((hasDerivAt_goursatKernel_snd 1 (1 - x) (1 - y)).comp y
        (by simpa using (hasDerivAt_id y).const_sub 1)).congr_deriv
        (by simp only [Pi.neg_apply]; ring))
      (fun y _ ↦ (((hasDerivAt_goursatKernelDv_snd 1 (1 - x) (1 - y)).comp y
        (by simpa using (hasDerivAt_id y).const_sub 1)).fun_neg).congr_deriv (by ring))
      (fun y _ ↦ hφ_d y) (fun y _ ↦ hφ'_d y)
    simp only [sub_zero, Pi.neg_apply] at hibp
    have hφ''_eq : ∀ y, φ'' y = -(kw ^ 2) * φ y := fun _ ↦ rfl
    have hi1 : IntervalIntegrable (fun y ↦ goursatKernelDuu 1 (1 - x) (1 - y) * φ y)
        volume 0 x :=
      ((hK_snd (continuous_goursatKernelDuu 1)).continuousOn.mul
        hφ_c.continuousOn).intervalIntegrable_of_Icc hx.1.le
    have hi2 : IntervalIntegrable (fun y ↦ goursatKernelDvv 1 (1 - x) (1 - y) * φ y)
        volume 0 x :=
      ((hK_snd (continuous_goursatKernelDvv 1)).continuousOn.mul
        hφ_c.continuousOn).intervalIntegrable_of_Icc hx.1.le
    have hgoursat : (∫ y in (0 : ℝ)..x, goursatKernelDuu 1 (1 - x) (1 - y) * φ y) -
        (∫ y in (0 : ℝ)..x, goursatKernelDvv 1 (1 - x) (1 - y) * φ y) =
        -∫ y in (0 : ℝ)..x, goursatKernel 1 (1 - x) (1 - y) * φ y := by
      rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      linear_combination φ y * goursatKernel_goursat_pde 1 (1 - x) (1 - y)
    have hφ''_int : ∫ y in (0 : ℝ)..x, goursatKernel 1 (1 - x) (1 - y) * φ'' y =
        -(kw ^ 2) * ∫ y in (0 : ℝ)..x, goursatKernel 1 (1 - x) (1 - y) * φ y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by rw [hφ''_eq y]; ring
    have hp1 : stefanObserverGainP1 1 1 x 1 = goursatKernelDv 1 (1 - x) 1 := by
      rw [stefanObserverGainP1_def, goursatKernelDv_def,
        show (1 : ℝ) ^ 2 - (x - 1) ^ 2 = 1 ^ 2 - (1 - x) ^ 2 by ring]; simp
    have hφ0 : φ 0 = 1 := by simp [φ]
    have hφ'0 : φ' 0 = 0 := by simp [φ']
    rw [hψ0, hp1]
    simp only [ψ, ψ'', μ]
    rw [hφ''_eq x]
    rw [hφ0, hφ'0, mul_zero, sub_zero] at hibp
    linear_combination -hibp + hφ''_int + hgoursat -
      φ x * goursatKernelDu_add_Dv_diag 1 (1 - x)
  let u : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-μ * t) * ψ x
  let ux : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-μ * t) * ψ' x
  let uxx : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-μ * t) * ψ'' x
  let ut : ℝ → ℝ → ℝ := fun x t ↦ -μ * Real.exp (-μ * t) * ψ x
  have hexp_c : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-μ * p.2)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_snd)
  refine ⟨u, ux, uxx, ut, ⟨one_pos,
    (hexp_c.mul (hψ_c.comp continuous_fst)).continuousOn,
    (hexp_c.mul (hψ'_c.comp continuous_fst)).continuousOn,
    (hexp_c.mul (hψ''_c.comp continuous_fst)).continuousOn,
    ((continuous_const.mul hexp_c).mul (hψ_c.comp continuous_fst)).continuousOn,
    fun t _ x hx ↦ (hψ_d x hx).const_mul (Real.exp (-μ * t)),
    fun t _ x hx ↦ (hψ'_d x hx).const_mul (Real.exp (-μ * t)),
    fun t _ x _ ↦ ((((hasDerivAt_id' t).const_mul (-μ)).exp).mul_const (ψ x)).congr_deriv
      (by simp only [ut]; ring),
    fun t _ x hx ↦ ?_,
    fun t _ ↦ ?_,
    fun t _ ↦ by simp only [u, hψ1, mul_zero]⟩,
    by simp [u, hψ0]⟩
  · have hode := hψ_ode x hx
    simp only [ut, uxx, u, one_mul]
    rw [show ψ'' x = -μ * ψ x + stefanObserverGainP1 1 1 x 1 * ψ 0 by linarith only [hode]]
    ring
  · simp only [ux, u, stefanObserverGainP2_def, hψ'0]; ring

/-! ### 5. Moving-Boundary Observer, Error System, and Reduction -/

/-- Classical moving-boundary Luenberger PDE observer for the one-phase Stefan problem measuring
interface position `Y₁(t) = s(t)` and wall temperature `Y₂(t) = T(0, t)`. -/
structure IsStefanObserver
    (α k Tm lam : ℝ) (qc : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (That : ℝ → ℝ → ℝ) : Prop where
  /-- Continuity of the estimated temperature on `stefanClosedDomain s`. -/
  temp_cont : ContinuousOn (fun p : ℝ × ℝ ↦ That p.1 p.2) (stefanClosedDomain s)
  /-- Melting-temperature Dirichlet boundary condition at `x = s(t)`. -/
  melting_bc : ∀ t ≥ 0, That (s t) t = Tm
  /-- Observer PDE `T̂_t = α T̂_{xx} + p₁(x, s(t)) (T(0, t) - T̂(0, t))`. -/
  observer_pde : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
    DifferentiableAt ℝ (fun y ↦ That y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ That y t)) x ∧
    HasDerivAt (fun τ ↦ That x τ) (α * deriv (deriv (fun y ↦ That y t)) x +
      stefanObserverGainP1 α lam x (s t) * (T 0 t - That 0 t)) t
  /-- Wall boundary condition `T̂_x(0, t) = -q_c(t)/k + p₂(s(t)) (T(0, t) - T̂(0, t))`. -/
  observer_bc : ∀ t > 0, ContinuousAt qc t →
    HasDerivWithinAt (fun x ↦ That x t)
      (-qc t / k + stefanObserverGainP2 α lam (s t) * (T 0 t - That 0 t)) (Set.Ici 0) 0

/-- Classical `C^{2,1}` moving-boundary estimation error system (`u = T - T̂`) with continuous
spatial derivatives `ux`, `uxx`, time derivative `ut`, and mixed derivative `uxt` on
`stefanClosedDomain s`. -/
structure IsStefanObserverError (α lam : ℝ) (s : ℝ → ℝ) (u ux uxx ut : ℝ → ℝ → ℝ) : Prop where
  /-- Continuity of `u` on `stefanClosedDomain s`. -/
  u_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (stefanClosedDomain s)
  /-- Continuity of `u_x` on `stefanClosedDomain s`. -/
  ux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ux p.1 p.2) (stefanClosedDomain s)
  /-- Continuity of `u_{xx}` on `stefanClosedDomain s`. -/
  uxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ uxx p.1 p.2) (stefanClosedDomain s)
  /-- Continuity of `u_t` on `stefanClosedDomain s`. -/
  ut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ut p.1 p.2) (stefanClosedDomain s)
  /-- Interior first spatial derivative `∂_x u = u_x`. -/
  has_ux : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun y ↦ u y t) (ux x t) x
  /-- Interior second spatial derivative `∂_x u_x = u_{xx}`. -/
  has_uxx : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun y ↦ ux y t) (uxx x t) x
  /-- Interior time derivative `∂_t u = u_t`. -/
  has_ut : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ u x τ) (ut x t) t
  /-- Existence of a continuous mixed derivative `u_{xt} = ∂_t u_x` on `stefanClosedDomain s`. -/
  has_uxt : ∃ uxt : ℝ → ℝ → ℝ, ContinuousOn (fun p : ℝ × ℝ ↦ uxt p.1 p.2) (stefanClosedDomain s) ∧
    ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ ux x τ) (uxt x t) t
  /-- Interior error PDE `u_t(x, t) = α u_{xx}(x, t) - p₁(x, s(t)) u(0, t)`. -/
  error_pde : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t),
    ut x t = α * uxx x t - stefanObserverGainP1 α lam x (s t) * u 0 t
  /-- Left boundary condition `u_x(0, t) = -p₂(s(t)) u(0, t)`. -/
  error_bc_left : ∀ t > 0, ux 0 t = -stefanObserverGainP2 α lam (s t) * u 0 t
  /-- Right boundary condition `u(s(t), t) = 0`. -/
  error_bc_right : ∀ t ≥ 0, u (s t) t = 0

/-- Plant-minus-observer reduction: for a classical Stefan plant `(T, s)` with nonzero thermal
conductivity `k ≠ 0` and observer `That` driven by a piecewise continuous wall heat flux `qc`, if
the error `u = T - That` has classical `C^{2,1}` regularity on `stefanClosedDomain s`, then
`(u, ux, uxx, ut)` solves `IsStefanObserverError`. -/
theorem isStefanObserverError_sub
    {α β k Tm s₀ lam : ℝ} (hk : k ≠ 0) {T₀ qc s : ℝ → ℝ} {T That ux uxx ut : ℝ → ℝ → ℝ}
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s)
    (hobs : IsStefanObserver α k Tm lam qc T s That) (hqc : IsPiecewiseContinuousOnIci qc)
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ux p.1 p.2) (stefanClosedDomain s))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ uxx p.1 p.2) (stefanClosedDomain s))
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ut p.1 p.2) (stefanClosedDomain s))
    (h_ux : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun y ↦ T y t - That y t) (ux x t) x)
    (h_uxx : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun y ↦ ux y t) (uxx x t) x)
    (h_ut : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ T x τ - That x τ) (ut x t) t)
    (h_uxt : ∃ uxt : ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ ↦ uxt p.1 p.2) (stefanClosedDomain s) ∧
      ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ ux x τ) (uxt x t) t) :
    IsStefanObserverError α lam s (fun x t ↦ T x t - That x t) ux uxx ut where
  u_cont := hsol.continuousOn_T.sub hobs.temp_cont
  ux_cont := hux_cont; uxx_cont := huxx_cont; ut_cont := hut_cont
  has_ux := h_ux; has_uxx := h_uxx; has_ut := h_ut; has_uxt := h_uxt
  error_pde t ht x hx := by
    obtain ⟨Tx, Txx, Tt, _, _, _, _, hint, _, _⟩ := hsol.exists_derivatives
    obtain ⟨_, hTxx, hTt, hTpde⟩ := hint t ht x hx
    obtain ⟨_, hH2, hHt⟩ := hobs.observer_pde t ht x hx
    have hux_ev : (fun y ↦ ux y t) =ᶠ[𝓝 x]
        fun y ↦ Tx y t - deriv (fun z ↦ That z t) y := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact (h_ux t ht y hy).unique
        ((hint t ht y hy).1.sub (hobs.observer_pde t ht y hy).1.hasDerivAt)
    have huxx_eq := (h_uxx t ht x hx).unique
      ((hTxx.sub hH2.hasDerivAt).congr_of_eventuallyEq hux_ev)
    rw [(h_ut t ht x hx).unique (hTt.sub hHt), hTpde, huxx_eq]; ring
  error_bc_left t ht := by
    obtain ⟨Tx, _, _, _, _, _, _, _, _, hleft⟩ := hsol.exists_derivatives
    let u : ℝ → ℝ → ℝ := fun x t ↦ T x t - That x t
    have hu_c : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (stefanClosedDomain s) :=
      hsol.continuousOn_T.sub hobs.temp_cont
    have h_at_cont : ∀ τ > 0, ContinuousAt qc τ →
        ux 0 τ = -stefanObserverGainP2 α lam (s τ) * u 0 τ := fun τ hτ hqc_τ ↦ by
      obtain ⟨_, hTx0, hflux⟩ := hleft τ hτ hqc_τ
      have hIcc_mem : Set.Icc 0 (s τ) ∈ nhdsWithin 0 (Set.Ici 0) :=
        mem_of_superset (Ico_mem_nhdsGE (hsol.s_pos hτ.le)) Set.Ico_subset_Icc_self
      have hTx0_Ici : HasDerivWithinAt (fun y ↦ T y τ) (-qc τ / k) (Set.Ici 0) 0 :=
        (hTx0.mono_of_mem_nhdsWithin hIcc_mem).congr_deriv (by rw [← hflux]; field_simp [hk])
      have hsub := hTx0_Ici.sub (hobs.observer_bc τ hτ hqc_τ)
      have hslice : ∀ {f : ℝ → ℝ → ℝ},
          ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (stefanClosedDomain s) →
          ContinuousOn (fun y ↦ f y τ) (Set.Icc 0 (s τ)) := fun hf ↦
        hf.comp (continuousOn_id.prodMk continuousOn_const)
          fun y hy ↦ mem_stefanClosedDomain_iff.mpr ⟨hτ.le, hy⟩
      have hderiv_ux := hasDerivWithinAt_zero_of_hasDerivAt_Ioo (hsol.s_pos hτ.le)
        (hslice hu_c) (hslice hux_cont) (h_ux τ hτ)
      linarith [(hderiv_ux.derivWithin (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici)).symm.trans
        (hsub.derivWithin (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici))]
    obtain ⟨S, hS⟩ := hqc.exists_finset_continuousAt_Ioc (b := t + 1) (by linarith)
    have hcont0 : ∀ {f : ℝ → ℝ → ℝ},
        ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (stefanClosedDomain s) →
        ContinuousAt (fun τ ↦ f 0 τ) t := fun hf ↦
      (hf.comp (continuousOn_const.prodMk continuousOn_id) fun τ (hτ : τ ∈ Set.Ici (0 : ℝ)) ↦
        mem_stefanClosedDomain_iff.mpr ⟨hτ, le_rfl, (hsol.s_pos hτ).le⟩).continuousAt
        (Ici_mem_nhds ht)
    have hcont_rhs := ((show Continuous fun y : ℝ ↦ -stefanObserverGainP2 α lam y by
        simp only [stefanObserverGainP2_def]; fun_prop).continuousAt.comp
      (hsol.continuousOn_s.continuousAt (Ici_mem_nhds ht))).mul (hcont0 hu_c)
    have hnotS : ∀ᶠ τ in 𝓝[>] t, ∀ r ∈ S, τ ≠ r := (eventually_all_finset S).mpr fun r _ ↦ by
      rcases le_or_gt r t with hrt | htr
      · exact eventually_nhdsWithin_of_forall fun τ (hτ : τ ∈ Set.Ioi t) ↦ (hrt.trans_lt hτ).ne'
      · filter_upwards [Ioo_mem_nhdsGT htr] with τ hτ; exact hτ.2.ne
    have hev : (fun τ ↦ ux 0 τ) =ᶠ[𝓝[>] t]
        fun τ ↦ -stefanObserverGainP2 α lam (s τ) * u 0 τ := by
      filter_upwards [Ioo_mem_nhdsGT (lt_add_one t), hnotS] with τ hτ hτS
      exact h_at_cont τ (by linarith [hτ.1])
        (hS τ ⟨by linarith [hτ.1], hτ.2.le⟩ fun hr ↦ hτS _ hr rfl)
    have hne : (𝓝[>] t).NeBot := nhdsGT_neBot t
    exact tendsto_nhds_unique
      (((hcont0 hux_cont).tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      (hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds)
  error_bc_right t ht := by rw [hsol.interface_eq ht, hobs.melting_bc t ht, sub_self]

/-! ### 6. Section 3.2 Single-Boundary-Measurement Coupled Observer and Witness -/

/-- Section 3.2 coupled PDE-ODE observer measuring only the inlet wall temperature
`Y(t) = T(0, t)` and estimating both `That` and `shat` via
`\eqref{challenge-observerPDE}`–`\eqref{challenge-observerODE}`. -/
structure IsSingleBoundaryStefanObserver (α k β Tm lam l : ℝ) (qc : ℝ → ℝ) (T : ℝ → ℝ → ℝ)
    (That : ℝ → ℝ → ℝ) (shat : ℝ → ℝ) : Prop where
  /-- Strict positivity of the estimated moving boundary on `[0, ∞)`. -/
  shat_pos : ∀ t ≥ 0, 0 < shat t
  /-- Continuity of the estimated moving boundary on `[0, ∞)`. -/
  shat_cont : ContinuousOn shat (Set.Ici 0)
  /-- Differentiability of the estimated moving boundary on `(0, ∞)`. -/
  shat_diff : ∀ t > 0, DifferentiableAt ℝ shat t
  /-- Continuity of the estimated temperature on `stefanClosedDomain shat`. -/
  temp_cont : ContinuousOn (fun p : ℝ × ℝ ↦ That p.1 p.2) (stefanClosedDomain shat)
  /-- Melting-temperature Dirichlet boundary condition at `x = ŝ(t)`. -/
  melting_bc : ∀ t ≥ 0, That (shat t) t = Tm
  /-- Observer PDE `T̂_t = α T̂_{xx} + p₁(x, ŝ(t)) (T(0, t) - T̂(0, t))`. -/
  observer_pde : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (shat t),
    DifferentiableAt ℝ (fun y ↦ That y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ That y t)) x ∧
    HasDerivAt (fun τ ↦ That x τ) (α * deriv (deriv (fun y ↦ That y t)) x +
      stefanObserverGainP1 α lam x (shat t) * (T 0 t - That 0 t)) t
  /-- Wall boundary condition `T̂_x(0, t) = -q_c(t)/k + p₂(ŝ(t)) (T(0, t) - T̂(0, t))`. -/
  observer_bc : ∀ t > 0, ContinuousAt qc t →
    HasDerivWithinAt (fun x ↦ That x t)
      (-qc t / k + stefanObserverGainP2 α lam (shat t) * (T 0 t - That 0 t)) (Set.Ici 0) 0
  /-- Observer interface ODE `ŝ'(t) = -β T̂_x(ŝ(t), t) + l (T(0, t) - T̂(0, t))`. -/
  interface_ode : ∀ t > 0, HasDerivAt shat
    (-β * derivWithin (fun x ↦ That x t) (Set.Iic (shat t)) (shat t) + l * (T 0 t - That 0 t)) t

/-- Any classical solution `(T, s)` of `IsOnePhaseStefanSolution` with `k ≠ 0` satisfies
`IsSingleBoundaryStefanObserver` with `That = T` and `shat = s` for every `lam, l : ℝ`. -/
theorem isSingleBoundaryStefanObserver_of_solution
    {α β k Tm s₀ : ℝ} (hk : k ≠ 0) {T₀ qc : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s) (lam l : ℝ) :
    IsSingleBoundaryStefanObserver α k β Tm lam l qc T T s where
  shat_pos _ ht := hsol.s_pos ht
  shat_cont := hsol.continuousOn_s
  shat_diff _ ht := (hsol.hasDerivAt_s ht).differentiableAt
  temp_cont := hsol.continuousOn_T
  melting_bc _ ht := hsol.interface_eq ht
  observer_pde t ht x hx := by
    obtain ⟨Tx, Txx, Tt, _, _, _, _, hint, _, _⟩ := hsol.exists_derivatives
    have hTx_ev : deriv (fun y ↦ T y t) =ᶠ[𝓝 x] fun y ↦ Tx y t := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact (hint t ht y hy).1.deriv
    have hd2 : HasDerivAt (deriv (fun y ↦ T y t)) (Txx x t) x :=
      (hint t ht x hx).2.1.congr_of_eventuallyEq hTx_ev
    refine ⟨(hint t ht x hx).1.differentiableAt, hd2.differentiableAt, ?_⟩
    rw [hd2.deriv, ← (hint t ht x hx).2.2.2]
    simpa only [sub_self, mul_zero, add_zero] using (hint t ht x hx).2.2.1
  observer_bc t ht hqc := by
    obtain ⟨Tx, _, _, _, _, _, _, _, _, hleft⟩ := hsol.exists_derivatives
    obtain ⟨_, hTx0, hflux⟩ := hleft t ht hqc
    have hIcc_mem : Set.Icc 0 (s t) ∈ nhdsWithin 0 (Set.Ici 0) :=
      mem_of_superset (Ico_mem_nhdsGE (hsol.s_pos ht.le)) Set.Ico_subset_Icc_self
    refine (hTx0.mono_of_mem_nhdsWithin hIcc_mem).congr_deriv ?_
    simp only [sub_self, mul_zero, add_zero]; rw [← hflux]; field_simp [hk]
  interface_ode t ht := by
    obtain ⟨Tx, _, _, _, _, _, _, _, hstefan, _⟩ := hsol.exists_derivatives
    obtain ⟨hTx_s, hs_d⟩ := hstefan t ht.le
    have hIcc_mem : Set.Icc 0 (s t) ∈ nhdsWithin (s t) (Set.Iic (s t)) :=
      mem_of_superset (Ioc_mem_nhdsLE (hsol.s_pos ht.le)) Set.Ioc_subset_Icc_self
    have hdx := (hTx_s.mono_of_mem_nhdsWithin hIcc_mem).derivWithin
      (uniqueDiffOn_Iic (s t) (s t) Set.self_mem_Iic)
    rw [hdx, sub_self, mul_zero, add_zero]
    exact hs_d.hasDerivAt (Ici_mem_nhds ht)

/-- Concrete nontrivial strictly moving traveling-wave witness satisfying both
`IsOnePhaseStefanSolution` and `IsSingleBoundaryStefanObserver` with strictly positive parameters
`α = k = β = s₀ = c = lam = l = 1` and strictly positive interface speed `s'(t) = 1`. -/
theorem exists_nontrivial_singleBoundaryStefanObserver :
    let T₀ : ℝ → ℝ := fun x ↦ Real.exp (1 - x) - 1
    let qc : ℝ → ℝ := fun t ↦ Real.exp (1 + t)
    let T : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (1 + t - x) - 1
    let s : ℝ → ℝ := fun t ↦ 1 + t
    IsOnePhaseStefanSolution 1 1 1 0 1 T₀ qc T s ∧
      IsSingleBoundaryStefanObserver 1 1 1 0 1 1 qc T T s ∧
      (∀ t : ℝ, HasDerivAt s 1 t) ∧ (∀ t ≥ 0, (0 : ℝ) < T 0 t) := by
  have hsol : IsOnePhaseStefanSolution 1 1 1 0 1
      (fun x ↦ Real.exp (1 - x) - 1) (fun t ↦ Real.exp (1 + t))
      (fun x t ↦ Real.exp (1 + t - x) - 1) (fun t ↦ 1 + t) := by
    simpa [stefanTravelingWaveTemp_def, stefanTravelingWaveFlux_def,
      stefanTravelingWaveInterface_def] using
      isOnePhaseStefanSolution_travelingWave (α := 1) (β := 1) (s₀ := 1) (c := 1) 1 0
        one_pos one_pos one_pos zero_le_one
  refine ⟨hsol, isSingleBoundaryStefanObserver_of_solution one_ne_zero hsol 1 1,
    fun t ↦ by simpa using (hasDerivAt_id t).const_add (1 : ℝ),
    fun t ht ↦ by simpa using Real.one_lt_exp_iff.mpr (by linarith : (0 : ℝ) < 1 + t)⟩

end Papers.arxiv_2111_11617

end

end
