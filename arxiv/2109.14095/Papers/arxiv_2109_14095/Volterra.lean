module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cenk Demir, Shumon Koga, and Miroslav Krstic, "Neuron Growth Control by PDE Backstepping: Axon
Length Regulation by Tubulin Flux Actuation in Soma", arXiv:2109.14095 (v1, 2021-09-28),
https://arxiv.org/abs/2109.14095. Original paper copyright (c) 2021 the authors, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2109_14095.Kernels
public import Papers.arxiv_2109_14095.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Volterra Resolvent Identities and Spatial Backstepping Inversion

Formalization of the parametric Volterra integral calculus, exact resolvent identities between
the forward and inverse backstepping kernels (`Kernels.lean`), and exact $H^1$ spatial
invertibility of the backstepping transformation `\eqref{bkst}` (`arXiv:2109.14095v1`, Section 3.2,
lines 441--457).

## Main declarations

- **Parametric kernel-integral differentiation**:
  `hasDerivWithinAt_integral_kernel_left`, `continuousOn_integral_kernel_left`.
- **Volterra resolvent identities**:
  `invPhiKernel_eq_phiKernel_add_integral`, `invBacksteppingKernel_resolvent`.
- **Exact spatial backstepping inversion**:
  `volterra_spatial_inversion`, `volterra_spatial_deriv_inversion`.

## Source correspondence

- Section 3.2 (lines 441--457): `invPhiKernel_eq_phiKernel_add_integral`,
  `invBacksteppingKernel_resolvent`, `volterra_spatial_inversion`,
  `volterra_spatial_deriv_inversion`.

## Formalization Notes

Using the corrected kernel matrices `matN1` and `matN2` from `Kernels.lean`, the inverse Volterra
kernel `invBacksteppingKernel` and vector `invPhiKernel` satisfy the exact spatial resolvent
identities and invert the forward backstepping transformation `\eqref{bkst}` identically on
`[0, l]`.
-/

@[expose] public section

namespace Papers.arxiv_2109_14095

open MeasureTheory Set
open scoped Matrix Topology

/-! ### 1. Parametric Differentiation and Continuity of Volterra Kernel Integrals -/

section ParametricVolterra

private lemma hasDerivAt_integral_fixed_upper {G Gx : ℝ × ℝ → ℝ}
    (hG : Continuous G) (hGx : Continuous Gx)
    (hd : ∀ x y : ℝ, HasDerivAt (fun r ↦ G (r, y)) (Gx (x, y)) x)
    {u : ℝ → ℝ} {a b : ℝ} (hu : ContinuousOn u (Icc a b))
    {c d : ℝ} (hc : a ≤ c) (hcd : c ≤ d) (hd_le : d ≤ b) (x : ℝ) :
    HasDerivAt (fun r ↦ ∫ y in c..d, G (r, y) * u y) (∫ y in c..d, Gx (x, y) * u y) x := by
  have hK : IsCompact (Metric.closedBall x 1 ×ˢ Icc c d) :=
    (isCompact_closedBall x 1).prod isCompact_Icc
  obtain ⟨CG, hCG⟩ := hK.exists_bound_of_continuousOn hGx.continuousOn
  obtain ⟨Cu, hCu⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn
    (hu.mono (Icc_subset_Icc hc hd_le))
  have hCG0 : 0 ≤ CG := (norm_nonneg _).trans (hCG (x, c)
    ⟨Metric.mem_closedBall_self zero_le_one, ⟨le_rfl, hcd⟩⟩)
  have hCu0 : 0 ≤ Cu := (norm_nonneg _).trans (hCu c ⟨le_rfl, hcd⟩)
  have hu_int : ∀ r : ℝ, IntervalIntegrable (fun y ↦ G (r, y) * u y) volume c d := fun r ↦
    (((hG.comp (continuous_const.prodMk continuous_id)).continuousOn.mono
      (subset_univ _)).mul (hu.mono (Icc_subset_Icc hc hd_le))).intervalIntegrable_of_Icc hcd
  have hGx_int : IntervalIntegrable (fun y ↦ Gx (x, y) * u y) volume c d :=
    (((hGx.comp (continuous_const.prodMk continuous_id)).continuousOn.mono
      (subset_univ _)).mul (hu.mono (Icc_subset_Icc hc hd_le))).intervalIntegrable_of_Icc hcd
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r y ↦ G (r, y) * u y) (F' := fun r y ↦ Gx (r, y) * u y)
    (bound := fun _ ↦ CG * Cu) (Metric.closedBall_mem_nhds x zero_lt_one) ?_ (hu_int x) ?_ ?_
    intervalIntegrable_const ?_).2
  · exact Filter.Eventually.of_forall fun r ↦
      (uIoc_of_le hcd).symm ▸ (hu_int r).aestronglyMeasurable
  · exact (uIoc_of_le hcd).symm ▸ hGx_int.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y hy r hr ↦ ?_
    rw [uIoc_of_le hcd] at hy
    have hyI : y ∈ Icc c d := Ioc_subset_Icc_self hy
    rw [norm_mul]
    exact mul_le_mul (hCG (r, y) ⟨hr, hyI⟩) (hCu y hyI) (norm_nonneg _) hCG0
  · exact Filter.Eventually.of_forall fun y _ r _ ↦ (hd r y).mul_const (u y)

private lemma intervalIntegrable_kernel_mul {G : ℝ × ℝ → ℝ} (hG : Continuous G)
    {u : ℝ → ℝ} {l : ℝ} (hu : ContinuousOn u (Icc 0 l)) (r : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ l) :
    IntervalIntegrable (fun y ↦ G (r, y) * u y) volume a b :=
  ((((hG.comp ((continuous_const : Continuous fun _ : ℝ ↦ r).prodMk
    continuous_id)).continuousOn).mul hu).mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc
    hab

private lemma intervalIntegrable_kernel_mul_uIcc {G : ℝ × ℝ → ℝ} (hG : Continuous G)
    {u : ℝ → ℝ} {l : ℝ} (hu : ContinuousOn u (Icc 0 l)) (r : ℝ)
    {a b : ℝ} (ha : a ∈ Icc 0 l) (hb : b ∈ Icc 0 l) :
    IntervalIntegrable (fun y ↦ G (r, y) * u y) volume a b :=
  ((((hG.comp ((continuous_const : Continuous fun _ : ℝ ↦ r).prodMk
    continuous_id)).continuousOn).mul hu).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- **Parametric Leibniz differentiation of a kernel integral at the lower limit**: if
`G, Gx : ℝ × ℝ → ℝ` are continuous, `∂₁G = Gx`, `0 ≤ l`, and `u` is continuous on `[0, l]`, then
`r ↦ ∫ y in r..l, G (r, y) * u y` is differentiable within `[0, l]` at every `x ∈ [0, l]` with
derivative `-G (x, x) * u x + ∫ y in x..l, Gx (x, y) * u y`. -/
theorem hasDerivWithinAt_integral_kernel_left {G Gx : ℝ × ℝ → ℝ}
    (hG : Continuous G) (hGx : Continuous Gx)
    (hd : ∀ x y : ℝ, HasDerivAt (fun r ↦ G (r, y)) (Gx (x, y)) x)
    {u : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l) (hu : ContinuousOn u (Icc 0 l))
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    HasDerivWithinAt (fun r ↦ ∫ y in r..l, G (r, y) * u y)
      (-G (x, x) * u x + ∫ y in x..l, Gx (x, y) * u y) (Icc 0 l) x := by
  have hint_0l :=
    hasDerivAt_integral_fixed_upper hG hGx hd (a := 0) (b := l) hu le_rfl hl le_rfl x
  have hint_0x :=
    hasDerivAt_integral_fixed_upper hG hGx hd (a := 0) (b := l) hu le_rfl hx.1 hx.2 x
  have hftc : HasDerivWithinAt (fun r ↦ ∫ y in (0 : ℝ)..r, G (x, y) * u y) (G (x, x) * u x)
      (Icc 0 l) x := by
    let f : ℝ → ℝ := fun y ↦ G (x, y) * u y
    have hf : ContinuousOn f (Icc 0 l) :=
      ((hG.comp ((continuous_const : Continuous fun _ : ℝ ↦ x).prodMk
        continuous_id)).continuousOn).mul hu
    let g : ℝ → ℝ := IccExtend hl ((Icc 0 l).domRestrict f)
    have hg : Continuous g :=
      (continuousOn_iff_continuous_domRestrict.1 hf).comp continuous_projIcc
    have hd_g : HasDerivAt (fun r ↦ ∫ y in (0 : ℝ)..r, g y) (g x) x :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
        hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    refine (hd_g.hasDerivWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun r hr ↦ ?_) ?_).congr_deriv
      (IccExtend_of_mem hl ((Icc 0 l).domRestrict f) hx)
    · refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hr.1] at hy
      exact (IccExtend_of_mem hl ((Icc 0 l).domRestrict f) ⟨hy.1, hy.2.trans hr.2⟩).symm
    · refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hx.1] at hy
      exact (IccExtend_of_mem hl ((Icc 0 l).domRestrict f) ⟨hy.1, hy.2.trans hx.2⟩).symm
  have hE : (fun r ↦ ∫ y in x..r, (G (r, y) - G (x, y)) * u y) =o[𝓝[Icc 0 l] x]
      fun r ↦ r - x := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hK : IsCompact (Metric.closedBall x 1 ×ˢ Icc (0 : ℝ) l) :=
      (isCompact_closedBall x 1).prod isCompact_Icc
    obtain ⟨CG, hCG⟩ := hK.exists_bound_of_continuousOn hGx.continuousOn
    obtain ⟨Cu, hCu⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := l)).exists_bound_of_continuousOn hu
    have hCG0 : 0 ≤ CG := (norm_nonneg _).trans (hCG (x, 0)
      ⟨Metric.mem_closedBall_self zero_le_one, ⟨le_rfl, hl⟩⟩)
    have hCu0 : 0 ≤ Cu := (norm_nonneg _).trans (hCu 0 ⟨le_rfl, hl⟩)
    let δ : ℝ := min 1 (ε / (CG * Cu + 1))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ), self_mem_nhdsWithin] with
      r hr hrI
    have hr1 : |r - x| ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hr
      exact hr.le.trans (min_le_left _ _)
    have hsub : uIcc x r ⊆ Icc 0 l := uIcc_subset_Icc hx hrI
    have hbd : ∀ y ∈ uIoc x r, ‖(G (r, y) - G (x, y)) * u y‖ ≤ (CG * Cu) * |r - x| := by
      intro y hy
      have hyI : y ∈ Icc 0 l := hsub (uIoc_subset_uIcc hy)
      have hmvt : |G (r, y) - G (x, y)| ≤ CG * |r - x| := by
        have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ G (s, y))
          (f' := fun s ↦ Gx (s, y)) (s := uIcc x r) (fun s _ ↦ (hd s y).hasDerivWithinAt)
          (fun s hs ↦ by
            refine hCG (s, y) ⟨?_, hyI⟩
            rw [Metric.mem_closedBall, Real.dist_eq]
            rcases le_total x r with hxr | hrx
            · rw [uIcc_of_le hxr] at hs
              rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2, abs_sub_le_iff.1 hr1]
            · rw [uIcc_of_ge hrx] at hs
              rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]; linarith [hs.1, abs_sub_le_iff.1 hr1])
          (convex_uIcc x r) left_mem_uIcc right_mem_uIcc
        simpa [Real.norm_eq_abs] using hm
      rw [norm_mul, Real.norm_eq_abs]
      calc |G (r, y) - G (x, y)| * ‖u y‖
          ≤ (CG * |r - x|) * Cu := mul_le_mul hmvt (hCu y hyI) (norm_nonneg _) (by positivity)
        _ = (CG * Cu) * |r - x| := by ring
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have h_eps : CG * Cu * |r - x| ≤ ε := by
      rw [Metric.mem_ball, Real.dist_eq] at hr
      have hlt : |r - x| ≤ ε / (CG * Cu + 1) := hr.le.trans (min_le_right _ _)
      have h1 : CG * Cu * |r - x| ≤ CG * Cu * (ε / (CG * Cu + 1)) :=
        mul_le_mul_of_nonneg_left hlt (by positivity)
      have h2 : CG * Cu * (ε / (CG * Cu + 1)) ≤ (CG * Cu + 1) * (ε / (CG * Cu + 1)) := by
        gcongr; linarith
      simpa [mul_div_cancel₀ _ (by positivity : CG * Cu + 1 ≠ 0)] using h1.trans h2
    simpa only [Real.norm_eq_abs] using hint_norm.trans (mul_le_mul_of_nonneg_right h_eps
      (abs_nonneg _))
  have heq_0r : ∀ r ∈ Icc 0 l,
      (∫ y in (0 : ℝ)..r, G (x, y) * u y) + (∫ y in (0 : ℝ)..x, G (r, y) * u y) +
        (∫ y in x..r, (G (r, y) - G (x, y)) * u y) - (∫ y in (0 : ℝ)..x, G (x, y) * u y) =
      ∫ y in (0 : ℝ)..r, G (r, y) * u y := fun r hrI ↦ by
    have h1 := intervalIntegrable_kernel_mul hG hu r le_rfl hx.1 hx.2
    have h2 := intervalIntegrable_kernel_mul_uIcc hG hu r hx hrI
    have h3 := intervalIntegrable_kernel_mul_uIcc hG hu x hx hrI
    have h4 := intervalIntegrable_kernel_mul hG hu x le_rfl hx.1 hx.2
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals h4 h3
    have hsub : (∫ y in x..r, G (r, y) * u y) - (∫ y in x..r, G (x, y) * u y) =
        ∫ y in x..r, (G (r, y) - G (x, y)) * u y := by
      rw [← intervalIntegral.integral_sub h2 h3]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_; ring
    linarith
  have h0r : HasDerivWithinAt (fun r ↦ ∫ y in (0 : ℝ)..r, G (r, y) * u y)
      (G (x, x) * u x + ∫ y in (0 : ℝ)..x, Gx (x, y) * u y) (Icc 0 l) x := by
    have hE' : HasDerivWithinAt (fun r ↦ ∫ y in x..r, (G (r, y) - G (x, y)) * u y) 0
        (Icc 0 l) x := by
      rw [hasDerivWithinAt_iff_isLittleO]
      simpa only [intervalIntegral.integral_same, sub_zero, smul_zero] using hE
    have hsum := ((hftc.add hint_0x.hasDerivWithinAt).add hE').sub
      (hasDerivWithinAt_const x (Icc 0 l) (∫ y in (0 : ℝ)..x, G (x, y) * u y))
    refine (hsum.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun r hrI ↦ ?_)
      ?_).congr_deriv (by simp)
    · simp only [Pi.sub_apply, Pi.add_apply]; exact (heq_0r r hrI).symm
    · simp only [Pi.sub_apply, Pi.add_apply]; exact (heq_0r x hx).symm
  have heq_rl : ∀ r ∈ Icc 0 l,
      (∫ y in (0 : ℝ)..l, G (r, y) * u y) - (∫ y in (0 : ℝ)..r, G (r, y) * u y) =
      ∫ y in r..l, G (r, y) * u y := fun r hrI ↦ by
    have h1 := intervalIntegrable_kernel_mul hG hu r le_rfl hrI.1 hrI.2
    have h2 := intervalIntegrable_kernel_mul hG hu r hrI.1 hrI.2 le_rfl
    have hsp := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  have hdiff := hint_0l.hasDerivWithinAt.sub h0r
  refine (hdiff.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun r hrI ↦ ?_)
    ?_).congr_deriv ?_
  · simp only [Pi.sub_apply]; exact (heq_rl r hrI).symm
  · simp only [Pi.sub_apply]; exact (heq_rl x hx).symm
  · have h1 := intervalIntegrable_kernel_mul hGx hu x le_rfl hx.1 hx.2
    have h2 := intervalIntegrable_kernel_mul hGx hu x hx.1 hx.2 le_rfl
    have hsp := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith

/-- Continuity of `r ↦ ∫ y in r..l, G (r, y) * u y` on `[0, l]`. -/
theorem continuousOn_integral_kernel_left {G Gx : ℝ × ℝ → ℝ}
    (hG : Continuous G) (hGx : Continuous Gx)
    (hd : ∀ x y : ℝ, HasDerivAt (fun r ↦ G (r, y)) (Gx (x, y)) x)
    {u : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l) (hu : ContinuousOn u (Icc 0 l)) :
    ContinuousOn (fun r ↦ ∫ y in r..l, G (r, y) * u y) (Icc 0 l) :=
  fun _ hx ↦ (hasDerivWithinAt_integral_kernel_left hG hGx hd hl hu hx).continuousWithinAt

end ParametricVolterra

/-! ### 2. Exact Volterra Resolvent Identity for `\varphi` and `q` -/

section ResolventIdentity

private lemma hasDerivAt_integral_param_upper_zero {G Gx : ℝ × ℝ → ℝ}
    (hG : Continuous G) (hGx : Continuous Gx)
    (hd : ∀ x y : ℝ, HasDerivAt (fun r ↦ G (r, y)) (Gx (x, y)) x) (s : ℝ) :
    HasDerivAt (fun r ↦ ∫ y in r..0, G (r, y)) (-G (s, s) + ∫ y in s..0, Gx (s, y)) s := by
  have hneg : (fun r ↦ ∫ y in r..0, G (r, y)) = fun r ↦ -(∫ y in (0 : ℝ)..r, G (r, y)) := by
    ext r; exact intervalIntegral.integral_symm 0 r
  rw [hneg]
  suffices h0 : HasDerivAt (fun r ↦ ∫ y in (0 : ℝ)..r, G (r, y))
      (G (s, s) + ∫ y in (0 : ℝ)..s, Gx (s, y)) s by
    refine h0.neg.congr_deriv ?_
    rw [intervalIntegral.integral_symm 0 s]; ring
  have hA : HasDerivAt (fun r ↦ ∫ y in (0 : ℝ)..r, G (s, y)) (G (s, s)) s := by
    have hc : Continuous fun y ↦ G (s, y) := hG.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hB : HasDerivAt (fun r ↦ ∫ y in (0 : ℝ)..s, G (r, y)) (∫ y in (0 : ℝ)..s, Gx (s, y)) s := by
    have hK : IsCompact (Metric.closedBall s 1 ×ˢ uIcc (0 : ℝ) s) :=
      (isCompact_closedBall s 1).prod isCompact_uIcc
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hGx.continuousOn
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r y ↦ G (r, y)) (F' := fun r y ↦ Gx (r, y))
      (bound := fun _ ↦ C) (Metric.closedBall_mem_nhds s zero_lt_one) ?_ ?_ ?_ ?_
      intervalIntegrable_const ?_).2
    · exact Filter.Eventually.of_forall fun r ↦
        (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact (hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 s
    · exact (hGx.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y hy r hr ↦
        hC (r, y) ⟨hr, uIoc_subset_uIcc hy⟩
    · exact Filter.Eventually.of_forall fun y _ r _ ↦ hd r y
  have hE : (fun r ↦ ∫ y in s..r, (G (r, y) - G (s, y))) =o[𝓝 s] fun r ↦ r - s := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hK : IsCompact (Metric.closedBall s 1 ×ˢ Metric.closedBall s 1) :=
      (isCompact_closedBall s 1).prod (isCompact_closedBall s 1)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hGx.continuousOn
    have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC (s, s) ⟨Metric.mem_closedBall_self zero_le_one,
      Metric.mem_closedBall_self zero_le_one⟩)
    let δ : ℝ := min 1 (ε / (C + 1))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
    filter_upwards [Metric.ball_mem_nhds s hδ] with r hr
    have hr1 : |r - s| ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hr
      exact hr.le.trans (min_le_left _ _)
    have hbd_diff : ∀ y ∈ uIcc s r, |G (r, y) - G (s, y)| ≤ C * |r - s| := fun y hy ↦ by
      have hy1 : y ∈ Metric.closedBall s 1 := by
        rw [Metric.mem_closedBall, Real.dist_eq]
        rcases le_total s r with hsr | hrs
        · rw [uIcc_of_le hsr] at hy
          rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2, abs_sub_le_iff.1 hr1]
        · rw [uIcc_of_ge hrs] at hy
          rw [abs_of_nonpos (sub_nonpos.mpr hy.2)]
          have hle : s - r ≤ 1 := by linarith [abs_sub_le_iff.1 hr1]
          linarith [hy.1]
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u ↦ G (u, y))
        (f' := fun u ↦ Gx (u, y)) (s := uIcc s r) (fun u _ ↦ (hd u y).hasDerivWithinAt)
        (fun u hu ↦ by
          refine hC (u, y) ⟨?_, hy1⟩
          rw [Metric.mem_closedBall, Real.dist_eq]
          rcases le_total s r with hsr | hrs
          · rw [uIcc_of_le hsr] at hu
            rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2, abs_sub_le_iff.1 hr1]
          · rw [uIcc_of_ge hrs] at hu
            rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]; linarith [hu.1, abs_sub_le_iff.1 hr1])
        (convex_uIcc s r) left_mem_uIcc right_mem_uIcc
      simpa [Real.norm_eq_abs] using hmvt
    have hint_norm : ‖∫ y in s..r, (G (r, y) - G (s, y))‖ ≤ (C * |r - s|) * |r - s| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun y hy ↦ hbd_diff y (uIoc_subset_uIcc hy))
    have h_eps : C * |r - s| ≤ ε := by
      rw [Metric.mem_ball, Real.dist_eq] at hr
      have hlt : |r - s| ≤ ε / (C + 1) := hr.le.trans (min_le_right _ _)
      have h1 : C * |r - s| ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hlt hC_nn
      have h2 : C * (ε / (C + 1)) ≤ (C + 1) * (ε / (C + 1)) := by gcongr; linarith
      simpa [mul_div_cancel₀ _ (by linarith : C + 1 ≠ 0)] using h1.trans h2
    simpa only [Real.norm_eq_abs] using hint_norm.trans (mul_le_mul_of_nonneg_right h_eps
      (abs_nonneg _))
  have hE' : HasDerivAt (fun r ↦ ∫ y in s..r, (G (r, y) - G (s, y))) 0 s := by
    rw [hasDerivAt_iff_isLittleO]
    simpa only [intervalIntegral.integral_same, sub_zero, smul_zero] using hE
  have hsum := ((hA.add hB).add hE').sub
    (hasDerivAt_const s (∫ y in (0 : ℝ)..s, G (s, y)))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
  · have h2 : IntervalIntegrable (fun y ↦ G (r, y)) volume 0 s :=
      (hG.comp ((continuous_const : Continuous fun _ : ℝ ↦ r).prodMk
        continuous_id)).intervalIntegrable 0 s
    have h3 : IntervalIntegrable (fun y ↦ G (r, y)) volume s r :=
      (hG.comp ((continuous_const : Continuous fun _ : ℝ ↦ r).prodMk
        continuous_id)).intervalIntegrable s r
    have h4 : IntervalIntegrable (fun y ↦ G (s, y)) volume s r :=
      (hG.comp ((continuous_const : Continuous fun _ : ℝ ↦ s).prodMk
        continuous_id)).intervalIntegrable s r
    have h5 : IntervalIntegrable (fun y ↦ G (s, y)) volume 0 s :=
      (hG.comp ((continuous_const : Continuous fun _ : ℝ ↦ s).prodMk
        continuous_id)).intervalIntegrable 0 s
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals h2 h3
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals h5 h4
    have hsub : (∫ y in s..r, G (r, y)) - (∫ y in s..r, G (s, y)) =
        ∫ y in s..r, (G (r, y) - G (s, y)) := (intervalIntegral.integral_sub h3 h4).symm
    simp only [Pi.sub_apply, Pi.add_apply]; linarith
  · simp

private lemma proj_intervalIntegral_comm {f : ℝ → Fin 2 → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin 2) :
    (∫ y in a..b, f y) i = ∫ y in a..b, f y i :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).intervalIntegral_comp_comm
    hf).symm

private lemma vec_integral_hasDerivAt_param_upper_zero
    {G Gx : ℝ × ℝ → Fin 2 → ℝ} (hG : Continuous G) (hGx : Continuous Gx)
    (hd : ∀ x y : ℝ, HasDerivAt (fun r ↦ G (r, y)) (Gx (x, y)) x) (s : ℝ) :
    HasDerivAt (fun r ↦ ∫ y in r..0, G (r, y)) (-G (s, s) + ∫ y in s..0, Gx (s, y)) s := by
  rw [hasDerivAt_pi]
  intro i
  have heq : (fun r ↦ (∫ y in r..0, G (r, y)) i) = fun r ↦ ∫ y in r..0, G (r, y) i := by
    ext r
    exact proj_intervalIntegral_comm
      ((hG.comp ((continuous_const : Continuous fun _ : ℝ ↦ r).prodMk
        continuous_id)).intervalIntegrable r 0) i
  rw [heq]
  have hd_i := hasDerivAt_integral_param_upper_zero ((continuous_apply i).comp hG)
    ((continuous_apply i).comp hGx) (fun x y ↦ hasDerivAt_pi.1 (hd x y) i) s
  refine hd_i.congr_deriv ?_
  have hgi : IntervalIntegrable (fun y ↦ Gx (s, y)) volume s 0 :=
    (hGx.comp ((continuous_const : Continuous fun _ : ℝ ↦ s).prodMk
      continuous_id)).intervalIntegrable s 0
  simp [proj_intervalIntegral_comm hgi i]

private lemma vec_intervalIntegral_ibp_zero {a a' : ℝ → ℝ}
    (ha : ∀ y, HasDerivAt a (a' y) y) (ha' : Continuous a')
    {f f' : ℝ → Fin 2 → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : Continuous f') (s : ℝ) :
    ∫ y in s..0, a' y • f y = (a 0 • f 0 - a s • f s) - ∫ y in s..0, a y • f' y := by
  have ha_cont : Continuous a := continuous_iff_continuousAt.2 fun y ↦ (ha y).continuousAt
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun y ↦ (hf y).continuousAt
  have hprod : ∀ y ∈ uIcc s 0, HasDerivAt (fun z ↦ a z • f z) (a' y • f y + a y • f' y) y :=
    fun y _ ↦ ((ha y).smul (hf y)).congr_deriv (add_comm _ _)
  have hint1 : IntervalIntegrable (fun y ↦ a' y • f y) volume s 0 :=
    (ha'.smul hf_cont).intervalIntegrable s 0
  have hint2 : IntervalIntegrable (fun y ↦ a y • f' y) volume s 0 :=
    (ha_cont.smul hf').intervalIntegrable s 0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  exact eq_sub_of_add_eq hftc

private lemma vecMul_intervalIntegral {M : Matrix (Fin 2) (Fin 2) ℝ} {g : ℝ → Fin 2 → ℝ}
    {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
    (∫ y in a..b, g y) ᵥ* M = ∫ y in a..b, (g y ᵥ* M) := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ v ᵥ* M
      map_add' := fun u v ↦ Matrix.add_vecMul M u v
      map_smul' := fun c v ↦ Matrix.smul_vecMul c v M
      cont := continuous_pi fun j ↦ by simp only [Matrix.vecMul, dotProduct]; fun_prop }
  exact (L.intervalIntegral_comp_comm hg).symm

private lemma kernel_ode_algebra_step (D a g : ℝ) (hD : D ≠ 0) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (B C K φ φ' φ'' ψ ψ' ψ'' I0 I1 I2 : Fin 2 → ℝ) (q0 q0' : ℝ)
    (hq0 : D * q0 = -(ψ ⬝ᵥ B)) (hq0' : D * q0' = -(ψ' ⬝ᵥ B))
    (hphi : D • φ'' + φ' ᵥ* (Matrix.vecMulVec B C - a • 1) -
      φ ᵥ* (g • 1 + A + (a / D) • Matrix.vecMulVec B C) = 0)
    (hpsi : D • ψ'' - a • ψ' - ψ ᵥ* (g • 1 + A + Matrix.vecMulVec B K) = 0)
    (hint : D • (I2 - φ'' + q0' • C + q0 • (K - ((C ⬝ᵥ B) / D) • C)) =
      (I0 - φ) ᵥ* (g • 1 + A + (a / D) • Matrix.vecMulVec B C) -
      (q0 • C + (I1 - φ')) ᵥ* (Matrix.vecMulVec B C - a • 1)) :
    D • (I2 - ψ'') + (I1 - ψ') ᵥ* (Matrix.vecMulVec B C - a • 1) -
      (I0 - ψ) ᵥ* (g • 1 + A + (a / D) • Matrix.vecMulVec B C) = 0 := by
  have expand1 (u : Fin 2 → ℝ) :
      u ᵥ* (g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A + (a / D) • Matrix.vecMulVec B C) =
        g • u + u ᵥ* A + (a / D) • ((u ⬝ᵥ B) • C) := by
    rw [Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.vecMul_smul, vecMul_vecMulVec]
  have expand2 (u : Fin 2 → ℝ) :
      u ᵥ* (Matrix.vecMulVec B C - a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        (u ⬝ᵥ B) • C - a • u := by
    have hsub : Matrix.vecMulVec B C - a • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.vecMulVec B C + (-a) • 1 := by rw [neg_smul, sub_eq_add_neg]
    rw [hsub, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one, vecMul_vecMulVec, neg_smul,
      sub_eq_add_neg]
  have expandK (u : Fin 2 → ℝ) :
      u ᵥ* (g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A + Matrix.vecMulVec B K) =
        g • u + u ᵥ* A + (u ⬝ᵥ B) • K := by
    rw [Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one,
      vecMul_vecMulVec]
  rw [expand1, expand2] at hphi hint ⊢
  rw [expandK] at hpsi
  have hA1 : ((I0 - φ) ᵥ* A) = I0 ᵥ* A - φ ᵥ* A := Matrix.sub_vecMul A I0 φ
  have hA2 : ((I0 - ψ) ᵥ* A) = I0 ᵥ* A - ψ ᵥ* A := Matrix.sub_vecMul A I0 ψ
  rw [hA1] at hint
  rw [hA2]
  ext i
  have hi_phi := congrFun hphi i
  have hi_psi := congrFun hpsi i
  have hi_int := congrFun hint i
  have hdot1 : (I0 - φ) ⬝ᵥ B = I0 ⬝ᵥ B - φ ⬝ᵥ B := sub_dotProduct _ _ B
  have hdot2 : (q0 • C + (I1 - φ')) ⬝ᵥ B = q0 * (C ⬝ᵥ B) + I1 ⬝ᵥ B - φ' ⬝ᵥ B := by
    rw [add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul]; ring
  have hdot3 : (I0 - ψ) ⬝ᵥ B = I0 ⬝ᵥ B - ψ ⬝ᵥ B := sub_dotProduct _ _ B
  have hdot4 : (I1 - ψ') ⬝ᵥ B = I1 ⬝ᵥ B - ψ' ⬝ᵥ B := sub_dotProduct _ _ B
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at hi_phi hi_psi hi_int ⊢
  rw [hdot1, hdot2] at hi_int
  rw [hdot3, hdot4]
  field_simp at hi_phi hi_int ⊢
  linear_combination hi_int + hi_phi - D * hi_psi - D * C i * hq0' -
    (D * K i - a * C i) * hq0

/-- **Exact Volterra resolvent identity for `\varphi` and `q`**: for any physical diffusivity
`D ≠ 0` and any feedback vector `K`,
`\varphi(s)^\top = \phi(s)^\top + \int_s^0 q(s, y) \phi(y)^\top dy` for every `s : ℝ`. -/
theorem invPhiKernel_eq_phiKernel_add_integral (p : AxonParameters) (K : Fin 2 → ℝ) (hD : p.D ≠ 0)
    (s : ℝ) :
    invPhiKernel p K s =
      phiKernel p K s + ∫ y in s..0, invBacksteppingKernel p K s y • phiKernel p K y := by
  let q0 : ℝ → ℝ := fun z ↦ invBacksteppingKernel p K z 0
  let q0' : ℝ → ℝ := fun z ↦ invBacksteppingKernelX p K z 0
  let q0'' : ℝ → ℝ := fun z ↦ invBacksteppingKernelXX p K z 0
  have hq_shift : ∀ r y, invBacksteppingKernel p K r y = q0 (r - y) := fun r y ↦ by
    simp [q0, invBacksteppingKernel_def]
  have hq'_shift : ∀ r y, invBacksteppingKernelX p K r y = q0' (r - y) := fun r y ↦ by
    simp [q0', invBacksteppingKernelX_def]
  have hq''_shift : ∀ r y, invBacksteppingKernelXX p K r y = q0'' (r - y) := fun r y ↦ by
    simp [q0'', invBacksteppingKernelXX_def]
  have hq_cont : Continuous q0 := by
    simpa only [Function.comp_def] using
      (continuous_invBacksteppingKernel p K).comp (continuous_id'.prodMk continuous_const)
  have hq'_cont : Continuous q0' := by
    simpa only [Function.comp_def] using
      (continuous_invBacksteppingKernelX p K).comp (continuous_id'.prodMk continuous_const)
  have hq''_cont : Continuous q0'' := by
    simpa only [Function.comp_def] using
      (continuous_invBacksteppingKernelXX p K).comp (continuous_id'.prodMk continuous_const)
  have hq0_0 : q0 0 = -(p.vecC ⬝ᵥ p.vecB) / p.D := by
    simp [q0, invBacksteppingKernel_def]; ring
  let I0 : ℝ → Fin 2 → ℝ :=
    fun r ↦ phiKernel p K r + ∫ y in r..0, invBacksteppingKernel p K r y • phiKernel p K y
  let I1 : ℝ → Fin 2 → ℝ :=
    fun r ↦ phiKernelDeriv p K r - q0 0 • phiKernel p K r +
      ∫ y in r..0, invBacksteppingKernelX p K r y • phiKernel p K y
  let I2 : ℝ → Fin 2 → ℝ :=
    fun r ↦ phiKernelSecondDeriv p K r - q0 0 • phiKernelDeriv p K r -
      q0' 0 • phiKernel p K r + ∫ y in r..0, invBacksteppingKernelXX p K r y • phiKernel p K y
  have hG0_cont : Continuous fun q : ℝ × ℝ ↦
      invBacksteppingKernel p K q.1 q.2 • phiKernel p K q.2 :=
    (continuous_invBacksteppingKernel p K).smul ((continuous_phiKernel p K).comp continuous_snd)
  have hG1_cont : Continuous fun q : ℝ × ℝ ↦
      invBacksteppingKernelX p K q.1 q.2 • phiKernel p K q.2 :=
    (continuous_invBacksteppingKernelX p K).smul ((continuous_phiKernel p K).comp continuous_snd)
  have hG2_cont : Continuous fun q : ℝ × ℝ ↦
      invBacksteppingKernelXX p K q.1 q.2 • phiKernel p K q.2 :=
    (continuous_invBacksteppingKernelXX p K).smul ((continuous_phiKernel p K).comp continuous_snd)
  have hd_I0 : ∀ r, HasDerivAt I0 (I1 r) r := fun r ↦ by
    have hInt := vec_integral_hasDerivAt_param_upper_zero hG0_cont hG1_cont
      (fun x y ↦ (hasDerivAt_invBacksteppingKernel_fst p K x y).smul_const (phiKernel p K y)) r
    have hsum := (hasDerivAt_phiKernel p K r).add hInt
    refine hsum.congr_deriv ?_
    simp only [I1, invBacksteppingKernel_def, sub_self, q0]; abel
  have hd_I1 : ∀ r, HasDerivAt I1 (I2 r) r := fun r ↦ by
    have hInt := vec_integral_hasDerivAt_param_upper_zero hG1_cont hG2_cont
      (fun x y ↦ (hasDerivAt_invBacksteppingKernelX_fst p K x y).smul_const (phiKernel p K y)) r
    have hsum := ((hasDerivAt_phiKernelDeriv p K r).sub
      ((hasDerivAt_phiKernel p K r).const_smul (q0 0))).add hInt
    refine hsum.congr_deriv ?_
    simp only [I2, invBacksteppingKernelX_def, sub_self, q0']; abel
  let E : ℝ → Fin 2 → ℝ := fun r ↦ I0 r - invPhiKernel p K r
  let E' : ℝ → Fin 2 → ℝ := fun r ↦ I1 r - invPhiKernelDeriv p K r
  let E'' : ℝ → Fin 2 → ℝ := fun r ↦ I2 r - invPhiKernelSecondDeriv p K r
  have hE0 : E 0 = 0 := by simp [E, I0]
  have hE'0 : E' 0 = 0 := by
    ext i
    simp only [E', I1, intervalIntegral.integral_same, add_zero, phiKernelDeriv_zero,
      phiKernel_zero, invPhiKernelDeriv_zero, hq0_0, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul]
    ring
  have hE_ode : ∀ r, p.D • E'' r + E' r ᵥ*
      (Matrix.vecMulVec p.vecB p.vecC - p.a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
      E r ᵥ* (p.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.matA +
        (p.a / p.D) • Matrix.vecMulVec p.vecB p.vecC) = 0 := fun r ↦ by
    have hq_y : ∀ y, HasDerivAt (fun z ↦ -q0 (r - z)) (q0' (r - y)) y := fun y ↦ by
      have h := (hasDerivAt_invBacksteppingKernel_snd p K r y).neg
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        simp only [Pi.neg_apply]; rw [hq_shift])).congr_deriv ?_
      simp only [q0', invBacksteppingKernelY_def, invBacksteppingKernelX_def, sub_zero]; ring
    have hq'_y : ∀ y, HasDerivAt (fun z ↦ -q0' (r - z)) (q0'' (r - y)) y := fun y ↦ by
      have hc := (hasDerivAt_invPhiKernelDeriv p K (r - y))
      have hdot : HasDerivAt (fun s ↦ invPhiKernelDeriv p K s ⬝ᵥ p.vecB)
          (invPhiKernelSecondDeriv p K (r - y) ⬝ᵥ p.vecB) (r - y) := by
        have hd : (fun s ↦ invPhiKernelDeriv p K s ⬝ᵥ p.vecB) =
            fun s ↦ invPhiKernelDeriv p K s 0 * p.vecB 0 +
              invPhiKernelDeriv p K s 1 * p.vecB 1 := by
          ext s; simp [dotProduct, Fin.sum_univ_two]
        rw [hd]
        exact (((hasDerivAt_pi.1 hc 0).mul_const _).add
          ((hasDerivAt_pi.1 hc 1).mul_const _)).congr_deriv (by
            simp [dotProduct, Fin.sum_univ_two])
      have hcomp := hdot.comp y ((hasDerivAt_const y r).sub (hasDerivAt_id y))
      have hfun : (fun z ↦ -q0' (r - z)) =
          fun z ↦ (1 / p.D) * (invPhiKernelDeriv p K (r - z) ⬝ᵥ p.vecB) := by
        ext z; simp [q0', invBacksteppingKernelX_def]
      rw [hfun]
      refine (hcomp.const_mul (1 / p.D)).congr_deriv ?_
      simp [q0'', invBacksteppingKernelXX_def]
    have hq'_cont_y : Continuous fun y ↦ q0' (r - y) :=
      hq'_cont.comp (continuous_const.sub continuous_id)
    have hq''_cont_y : Continuous fun y ↦ q0'' (r - y) :=
      hq''_cont.comp (continuous_const.sub continuous_id)
    have hibp1 := vec_intervalIntegral_ibp_zero hq_y hq'_cont_y
      (hasDerivAt_phiKernel p K) (continuous_phiKernelDeriv p K) r
    have hibp2 := vec_intervalIntegral_ibp_zero hq'_y hq''_cont_y
      (hasDerivAt_phiKernel p K) (continuous_phiKernelDeriv p K) r
    have hibp2_b := vec_intervalIntegral_ibp_zero hq_y hq'_cont_y
      (hasDerivAt_phiKernelDeriv p K) (continuous_phiKernelSecondDeriv p K) r
    simp only [sub_zero] at hibp1 hibp2 hibp2_b
    have hneg_1 : ∫ y in r..0, (-q0 (r - y)) • phiKernelDeriv p K y =
        -(∫ y in r..0, q0 (r - y) • phiKernelDeriv p K y) := by
      simp_rw [neg_smul]; exact intervalIntegral.integral_neg
    have hneg_2 : ∫ y in r..0, (-q0' (r - y)) • phiKernelDeriv p K y =
        -(∫ y in r..0, q0' (r - y) • phiKernelDeriv p K y) := by
      simp_rw [neg_smul]; exact intervalIntegral.integral_neg
    have hneg_3 : ∫ y in r..0, (-q0 (r - y)) • phiKernelSecondDeriv p K y =
        -(∫ y in r..0, q0 (r - y) • phiKernelSecondDeriv p K y) := by
      simp_rw [neg_smul]; exact intervalIntegral.integral_neg
    rw [hneg_1] at hibp1
    rw [hneg_2] at hibp2
    rw [hneg_3] at hibp2_b
    have hcongr0 : ∫ y in r..0, invBacksteppingKernel p K r y • phiKernel p K y =
        ∫ y in r..0, q0 (r - y) • phiKernel p K y :=
      intervalIntegral.integral_congr fun y _ ↦ by rw [hq_shift]
    have hcongr1 : ∫ y in r..0, invBacksteppingKernelX p K r y • phiKernel p K y =
        ∫ y in r..0, q0' (r - y) • phiKernel p K y :=
      intervalIntegral.integral_congr fun y _ ↦ by rw [hq'_shift]
    have hcongr2 : ∫ y in r..0, invBacksteppingKernelXX p K r y • phiKernel p K y =
        ∫ y in r..0, q0'' (r - y) • phiKernel p K y :=
      intervalIntegral.integral_congr fun y _ ↦ by rw [hq''_shift]
    have hJ0 : ∫ y in r..0, q0 (r - y) • phiKernel p K y = I0 r - phiKernel p K r := by
      ext i; simp [I0, hcongr0]
    have hJ1 : ∫ y in r..0, q0 (r - y) • phiKernelDeriv p K y =
        q0 r • p.vecC + (I1 r - phiKernelDeriv p K r) := by
      ext i
      have hi1 := congrFun hibp1 i
      simp only [I1, hcongr1, phiKernel_zero, sub_self, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.neg_apply, smul_eq_mul] at hi1 ⊢
      linarith
    have hJ2 : ∫ y in r..0, q0 (r - y) • phiKernelSecondDeriv p K y =
        I2 r - phiKernelSecondDeriv p K r + q0' r • p.vecC +
          q0 r • (K - ((p.vecC ⬝ᵥ p.vecB) / p.D) • p.vecC) := by
      ext i
      have hi2a := congrFun hibp2 i
      have hi2b := congrFun hibp2_b i
      simp only [I2, hcongr2, phiKernel_zero, phiKernelDeriv_zero, sub_self, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi2a hi2b ⊢
      linarith
    let M1 : Matrix (Fin 2) (Fin 2) ℝ :=
      p.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.matA +
        (p.a / p.D) • Matrix.vecMulVec p.vecB p.vecC
    let M2 : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.vecMulVec p.vecB p.vecC - p.a • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hc_phi : Continuous fun y ↦ q0 (r - y) • phiKernel p K y :=
      (hq_cont.comp (continuous_const.sub continuous_id)).smul (continuous_phiKernel p K)
    have hc_phip : Continuous fun y ↦ q0 (r - y) • phiKernelDeriv p K y :=
      (hq_cont.comp (continuous_const.sub continuous_id)).smul (continuous_phiKernelDeriv p K)
    have hint_phi : IntervalIntegrable (fun y ↦ q0 (r - y) • phiKernel p K y) volume r 0 :=
      hc_phi.intervalIntegrable r 0
    have hint_phip : IntervalIntegrable (fun y ↦ q0 (r - y) • phiKernelDeriv p K y) volume r 0 :=
      hc_phip.intervalIntegrable r 0
    have hode_int : ∫ y in r..0, q0 (r - y) • (p.D • phiKernelSecondDeriv p K y) =
        ∫ y in r..0, q0 (r - y) • (phiKernel p K y ᵥ* M1 - phiKernelDeriv p K y ᵥ* M2) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hode := phiKernel_ode p K hD y
      have heq : p.D • phiKernelSecondDeriv p K y =
          phiKernel p K y ᵥ* M1 - phiKernelDeriv p K y ᵥ* M2 := by
        ext i; have hi := congrFun hode i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, M1, M2] at hi ⊢; linarith
      rw [heq]
    have hD_int : ∫ y in r..0, q0 (r - y) • (p.D • phiKernelSecondDeriv p K y) =
        p.D • ∫ y in r..0, q0 (r - y) • phiKernelSecondDeriv p K y := by
      simp_rw [smul_comm (q0 _) p.D]
      exact intervalIntegral.integral_smul p.D _
    have hM_split : ∫ y in r..0, q0 (r - y) • (phiKernel p K y ᵥ* M1 - phiKernelDeriv p K y ᵥ* M2) =
        (∫ y in r..0, (q0 (r - y) • phiKernel p K y) ᵥ* M1) -
          (∫ y in r..0, (q0 (r - y) • phiKernelDeriv p K y) ᵥ* M2) := by
      have h1 : IntervalIntegrable (fun y ↦ (q0 (r - y) • phiKernel p K y) ᵥ* M1) volume r 0 :=
        (continuous_pi fun j ↦ by
          simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
          exact (((continuous_apply 0).comp hc_phi).mul continuous_const).add
            (((continuous_apply 1).comp hc_phi).mul continuous_const)).intervalIntegrable r 0
      have h2 :
          IntervalIntegrable (fun y ↦ (q0 (r - y) • phiKernelDeriv p K y) ᵥ* M2) volume r 0 :=
        (continuous_pi fun j ↦ by
          simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
          exact (((continuous_apply 0).comp hc_phip).mul continuous_const).add
            (((continuous_apply 1).comp hc_phip).mul continuous_const)).intervalIntegrable r 0
      rw [← intervalIntegral.integral_sub h1 h2]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [Matrix.smul_vecMul, Matrix.smul_vecMul, smul_sub]
    rw [hD_int, hM_split, ← vecMul_intervalIntegral hint_phi,
      ← vecMul_intervalIntegral hint_phip, hJ0, hJ1, hJ2] at hode_int
    have hq0_rel : p.D * q0 r = -(invPhiKernel p K r ⬝ᵥ p.vecB) := by
      simp only [q0, invBacksteppingKernel_def, sub_zero]; field_simp [hD]
    have hq0'_rel : p.D * q0' r = -(invPhiKernelDeriv p K r ⬝ᵥ p.vecB) := by
      simp only [q0', invBacksteppingKernelX_def, sub_zero]; field_simp [hD]
    exact kernel_ode_algebra_step p.D p.a p.g hD p.matA p.vecB p.vecC K
      (phiKernel p K r) (phiKernelDeriv p K r) (phiKernelSecondDeriv p K r)
      (invPhiKernel p K r) (invPhiKernelDeriv p K r) (invPhiKernelSecondDeriv p K r)
      (I0 r) (I1 r) (I2 r) (q0 r) (q0' r) hq0_rel hq0'_rel
      (phiKernel_ode p K hD r) (invPhiKernel_ode p K hD r) hode_int
  let Y : ℝ → Fin 2 ⊕ Fin 2 → ℝ := fun r ↦ Sum.elim (E r) (E' r)
  have hY_deriv : ∀ r, HasDerivAt Y (Y r ᵥ* matN1 p) r := fun r ↦ by
    rw [hasDerivAt_pi]
    rintro (i | i)
    · have hd0 := hasDerivAt_pi.1 ((hd_I0 r).sub (hasDerivAt_invPhiKernel p K r)) i
      refine hd0.congr_deriv ?_
      change E' r i = ((Y r ᵥ* matN1 p) (Sum.inl i))
      rw [matN1_def, Matrix.vecMul_fromBlocks, Sum.elim_inl]
      simp [Y]
    · have hd1 := hasDerivAt_pi.1 ((hd_I1 r).sub (hasDerivAt_invPhiKernelDeriv p K r)) i
      refine hd1.congr_deriv ?_
      change E'' r i = ((Y r ᵥ* matN1 p) (Sum.inr i))
      rw [matN1_def, Matrix.vecMul_fromBlocks, Sum.elim_inr]
      have hode := congrFun (hE_ode r) i
      have hcomp_inl : (Y r ∘ Sum.inl) = E r := rfl
      have hcomp_inr : (Y r ∘ Sum.inr) = E' r := rfl
      rw [hcomp_inl, hcomp_inr, Matrix.vecMul_smul, Matrix.vecMul_smul]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one] at hode ⊢
      field_simp [hD]
      linarith
  let Z : ℝ → Fin 2 ⊕ Fin 2 → ℝ := fun r ↦ Y r ᵥ* NormedSpace.exp ((-r) • matN1 p)
  have hZ_deriv : ∀ r, HasDerivAt Z 0 r := fun r ↦ by
    open scoped Matrix.Norms.L2Operator in
    let : NormedAlgebra ℚ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) := .restrictScalars ℚ ℝ _
    have hExp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((-t) • matN1 p))
        (-(NormedSpace.exp ((-r) • matN1 p) * matN1 p)) r := by
      have h1 := (hasDerivAt_exp_smul_const (matN1 p) (-r)).scomp r (hasDerivAt_neg r)
      refine h1.congr_deriv ?_; simp
    rw [hasDerivAt_pi]
    intro j
    have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin 2 ⊕ Fin 2,
        Y t k * NormedSpace.exp ((-t) • matN1 p) k j)
        (∑ k : Fin 2 ⊕ Fin 2, ((Y r ᵥ* matN1 p) k * NormedSpace.exp ((-r) • matN1 p) k j +
          Y r k * (-(NormedSpace.exp ((-r) • matN1 p) * matN1 p)) k j)) r :=
      HasDerivAt.fun_sum fun k _ ↦
        ((hasDerivAt_pi.1 (hY_deriv r) k)).mul (hasDerivAt_pi.1 ((hasDerivAt_pi.1 hExp) k) j)
    refine hsum.congr_deriv ?_
    have hmul : ∑ k : Fin 2 ⊕ Fin 2, (Y r ᵥ* matN1 p) k * NormedSpace.exp ((-r) • matN1 p) k j =
        ∑ k : Fin 2 ⊕ Fin 2, Y r k * (matN1 p * NormedSpace.exp ((-r) • matN1 p)) k j := by
      change ((Y r ᵥ* matN1 p) ᵥ* NormedSpace.exp ((-r) • matN1 p)) j =
        (Y r ᵥ* (matN1 p * NormedSpace.exp ((-r) • matN1 p))) j
      simp only [Matrix.vecMul, Matrix.mul_apply, dotProduct]
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hcomm : matN1 p * NormedSpace.exp ((-r) • matN1 p) =
        NormedSpace.exp ((-r) • matN1 p) * matN1 p :=
      (Commute.smul_right (Commute.refl (matN1 p)) (-r)).exp_right
    simp only [Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib, Matrix.neg_apply,
      Pi.zero_apply]
    rw [hmul, hcomm]
    exact add_neg_cancel _
  have hZ_const : Z s = Z 0 :=
    is_const_of_deriv_eq_zero (fun r ↦ (hZ_deriv r).differentiableAt)
      (fun r ↦ (hZ_deriv r).deriv) s 0
  have hZ0 : Z 0 = 0 := by ext (i | i) <;> simp [Z, Y, hE0, hE'0]
  have hZs : Z s = 0 := hZ_const.trans hZ0
  have hYs : Y s = 0 := by
    open scoped Matrix.Norms.L2Operator in
    have hinv : NormedSpace.exp ((-s) • matN1 p) * NormedSpace.exp (s • matN1 p) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl (matN1 p)).smul_left (-s)).smul_right s),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    calc Y s = Y s ᵥ* (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) := (Matrix.vecMul_one _).symm
      _ = Y s ᵥ* (NormedSpace.exp ((-s) • matN1 p) * NormedSpace.exp (s • matN1 p)) := by rw [hinv]
      _ = Z s ᵥ* NormedSpace.exp (s • matN1 p) := by
          ext j; simp only [Matrix.vecMul, Matrix.mul_apply, dotProduct, Z]
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm.symm
      _ = 0 := by rw [hZs, Matrix.zero_vecMul]
  have hEs : E s = 0 := by ext i; exact congrFun hYs (Sum.inl i)
  exact (eq_of_sub_eq_zero hEs).symm

/-- **Volterra resolvent identity for scalar kernels `k` and `q`**:
`q(x, y) = k(x, y) + \int_x^y q(x, z) k(z, y) dz` for all `x, y : ℝ`. -/
theorem invBacksteppingKernel_resolvent (p : AxonParameters) (K : Fin 2 → ℝ) (hD : p.D ≠ 0)
    (x y : ℝ) :
    invBacksteppingKernel p K x y =
      backsteppingKernel p K x y +
        ∫ z in x..y, invBacksteppingKernel p K x z * backsteppingKernel p K z y := by
  have hid := invPhiKernel_eq_phiKernel_add_integral p K hD (x - y)
  have hdot := congrArg (fun v : Fin 2 → ℝ ↦ -(1 / p.D) * (v ⬝ᵥ p.vecB)) hid
  have hq_sub : Continuous fun w ↦ invBacksteppingKernel p K (x - y) w := by
    simpa only [Function.comp_def] using
      (continuous_invBacksteppingKernel p K).comp
        ((continuous_const : Continuous fun _ : ℝ ↦ x - y).prodMk continuous_id')
  have hint_phi : IntervalIntegrable
      (fun w ↦ invBacksteppingKernel p K (x - y) w • phiKernel p K w) volume (x - y) 0 :=
    (hq_sub.smul (continuous_phiKernel p K)).intervalIntegrable (x - y) 0
  have hdot_int : (∫ w in (x - y)..0, invBacksteppingKernel p K (x - y) w • phiKernel p K w) ⬝ᵥ
      p.vecB =
      ∫ w in (x - y)..0, invBacksteppingKernel p K (x - y) w * (phiKernel p K w ⬝ᵥ p.vecB) := by
    have hcomp : ∀ i : Fin 2,
        ((∫ w in (x - y)..0, invBacksteppingKernel p K (x - y) w • phiKernel p K w) i) *
          p.vecB i =
        ∫ w in (x - y)..0,
          (invBacksteppingKernel p K (x - y) w * phiKernel p K w i) * p.vecB i := fun i ↦ by
      rw [proj_intervalIntegral_comm hint_phi i, ← intervalIntegral.integral_mul_const]
      rfl
    simp only [dotProduct, Fin.sum_univ_two]
    rw [hcomp 0, hcomp 1, ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun w _ ↦ ?_; ring
    · exact ((hq_sub.mul ((continuous_apply 0).comp (continuous_phiKernel p K))).mul
        continuous_const).intervalIntegrable _ _
    · exact ((hq_sub.mul ((continuous_apply 1).comp (continuous_phiKernel p K))).mul
        continuous_const).intervalIntegrable _ _
  have hch : ∫ w in (x - y)..0, invBacksteppingKernel p K (x - y) w *
      (-(1 / p.D) * (phiKernel p K w ⬝ᵥ p.vecB)) =
      ∫ z in x..y, invBacksteppingKernel p K x z * backsteppingKernel p K z y := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun z ↦ invBacksteppingKernel p K x z * backsteppingKernel p K z y) y
      (a := x - y) (b := 0)
    simp only [sub_add_cancel, zero_add] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun w _ ↦ ?_
    simp only [invBacksteppingKernel_def, backsteppingKernel_def]
    rw [show x - (w + y) = (x - y) - w by ring, show w + y - y = w by ring]
  calc invBacksteppingKernel p K x y
      = -(1 / p.D) * (invPhiKernel p K (x - y) ⬝ᵥ p.vecB) := rfl
    _ = -(1 / p.D) * ((phiKernel p K (x - y) +
          ∫ w in (x - y)..0, invBacksteppingKernel p K (x - y) w • phiKernel p K w) ⬝ᵥ p.vecB) :=
          hdot
    _ = -(1 / p.D) * (phiKernel p K (x - y) ⬝ᵥ p.vecB) +
        -(1 / p.D) * ((∫ w in (x - y)..0,
          invBacksteppingKernel p K (x - y) w • phiKernel p K w) ⬝ᵥ p.vecB) := by
          rw [add_dotProduct, mul_add]
    _ = backsteppingKernel p K x y +
        ∫ w in (x - y)..0, invBacksteppingKernel p K (x - y) w *
          (-(1 / p.D) * (phiKernel p K w ⬝ᵥ p.vecB)) := by
        rw [hdot_int, ← intervalIntegral.integral_const_mul, backsteppingKernel_def]
        congr 1; exact intervalIntegral.integral_congr fun w _ ↦ by ring
    _ = backsteppingKernel p K x y +
        ∫ z in x..y, invBacksteppingKernel p K x z * backsteppingKernel p K z y := by
        rw [hch]

end ResolventIdentity

/-! ### 3. Spatial Backstepping Inversion via Fubini's Theorem -/

section SpatialInversion

/-- **Volterra spatial inversion**: for any `0 ≤ l`, any continuous `u` on `[0, l]`, and any
`X : Fin 2 → ℝ`, if `w(x) = u(x) - \int_x^l k(x, y) u(y) dy - \phi(x - l)^\top X` on `[0, l]`,
then `u(x) = w(x) + \int_x^l q(x, y) w(y) dy + \varphi(x - l)^\top X` for all `x ∈ [0, l]`. -/
theorem volterra_spatial_inversion (p : AxonParameters) (K : Fin 2 → ℝ) (hD : p.D ≠ 0)
    {l : ℝ} (hl : 0 ≤ l) {u w : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 l)) (X : Fin 2 → ℝ)
    (hw : ∀ x ∈ Icc 0 l, w x = u x - (∫ y in x..l, backsteppingKernel p K x y * u y) -
      phiKernel p K (x - l) ⬝ᵥ X)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    u x = w x + (∫ y in x..l, invBacksteppingKernel p K x y * w y) +
      invPhiKernel p K (x - l) ⬝ᵥ X := by
  have hw_cont : ContinuousOn w (Icc 0 l) := by
    have hK_cont : ContinuousOn
        (fun r ↦ ∫ y in r..l, backsteppingKernel p K r y * u y) (Icc 0 l) :=
      continuousOn_integral_kernel_left (continuous_backsteppingKernel p K)
        (continuous_backsteppingKernelX p K) (hasDerivAt_backsteppingKernel_fst p K) hl hu
    have hphi_cont : ContinuousOn (fun r ↦ phiKernel p K (r - l) ⬝ᵥ X) (Icc 0 l) := by
      have hphi_s : Continuous fun r ↦ phiKernel p K (r - l) := by
        simpa only [Function.comp_def, Pi.sub_apply] using
          (continuous_phiKernel p K).comp (continuous_id'.sub continuous_const)
      exact (hphi_s.dotProduct continuous_const).continuousOn
    exact ((hu.sub hK_cont).sub hphi_cont).congr hw
  have hsub_xl : Icc x l ⊆ Icc 0 l := Icc_subset_Icc_left hx.1
  have hqx_cont : Continuous fun y ↦ invBacksteppingKernel p K x y := by
    simpa only [Function.comp_def] using
      (continuous_invBacksteppingKernel p K).comp
        ((continuous_const : Continuous fun _ : ℝ ↦ x).prodMk continuous_id')
  have hint_qu : IntervalIntegrable (fun y ↦ invBacksteppingKernel p K x y * u y) volume x l :=
    (hqx_cont.continuousOn.mul (hu.mono hsub_xl)).intervalIntegrable_of_Icc hx.2
  have hint_qKu : IntervalIntegrable
      (fun y ↦ invBacksteppingKernel p K x y * ∫ z in y..l, backsteppingKernel p K y z * u z)
      volume x l := by
    have hKu_cont : ContinuousOn
        (fun y ↦ ∫ z in y..l, backsteppingKernel p K y z * u z) (Icc 0 l) :=
      continuousOn_integral_kernel_left (continuous_backsteppingKernel p K)
        (continuous_backsteppingKernelX p K) (hasDerivAt_backsteppingKernel_fst p K) hl hu
    exact (hqx_cont.continuousOn.mul (hKu_cont.mono hsub_xl)).intervalIntegrable_of_Icc hx.2
  have hint_qphi : IntervalIntegrable
      (fun y ↦ invBacksteppingKernel p K x y * (phiKernel p K (y - l) ⬝ᵥ X)) volume x l := by
    have hphi_s : Continuous fun y ↦ phiKernel p K (y - l) := by
      simpa only [Function.comp_def, Pi.sub_apply] using
        (continuous_phiKernel p K).comp (continuous_id'.sub continuous_const)
    exact (hqx_cont.continuousOn.mul
      (hphi_s.dotProduct continuous_const).continuousOn).intervalIntegrable_of_Icc hx.2
  have h_qw : ∫ y in x..l, invBacksteppingKernel p K x y * w y =
      (∫ y in x..l, invBacksteppingKernel p K x y * u y) -
      (∫ y in x..l, invBacksteppingKernel p K x y * ∫ z in y..l, backsteppingKernel p K y z * u z) -
      (∫ y in x..l, invBacksteppingKernel p K x y * (phiKernel p K (y - l) ⬝ᵥ X)) := by
    have hcongr : ∫ y in x..l, invBacksteppingKernel p K x y * w y =
        ∫ y in x..l, (invBacksteppingKernel p K x y * u y -
          invBacksteppingKernel p K x y * ∫ z in y..l, backsteppingKernel p K y z * u z) -
          invBacksteppingKernel p K x y * (phiKernel p K (y - l) ⬝ᵥ X) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hx.2] at hy
      rw [hw y (hsub_xl hy)]; ring
    rw [hcongr, intervalIntegral.integral_sub (hint_qu.sub hint_qKu) hint_qphi,
      intervalIntegral.integral_sub hint_qu hint_qKu]
  have h_phi_term : ∫ y in x..l, invBacksteppingKernel p K x y * (phiKernel p K (y - l) ⬝ᵥ X) =
      invPhiKernel p K (x - l) ⬝ᵥ X - phiKernel p K (x - l) ⬝ᵥ X := by
    have hid := congrArg (· ⬝ᵥ X) (invPhiKernel_eq_phiKernel_add_integral p K hD (x - l))
    have hq_xl_cont : Continuous fun w' ↦ invBacksteppingKernel p K (x - l) w' := by
      simpa only [Function.comp_def] using
        (continuous_invBacksteppingKernel p K).comp
          ((continuous_const : Continuous fun _ : ℝ ↦ x - l).prodMk continuous_id')
    have hint_vec : IntervalIntegrable
        (fun w' ↦ invBacksteppingKernel p K (x - l) w' • phiKernel p K w') volume (x - l) 0 :=
      (hq_xl_cont.smul (continuous_phiKernel p K)).intervalIntegrable (x - l) 0
    have hdot_vec :
        (∫ w' in (x - l)..0, invBacksteppingKernel p K (x - l) w' • phiKernel p K w') ⬝ᵥ X =
        ∫ w' in (x - l)..0, invBacksteppingKernel p K (x - l) w' * (phiKernel p K w' ⬝ᵥ X) := by
      have hcomp : ∀ i : Fin 2,
          ((∫ w' in (x - l)..0, invBacksteppingKernel p K (x - l) w' • phiKernel p K w') i) *
            X i =
          ∫ w' in (x - l)..0,
            (invBacksteppingKernel p K (x - l) w' * phiKernel p K w' i) * X i := fun i ↦ by
        rw [proj_intervalIntegral_comm hint_vec i, ← intervalIntegral.integral_mul_const]; rfl
      simp only [dotProduct, Fin.sum_univ_two]
      rw [hcomp 0, hcomp 1, ← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun w' _ ↦ ?_; ring
      · exact ((hq_xl_cont.mul ((continuous_apply 0).comp (continuous_phiKernel p K))).mul
          continuous_const).intervalIntegrable _ _
      · exact ((hq_xl_cont.mul ((continuous_apply 1).comp (continuous_phiKernel p K))).mul
          continuous_const).intervalIntegrable _ _
    have hch := intervalIntegral.integral_comp_add_right
      (fun y ↦ invBacksteppingKernel p K x y * (phiKernel p K (y - l) ⬝ᵥ X)) l
      (a := x - l) (b := 0)
    simp only [sub_add_cancel, zero_add] at hch
    rw [← hch]
    have hcongr : ∫ w' in (x - l)..0,
        invBacksteppingKernel p K x (w' + l) * (phiKernel p K (w' + l - l) ⬝ᵥ X) =
        ∫ w' in (x - l)..0, invBacksteppingKernel p K (x - l) w' * (phiKernel p K w' ⬝ᵥ X) := by
      refine intervalIntegral.integral_congr fun w' _ ↦ ?_
      simp only [invBacksteppingKernel_def]
      rw [show x - (w' + l) = (x - l) - w' by ring, show w' + l - l = w' by ring]
    rw [hcongr, ← hdot_vec]
    rw [add_dotProduct] at hid
    linarith
  let G : ℝ → ℝ → ℝ := fun y z ↦
    if y ≤ z then invBacksteppingKernel p K x y * (backsteppingKernel p K y z * u z) else 0
  let μ := volume.restrict (Ioc x l)
  have h_prod_int : Integrable (Function.uncurry G) (μ.prod μ) := by
    have hcont_prod : ContinuousOn (fun q : ℝ × ℝ ↦
        invBacksteppingKernel p K x q.1 * (backsteppingKernel p K q.1 q.2 * u q.2))
        (Icc x l ×ˢ Icc x l) := by
      have h1 : Continuous fun q : ℝ × ℝ ↦ invBacksteppingKernel p K x q.1 := by
        simpa only [Function.comp_def] using hqx_cont.comp continuous_fst
      have h3 : ContinuousOn (fun q : ℝ × ℝ ↦ u q.2) (Icc x l ×ˢ Icc x l) :=
        hu.comp continuous_snd.continuousOn fun q hq ↦ hsub_xl hq.2
      exact (h1.continuousOn).mul ((continuous_backsteppingKernel p K).continuousOn.mul h3)
    have hK : IsCompact (Icc x l ×ˢ Icc x l) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont_prod
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (x, x) ⟨⟨le_rfl, hx.2⟩, ⟨le_rfl, hx.2⟩⟩)
    have hmeas : AEStronglyMeasurable (Function.uncurry G) (μ.prod μ) := by
      have hmeas1 : AEStronglyMeasurable
          (fun q : ℝ × ℝ ↦ invBacksteppingKernel p K x q.1 *
            (backsteppingKernel p K q.1 q.2 * u q.2)) (μ.prod μ) := by
        rw [Measure.prod_restrict]
        exact (hcont_prod.aestronglyMeasurable
          (measurableSet_Icc.prod measurableSet_Icc)).mono_measure
          (Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) le_rfl)
      have hm_set : MeasurableSet {q : ℝ × ℝ | q.1 ≤ q.2} :=
        (isClosed_le continuous_fst continuous_snd).measurableSet
      have hG_ind : Function.uncurry G = ({q : ℝ × ℝ | q.1 ≤ q.2}).indicator
          (fun q : ℝ × ℝ ↦ invBacksteppingKernel p K x q.1 *
            (backsteppingKernel p K q.1 q.2 * u q.2)) := by
        ext ⟨y, z⟩
        by_cases hyz : y ≤ z
        · simp [G, hyz, Set.indicator_of_mem]
        · simp [G, hyz, Set.indicator_of_notMem]
      rw [hG_ind]
      exact hmeas1.indicator hm_set
    have hfin : IsFiniteMeasure (μ.prod μ) := by
      have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
      infer_instance
    refine Integrable.of_bound hmeas C ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
    have hqI : q ∈ Icc x l ×ˢ Icc x l :=
      ⟨Ioc_subset_Icc_self hq.1, Ioc_subset_Icc_self hq.2⟩
    change ‖G q.1 q.2‖ ≤ C
    dsimp [G]
    split_ifs
    · exact hC q hqI
    · simpa using hC0
  have hFubini := integral_integral_swap h_prod_int
  have hLHS : (∫ y, ∫ z, G y z ∂μ ∂μ) =
      ∫ y in x..l,
        invBacksteppingKernel p K x y * ∫ z in y..l, backsteppingKernel p K y z * u z := by
    rw [intervalIntegral.integral_of_le hx.2]
    dsimp only [μ]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have hinner : ∫ z, G y z ∂volume.restrict (Ioc x l) =
        invBacksteppingKernel p K x y * ∫ z in y..l, backsteppingKernel p K y z * u z := by
      have h_eq_ind : (fun z ↦ G y z) =ᵐ[volume.restrict (Ioc x l)]
          (Ioc y l).indicator (fun z ↦ invBacksteppingKernel p K x y *
            (backsteppingKernel p K y z * u z)) := by
        have hne : ∀ᵐ z ∂volume.restrict (Ioc x l), z ≠ y := ae_iff.2 (by simp)
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with z hz hzy
        by_cases hyz : y ≤ z
        · have hlt : y < z := lt_of_le_of_ne hyz (Ne.symm hzy)
          simp [G, hyz, Set.indicator_of_mem (show z ∈ Ioc y l from ⟨hlt, hz.2⟩)]
        · simp [G, hyz, Set.indicator_of_notMem (show z ∉ Ioc y l from fun h ↦ hyz h.1.le)]
      rw [integral_congr_ae h_eq_ind, setIntegral_indicator measurableSet_Ioc,
        Ioc_inter_Ioc, max_eq_right hy.1.le, min_self,
        ← intervalIntegral.integral_of_le (hy.2 : y ≤ l), intervalIntegral.integral_const_mul]
    exact hinner
  have hRHS : (∫ z, ∫ y, G y z ∂μ ∂μ) =
      ∫ z in x..l, (invBacksteppingKernel p K x z - backsteppingKernel p K x z) * u z := by
    rw [intervalIntegral.integral_of_le hx.2]
    dsimp only [μ]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
    have h_eq_ind : (fun y ↦ G y z) =ᵐ[volume.restrict (Ioc x l)]
        (Ioc x z).indicator (fun y ↦ invBacksteppingKernel p K x y *
          (backsteppingKernel p K y z * u z)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      by_cases hyz : y ≤ z
      · simp [G, hyz, Set.indicator_of_mem (show y ∈ Ioc x z from ⟨hy.1, hyz⟩)]
      · simp [G, hyz]
    rw [integral_congr_ae h_eq_ind, setIntegral_indicator measurableSet_Ioc,
      Ioc_inter_Ioc, max_self, min_eq_right hz.2,
      ← intervalIntegral.integral_of_le hz.1.le]
    have hmul_out : (∫ y in x..z, invBacksteppingKernel p K x y *
        (backsteppingKernel p K y z * u z)) =
        (∫ y in x..z, invBacksteppingKernel p K x y * backsteppingKernel p K y z) * u z := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_; ring
    rw [hmul_out]
    have hres := invBacksteppingKernel_resolvent p K hD x z
    rw [hres]; ring
  have hint_ku : IntervalIntegrable (fun z ↦ backsteppingKernel p K x z * u z) volume x l := by
    have hkx_cont : Continuous fun z ↦ backsteppingKernel p K x z := by
      simpa only [Function.comp_def] using
        (continuous_backsteppingKernel p K).comp
          ((continuous_const : Continuous fun _ : ℝ ↦ x).prodMk continuous_id')
    exact (hkx_cont.continuousOn.mul (hu.mono hsub_xl)).intervalIntegrable_of_Icc hx.2
  have hRHS_split :
      ∫ z in x..l, (invBacksteppingKernel p K x z - backsteppingKernel p K x z) * u z =
        (∫ z in x..l, invBacksteppingKernel p K x z * u z) -
          (∫ z in x..l, backsteppingKernel p K x z * u z) := by
    rw [← intervalIntegral.integral_sub hint_qu hint_ku]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_; ring
  have hDouble : ∫ y in x..l, invBacksteppingKernel p K x y *
      ∫ z in y..l, backsteppingKernel p K y z * u z =
      (∫ z in x..l, invBacksteppingKernel p K x z * u z) -
        (∫ z in x..l, backsteppingKernel p K x z * u z) := by
    rw [← hLHS, hFubini, hRHS, hRHS_split]
  rw [h_qw, hDouble, h_phi_term, hw x hx]
  ring

/-- **Spatial derivative of the Volterra inversion**: if `u, ux, w, wx` are continuous on `[0, l]`
(`0 < l`), `u` has spatial derivative `ux` and `w` has spatial derivative `wx` on `[0, l]`, and
`w(x) = u(x) - \int_x^l k(x, y) u(y) dy - \phi(x - l)^\top X` on `[0, l]`, then
`u_x(x) = w_x(x) - q(x, x) w(x) + \int_x^l q_x(x, y) w(y) dy + \varphi'(x - l)^\top X` for all
`x ∈ [0, l]`. -/
theorem volterra_spatial_deriv_inversion (p : AxonParameters) (K : Fin 2 → ℝ) (hD : p.D ≠ 0)
    {l : ℝ} (hl : 0 < l) {u ux w wx : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 l)) (hw_cont : ContinuousOn w (Icc 0 l))
    (hdu : ∀ x ∈ Icc 0 l, HasDerivWithinAt u (ux x) (Icc 0 l) x)
    (hdw : ∀ x ∈ Icc 0 l, HasDerivWithinAt w (wx x) (Icc 0 l) x)
    (X : Fin 2 → ℝ)
    (hw : ∀ x ∈ Icc 0 l, w x = u x - (∫ y in x..l, backsteppingKernel p K x y * u y) -
      phiKernel p K (x - l) ⬝ᵥ X)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    ux x = wx x - invBacksteppingKernel p K x x * w x +
      (∫ y in x..l, invBacksteppingKernelX p K x y * w y) +
      invPhiKernelDeriv p K (x - l) ⬝ᵥ X := by
  have hinv : EqOn u (fun r ↦ w r + (∫ y in r..l, invBacksteppingKernel p K r y * w y) +
      invPhiKernel p K (r - l) ⬝ᵥ X) (Icc 0 l) :=
    fun r hr ↦ volterra_spatial_inversion p K hD hl.le hu X hw hr
  have hd_rhs : HasDerivWithinAt
      (fun r ↦ w r + (∫ y in r..l, invBacksteppingKernel p K r y * w y) +
        invPhiKernel p K (r - l) ⬝ᵥ X)
      (wx x - invBacksteppingKernel p K x x * w x +
        (∫ y in x..l, invBacksteppingKernelX p K x y * w y) +
        invPhiKernelDeriv p K (x - l) ⬝ᵥ X)
      (Icc 0 l) x := by
    have hd1 := hdw x hx
    have hd2 := hasDerivWithinAt_integral_kernel_left (continuous_invBacksteppingKernel p K)
      (continuous_invBacksteppingKernelX p K) (hasDerivAt_invBacksteppingKernel_fst p K) hl.le
      hw_cont hx
    have hd3 : HasDerivWithinAt (fun r ↦ invPhiKernel p K (r - l) ⬝ᵥ X)
        (invPhiKernelDeriv p K (x - l) ⬝ᵥ X) (Icc 0 l) x := by
      have hdot : HasDerivAt (fun s ↦ invPhiKernel p K s ⬝ᵥ X)
          (invPhiKernelDeriv p K (x - l) ⬝ᵥ X) (x - l) := by
        have hd_f : (fun s ↦ invPhiKernel p K s ⬝ᵥ X) =
            fun s ↦ invPhiKernel p K s 0 * X 0 + invPhiKernel p K s 1 * X 1 := by
          ext s; simp [dotProduct, Fin.sum_univ_two]
        rw [hd_f]
        refine (((hasDerivAt_pi.1 (hasDerivAt_invPhiKernel p K (x - l)) 0).mul_const (X 0)).add
          ((hasDerivAt_pi.1
            (hasDerivAt_invPhiKernel p K (x - l)) 1).mul_const (X 1))).congr_deriv ?_
        simp [dotProduct, Fin.sum_univ_two]
      exact ((hdot.comp x ((hasDerivAt_id x).sub_const l)).hasDerivWithinAt).congr_deriv (mul_one _)
    exact ((hd1.add hd2).add hd3).congr_deriv (by ring)
  have hd_u_rhs := (hdu x hx).congr (fun r hr ↦ (hinv hr).symm) (hinv hx).symm
  simpa using congrArg (· (1 : ℝ)) ((uniqueDiffOn_Icc hl x hx).eq hd_u_rhs hd_rhs)

end SpatialInversion

end Papers.arxiv_2109_14095

end
