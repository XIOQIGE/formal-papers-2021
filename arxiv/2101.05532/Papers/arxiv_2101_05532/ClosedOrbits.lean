module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Papers.arxiv_2101_05532.Qualitative

import PaperLib.Analysis.ODE.Bendixson
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Non-Existence of Closed and Periodic Trajectories

Complete formalization of Lemma 3.1(d) (``, `openMM1.tex`, §3.1, lines
283–288) for the open Michaelis--Menten system under arbitrary nonnegative parameters
$k_0, e_T, k_1, k_2, k_{-1} \ge 0$, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Bendixson on $W$** (`div_field_neg_near_strip`, `no_nonconstant_closed_trajectory_in_strip`):
   for $k_{-1} + k_2 > 0$, negative divergence on an open neighborhood of the closed convex strip
   $\{s \ge 0,\; 0 \le c \le e_T\}$ excludes simple closed trajectories in `r.invariantStrip`.
2. **First quadrant** (`no_nonconstant_closed_trajectory_firstQuadrant`): excludes simple closed
   trajectories in `firstQuadrant` for all nonnegative parameters, including degenerate cases.
3. **Global plane** (`no_nonconstant_closed_trajectory_univ`): excludes simple closed
   trajectories on $\mathbb{R}^2$ via $k_1 = 0$ integrating factor, $k_2 = 0$ 1D uniqueness,
   first-quadrant reduction, Grönwall trapping of $\{c \le 0\}$, and Dulac multiplier
   $B(s, c) = -(s c)^{-1}$ on $\{s < 0,\; c > 0\}$.
4. **Periodic orbits** (`no_nonconstant_periodic_trajectory`): reduces any nonconstant
   $T$-periodic global solution ($T > 0$) to a minimal-period simple closed trajectory.

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.div_field_neg_near_strip`
* `Papers.arxiv_2101_05532.ReactionRates.no_nonconstant_closed_trajectory_in_strip`
* `Papers.arxiv_2101_05532.ReactionRates.no_nonconstant_closed_trajectory_firstQuadrant`
* `Papers.arxiv_2101_05532.ReactionRates.no_nonconstant_closed_trajectory_univ`
* `Papers.arxiv_2101_05532.ReactionRates.no_nonconstant_periodic_trajectory`

## Source correspondence

* `openMM1.tex` §3.1, `` part (d) (lines 283–288):
  `div_field_neg_near_strip`, `no_nonconstant_closed_trajectory_in_strip`,
  `no_nonconstant_closed_trajectory_firstQuadrant`, `no_nonconstant_closed_trajectory_univ`,
  `no_nonconstant_periodic_trajectory`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter MeasureTheory ODE Set TauCeti Topology
open scoped Topology

namespace ReactionRates

/-! ### 1. Complexified Field Calculus and Bendixson Criterion on $W$ -/

private theorem contDiff_sDot_complex (r : ReactionRates) :
    ContDiff ℝ ⊤ (fun z : ℂ ↦ r.sDot z.re z.im) := by
  have heq : (fun z : ℂ ↦ r.sDot z.re z.im) =
      fun z ↦ r.k0 - r.k1 * r.eT * z.re + r.k1 * (z.re * z.im) + r.km1 * z.im := by
    funext z; simp only [sDot_apply]; ring
  rw [heq]
  exact ((contDiff_const.sub (contDiff_const.mul Complex.reCLM.contDiff)).add
    (contDiff_const.mul (Complex.reCLM.contDiff.mul Complex.imCLM.contDiff))).add
    (contDiff_const.mul Complex.imCLM.contDiff)

private theorem contDiff_cDot_complex (r : ReactionRates) :
    ContDiff ℝ ⊤ (fun z : ℂ ↦ r.cDot z.re z.im) := by
  have heq : (fun z : ℂ ↦ r.cDot z.re z.im) =
      fun z ↦ r.k1 * r.eT * z.re - r.k1 * (z.re * z.im) - (r.km1 + r.k2) * z.im := by
    funext z; simp only [cDot_apply]; ring
  rw [heq]
  exact ((contDiff_const.mul Complex.reCLM.contDiff).sub
    (contDiff_const.mul (Complex.reCLM.contDiff.mul Complex.imCLM.contDiff))).sub
    (contDiff_const.mul Complex.imCLM.contDiff)

private theorem hasFDerivAt_re_mul_im_complex (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ w.re * w.im)
      (z.im • Complex.reCLM + z.re • Complex.imCLM) z := by
  refine (Complex.reCLM.hasFDerivAt.fun_mul Complex.imCLM.hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]; ring

private theorem hasFDerivAt_sDot_complex (r : ReactionRates) (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ r.sDot w.re w.im)
      ((-r.k1 * (r.eT - z.im)) • Complex.reCLM + (r.k1 * z.re + r.km1) • Complex.imCLM) z := by
  have heq : (fun w : ℂ ↦ r.sDot w.re w.im) =
      fun w ↦ r.k0 - r.k1 * r.eT * w.re + r.k1 * (w.re * w.im) + r.km1 * w.im := by
    funext w; simp only [sDot_apply]; ring
  rw [heq]
  refine ((((hasFDerivAt_const r.k0 z).fun_sub (Complex.reCLM.hasFDerivAt.const_mul
    (r.k1 * r.eT))).fun_add ((hasFDerivAt_re_mul_im_complex z).const_mul r.k1)).fun_add
    (Complex.imCLM.hasFDerivAt.const_mul r.km1)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, zero_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul]; ring

private theorem hasFDerivAt_cDot_complex (r : ReactionRates) (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ r.cDot w.re w.im)
      ((r.k1 * (r.eT - z.im)) • Complex.reCLM +
        (-(r.k1 * z.re + r.km1 + r.k2)) • Complex.imCLM) z := by
  have heq : (fun w : ℂ ↦ r.cDot w.re w.im) =
      fun w ↦ r.k1 * r.eT * w.re - r.k1 * (w.re * w.im) - (r.km1 + r.k2) * w.im := by
    funext w; simp only [cDot_apply]; ring
  rw [heq]
  refine (((Complex.reCLM.hasFDerivAt.const_mul (r.k1 * r.eT)).fun_sub
    ((hasFDerivAt_re_mul_im_complex z).const_mul r.k1)).fun_sub
    (Complex.imCLM.hasFDerivAt.const_mul (r.km1 + r.k2))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    smul_eq_mul]; ring

/-- **Divergence negativity near $W$**: when parameters are nonnegative and $k_{-1} + k_2 > 0$,
the complexified open Michaelis--Menten vector field has strictly negative divergence on an open
neighborhood $U \subseteq \mathbb{C}$ containing the closed strip
$\{s \ge 0,\; 0 \le c \le e_T\}$. -/
theorem div_field_neg_near_strip {r : ReactionRates} (hr : r.IsNonneg)
    (hsum : 0 < r.km1 + r.k2) :
    ∃ U : Set ℂ, IsOpen U ∧
      ({z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.im ≤ r.eT} ⊆ U) ∧
      ContDiffOn ℝ 1 (fun z : ℂ ↦ r.sDot z.re z.im) U ∧
      ContDiffOn ℝ 1 (fun z : ℂ ↦ r.cDot z.re z.im) U ∧
      ∀ z ∈ U,
        fderiv ℝ (fun w : ℂ ↦ r.sDot w.re w.im) z 1 +
          fderiv ℝ (fun w : ℂ ↦ r.cDot w.re w.im) z Complex.I < 0 := by
  rw [isNonneg_iff] at hr; rcases hr with ⟨_, heT, hk1, _, _⟩
  let δ : ℝ := (r.km1 + r.k2) / (2 * (r.k1 + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let U : Set ℂ := {z : ℂ | -δ < z.re ∧ z.im < r.eT + δ}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  refine ⟨U, hU, fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2.2]⟩,
    r.contDiff_sDot_complex.contDiffOn.of_le le_top,
    r.contDiff_cDot_complex.contDiffOn.of_le le_top, fun z hz ↦ ?_⟩
  rw [(r.hasFDerivAt_sDot_complex z).fderiv, (r.hasFDerivAt_cDot_complex z).fderiv]
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  have h1 : -r.k1 * δ ≤ r.k1 * (r.eT - z.im) := by nlinarith [hz.2]
  have h2 : -r.k1 * δ ≤ r.k1 * z.re := by nlinarith [hz.1]
  have h3 : 2 * r.k1 * δ < r.km1 + r.k2 := by
    have hk1_lt : r.k1 / (r.k1 + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc 2 * r.k1 * δ = (r.k1 / (r.k1 + 1)) * (r.km1 + r.k2) := by
          dsimp only [δ]; field_simp [show r.k1 + 1 ≠ 0 by positivity]
      _ < 1 * (r.km1 + r.k2) := mul_lt_mul_of_pos_right hk1_lt hsum
      _ = r.km1 + r.k2 := one_mul _
  linarith

private theorem hasDerivAt_fst_of_field {r : ReactionRates} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ (r.field (γ t)) t) :
    HasDerivAt (fun u ↦ (γ u).1) (r.sDot (γ t).1 (γ t).2) t := by
  have h' : HasDerivAt (fun u ↦ (γ u).1) (r.field (γ t)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  rwa [field_apply] at h'

private theorem hasDerivAt_snd_of_field {r : ReactionRates} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ (r.field (γ t)) t) :
    HasDerivAt (fun u ↦ (γ u).2) (r.cDot (γ t).1 (γ t).2) t := by
  have h' : HasDerivAt (fun u ↦ (γ u).2) (r.field (γ t)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  rwa [field_apply] at h'

private theorem hasDerivAt_mk_complex_field {r : ReactionRates} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ (r.field (γ t)) t) :
    HasDerivAt (fun u ↦ (⟨(γ u).1, (γ u).2⟩ : ℂ))
      ⟨r.sDot (γ t).1 (γ t).2, r.cDot (γ t).1 (γ t).2⟩ t := by
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_fst_of_field h)
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_snd_of_field h)).mul_const Complex.I
  have hsum : HasDerivAt (fun u ↦ ((γ u).1 : ℂ) + ((γ u).2 : ℂ) * Complex.I)
      ((r.sDot (γ t).1 (γ t).2 : ℂ) + (r.cDot (γ t).1 (γ t).2 : ℂ) * Complex.I) t := h1.add h2
  rwa [show (fun u ↦ ((γ u).1 : ℂ) + ((γ u).2 : ℂ) * Complex.I) =
      fun u ↦ (⟨(γ u).1, (γ u).2⟩ : ℂ) by funext u; apply Complex.ext <;> simp,
    show (r.sDot (γ t).1 (γ t).2 : ℂ) + (r.cDot (γ t).1 (γ t).2 : ℂ) * Complex.I =
      ⟨r.sDot (γ t).1 (γ t).2, r.cDot (γ t).1 (γ t).2⟩ by apply Complex.ext <;> simp] at hsum

private theorem closed_orbit_complex_lift {r : ReactionRates} (U S : Set ℂ)
    {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b) (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hsol : ∀ t ∈ Icc a b, HasDerivAt γ (r.field (γ t)) t)
    (hSU : S ⊆ U) (hS_cl : IsClosed S) (hS_cvx : Convex ℝ S)
    (hmem : ∀ t ∈ Icc a b, (⟨(γ t).1, (γ t).2⟩ : ℂ) ∈ S) :
    let γℂ : ℝ → ℂ := fun t ↦ ⟨(γ t).1, (γ t).2⟩
    AbsolutelyContinuousOnInterval γℂ a b ∧ γℂ a = γℂ b ∧ InjOn γℂ (Ico a b) ∧
      filledHull (γℂ '' uIcc a b) ⊆ U ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        r.sDot (γℂ t).re (γℂ t).im * (deriv γℂ t).im -
          r.cDot (γℂ t).re (γℂ t).im * (deriv γℂ t).re = 0 := by
  intro γℂ
  have hfc : ContinuousOn (fun t ↦ r.field (γ t)) (Icc a b) :=
    r.contDiff_field.continuous.comp_continuousOn
      fun t ht ↦ (hsol t ht).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn (fun t ↦ r.sDot (γ t).1 (γ t).2) (Icc a b) := by
    have h : ContinuousOn (fun t ↦ (r.field (γ t)).1) (Icc a b) :=
      continuous_fst.comp_continuousOn hfc
    simp_rw [field_apply] at h; exact h
  have hg_cont : ContinuousOn (fun t ↦ r.cDot (γ t).1 (γ t).2) (Icc a b) := by
    have h : ContinuousOn (fun t ↦ (r.field (γ t)).2) (Icc a b) :=
      continuous_snd.comp_continuousOn hfc
    simp_rw [field_apply] at h; exact h
  have hAC : AbsolutelyContinuousOnInterval γℂ a b :=
    ODE.absolutelyContinuousOnInterval_mk_complex_of_hasDerivAt hab.le
      (fun t ht ↦ ⟨hasDerivAt_fst_of_field (hsol t ht), hasDerivAt_snd_of_field (hsol t ht)⟩)
      hf_cont hg_cont
  have hhull : filledHull (γℂ '' uIcc a b) ⊆ U := by
    have hsub : γℂ '' uIcc a b ⊆ S := by
      rintro _ ⟨t, ht, rfl⟩; rw [uIcc_of_le hab.le] at ht; exact hmem t ht
    exact (TauCeti.filledHull_subset_closedConvexHull
      ⟨γℂ a, mem_image_of_mem _ left_mem_uIcc⟩).trans
      ((closedConvexHull_min hsub hS_cvx hS_cl).trans hSU)
  refine ⟨hAC, Complex.ext (congrArg Prod.fst hclosed) (congrArg Prod.snd hclosed),
    fun s hs t ht heq ↦ hinj hs ht (Prod.ext (congrArg Complex.re heq) (congrArg Complex.im heq)),
    hhull, ?_⟩
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ ?_
  rw [(hasDerivAt_mk_complex_field (hsol t (Ioo_subset_Icc_self ht))).deriv]
  dsimp only [γℂ]; ring

/-- **Lemma 3.1(d), strip case**: Under nonnegative parameters with $k_{-1} + k_2 > 0$,
`r.field` admits no simple closed trajectory contained in the invariant strip
$W = \{s \ge 0,\; 0 \le c \le e_T\}$. -/
theorem no_nonconstant_closed_trajectory_in_strip {r : ReactionRates} (hr : r.IsNonneg)
    (hsum : 0 < r.km1 + r.k2) {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hsol : ∀ t ∈ Icc a b, HasDerivAt γ (r.field (γ t)) t)
    (hstrip : ∀ t ∈ Icc a b, γ t ∈ r.invariantStrip) : False := by
  obtain ⟨U, hU, hSU, hX, hY, hdiv⟩ := r.div_field_neg_near_strip hr hsum
  let S : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.im ≤ r.eT}
  have hS_cl : IsClosed S :=
    (isClosed_Ici.preimage Complex.continuous_re).inter
      ((isClosed_Ici.preimage Complex.continuous_im).inter
        (isClosed_Iic.preimage Complex.continuous_im))
  have hS_cvx : Convex ℝ S := fun x hx y hy p q hp hq _ ↦ by
    simp only [S, mem_ofPred_eq] at hx hy ⊢
    simp only [Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im, smul_eq_mul]
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩
  obtain ⟨hAC, hclℂ, hinjℂ, hhull, htang⟩ := closed_orbit_complex_lift U S hab hclosed hinj hsol
    hSU hS_cl hS_cvx (fun t ht ↦ mem_invariantStrip_iff.mp (hstrip t ht))
  exact ODE.not_simpleClosed_tangent_of_div_neg hU hX hY hdiv hab hAC hclℂ hinjℂ hhull htang

/-! ### 2. Closed-Trajectory Helpers: Periodic Extrema and Time-Wrapping -/

private theorem isMinOn_endpoint_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : HasDerivAt f (f' a) a) (hmin : IsMinOn f (Icc a b) a) : 0 ≤ f' a := by
  have hslope : Tendsto (slope f a) (𝓝[Ioo a b] a) (𝓝 (f' a)) :=
    hf.tendsto_slope.mono_left (nhdsWithin_mono _ fun _ ht ↦ ht.1.ne')
  have : (𝓝[Ioo a b] a).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hab]; infer_instance
  refine ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmin (Ioo_subset_Icc_self ht))) (sub_pos.mpr ht.1).le

private theorem isMinOn_endpoint_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : HasDerivAt f (f' b) b) (hmin : IsMinOn f (Icc a b) b) : f' b ≤ 0 := by
  have hslope : Tendsto (slope f b) (𝓝[Ioo a b] b) (𝓝 (f' b)) :=
    hf.tendsto_slope.mono_left (nhdsWithin_mono _ fun _ ht ↦ ht.2.ne)
  have : (𝓝[Ioo a b] b).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hab]; infer_instance
  refine le_of_tendsto hslope (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (hmin (Ioo_subset_Icc_self ht))) (sub_nonpos.mpr ht.2.le)

private theorem exists_isMinOn_deriv_eq_zero {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hclosed : f a = f b) (hf' : f' a = f' b) :
    ∃ t₀ ∈ Ico a b, IsMinOn f (Icc a b) t₀ ∧ f' t₀ = 0 := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
  by_cases hbd : t₀ = a ∨ t₀ = b
  · have hmin_a : IsMinOn f (Icc a b) a := fun t ht ↦
      hbd.elim (fun h ↦ h ▸ hmin ht) (fun h ↦ by rw [hclosed, ← h]; exact hmin ht)
    have hmin_b : IsMinOn f (Icc a b) b := fun t ht ↦ by rw [← hclosed]; exact hmin_a ht
    exact ⟨a, ⟨le_rfl, hab⟩, hmin_a, le_antisymm
      (hf' ▸ isMinOn_endpoint_deriv_nonpos hab (hf b (right_mem_Icc.mpr hab.le)) hmin_b)
      (isMinOn_endpoint_deriv_nonneg hab (hf a (left_mem_Icc.mpr hab.le)) hmin_a)⟩
  · push Not at hbd
    have ha_lt : a < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm hbd.1)
    have hb_lt : t₀ < b := lt_of_le_of_ne ht₀.2 hbd.2
    have hloc : IsLocalMin f t₀ :=
      Filter.mem_of_superset (Ioo_mem_nhds ha_lt hb_lt) fun t ht ↦ hmin (Ioo_subset_Icc_self ht)
    exact ⟨t₀, ⟨ha_lt.le, hb_lt⟩, hmin, (hf t₀ ht₀).deriv ▸ hloc.deriv_eq_zero⟩

private theorem exists_isMaxOn_deriv_eq_zero {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hclosed : f a = f b) (hf' : f' a = f' b) :
    ∃ t₀ ∈ Ico a b, IsMaxOn f (Icc a b) t₀ ∧ f' t₀ = 0 := by
  obtain ⟨t₀, ht₀, hmin, hder⟩ := exists_isMinOn_deriv_eq_zero (f := -f) (f' := -f') hab
    (fun t ht ↦ (hf t ht).neg) (by simp only [Pi.neg_apply, hclosed])
    (by simp only [Pi.neg_apply, hf'])
  exact ⟨t₀, ht₀, fun t ht ↦ neg_le_neg_iff.mp (hmin ht),
    by dsimp only [Pi.neg_apply] at hder; linarith⟩

private theorem wrapClosed_sol {r : ReactionRates} {γ : ℝ → ℝ × ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hclosed : γ a = γ b)
    (hsol : ∀ t ∈ Icc a b, HasDerivAt γ (r.field (γ t)) t) :
    let z : ℝ → ℝ × ℝ :=
      ODE.glueForward (b - t₀) (fun u ↦ γ (u + t₀)) (fun u ↦ γ (u + a))
    ODE.IsLocalForwardODESol r.field univ (γ t₀) (b - a) z ∧
      (∀ t ∈ Icc a b, ∃ u ∈ Icc 0 (b - a), z u = γ t) ∧
      (∀ u ∈ Icc 0 (b - a), ∃ t ∈ Icc a b, z u = γ t) := by
  intro z
  have hmaps₁ : MapsTo (fun u : ℝ ↦ u + t₀) (Icc 0 (b - t₀)) (Icc a b) :=
    fun u hu ↦ ⟨by linarith [hu.1, ht₀.1], by linarith [hu.2]⟩
  have hmaps₂ : MapsTo (fun u : ℝ ↦ u + a) (Icc 0 (t₀ - a)) (Icc a b) :=
    fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2, ht₀.2]⟩
  have hx₁ : ODE.IsLocalForwardODESol r.field univ (γ t₀) (b - t₀) (fun u ↦ γ (u + t₀)) :=
    ⟨sub_nonneg.mpr ht₀.2, by simp, fun _ _ ↦ mem_univ _, fun u hu ↦
      ((hsol _ (hmaps₁ hu)).scomp u ((hasDerivAt_id' u).add_const t₀)).congr_deriv
        (one_smul _ _) |>.hasDerivWithinAt⟩
  have hx₂ : ODE.IsLocalForwardODESol r.field univ (γ (b - t₀ + t₀)) (t₀ - a)
      (fun u ↦ γ (u + a)) :=
    ⟨sub_nonneg.mpr ht₀.1, by simp [sub_add_cancel, hclosed], fun _ _ ↦ mem_univ _, fun u hu ↦
      ((hsol _ (hmaps₂ hu)).scomp u ((hasDerivAt_id' u).add_const a)).congr_deriv
        (one_smul _ _) |>.hasDerivWithinAt⟩
  have hglue := hx₁.glue hx₂
  rw [show b - t₀ + (t₀ - a) = b - a by ring] at hglue
  refine ⟨hglue, fun t ht ↦ ?_, fun u hu ↦ ?_⟩
  · by_cases hle : t₀ ≤ t
    · exact ⟨t - t₀, ⟨sub_nonneg.mpr hle, by linarith [ht.2, ht₀.1]⟩, by
        simp [z, ODE.glueForward_of_le _ _ (show t - t₀ ≤ b - t₀ by linarith [ht.2])]⟩
    · refine ⟨b - t₀ + (t - a), ⟨by linarith [ht₀.2, ht.1], by linarith [not_le.mp hle]⟩, ?_⟩
      dsimp only [z]
      rw [ODE.glueForward_eq_right (by simp [sub_add_cancel, hclosed]) (by linarith [ht.1]),
        show b - t₀ + (t - a) - (b - t₀) + a = t by ring]
  · by_cases hle : u ≤ b - t₀
    · exact ⟨u + t₀, hmaps₁ ⟨hu.1, hle⟩, by simp [z, ODE.glueForward_of_le _ _ hle]⟩
    · exact ⟨u - (b - t₀) + a, ⟨by linarith [not_le.mp hle], by linarith [hu.2, ht₀.2]⟩, by
        simp [z, ODE.glueForward_of_gt _ _ (not_le.mp hle)]⟩

private theorem const_of_hasDerivAt_const_Icc {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f C t) : ∀ t ∈ Icc a b, f t = f a + C * (t - a) := by
  intro t ht
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [le_antisymm ht.2 ht.1, sub_self, mul_zero, add_zero]
  · let g : ℝ → ℝ := fun u ↦ f u - C * u
    have hg : ∀ u ∈ Icc a b, HasDerivWithinAt g 0 (Icc a b) u := fun u hu ↦ by
      have hlin : HasDerivAt (fun τ : ℝ ↦ C * τ) C u := by
        simpa using (hasDerivAt_id' u).const_mul C
      exact (((hf u hu).fun_sub hlin).congr_deriv (sub_self C)).hasDerivWithinAt
    have hconst := (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hg u hu).differentiableWithinAt) (fun u hu ↦ by
        rw [(hg u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt u hu)]; simp)
      ht (left_mem_Icc.mpr hab)
    dsimp only [g] at hconst; linarith

private theorem not_injOn_of_eq_const {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hinj : InjOn γ (Ico a b)) (hconst : ∀ t ∈ Icc a b, γ t = γ a) : False := by
  have hm : (a + b) / 2 ∈ Ico a b := ⟨by linarith, by linarith⟩
  exact absurd (hinj hm ⟨le_rfl, hab⟩ ((hconst _ (Ico_subset_Icc_self hm)).trans
    (hconst a (left_mem_Icc.mpr hab.le)).symm)) (by linarith)

private theorem no_closed_of_k1_zero {r : ReactionRates} (hr : r.IsNonneg) (hk1 : r.k1 = 0)
    {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b) (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hsol : ∀ t ∈ Icc a b, HasDerivAt γ (r.field (γ t)) t) : False := by
  rw [isNonneg_iff] at hr
  let s : ℝ → ℝ := fun t ↦ (γ t).1; let c : ℝ → ℝ := fun t ↦ (γ t).2
  have hs_d : ∀ t ∈ Icc a b, HasDerivAt s (r.k0 + r.km1 * c t) t := fun t ht ↦ by
    have h := hasDerivAt_fst_of_field (hsol t ht)
    rwa [sDot_apply, hk1, zero_mul, zero_mul, sub_zero] at h
  have hc_d : ∀ t ∈ Icc a b, HasDerivAt c (-(r.km1 + r.k2) * c t) t := fun t ht ↦ by
    have h := hasDerivAt_snd_of_field (hsol t ht)
    rwa [cDot_apply, hk1, zero_mul, zero_mul, zero_sub, ← neg_mul] at h
  have hc_exp : ∀ t ∈ Icc a b, c t = Real.exp (-(r.km1 + r.k2) * (t - a)) * c a := fun t ht ↦ by
    have h := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc
      (g := fun _ ↦ -(r.km1 + r.k2)) continuousOn_const
      (fun u hu ↦ (hc_d u hu).hasDerivWithinAt) (left_mem_Icc.mpr hab.le) ht
    rwa [intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, mul_comm (t - a)] at h
  have hc_const : ∀ t ∈ Icc a b, c t = c a := by
    by_cases hsum : r.km1 + r.k2 = 0
    · exact fun t ht ↦ by simpa [hsum] using hc_exp t ht
    · have hsum_pos : 0 < r.km1 + r.k2 := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
      have hexp_lt : Real.exp (-(r.km1 + r.k2) * (b - a)) < 1 :=
        Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hsum_pos) (sub_pos.mpr hab))
      have hcb := hc_exp b (right_mem_Icc.mpr hab.le)
      have hca0 : c a = 0 := by nlinarith [congrArg Prod.snd hclosed]
      exact fun t ht ↦ by rw [hc_exp t ht, hca0, mul_zero]
  have hs_lin : ∀ t ∈ Icc a b, s t = s a + (r.k0 + r.km1 * c a) * (t - a) :=
    const_of_hasDerivAt_const_Icc hab.le fun t ht ↦ by rw [← hc_const t ht]; exact hs_d t ht
  have hrate0 : r.k0 + r.km1 * c a = 0 := by
    have hs_b := hs_lin b (right_mem_Icc.mpr hab.le)
    have hmul0 : (r.k0 + r.km1 * c a) * (b - a) = 0 := by linarith [congrArg Prod.fst hclosed]
    exact (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hab.ne')
  exact not_injOn_of_eq_const hab hinj fun t ht ↦
    Prod.ext (by change s t = s a; rw [hs_lin t ht, hrate0, zero_mul, add_zero]) (hc_const t ht)

private theorem no_closed_of_k2_zero {r : ReactionRates} (hk2 : r.k2 = 0)
    {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b) (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hsol : ∀ t ∈ Icc a b, HasDerivAt γ (r.field (γ t)) t) : False := by
  let s : ℝ → ℝ := fun t ↦ (γ t).1; let c : ℝ → ℝ := fun t ↦ (γ t).2
  have hsum_d : ∀ t ∈ Icc a b, HasDerivAt (fun u ↦ s u + c u) r.k0 t := fun t ht ↦ by
    refine ((hasDerivAt_fst_of_field (hsol t ht)).add
      (hasDerivAt_snd_of_field (hsol t ht))).congr_deriv ?_
    rw [sDot_add_cDot, hk2, zero_mul, sub_zero]
  have hsum_eq := const_of_hasDerivAt_const_Icc hab.le hsum_d
  have hk0 : r.k0 = 0 := by
    have := hsum_eq b (right_mem_Icc.mpr hab.le)
    have hcl : s b + c b = s a + c a := by simp [s, c, hclosed]
    exact (mul_eq_zero.mp (by linarith : r.k0 * (b - a) = 0)).resolve_right
      (sub_ne_zero.mpr hab.ne')
  let S₀ : ℝ := s a + c a
  have hS₀ : ∀ t ∈ Icc a b, s t + c t = S₀ := fun t ht ↦ by
    rw [hsum_eq t ht, hk0, zero_mul, add_zero]
  obtain ⟨t₀, ht₀, _, hs0⟩ := exists_isMinOn_deriv_eq_zero hab
    (fun t ht ↦ hasDerivAt_fst_of_field (hsol t ht)) (congrArg Prod.fst hclosed) (by simp [hclosed])
  obtain ⟨hz, hcov, hback⟩ := wrapClosed_sol (Ico_subset_Icc_self ht₀) hclosed hsol
  let z : ℝ → ℝ × ℝ := ODE.glueForward (b - t₀) (fun u ↦ γ (u + t₀)) (fun u ↦ γ (u + a))
  have hzS : ∀ u ∈ Icc 0 (b - a), (z u).1 + (z u).2 = S₀ := fun u hu ↦ by
    dsimp only [z]; obtain ⟨t, ht, hzt⟩ := hback u hu; rw [hzt]; exact hS₀ t ht
  let v : ℝ → ℝ := fun ξ ↦ r.sDot ξ (S₀ - ξ)
  have hv_lip : LocallyLipschitzOn univ v := fun ξ _ ↦ by
    have hcd : ContDiff ℝ 1 v := by
      have heq : v = fun y ↦ r.k0 - r.k1 * (r.eT - (S₀ - y)) * y + r.km1 * (S₀ - y) := by
        funext y; simp [v, sDot_apply]
      rw [heq]
      exact (contDiff_const.sub ((contDiff_const.mul (contDiff_const.sub (contDiff_const.sub
        contDiff_id))).mul contDiff_id)).add (contDiff_const.mul (contDiff_const.sub contDiff_id))
    obtain ⟨K, U, hU, hLip⟩ := hcd.contDiffAt.exists_lipschitzOnWith
    exact ⟨K, U, nhdsWithin_le_nhds hU, hLip⟩
  have hsol_z1 : ODE.IsLocalForwardODESol v univ (s t₀) (b - a) (fun u ↦ (z u).1) := by
    refine ⟨sub_nonneg.mpr hab.le,
      by simp [z, ODE.glueForward_of_le _ _ (sub_nonneg.mpr ht₀.2.le), s],
      fun _ _ ↦ mem_univ _, fun u hu ↦ ?_⟩
    have hd : HasDerivWithinAt (fun τ ↦ (z τ).1) (r.sDot (z u).1 (z u).2) (Icc 0 (b - a)) u := by
      have h' : HasDerivWithinAt (fun τ ↦ (z τ).1) (r.field (z u)).1 (Icc 0 (b - a)) u :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
          (hz.hasDerivWithinAt hu)
      rwa [field_apply] at h'
    rwa [show r.sDot (z u).1 (z u).2 = v (z u).1 by
      dsimp only [v]; rw [show (z u).2 = S₀ - (z u).1 by linarith [hzS u hu]]] at hd
  have hv0 : v (s t₀) = 0 := by
    dsimp only [v]
    rw [show S₀ - s t₀ = c t₀ by linarith [hS₀ t₀ (Ico_subset_Icc_self ht₀)]]; exact hs0
  have heq1 := ODE.eqOn_Icc_of_locallyLipschitzOn hv_lip hsol_z1
    ⟨sub_nonneg.mpr hab.le, rfl, fun _ _ ↦ mem_univ _, fun u _ ↦ by
      rw [hv0]; exact (hasDerivAt_const u (s t₀)).hasDerivWithinAt⟩
  exact not_injOn_of_eq_const hab hinj fun t ht ↦ by
    obtain ⟨u, hu, hzu⟩ := hcov t ht
    obtain ⟨ua, hua, hzua⟩ := hcov a (left_mem_Icc.mpr hab.le)
    have hst : (γ t).1 = (γ t₀).1 := by rw [← hzu]; exact heq1 hu
    have hsa : (γ a).1 = (γ t₀).1 := by rw [← hzua]; exact heq1 hua
    exact Prod.ext (hst.trans hsa.symm) (by
      change c t = c a; linarith [hS₀ t ht, hS₀ a (left_mem_Icc.mpr hab.le), hst, hsa])

/-! ### 3. Global Closed-Trajectory Exclusion on $Q_1$ and $\mathbb{R}^2$ -/

/-- **Lemma 3.1(d), first-quadrant case**: Under arbitrary nonnegative parameters, `r.field`
admits no simple closed trajectory contained in `firstQuadrant` $\{s \ge 0,\; c \ge 0\}$. -/
theorem no_nonconstant_closed_trajectory_firstQuadrant {r : ReactionRates} (hr : r.IsNonneg)
    {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b) (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hsol : ∀ t ∈ Icc a b, HasDerivAt γ (r.field (γ t)) t)
    (hquad : ∀ t ∈ Icc a b, γ t ∈ firstQuadrant) : False := by
  by_cases hk1 : r.k1 = 0
  · exact no_closed_of_k1_zero hr hk1 hab hclosed hinj hsol
  · by_cases hk2 : r.k2 = 0
    · exact no_closed_of_k2_zero hk2 hab hclosed hinj hsol
    · have hr' := hr; rw [isNonneg_iff] at hr
      have hk1_pos : 0 < r.k1 := lt_of_le_of_ne hr.2.2.1 (Ne.symm hk1)
      have hsum : 0 < r.km1 + r.k2 := by
        have hk2_pos : 0 < r.k2 := lt_of_le_of_ne hr.2.2.2.1 (Ne.symm hk2)
        linarith [hr.2.2.2.2]
      obtain ⟨t₁, ht₁, hmax, hc1⟩ := exists_isMaxOn_deriv_eq_zero hab
        (fun t ht ↦ hasDerivAt_snd_of_field (hsol t ht)) (congrArg Prod.snd hclosed)
        (by simp [hclosed])
      have hQ₁ := mem_firstQuadrant_iff.mp (hquad t₁ (Ico_subset_Icc_self ht₁))
      rw [cDot_apply] at hc1
      have hceT : (γ t₁).2 ≤ r.eT := by
        by_cases hs0 : (γ t₁).1 = 0
        · rw [hs0, mul_zero, zero_sub] at hc1
          have hc0 : (γ t₁).2 = 0 := by nlinarith [hsum]
          linarith [hr.2.1]
        · have hs_pos : 0 < (γ t₁).1 := lt_of_le_of_ne hQ₁.1 (Ne.symm hs0)
          have : 0 ≤ (r.km1 + r.k2) * (γ t₁).2 := mul_nonneg hsum.le hQ₁.2
          by_contra hlt; push Not at hlt
          nlinarith [mul_pos hk1_pos hs_pos]
      exact r.no_nonconstant_closed_trajectory_in_strip hr' hsum hab hclosed hinj hsol
        fun t ht ↦ mem_invariantStrip_iff.mpr
          ⟨(mem_firstQuadrant_iff.mp (hquad t ht)).1,
           (mem_firstQuadrant_iff.mp (hquad t ht)).2, (hmax ht).trans hceT⟩

private theorem not_cross_nonpos_snd_to_pos {r : ReactionRates} (hr : r.IsNonneg)
    (hk1 : 0 < r.k1) {γ : ℝ → ℝ × ℝ} {a b t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Ico a b) (ht₁ : t₁ ∈ Ico a b) (hclosed : γ a = γ b)
    (hsol : ∀ t ∈ Icc a b, HasDerivAt γ (r.field (γ t)) t)
    (hnoQ : ∀ t ∈ Icc a b, γ t ∉ firstQuadrant)
    (hc₀ : (γ t₀).2 ≤ 0) (hc₁ : 0 < (γ t₁).2) : False := by
  rw [isNonneg_iff] at hr
  obtain ⟨hz, hcov, hback⟩ := wrapClosed_sol (Ico_subset_Icc_self ht₀) hclosed hsol
  let z : ℝ → ℝ × ℝ := ODE.glueForward (b - t₀) (fun u ↦ γ (u + t₀)) (fun u ↦ γ (u + a))
  obtain ⟨u₁, hu₁, hzu₁⟩ := hcov t₁ (Ico_subset_Icc_self ht₁)
  have hzu₁_pos : 0 < (z u₁).2 := by dsimp only [z]; rw [hzu₁]; exact hc₁
  have hz0_le : (z 0).2 ≤ 0 := by rw [show z 0 = γ t₀ from hz.apply_zero]; exact hc₀
  let S₀ : Set ℝ := {u ∈ Icc 0 u₁ | (z u).2 ≤ 0}
  have hS₀_cl : IsClosed S₀ :=
    (continuous_snd.comp_continuousOn
      (hz.continuousOn.mono (Icc_subset_Icc_right hu₁.2))).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  let u_star : ℝ := sSup S₀
  have hu_mem : u_star ∈ S₀ := hS₀_cl.csSup_mem ⟨0, ⟨le_rfl, hu₁.1⟩, hz0_le⟩ ⟨u₁, fun _ h ↦ h.1.2⟩
  have hu_lt : u_star < u₁ := lt_of_le_of_ne hu_mem.1.2 fun h ↦ by
    rw [h] at hu_mem; linarith [hu_mem.2, hzu₁_pos]
  have hu_gt : ∀ u ∈ Ioc u_star u₁, 0 < (z u).2 := fun u hu ↦ by
    by_contra hle; push Not at hle
    exact not_le_of_gt hu.1 (le_csSup ⟨u₁, fun _ h ↦ h.1.2⟩ ⟨⟨hu_mem.1.1.trans hu.1.le, hu.2⟩, hle⟩)
  have hz_snd_zero : (z u_star).2 = 0 := by
    refine le_antisymm hu_mem.2 ?_
    by_contra hneg; push Not at hneg
    have hcw : ContinuousWithinAt (fun u ↦ (z u).2) (Icc 0 u₁) u_star :=
      (continuous_snd.comp_continuousOn (hz.continuousOn.mono (Icc_subset_Icc_right hu₁.2)))
        u_star hu_mem.1
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousWithinAt_iff.mp hcw (-(z u_star).2) (by linarith)
    let u' : ℝ := u_star + min (δ / 2) ((u₁ - u_star) / 2)
    have hmin_pos : 0 < min (δ / 2) ((u₁ - u_star) / 2) :=
      lt_min (half_pos hδ) (half_pos (sub_pos.mpr hu_lt))
    have hu'_mem : u' ∈ Icc 0 u₁ := ⟨by linarith [hu_mem.1.1],
      by dsimp only [u']; linarith [min_le_right (δ / 2) ((u₁ - u_star) / 2)]⟩
    have hdist : dist u' u_star < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by dsimp only [u']; linarith)]
      dsimp only [u']; linarith [min_le_left (δ / 2) ((u₁ - u_star) / 2)]
    have := hδ_lt hu'_mem hdist; rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2, hu_gt u' ⟨by dsimp only [u']; linarith, hu'_mem.2⟩]
  have hz_fst_neg : (z u_star).1 < 0 := by
    obtain ⟨t_s, ht_s, hzs⟩ := hback u_star ⟨hu_mem.1.1, hu_mem.1.2.trans hu₁.2⟩
    have hnot := hnoQ t_s ht_s
    dsimp only [z] at hz_snd_zero ⊢
    rw [← hzs, mem_firstQuadrant_iff, hz_snd_zero] at hnot
    exact not_le.mp fun hge ↦ hnot ⟨hge, le_rfl⟩
  have hcw1 : ContinuousWithinAt (fun u ↦ (z u).1) (Icc 0 (b - a)) u_star :=
    (continuous_fst.comp_continuousOn hz.continuousOn) u_star ⟨hu_mem.1.1, hu_mem.1.2.trans hu₁.2⟩
  obtain ⟨δ, hδ, hδ_fst⟩ := Metric.continuousWithinAt_iff.mp hcw1 (-(z u_star).1) (by linarith)
  let u₂ : ℝ := min u₁ (u_star + δ / 2)
  have hu₂_gt : u_star < u₂ := lt_min hu_lt (by linarith)
  have hu₂_le_ba : u₂ ≤ b - a := (min_le_left _ _).trans hu₁.2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hz.continuousOn
  have hle_exp := TauCeti.le_mul_exp_integral_of_deriv_le_mul hu₂_gt.le
    (f := fun u ↦ (z u).2) (f' := fun u ↦ r.cDot (z u).1 (z u).2) (q := fun _ ↦ r.k1 * M)
    (continuous_snd.comp_continuousOn (hz.continuousOn.mono (Icc_subset_Icc hu_mem.1.1 hu₂_le_ba)))
    continuousOn_const intervalIntegrable_const
    (fun u hu ↦ by
      have h' : HasDerivAt (fun τ ↦ (z τ).2) (r.field (z u)).2 u :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
          (hz.hasDerivAt ⟨hu_mem.1.1.trans_lt hu.1, hu.2.trans_le hu₂_le_ba⟩)
      rwa [field_apply] at h')
    (fun u hu ↦ by
      have hu_ba : u ∈ Icc 0 (b - a) := ⟨hu_mem.1.1.trans hu.1.le, hu.2.le.trans hu₂_le_ba⟩
      have hdist : dist u u_star < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
        linarith [hu.2, min_le_right u₁ (u_star + δ / 2)]
      have hs_neg : (z u).1 < 0 := by
        have := hδ_fst hu_ba hdist; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
      have hc_pos : 0 < (z u).2 := hu_gt u ⟨hu.1, hu.2.le.trans (min_le_left _ _)⟩
      have hsM : -(z u).1 ≤ M := by
        have hnorm := hM u hu_ba; rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
        linarith [(abs_le.mp ((le_max_left _ _).trans hnorm)).1]
      rw [cDot_apply]
      have h2 : -(r.k1 * (z u).2 * (z u).1) ≤ (r.k1 * M) * (z u).2 := by
        rw [show -(r.k1 * (z u).2 * (z u).1) = (r.k1 * (-(z u).1)) * (z u).2 by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsM hk1.le) hc_pos.le
      linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk1.le hr.2.1) hs_neg.le,
        mul_nonneg (add_nonneg hr.2.2.2.2 hr.2.2.2.1) hc_pos.le])
  rw [hz_snd_zero, zero_mul] at hle_exp
  linarith [hu_gt u₂ ⟨hu₂_gt, min_le_left _ _⟩]

private theorem no_closed_of_snd_nonpos {r : ReactionRates} (hr : r.IsNonneg) (hk2 : 0 < r.k2)
    {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b) (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hsol : ∀ t ∈ Icc a b, HasDerivAt γ (r.field (γ t)) t)
    (hnonpos : ∀ t ∈ Icc a b, (γ t).2 ≤ 0) : False := by
  rw [isNonneg_iff] at hr
  have hsum_d : ∀ t ∈ Icc a b, HasDerivWithinAt (fun u ↦ (γ u).1 + (γ u).2)
      (r.k0 - r.k2 * (γ t).2) (Icc a b) t := fun t ht ↦ by
    refine ((hasDerivAt_fst_of_field (hsol t ht)).add
      (hasDerivAt_snd_of_field (hsol t ht))).hasDerivWithinAt.congr_deriv ?_
    rw [sDot_add_cDot]
  have hmono : MonotoneOn (fun u ↦ (γ u).1 + (γ u).2) (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht ↦ (hsum_d t ht).continuousWithinAt)
      (fun t ht ↦ (hsum_d t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ by have := hnonpos t (interior_subset ht); nlinarith [hr.1, hk2])
  have hsum_eq : ∀ t ∈ Icc a b, (γ t).1 + (γ t).2 = (γ a).1 + (γ a).2 := fun t ht ↦ by
    have hcl : (γ b).1 + (γ b).2 = (γ a).1 + (γ a).2 := by simp [hclosed]
    linarith [hmono (left_mem_Icc.mpr hab.le) ht ht.1, hmono ht (right_mem_Icc.mpr hab.le) ht.2]
  have hc_zero : ∀ t ∈ Ioo a b, (γ t).2 = 0 := fun t ht ↦ by
    have hd := (hsum_d t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hconst : (fun _ ↦ (γ a).1 + (γ a).2) =ᶠ[𝓝 t] fun u ↦ (γ u).1 + (γ u).2 :=
      Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
        fun u hu ↦ (hsum_eq u (Ioo_subset_Icc_self hu)).symm
    have h0 : r.k0 - r.k2 * (γ t).2 = 0 :=
      (hd.congr_of_eventuallyEq hconst).unique (hasDerivAt_const t _)
    nlinarith [hr.1, hnonpos t (Ioo_subset_Icc_self ht)]
  let t₁ : ℝ := a + (b - a) / 3; let t₂ : ℝ := a + 2 * (b - a) / 3
  have ht₁ : t₁ ∈ Ioo a b := ⟨by dsimp only [t₁]; linarith, by dsimp only [t₁]; linarith⟩
  have ht₂ : t₂ ∈ Ioo a b := ⟨by dsimp only [t₂]; linarith, by dsimp only [t₂]; linarith⟩
  have hc12 : (γ t₁).2 = (γ t₂).2 := (hc_zero t₁ ht₁).trans (hc_zero t₂ ht₂).symm
  have hs12 : (γ t₁).1 = (γ t₂).1 := by
    linarith [hsum_eq t₁ (Ioo_subset_Icc_self ht₁), hsum_eq t₂ (Ioo_subset_Icc_self ht₂), hc12]
  exact absurd (hinj ⟨ht₁.1.le, ht₁.2⟩ ⟨ht₂.1.le, ht₂.2⟩ (Prod.ext hs12 hc12))
    (by dsimp only [t₁, t₂]; linarith)

private theorem no_closed_in_openSecondQuadrant {r : ReactionRates} (hr : r.IsNonneg)
    (hk1 : 0 < r.k1) {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hsol : ∀ t ∈ Icc a b, HasDerivAt γ (r.field (γ t)) t)
    (hQ2 : ∀ t ∈ Icc a b, (γ t).1 < 0 ∧ 0 < (γ t).2) : False := by
  rw [isNonneg_iff] at hr
  by_cases hdeg : r.k0 = 0 ∧ r.eT = 0 ∧ r.km1 = 0
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ (γ u).1) _ hab
      (fun t ht ↦ (hasDerivAt_fst_of_field (hsol t ht)).continuousAt.continuousWithinAt)
      fun t ht ↦ hasDerivAt_fst_of_field (hsol t (Ioo_subset_Icc_self ht))
    have hq := hQ2 c (Ioo_subset_Icc_self hc)
    rw [sDot_apply, hdeg.1, hdeg.2.1, hdeg.2.2, zero_sub, zero_mul, add_zero] at hslope
    have h0 : -r.k1 * (0 - (γ c).2) * (γ c).1 = 0 := by
      have heq : (γ b).1 - (γ a).1 = 0 := by simp [hclosed]
      rw [heq, zero_div] at hslope; linarith
    linarith [mul_neg_of_pos_of_neg (mul_pos hk1 hq.2) hq.1]
  · have hpos_sum : 0 < r.k0 + r.eT + r.km1 := by
      by_contra hle; push Not at hle
      exact hdeg ⟨by linarith [hr.1, hr.2.1, hr.2.2.2.2], by linarith [hr.1, hr.2.1, hr.2.2.2.2],
        by linarith [hr.1, hr.2.1, hr.2.2.2.2]⟩
    let U : Set ℂ := {z : ℂ | z.re < 0 ∧ 0 < z.im}
    have hU : IsOpen U :=
      (isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    let B : ℂ → ℝ := fun z ↦ -(z.re * z.im)⁻¹
    have hB_cd : ContDiffOn ℝ 1 B U :=
      (((Complex.reCLM.contDiff.mul Complex.imCLM.contDiff).contDiffOn (s := U)).inv
        fun z hz ↦ mul_ne_zero hz.1.ne hz.2.ne').neg.of_le le_top
    have hcontγ : ContinuousOn γ (Icc a b) := fun t ht ↦ (hsol t ht).continuousAt.continuousWithinAt
    obtain ⟨t_s, ht_s, hs_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩
      (continuous_fst.comp_continuousOn hcontγ)
    obtain ⟨t_c, ht_c, hc_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩
      (continuous_snd.comp_continuousOn hcontγ)
    let S : Set ℂ := {z : ℂ | z.re ≤ (γ t_s).1 ∧ (γ t_c).2 ≤ z.im}
    have hS_cl : IsClosed S :=
      (isClosed_Iic.preimage Complex.continuous_re).inter
        (isClosed_Ici.preimage Complex.continuous_im)
    have hS_cvx : Convex ℝ S := fun x hx y hy p q hp hq hpq ↦ by
      simp only [S, mem_ofPred_eq] at hx hy ⊢
      simp only [Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im, smul_eq_mul]
      have hre : p * (γ t_s).1 + q * (γ t_s).1 = (γ t_s).1 := by rw [← add_mul, hpq, one_mul]
      have him : p * (γ t_c).2 + q * (γ t_c).2 = (γ t_c).2 := by rw [← add_mul, hpq, one_mul]
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hx.1 hp, mul_le_mul_of_nonneg_left hy.1 hq],
        by linarith [mul_le_mul_of_nonneg_left hx.2 hp, mul_le_mul_of_nonneg_left hy.2 hq]⟩
    obtain ⟨hAC, hclℂ, hinjℂ, hhull, htang⟩ := closed_orbit_complex_lift U S hab hclosed hinj hsol
      (fun z hz ↦ ⟨hz.1.trans_lt (hQ2 t_s ht_s).1, (hQ2 t_c ht_c).2.trans_le hz.2⟩)
      hS_cl hS_cvx (fun t ht ↦ ⟨hs_max ht, hc_min ht⟩)
    have hdiv : ∀ z ∈ U, 0 < fderiv ℝ (fun w ↦ B w * r.sDot w.re w.im) z 1 +
        fderiv ℝ (fun w ↦ B w * r.cDot w.re w.im) z Complex.I := by
      intro z hz
      have hp_ne : z.re * z.im ≠ 0 := mul_ne_zero hz.1.ne hz.2.ne'
      let L_B : ℂ →L[ℝ] ℝ :=
        ((z.re * z.im) ^ 2)⁻¹ • (z.im • Complex.reCLM + z.re • Complex.imCLM)
      have hB_fd : HasFDerivAt B L_B z := by
        refine ((hasFDerivAt_inv hp_ne).comp z (hasFDerivAt_re_mul_im_complex z)).neg.congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ ?_)
        simp only [L_B, neg_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, add_apply, smul_apply, Complex.reCLM_apply,
          Complex.imCLM_apply, smul_eq_mul]; ring
      rw [(hB_fd.fun_mul (r.hasFDerivAt_sDot_complex z)).fderiv,
        (hB_fd.fun_mul (r.hasFDerivAt_cDot_complex z)).fderiv]
      simp only [L_B, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul, mul_one, mul_zero,
        add_zero, zero_add]
      have hid : B z * (-r.k1 * (r.eT - z.im)) + r.sDot z.re z.im * (((z.re * z.im) ^ 2)⁻¹ * z.im) +
          (B z * -(r.k1 * z.re + r.km1 + r.k2) +
            r.cDot z.re z.im * (((z.re * z.im) ^ 2)⁻¹ * z.re)) =
          (r.k0 * z.im + r.km1 * z.im ^ 2 + r.k1 * r.eT * z.re ^ 2) / (z.re ^ 2 * z.im ^ 2) := by
        dsimp only [B]; rw [sDot_apply, cDot_apply]; field_simp [hz.1.ne, hz.2.ne']; ring
      rw [hid]
      refine div_pos ?_ (mul_pos (sq_pos_of_ne_zero hz.1.ne) (sq_pos_of_ne_zero hz.2.ne'))
      have h1 := mul_nonneg hr.1 hz.2.le; have h2 := mul_nonneg hr.2.2.2.2 (sq_nonneg z.im)
      have h3 := mul_nonneg (mul_nonneg hk1.le hr.2.1) (sq_nonneg z.re)
      rcases lt_or_eq_of_le hr.1 with hk0_pos | _
      · linarith [mul_pos hk0_pos hz.2]
      · rcases lt_or_eq_of_le hr.2.1 with heT_pos | _
        · linarith [mul_pos (mul_pos hk1 heT_pos) (sq_pos_of_ne_zero hz.1.ne)]
        · linarith [mul_pos (show 0 < r.km1 by linarith) (sq_pos_of_pos hz.2)]
    exact ODE.not_simpleClosed_tangent_of_mul_div_pos hU hB_cd
      (r.contDiff_sDot_complex.contDiffOn.of_le le_top)
      (r.contDiff_cDot_complex.contDiffOn.of_le le_top) hdiv hab hAC hclℂ hinjℂ hhull htang

/-- **Lemma 3.1(d), global closed-trajectory exclusion on $\mathbb{R}^2$**: Under arbitrary
nonnegative parameters, `r.field` admits no nonconstant simple closed trajectory anywhere in
$\mathbb{R}^2$. -/
theorem no_nonconstant_closed_trajectory_univ {r : ReactionRates} (hr : r.IsNonneg)
    {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b) (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hsol : ∀ t ∈ Icc a b, HasDerivAt γ (r.field (γ t)) t) : False := by
  by_cases hk1 : r.k1 = 0
  · exact no_closed_of_k1_zero hr hk1 hab hclosed hinj hsol
  · by_cases hk2 : r.k2 = 0
    · exact no_closed_of_k2_zero hk2 hab hclosed hinj hsol
    · have hr' := hr; rw [isNonneg_iff] at hr
      have hk1_pos : 0 < r.k1 := lt_of_le_of_ne hr.2.2.1 (Ne.symm hk1)
      have hk2_pos : 0 < r.k2 := lt_of_le_of_ne hr.2.2.2.1 (Ne.symm hk2)
      by_cases hhit : ∃ t₀ ∈ Ico a b, γ t₀ ∈ firstQuadrant
      · obtain ⟨t₀, ht₀, hQt₀⟩ := hhit
        obtain ⟨hz, hcov, _⟩ := wrapClosed_sol (Ico_subset_Icc_self ht₀) hclosed hsol
        have hzQ := r.mem_firstQuadrant_of_isLocalForwardODESol hr' hQt₀ hz
        exact r.no_nonconstant_closed_trajectory_firstQuadrant hr' hab hclosed hinj hsol
          fun t ht ↦ by obtain ⟨u, hu, hzu⟩ := hcov t ht; rw [← hzu]; exact hzQ u hu
      · push Not at hhit
        have hnoQ : ∀ t ∈ Icc a b, γ t ∉ firstQuadrant := fun t ht ↦
          ht.2.eq_or_lt.elim (fun h ↦ h ▸ hclosed ▸ hhit a ⟨le_rfl, hab⟩) fun h ↦ hhit t ⟨ht.1, h⟩
        by_cases hall : ∀ t ∈ Icc a b, (γ t).2 ≤ 0
        · exact no_closed_of_snd_nonpos hr' hk2_pos hab hclosed hinj hsol hall
        · push Not at hall
          obtain ⟨t₁, ht₁, hc₁⟩ := hall
          obtain ⟨t₁', ht₁', hc₁'⟩ : ∃ t₁' ∈ Ico a b, 0 < (γ t₁').2 :=
            ht₁.2.eq_or_lt.elim (fun h ↦ ⟨a, ⟨le_rfl, hab⟩, by rwa [hclosed, ← h]⟩)
              fun h ↦ ⟨t₁, ⟨ht₁.1, h⟩, hc₁⟩
          have hpos_all : ∀ t ∈ Icc a b, 0 < (γ t).2 := fun t ht ↦ by
            by_contra hle; push Not at hle
            exact ht.2.eq_or_lt.elim
              (fun h ↦ not_cross_nonpos_snd_to_pos hr' hk1_pos ⟨le_rfl, hab⟩ ht₁' hclosed hsol
                hnoQ (by rwa [hclosed, ← h]) hc₁')
              (fun h ↦ not_cross_nonpos_snd_to_pos hr' hk1_pos ⟨ht.1, h⟩ ht₁' hclosed hsol
                hnoQ hle hc₁')
          exact no_closed_in_openSecondQuadrant hr' hk1_pos hab hclosed hinj hsol fun t ht ↦ by
            have hnot := hnoQ t ht; have hpos := hpos_all t ht
            rw [mem_firstQuadrant_iff] at hnot
            exact ⟨by_contra fun hge ↦ hnot ⟨not_lt.mp hge, hpos.le⟩, hpos⟩

/-- **Lemma 3.1(d), periodic trajectory exclusion**: Under arbitrary nonnegative parameters,
`r.field` admits no nonconstant periodic trajectory `γ : ℝ → ℝ × ℝ` with period `T > 0`. -/
theorem no_nonconstant_periodic_trajectory {r : ReactionRates} (hr : r.IsNonneg)
    {γ : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T)
    (hsol : ∀ t : ℝ, HasDerivAt γ (r.field (γ t)) t)
    (hnc : ∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) : False := by
  let P : Set ℝ := {τ : ℝ | 0 < τ ∧ Function.Periodic γ τ}
  have hP_ne : P.Nonempty := ⟨T, hT, hper⟩
  have hP_bdd : BddBelow P := ⟨0, fun _ h ↦ h.1.le⟩
  let τ₀ : ℝ := sInf P
  have hτ₀_pos : 0 < τ₀ := by
    by_contra hle
    have hτ₀_0 : τ₀ = 0 := le_antisymm (not_lt.mp hle) (le_csInf hP_ne fun _ h ↦ h.1.le)
    obtain ⟨t₁, t₂, ht₁₂⟩ := hnc
    have hEq0 : ∀ t : ℝ, γ t = γ 0 := fun t ↦ eq_of_forall_dist_le fun ε hε ↦ by
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp (hsol 0).continuousAt ε hε
      obtain ⟨τ, hτ, hτ_lt⟩ := exists_lt_of_csInf_lt hP_ne (by linarith : τ₀ < δ)
      let rem : ℝ := t - (⌊t / τ⌋ : ℤ) * τ
      have hrem_nn : 0 ≤ rem := sub_nonneg.mpr <| by
        simpa only [← le_div_iff₀ hτ.1] using Int.floor_le (t / τ)
      have hrem_lt : rem < τ := by
        have hfl := Int.lt_floor_add_one (t / τ)
        rw [div_lt_iff₀ hτ.1] at hfl; dsimp only [rem]; linarith
      have hdist : dist rem 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hrem_nn]; exact hrem_lt.trans hτ_lt
      exact (hτ.2.sub_int_mul_eq ⌊t / τ⌋ ▸ hδ_lt hdist).le
    exact ht₁₂ ((hEq0 t₁).trans (hEq0 t₂).symm)
  have hper_τ₀ : Function.Periodic γ τ₀ := fun t ↦ eq_of_forall_dist_le fun ε hε ↦ by
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp (hsol (t + τ₀)).continuousAt ε hε
    obtain ⟨τ, hτ, hτ_lt⟩ := exists_lt_of_csInf_lt hP_ne (by linarith : τ₀ < τ₀ + δ)
    have hdist : dist (t + τ) (t + τ₀) < δ := by
      rw [Real.dist_eq, show (t + τ) - (t + τ₀) = τ - τ₀ by ring,
        abs_of_nonneg (sub_nonneg.mpr (csInf_le hP_bdd hτ))]; linarith
    have hlt := hδ_lt hdist; rw [hτ.2 t, dist_comm] at hlt; exact hlt.le
  have hinj : InjOn γ (Ico 0 τ₀) := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this ht₂ ht₁ heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hx_shift (a₀ : ℝ) :
        ODE.IsGlobalForwardODESol r.field univ (γ a₀) (fun u ↦ γ (a₀ + u)) :=
      ⟨by simp, fun _ _ ↦ mem_univ _, fun u _ ↦
        (((hsol (a₀ + u)).scomp u ((hasDerivAt_id' u).const_add a₀)).congr_deriv
          (one_smul _ _)).hasDerivWithinAt⟩
    have hshift := ODE.eqOn_Ici_of_locallyLipschitzOn r.locallyLipschitzOn_field (hx_shift t₁)
      (show ODE.IsGlobalForwardODESol r.field univ (γ t₁) (fun u ↦ γ (t₂ + u)) by
        rw [heq]; exact hx_shift t₂)
    have hper_diff : Function.Periodic γ (t₂ - t₁) := fun s ↦ by
      let k : ℕ := ⌈max (t₁ - s) 0 / τ₀⌉₊
      have hk : t₁ ≤ s + k * τ₀ := by
        have h1 : (t₁ - s) / τ₀ ≤ k :=
          (div_le_div_of_nonneg_right (le_max_left _ _) hτ₀_pos.le).trans (Nat.le_ceil _)
        linarith [(div_le_iff₀ hτ₀_pos).mp h1]
      have h1 := hshift (sub_nonneg.mpr hk); dsimp only at h1
      rw [show t₁ + (s + k * τ₀ - t₁) = s + k * τ₀ by ring,
        show t₂ + (s + k * τ₀ - t₁) = s + (t₂ - t₁) + k * τ₀ by ring] at h1
      rw [← hper_τ₀.nat_mul k (s + (t₂ - t₁)), ← h1, hper_τ₀.nat_mul k s]
    linarith [csInf_le hP_bdd ⟨sub_pos.mpr hlt, hper_diff⟩, ht₁.1, ht₂.2]
  exact r.no_nonconstant_closed_trajectory_univ hr hτ₀_pos hper_τ₀.eq.symm hinj fun t _ ↦ hsol t

end ReactionRates

end Papers.arxiv_2101_05532
