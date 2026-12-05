module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nail A. Gumerov, Ramani Duraiswami,
   "Analytical computation of boundary integrals for the Helmholtz equation in three
   dimensions", arXiv:2103.17196v1, https://arxiv.org/abs/2103.17196. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2103_17196.ExactPrimitiveDerivatives

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feynman-Parameter Representation and $0 < y'$ Regularity of $H(x, y', z')$

Formalizes the Feynman-parameter integral representation of `exactPrimitiveH` and proves $C^2$/$C^1$
regularity and all partial derivatives on $y' > 0$ (across $z' = 0$) from Nail A. Gumerov and
Ramani Duraiswami, *Analytical computation of boundary integrals for the Helmholtz equation in
three dimensions*, `arXiv:2103.17196v1` (`BEM_Helmholtz_integrals.tex`, lines 239–296).

Main declarations:
* `exactPrimitiveH_eq_feynman_integral`, `exactPrimitiveH_eq_feynman_rescaled`:
  Feynman-parameter representations of `exactPrimitiveH` for $k \ne 0$ and $y' > 0$.
* `contDiffOn_exactPrimitiveH_of_y'_pos`, `hasFDerivAt_exactPrimitiveH_of_y'_pos`,
  `hasDerivAt_exactPrimitiveH_{x,y'}_all`, `hasDerivAt_exactPrimitiveH_z'_of_y'_pos`:
  $C^2$ regularity and first partials (on $\mathbb{R}^3$ for $x, y'$; $y' > 0$ for $z'$).
* `contDiffOn_exactDy'H_of_y'_pos`, `hasFDerivAt_exactDy'H_of_y'_pos`,
  `hasDerivAt_exactDy'H_y'_all`, `hasDerivAt_exactDy'H_{x,z'}_of_y'_pos`:
  $C^1$ regularity & second partials of `exactDy'H`. -/

public section

namespace Papers.arxiv_2103_17196

open Real Filter Topology MeasureTheory

/-! ### Local differentiation and arithmetic helpers -/
private lemma r3D_zero_z (x y' : ℝ) : r3D x y' 0 = rAux x |y'| := by
  rw [r3D_eq_rAux]; simp [Real.sqrt_sq_eq_abs]
private lemma c_t_sq_add_z_sq_ne_zero (t : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    (t : ℂ) ^ 2 + (z' : ℂ) ^ 2 ≠ 0 :=
  mod_cast (show t ^ 2 + z' ^ 2 ≠ 0 by linarith [sq_nonneg t, sq_pos_of_ne_zero hz])
private lemma c_four_pi_ne_zero : (4 * (Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
private noncomputable def dy'H_g2 (k y' z' t : ℝ) : ℂ :=
  (Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3) *
    Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))

private lemma hasDerivAt_intervalIntegral_of_continuousOn (F F' : ℝ → ℝ → ℂ) (x p₀ δ : ℝ)
    (hδ : 0 < δ)
    (hF_c : ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (Metric.closedBall p₀ δ ×ˢ Set.uIcc 0 x))
    (hF'_c : ContinuousOn (fun q : ℝ × ℝ ↦ F' q.1 q.2) (Metric.closedBall p₀ δ ×ˢ Set.uIcc 0 x))
    (hdiff : ∀ p ∈ Metric.ball p₀ δ, ∀ t ∈ Set.uIcc 0 x, HasDerivAt (F · t) (F' p t) p) :
    HasDerivAt (fun p : ℝ ↦ ∫ t in (0 : ℝ)..x, F p t) (∫ t in (0 : ℝ)..x, F' p₀ t) p₀ := by
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall p₀ δ).prod isCompact_uIcc).exists_bound_of_continuousOn hF'_c
  have hb : Metric.ball p₀ δ ∈ 𝓝 p₀ := Metric.ball_mem_nhds p₀ hδ
  have hsl : Continuous (fun t : ℝ ↦ (p₀, t)) := continuous_const.prodMk continuous_id
  have hFm : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (F p) (volume.restrict (Set.uIoc 0 x)) := by
    filter_upwards [hb] with p hp; exact ((hF_c.comp (continuous_const.prodMk
      continuous_id).continuousOn (fun t ht ↦ ⟨Metric.ball_subset_closedBall hp, ht⟩)).mono
      Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hFi : IntervalIntegrable (F p₀) volume 0 x := (hF_c.comp hsl.continuousOn
    (fun t ht ↦ ⟨Metric.mem_closedBall_self hδ.le, ht⟩)).intervalIntegrable
  have hF'm : AEStronglyMeasurable (F' p₀) (volume.restrict (Set.uIoc 0 x)) := ((hF'_c.comp
    hsl.continuousOn (fun t ht ↦ ⟨Metric.mem_closedBall_self hδ.le, ht⟩)).mono
    Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hb hFm hFi hF'm
    (Filter.Eventually.of_forall (fun t ht p hp ↦ hB (p, t)
      ⟨Metric.ball_subset_closedBall hp, Set.uIoc_subset_uIcc ht⟩)) intervalIntegrable_const
    (Filter.Eventually.of_forall (fun t ht p hp ↦ hdiff p hp t (Set.uIoc_subset_uIcc ht)))).2

/-! ### Feynman-parameter integral representation and $0 < y'$ regularity -/
private noncomputable def feynmanHIntegrand (k x y' z' s u : ℝ) : ℂ :=
  let ρ : ℝ := Real.sqrt (y' ^ 2 + u * (x ^ 2 * s ^ 2 + z' ^ 2))
  Complex.exp (Complex.I * (k : ℂ) * (ρ : ℂ)) / (ρ : ℂ)

private lemma contDiffOn_feynmanHIntegrand_on_box (k x₀ y₀' z₀' : ℝ) (hy₀ : 0 < y₀') :
    ∃ V : Set (ℝ × ℝ × ℝ), IsOpen V ∧ (x₀, y₀', z₀') ∈ V ∧ ∃ δ : ℝ, 0 < δ ∧ ContDiffOn ℝ 2
      (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ feynmanHIntegrand k p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (V ×ˢ (Set.Ioo (-δ) (1 + δ) ×ˢ Set.Ioo (-δ) (1 + δ))) := by
  let R : ℝ := (|x₀| + 1) ^ 2 * 4 + (|z₀'| + 1) ^ 2 + 1; have hR_pos : 0 < R := by positivity
  let δ : ℝ := min (1 / 2) (y₀' ^ 2 / (8 * R))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (sq_pos_of_pos hy₀) (by positivity))
  let V : Set (ℝ × ℝ × ℝ) :=
    Set.Ioo (x₀ - 1) (x₀ + 1) ×ˢ (Set.Ioo (y₀' / 2) (y₀' + 1) ×ˢ Set.Ioo (z₀' - 1) (z₀' + 1))
  refine ⟨V, isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo), ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, δ, hδ_pos, ?_⟩
  let W : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ)) := V ×ˢ (Set.Ioo (-δ) (1 + δ) ×ˢ Set.Ioo (-δ) (1 + δ))
  let F₁ := ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)
  let S₁ := ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)
  let S₂ := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  have hrad_poly : ContDiff ℝ 2 (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦
      p.1.2.1 ^ 2 + p.2.2 * (p.1.1 ^ 2 * p.2.1 ^ 2 + p.1.2.2 ^ 2)) :=
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp S₂).comp F₁).contDiff.pow 2).add
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp S₁).contDiff.mul
        (((((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp F₁).contDiff.pow 2).mul
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp S₁).contDiff.pow 2)).add
          ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp S₂).comp F₁).contDiff.pow 2)))
  have hrad_pos :
      ∀ p ∈ W, 0 < p.1.2.1 ^ 2 + p.2.2 * (p.1.1 ^ 2 * p.2.1 ^ 2 + p.1.2.2 ^ 2) := fun p hp ↦ by
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_b : δ ≤ y₀' ^ 2 / (8 * R) := min_le_right _ _
    have hy_gt : y₀' / 2 < p.1.2.1 := hp.1.2.1.1; have hu_gt : -δ < p.2.2 := hp.2.2.1
    have hx2 : p.1.1 ^ 2 ≤ (|x₀| + 1) ^ 2 := by
      rw [← sq_abs p.1.1]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
        ⟨by linarith [hp.1.1.1, neg_abs_le x₀], by linarith [hp.1.1.2, le_abs_self x₀]⟩) 2
    have hs_b : |p.2.1| ≤ 2 := abs_le.mpr
      ⟨by linarith [hp.2.1.1, hδ_half], by linarith [hp.2.1.2, hδ_half]⟩
    have hs2 : p.2.1 ^ 2 ≤ 4 := by rw [← sq_abs p.2.1]; nlinarith [abs_nonneg p.2.1]
    have hz2 : p.1.2.2 ^ 2 ≤ (|z₀'| + 1) ^ 2 := by
      rw [← sq_abs p.1.2.2]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
        ⟨by linarith [hp.1.2.2.1, neg_abs_le z₀'], by linarith [hp.1.2.2.2, le_abs_self z₀']⟩) 2
    have hpoly_le : p.1.1 ^ 2 * p.2.1 ^ 2 + p.1.2.2 ^ 2 ≤ R := by
      have h1 := mul_le_mul hx2 hs2 (sq_nonneg _) (by positivity); dsimp only [R]; linarith
    have hy2_gt : y₀' ^ 2 / 4 < p.1.2.1 ^ 2 := by nlinarith
    have hneg_ge : -δ * R ≤ p.2.2 * (p.1.1 ^ 2 * p.2.1 ^ 2 + p.1.2.2 ^ 2) := by
      rcases le_total 0 p.2.2 with hu0 | hu0
      · exact (by nlinarith : -δ * R ≤ 0).trans (mul_nonneg hu0 (by positivity))
      · exact (mul_le_mul_of_nonneg_right (by linarith) hR_pos.le).trans
          (mul_le_mul_of_nonpos_left hpoly_le hu0)
    have hδR : δ * R ≤ y₀' ^ 2 / 8 :=
      (mul_le_mul_of_nonneg_right hδ_b hR_pos.le).trans_eq (by field_simp)
    linarith [sq_pos_of_pos hy₀]
  have hρC : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦
      (Real.sqrt (p.1.2.1 ^ 2 + p.2.2 * (p.1.1 ^ 2 * p.2.1 ^ 2 + p.1.2.2 ^ 2)) : ℂ)) W :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hrad_poly.contDiffOn.sqrt (fun p hp ↦ (hrad_pos p hp).ne'))
  have hexp : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ Complex.exp (Complex.I * (k : ℂ) *
      (Real.sqrt (p.1.2.1 ^ 2 + p.2.2 * (p.1.1 ^ 2 * p.2.1 ^ 2 + p.1.2.2 ^ 2)) : ℂ))) W :=
    ((AnalyticOnNhd.contDiff (fun _ _ ↦ analyticAt_cexp)
      (n := 2)).restrict_scalars ℝ).comp_contDiffOn (contDiffOn_const.mul hρC)
  have hρC_ne : ∀ p ∈ W,
      (Real.sqrt (p.1.2.1 ^ 2 + p.2.2 * (p.1.1 ^ 2 * p.2.1 ^ 2 + p.1.2.2 ^ 2)) : ℂ) ≠ 0 :=
    fun p hp ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hrad_pos p hp))
  exact hexp.mul (ContDiffOn.inv hρC hρC_ne)

private lemma feynman_inner_u_integral (k y' A : ℝ) (hk : k ≠ 0) (hy : 0 < y') (hA : 0 < A) :
    (∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt (y' ^ 2 + u * A) : ℂ)) /
        (Real.sqrt (y' ^ 2 + u * A) : ℂ)) = (2 / (Complex.I * (k : ℂ) * (A : ℂ))) *
      (Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt (y' ^ 2 + A) : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) := by
  let g : ℝ → ℝ := fun u ↦ Real.sqrt (y' ^ 2 + u * A)
  let G : ℝ → ℂ := fun u ↦
    (2 / (Complex.I * (k : ℂ) * (A : ℂ))) * Complex.exp (Complex.I * (k : ℂ) * (g u : ℂ))
  have hg_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G (Complex.exp (Complex.I * (k : ℂ) * (g u : ℂ)) / (g u : ℂ)) u := fun u hu ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hpos : 0 < y' ^ 2 + u * A := by linarith [sq_pos_of_pos hy, mul_nonneg hu.1 hA.le]
    have hlin : HasDerivAt (fun v : ℝ ↦ y' ^ 2 + v * A) A u := by
      simpa using ((hasDerivAt_id u).mul_const A).const_add (y' ^ 2)
    refine (((hlin.sqrt hpos.ne').ofReal_comp.const_mul (Complex.I * (k : ℂ))).cexp.const_mul
      (2 / (Complex.I * (k : ℂ) * (A : ℂ)))).congr_deriv ?_
    have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk; have hI := Complex.I_ne_zero
    have hA_c : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
    have hg_c : (g u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
    dsimp only [g]; push_cast; field_simp
  have hg_cont : ContinuousOn
      (fun u : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (g u : ℂ)) / (g u : ℂ)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hg_c : ContinuousOn g (Set.Icc 0 1) :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousOn.sqrt
    exact ContinuousOn.div ((Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal)).continuousOn.comp hg_c (fun _ _ ↦ Set.mem_univ _))
      (Complex.continuous_ofReal.continuousOn.comp hg_c (fun _ _ ↦ Set.mem_univ _))
      (fun u hu ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
        (by linarith [sq_pos_of_pos hy, mul_nonneg hu.1 hA.le])))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg_cont.intervalIntegrable]
  dsimp only [G]; rw [show g 1 = Real.sqrt (y' ^ 2 + A) by simp [g],
    show g 0 = y' by simp [g, Real.sqrt_sq hy.le]]; ring

/-- Feynman-parameter integral representation of `exactPrimitiveH` (Eq. `(4)`) for $k \ne 0$,
$y' > 0$, and all $x, z' \in \mathbb{R}$ (including $z' = 0$ and $x = 0$). -/
theorem exactPrimitiveH_eq_feynman_integral (k x y' z' : ℝ) (hk : k ≠ 0) (hy : 0 < y') :
    exactPrimitiveH k x y' z' = (-(z' : ℂ) / (8 * (Real.pi : ℂ))) *
      ∫ t in (0 : ℝ)..x, ∫ u in (0 : ℝ)..1,
        Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt (y' ^ 2 + u * (t ^ 2 + z' ^ 2)) : ℂ)) /
          (Real.sqrt (y' ^ 2 + u * (t ^ 2 + z' ^ 2)) : ℂ) := by
  by_cases hz : z' = 0
  · subst hz; simp
  · rw [exactPrimitiveH_def]
    have hinner : ∀ t : ℝ, (∫ u in (0 : ℝ)..1, Complex.exp
          (Complex.I * (k : ℂ) * (Real.sqrt (y' ^ 2 + u * (t ^ 2 + z' ^ 2)) : ℂ)) /
          (Real.sqrt (y' ^ 2 + u * (t ^ 2 + z' ^ 2)) : ℂ)) =
        (2 / (Complex.I * (k : ℂ))) * ((Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) -
          Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) / ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) :=
      fun t ↦ by
        rw [feynman_inner_u_integral k y' (t ^ 2 + z' ^ 2) hk hy
          (by linarith [sq_nonneg t, sq_pos_of_ne_zero hz]), r3D_def,
          show y' ^ 2 + (t ^ 2 + z' ^ 2) = t ^ 2 + y' ^ 2 + z' ^ 2 by ring]
        have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk; have hI := Complex.I_ne_zero
        have htz := c_t_sq_add_z_sq_ne_zero t hz; push_cast; field_simp
    simp_rw [hinner, intervalIntegral.integral_const_mul]
    have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk; have hI := Complex.I_ne_zero
    have h4pi := c_four_pi_ne_zero; field_simp; ring

/-- Rescaled Feynman-parameter integral representation of `exactPrimitiveH` over
$[0, 1] \times [0, 1]$ for $k \ne 0$, $y' > 0$, and all $x, z' \in \mathbb{R}$. -/
theorem exactPrimitiveH_eq_feynman_rescaled (k x y' z' : ℝ) (hk : k ≠ 0) (hy : 0 < y') :
    exactPrimitiveH k x y' z' = (-((x * z' : ℝ) : ℂ) / (8 * (Real.pi : ℂ))) *
      ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
        Complex.exp (Complex.I * (k : ℂ) *
            (Real.sqrt (y' ^ 2 + u * (x ^ 2 * s ^ 2 + z' ^ 2)) : ℂ)) /
          (Real.sqrt (y' ^ 2 + u * (x ^ 2 * s ^ 2 + z' ^ 2)) : ℂ) := by
  rw [exactPrimitiveH_eq_feynman_integral k x y' z' hk hy]
  by_cases hx : x = 0
  · subst hx; simp
  · let F : ℝ → ℂ := fun t ↦ ∫ u in (0 : ℝ)..1,
      Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt (y' ^ 2 + u * (t ^ 2 + z' ^ 2)) : ℂ)) /
        (Real.sqrt (y' ^ 2 + u * (t ^ 2 + z' ^ 2)) : ℂ)
    have hcomp := intervalIntegral.integral_comp_mul_left F hx (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv] at hcomp
    rw [← (show (x : ℂ) * ∫ s in (0 : ℝ)..1, F (x * s) = ∫ t in (0 : ℝ)..x, F t from by
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx), one_mul]),
      show (fun s : ℝ ↦ F (x * s)) = fun s : ℝ ↦ ∫ u in (0 : ℝ)..1, Complex.exp (Complex.I *
          (k : ℂ) * (Real.sqrt (y' ^ 2 + u * (x ^ 2 * s ^ 2 + z' ^ 2)) : ℂ)) /
        (Real.sqrt (y' ^ 2 + u * (x ^ 2 * s ^ 2 + z' ^ 2)) : ℂ) from funext fun s ↦ by
        dsimp only [F]; congr 1; ext u; rw [mul_pow]]; push_cast; ring

private lemma contDiffOn_feynmanDoubleIntegral_of_y'_pos (k : ℝ) :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
        feynmanHIntegrand k q.1 q.2.1 q.2.2 s u) { q : ℝ × ℝ × ℝ | 0 < q.2.1 } := by
  have hopen : IsOpen { q : ℝ × ℝ × ℝ | 0 < q.2.1 } :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  rw [hopen.contDiffOn_iff]; intro ⟨x₀, y₀', z₀'⟩ hq₀
  obtain ⟨V, hV_open, hV_mem, δ, hδ_pos, hF⟩ :=
    contDiffOn_feynmanHIntegrand_on_box k x₀ y₀' z₀' hq₀
  have hs_sub : Set.uIcc (0 : ℝ) 1 ⊆ Set.Ioo (-δ) (1 + δ) := by
    rw [Set.uIcc_of_le zero_le_one]; exact fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hinner_cd : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
        ∫ u in (0 : ℝ)..1, feynmanHIntegrand k p.1.1 p.1.2.1 p.1.2.2 p.2 u)
      (V ×ˢ Set.Ioo (-δ) (1 + δ)) := by
    refine ContDiffOn.parametric_intervalIntegral (hV_open.prod isOpen_Ioo) ?_
    let L₁ : ((ℝ × ℝ × ℝ) × ℝ) × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ).comp
      (ContinuousLinearMap.fst ℝ ((ℝ × ℝ × ℝ) × ℝ) ℝ)
    let L₂ : ((ℝ × ℝ × ℝ) × ℝ) × ℝ →L[ℝ] ℝ × ℝ := ((ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ℝ).comp
      (ContinuousLinearMap.fst ℝ ((ℝ × ℝ × ℝ) × ℝ) ℝ)).prod
      (ContinuousLinearMap.snd ℝ ((ℝ × ℝ × ℝ) × ℝ) ℝ)
    exact hF.comp (L₁.prod L₂).contDiff.contDiffOn
      (fun ⟨⟨q, s⟩, u⟩ ⟨⟨hq, hs⟩, hu⟩ ↦ ⟨hq, hs, hs_sub hu⟩)
  exact (ContDiffOn.parametric_intervalIntegral hV_open
    (hinner_cd.mono (Set.prod_mono_right hs_sub))).contDiffAt (hV_open.mem_nhds hV_mem)

/-- For $k \ne 0$, $(x, y', z') \mapsto H(x, y', z')$ is $C^2$ on the open half-space
$\{ (x, y', z') \in \mathbb{R}^3 \mid y' > 0 \}$ (including across the plane $z' = 0$). -/
theorem contDiffOn_exactPrimitiveH_of_y'_pos (k : ℝ) (hk : k ≠ 0) :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ exactPrimitiveH k q.1 q.2.1 q.2.2)
      { q : ℝ × ℝ × ℝ | 0 < q.2.1 } := by
  have hx : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (q.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).contDiff
  have hz : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (q.2.2 : ℂ)) := Complex.ofRealCLM.contDiff.comp
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).contDiff
  refine (((hx.mul hz).neg.div_const (8 * (Real.pi : ℂ))).contDiffOn.mul
    (contDiffOn_feynmanDoubleIntegral_of_y'_pos k)).congr fun q hq ↦ ?_
  rw [exactPrimitiveH_eq_feynman_rescaled k q.1 q.2.1 q.2.2 hk hq]
  dsimp only [feynmanHIntegrand]; push_cast; ring

/-- Total Fréchet derivative of `exactPrimitiveH` with respect to $(x, y', z')$ for $k \ne 0$
and $y' > 0$ (covering $z' = 0$). -/
theorem hasFDerivAt_exactPrimitiveH_of_y'_pos (k x y' z' : ℝ) (hk : k ≠ 0) (hy : 0 < y') :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ exactPrimitiveH k q.1 q.2.1 q.2.2)
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ exactPrimitiveH k q.1 q.2.1 q.2.2) (x, y', z'))
      (x, y', z') := by
  have hopen : IsOpen { q : ℝ × ℝ × ℝ | 0 < q.2.1 } :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  exact ((contDiffOn_exactPrimitiveH_of_y'_pos k hk).contDiffAt
    (hopen.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt

/-- Exact $x$-derivative of `exactPrimitiveH` for all $k, x, y', z' \in \mathbb{R}$
(covering $z' = 0$ and $k = 0$). -/
theorem hasDerivAt_exactPrimitiveH_x_all (k x y' z' : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exactPrimitiveH k t y' z') (exactDxH k x y' z') x := by
  by_cases hz : z' = 0
  · subst hz; simp only [exactPrimitiveH_zero_z, exactDxH_zero_z]; exact hasDerivAt_const x 0
  · exact hasDerivAt_exactPrimitiveH_x k x y' z' hz

/-- Exact $y'$-derivative of `exactPrimitiveH` for $k \ne 0$ and all $x, y', z' \in \mathbb{R}$
(covering $z' = 0$). -/
theorem hasDerivAt_exactPrimitiveH_y'_all (k x y' z' : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ exactPrimitiveH k x y z') (exactDy'H k x y' z') y' := by
  by_cases hz : z' = 0
  · subst hz; simp only [exactPrimitiveH_zero_z, exactDy'H_zero_z]; exact hasDerivAt_const y' 0
  · exact hasDerivAt_exactPrimitiveH_y' k x y' z' hk hz

private lemma intervalIntegral_prod_ftc_zero {F H : ℝ → ℝ → ℂ} {a b c d : ℝ} (c₁ : ℂ)
    (hF : ContinuousOn (Function.uncurry F) (Set.uIcc a b ×ˢ Set.uIcc c d))
    (hH : ContinuousOn (Function.uncurry H) (Set.uIcc a b ×ˢ Set.uIcc c d))
    (hftc₁ : ∀ t ∈ Set.uIcc a b, (∫ u in c..d, c₁ * F t u + H t u) = c₁ * F t d)
    (hftc₂ : ∀ u ∈ Set.uIcc c d, (∫ t in a..b, F t u + H t u) = (b : ℂ) * F b u - (a : ℂ) * F a u) :
    c₁ * (∫ t in a..b, F t d) = (∫ u in c..d, (b : ℂ) * F b u - (a : ℂ) * F a u) +
      (c₁ - 1) * (∫ t in a..b, ∫ u in c..d, F t u) := by
  have hFi : Integrable (Function.uncurry F) (volume.restrict (Set.uIoc a b ×ˢ Set.uIoc c d)) :=
    (hF.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hHi : Integrable (Function.uncurry H) (volume.restrict (Set.uIoc a b ×ˢ Set.uIoc c d)) :=
    (hH.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hFp : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.uIoc c d))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hHp : Integrable (Function.uncurry H)
      ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.uIoc c d))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  let μp := (volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.uIoc c d))
  have mk_l : ∀ {G : ℝ → ℝ → ℂ}, Integrable (Function.uncurry G) μp →
      IntervalIntegrable (fun t ↦ ∫ u in c..d, G t u) volume a b := fun hG ↦ by
    rw [intervalIntegrable_iff]; simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    exact hG.integral_prod_left.smul _
  have mk_r : ∀ {G : ℝ → ℝ → ℂ}, Integrable (Function.uncurry G) μp →
      IntervalIntegrable (fun u ↦ ∫ t in a..b, G t u) volume c d := fun hG ↦ by
    rw [intervalIntegrable_iff]; simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    exact hG.integral_prod_right.smul _
  have h1 : c₁ * (∫ t in a..b, F t d) =
      c₁ * (∫ t in a..b, ∫ u in c..d, F t u) + ∫ t in a..b, ∫ u in c..d, H t u := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr (fun t ht ↦ by
      have sF : IntervalIntegrable (F t) volume c d :=
        (hF.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun u hu ↦ ⟨ht, hu⟩)).intervalIntegrable
      have sH : IntervalIntegrable (H t) volume c d :=
        (hH.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun u hu ↦ ⟨ht, hu⟩)).intervalIntegrable
      rw [← hftc₁ t ht, intervalIntegral.integral_add (sF.const_mul c₁) sH,
        intervalIntegral.integral_const_mul]),
      intervalIntegral.integral_add ((mk_l hFp).const_mul c₁) (mk_l hHp),
      intervalIntegral.integral_const_mul]
  have h2 : (∫ u in c..d, (b : ℂ) * F b u - (a : ℂ) * F a u) =
      (∫ u in c..d, ∫ t in a..b, F t u) + ∫ u in c..d, ∫ t in a..b, H t u := by
    rw [intervalIntegral.integral_congr (fun u hu ↦ by
      have sF : IntervalIntegrable (fun t ↦ F t u) volume a b :=
        (hF.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun t ht ↦ ⟨ht, hu⟩)).intervalIntegrable
      have sH : IntervalIntegrable (fun t ↦ H t u) volume a b :=
        (hH.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun t ht ↦ ⟨ht, hu⟩)).intervalIntegrable
      rw [← hftc₂ u hu, intervalIntegral.integral_add sF sH]),
      intervalIntegral.integral_add (mk_r hFp) (mk_r hHp)]
  rw [h1, h2, MeasureTheory.intervalIntegral_intervalIntegral_swap hFi,
    MeasureTheory.intervalIntegral_intervalIntegral_swap hHi]; ring

private noncomputable def feynmanRadialF (k y' t u : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt (y' ^ 2 + u * t ^ 2) : ℂ)) /
    (Real.sqrt (y' ^ 2 + u * t ^ 2) : ℂ)

private noncomputable def feynmanRadialRem (k y' t u : ℝ) : ℂ :=
  (u : ℂ) * ((Complex.I * (k : ℂ) * (t : ℂ) ^ 2 / (Real.sqrt (y' ^ 2 + u * t ^ 2) : ℂ) -
    (t : ℂ) ^ 2 / (Real.sqrt (y' ^ 2 + u * t ^ 2) : ℂ) ^ 2) * feynmanRadialF k y' t u)

private lemma continuousOn_feynman_radial_F (k x y' : ℝ) (hy : 0 < y') :
    ContinuousOn (fun p : ℝ × ℝ ↦ feynmanRadialF k y' p.1 p.2) (Set.uIcc 0 x ×ˢ Set.uIcc 0 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  have hsq : ContinuousOn (fun p : ℝ × ℝ ↦ (Real.sqrt (y' ^ 2 + p.2 * p.1 ^ 2) : ℂ))
      (Set.uIcc 0 x ×ˢ Set.Icc 0 1) := Complex.continuous_ofReal.continuousOn.comp
    (continuous_const.add (continuous_snd.mul (continuous_fst.pow 2))).continuousOn.sqrt
    (fun _ _ ↦ Set.mem_univ _)
  exact (continuousOn_const.fun_mul hsq).cexp.div₀ hsq (fun p hp ↦ Complex.ofReal_ne_zero.mpr
    (Real.sqrt_ne_zero'.mpr (by linarith [sq_pos_of_pos hy, mul_nonneg hp.2.1 (sq_nonneg p.1)])))

private lemma feynman_radial_deriv_u (k y' t u : ℝ) (hpos : 0 < y' ^ 2 + u * t ^ 2) :
    HasDerivAt (fun v : ℝ ↦ (v : ℂ) * feynmanRadialF k y' t v)
      (feynmanRadialF k y' t u + (1 / 2 : ℂ) * feynmanRadialRem k y' t u) u := by
  have hlin : HasDerivAt (fun v : ℝ ↦ y' ^ 2 + v * t ^ 2) (t ^ 2) u := by
    simpa using ((hasDerivAt_id u).mul_const (t ^ 2)).const_add (y' ^ 2)
  have hsqC : HasDerivAt (fun v : ℝ ↦ (Real.sqrt (y' ^ 2 + v * t ^ 2) : ℂ))
      ((t ^ 2 / (2 * Real.sqrt (y' ^ 2 + u * t ^ 2)) : ℝ) : ℂ) u := (hlin.sqrt hpos.ne').ofReal_comp
  have hrC_ne : (Real.sqrt (y' ^ 2 + u * t ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
  have hid : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 u := by simpa using (hasDerivAt_id u).ofReal_comp
  refine (hid.fun_mul (((hsqC.const_mul (Complex.I * (k : ℂ))).cexp).div
    hsqC hrC_ne)).congr_deriv ?_
  change 1 * feynmanRadialF k y' t u + (u : ℂ) * _ = _
  dsimp only [feynmanRadialF, feynmanRadialRem]; push_cast; field_simp

private lemma feynman_radial_deriv_t (k y' u t : ℝ) (hpos : 0 < y' ^ 2 + u * t ^ 2) :
    HasDerivAt (fun v : ℝ ↦ (v : ℂ) * feynmanRadialF k y' v u)
      (feynmanRadialF k y' t u + feynmanRadialRem k y' t u) t := by
  have hlin : HasDerivAt (fun v : ℝ ↦ y' ^ 2 + u * v ^ 2) (u * (2 * t)) t := by
    simpa using (((hasDerivAt_id t).pow 2).const_mul u).const_add (y' ^ 2)
  have hsqC : HasDerivAt (fun v : ℝ ↦ (Real.sqrt (y' ^ 2 + u * v ^ 2) : ℂ))
      ((u * (2 * t) / (2 * Real.sqrt (y' ^ 2 + u * t ^ 2)) : ℝ) : ℂ) t :=
    (hlin.sqrt hpos.ne').ofReal_comp
  have hrC_ne : (Real.sqrt (y' ^ 2 + u * t ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
  have hid : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
  refine (hid.fun_mul (((hsqC.const_mul (Complex.I * (k : ℂ))).cexp).div
    hsqC hrC_ne)).congr_deriv ?_
  change 1 * feynmanRadialF k y' t u + (t : ℂ) * _ = _
  dsimp only [feynmanRadialF, feynmanRadialRem]; push_cast; field_simp

private lemma feynman_radial_ftc_key (k x y' : ℝ) (hy : 0 < y') :
    let F := feynmanRadialF k y'
    (2 : ℂ) * (∫ t in (0 : ℝ)..x, F t 1) =
      (x : ℂ) * (∫ u in (0 : ℝ)..1, F x u) + ∫ t in (0 : ℝ)..x, ∫ u in (0 : ℝ)..1, F t u := by
  intro F; let Hrem := feynmanRadialRem k y'
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.uIcc 0 x ×ˢ Set.uIcc 0 1) :=
    continuousOn_feynman_radial_F k x y' hy
  have hHrem_cont : ContinuousOn (Function.uncurry Hrem) (Set.uIcc 0 x ×ˢ Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; let S := Set.uIcc (0 : ℝ) x ×ˢ Set.Icc (0 : ℝ) 1
    have hsq : ContinuousOn (fun p : ℝ × ℝ ↦ (Real.sqrt (y' ^ 2 + p.2 * p.1 ^ 2) : ℂ)) S :=
      Complex.continuous_ofReal.continuousOn.comp
        (continuous_const.add (continuous_snd.mul (continuous_fst.pow 2))).continuousOn.sqrt
        (fun _ _ ↦ Set.mem_univ _)
    have hne : ∀ p ∈ S, (Real.sqrt (y' ^ 2 + p.2 * p.1 ^ 2) : ℂ) ≠ 0 :=
      fun p hp ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
        (by linarith [sq_pos_of_pos hy, mul_nonneg hp.2.1 (sq_nonneg p.1)]))
    have hF_cc : ContinuousOn (Function.uncurry F) S := by
      simpa [S, Set.uIcc_of_le zero_le_one] using hF_cont
    have htC : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ 2) S :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn.fun_pow 2
    exact (Complex.continuous_ofReal.comp continuous_snd).continuousOn.fun_mul
      ((((continuousOn_const.fun_mul htC).div₀ hsq hne).fun_sub
        (htC.div₀ (hsq.fun_pow 2) (fun p hp ↦ pow_ne_zero 2 (hne p hp)))).fun_mul hF_cc)
  have hftc_u : ∀ t ∈ Set.uIcc 0 x,
      (∫ u in (0 : ℝ)..1, (2 : ℂ) * F t u + Hrem t u) = (2 : ℂ) * F t 1 := fun t ht ↦ by
    have hJu_d : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ ↦ (2 : ℂ) * ((v : ℂ) * F t v))
        ((2 : ℂ) * F t u + Hrem t u) u := fun u hu ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hpos : 0 < y' ^ 2 + u * t ^ 2 := by
        linarith [sq_pos_of_pos hy, mul_nonneg hu.1 (sq_nonneg t)]
      exact ((feynman_radial_deriv_u k y' t u hpos).const_mul (2 : ℂ)).congr_deriv (by ring)
    have hJu_c : ContinuousOn (fun u ↦ (2 : ℂ) * F t u + Hrem t u) (Set.uIcc 0 1) :=
      (continuousOn_const.fun_mul (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun u hu ↦ ⟨ht, hu⟩))).fun_add (hHrem_cont.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun u hu ↦ ⟨ht, hu⟩))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hJu_d hJu_c.intervalIntegrable]; simp
  have hftc_t : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      (∫ t in (0 : ℝ)..x, F t u + Hrem t u) = (x : ℂ) * F x u - (0 : ℂ) * F 0 u := fun u hu ↦ by
    have hu_icc : u ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hu
    have hJt_d : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun v : ℝ ↦ (v : ℂ) * F v u)
        (F t u + Hrem t u) t := fun t _ ↦ feynman_radial_deriv_t k y' u t
      (by linarith [sq_pos_of_pos hy, mul_nonneg hu_icc.1 (sq_nonneg t)])
    have hJt_c : ContinuousOn (fun t ↦ F t u + Hrem t u) (Set.uIcc 0 x) :=
      (hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht ↦ ⟨ht, hu⟩)).fun_add (hHrem_cont.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun t ht ↦ ⟨ht, hu⟩))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hJt_d hJt_c.intervalIntegrable]; simp
  have hid := intervalIntegral_prod_ftc_zero (2 : ℂ) hF_cont hHrem_cont hftc_u hftc_t
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, intervalIntegral.integral_const_mul] at hid
  linear_combination hid

private lemma exactDz'H_eq_feynman_at_zero_z (k x y' : ℝ) (hk : k ≠ 0) (hy : 0 < y') :
    exactDz'H k x y' 0 = (-(x : ℂ) / (8 * (Real.pi : ℂ))) *
      ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
        Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt (y' ^ 2 + u * (x ^ 2 * s ^ 2)) : ℂ)) /
          (Real.sqrt (y' ^ 2 + u * (x ^ 2 * s ^ 2)) : ℂ) := by
  by_cases hx : x = 0
  · subst hx; rw [exactDz'H_zero_z]; simp
  · let F := feynmanRadialF k y'; have hkey := feynman_radial_ftc_key k x y' hy
    have hcomp_st : (x : ℂ) * (∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, F (x * s) u) =
        ∫ t in (0 : ℝ)..x, ∫ u in (0 : ℝ)..1, F t u := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun t ↦ ∫ u in (0 : ℝ)..1, F t u) hx (a := (0 : ℝ)) (b := 1)
      simp only [mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv] at hcomp
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx), one_mul]
    have hF1_t : (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (rAux t |y'| : ℂ)) /
        (rAux t |y'| : ℂ)) = fun t ↦ F t 1 := funext fun t ↦ by
      dsimp only [F, feynmanRadialF]; rw [one_mul, rAux_def, sq_abs, add_comm (y' ^ 2) (t ^ 2)]
    have hAuxT0 : auxT k x y' 0 = (1 / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) *
        ((Complex.exp (Complex.I * (k : ℂ) * (rAux x |y'| : ℂ)) -
          Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) / (x : ℂ) ^ 2) := by
      rw [auxT_def, r3D_zero_z]; simp
    have hAuxT_feyn : auxT k x y' 0 = (1 / (8 * (Real.pi : ℂ))) * ∫ u in (0 : ℝ)..1, F x u := by
      rw [hAuxT0]
      change (1 / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) * ((Complex.exp (Complex.I * (k : ℂ) *
        (rAux x |y'| : ℂ)) - Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) / (x : ℂ) ^ 2) =
        (1 / (8 * (Real.pi : ℂ))) * ∫ u in (0 : ℝ)..1, Complex.exp (Complex.I * (k : ℂ) *
          (Real.sqrt (y' ^ 2 + u * x ^ 2) : ℂ)) / (Real.sqrt (y' ^ 2 + u * x ^ 2) : ℂ)
      rw [feynman_inner_u_integral k y' (x ^ 2) hk hy (sq_pos_of_ne_zero hx),
        rAux_def, sq_abs, add_comm (y' ^ 2) (x ^ 2)]
      have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk; have hI := Complex.I_ne_zero
      have h4pi := c_four_pi_ne_zero; have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      push_cast; field_simp; ring
    have hdouble : (∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
        Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt (y' ^ 2 + u * (x ^ 2 * s ^ 2)) : ℂ)) /
          (Real.sqrt (y' ^ 2 + u * (x ^ 2 * s ^ 2)) : ℂ)) =
        ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, F (x * s) u := by
      congr 1; ext s; congr 1; ext u; dsimp only [F, feynmanRadialF]; rw [mul_pow]
    rw [exactDz'H_zero_z, hF1_t, hAuxT_feyn, hdouble, show (-(x : ℂ) / (8 * (Real.pi : ℂ))) *
          (∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, F (x * s) u) =
        -(1 / (8 * (Real.pi : ℂ))) * ∫ t in (0 : ℝ)..x, ∫ u in (0 : ℝ)..1, F t u from by
      rw [← hcomp_st]; ring]
    have hpi := c_four_pi_ne_zero; linear_combination -(1 / (8 * (Real.pi : ℂ))) * hkey

private lemma continuousAt_feynman_zero_slice (k x y' : ℝ) (hy : 0 < y') :
    ContinuousAt (fun z : ℝ ↦
      ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, feynmanHIntegrand k x y' z s u) 0 := by
  let g : (ℝ × ℝ) → ℝ → ℂ := fun p u ↦ feynmanHIntegrand k x y' p.1 p.2 (max 0 u)
  have hg_pos : ∀ p : (ℝ × ℝ) × ℝ, 0 < y' ^ 2 + max 0 p.2 * (x ^ 2 * p.1.2 ^ 2 + p.1.1 ^ 2) :=
    fun p ↦ add_pos_of_pos_of_nonneg (sq_pos_of_pos hy) (mul_nonneg (le_max_left 0 p.2)
      (add_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg p.1.2)) (sq_nonneg p.1.1)))
  have hg_cont : Continuous (Function.uncurry g) := by
    have hρ : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
        (Real.sqrt (y' ^ 2 + max 0 p.2 * (x ^ 2 * p.1.2 ^ 2 + p.1.1 ^ 2)) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_const.add
        ((continuous_const.max continuous_snd).mul ((continuous_const.mul
          ((continuous_snd.comp continuous_fst).pow 2)).add
          ((continuous_fst.comp continuous_fst).pow 2)))).sqrt)
    exact (continuous_const.fun_mul hρ).cexp.div₀ hρ
      (fun p ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hg_pos p)))
  have h1 : Continuous (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..1, g p u) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := (volume : Measure ℝ)) hg_cont 0 1
  have h2 : Continuous (fun z : ℝ ↦ ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, g (z, s) u) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := (volume : Measure ℝ)) h1 0 1
  have heq : (fun z : ℝ ↦ ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, feynmanHIntegrand k x y' z s u) =
      fun z : ℝ ↦ ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, g (z, s) u := funext fun z ↦
    intervalIntegral.integral_congr fun s _ ↦ intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu; simp [g, max_eq_right hu.1]
  rw [heq]; exact h2.continuousAt

/-- Exact $z'$-derivative of `exactPrimitiveH` for $k \ne 0$ and $y' > 0$ (covering $z' = 0$). -/
theorem hasDerivAt_exactPrimitiveH_z'_of_y'_pos (k x y' z' : ℝ) (hk : k ≠ 0) (hy : 0 < y') :
    HasDerivAt (fun z : ℝ ↦ exactPrimitiveH k x y' z) (exactDz'H k x y' z') z' := by
  by_cases hz : z' = 0
  · subst hz
    let g : ℝ → ℂ := fun z ↦ (-(x : ℂ) / (8 * (Real.pi : ℂ))) *
      ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, feynmanHIntegrand k x y' z s u
    have hg_cont : ContinuousAt g 0 :=
      continuousAt_const.mul (continuousAt_feynman_zero_slice k x y' hy)
    have hg0 : g 0 = exactDz'H k x y' 0 := by
      dsimp only [g, feynmanHIntegrand]
      simp_rw [show ∀ s u : ℝ, y' ^ 2 + u * (x ^ 2 * s ^ 2 + (0 : ℝ) ^ 2) =
        y' ^ 2 + u * (x ^ 2 * s ^ 2) from fun _ _ ↦ by ring]
      exact (exactDz'H_eq_feynman_at_zero_z k x y' hk hy).symm
    have hmul_deriv : HasDerivAt (fun z : ℝ ↦ (z : ℂ) * g z) (g 0) 0 := by
      rw [hasDerivAt_iff_tendsto_slope]; refine (hg_cont.tendsto.mono_left
        nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun z hz0 ↦ ?_)
      have hz_c : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0
      rw [slope_def_module, sub_zero, Complex.ofReal_zero, zero_mul, sub_zero,
        Complex.real_smul, Complex.ofReal_inv]; field_simp
    rw [show (fun z : ℝ ↦ exactPrimitiveH k x y' z) = fun z : ℝ ↦ (z : ℂ) * g z from funext fun z ↦
      by rw [exactPrimitiveH_eq_feynman_rescaled k x y' z hk hy]
         dsimp only [g, feynmanHIntegrand]; push_cast; ring, ← hg0]
    exact hmul_deriv
  · exact hasDerivAt_exactPrimitiveH_z' k x y' z' hk hz

private lemma fderiv_exactPrimitiveH_basis (k x y' z' : ℝ) (hk : k ≠ 0) (hy : 0 < y') :
    let Df := fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ exactPrimitiveH k q.1 q.2.1 q.2.2) (x, y', z')
    Df (1, 0, 0) = exactDxH k x y' z' ∧
      Df (0, 1, 0) = exactDy'H k x y' z' ∧ Df (0, 0, 1) = exactDz'H k x y' z' := by
  intro Df
  have hF : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ exactPrimitiveH k q.1 q.2.1 q.2.2) Df (x, y', z') :=
    hasFDerivAt_exactPrimitiveH_of_y'_pos k x y' z' hk hy
  have h1 : HasDerivAt (fun t : ℝ ↦ (t, y', z')) (1, 0, 0) x :=
    (hasDerivAt_id x).prodMk ((hasDerivAt_const x y').prodMk (hasDerivAt_const x z'))
  have h2 : HasDerivAt (fun y : ℝ ↦ (x, y, z')) (0, 1, 0) y' :=
    (hasDerivAt_const y' x).prodMk ((hasDerivAt_id y').prodMk (hasDerivAt_const y' z'))
  have h3 : HasDerivAt (fun z : ℝ ↦ (x, y', z)) (0, 0, 1) z' :=
    (hasDerivAt_const z' x).prodMk ((hasDerivAt_const z' y').prodMk (hasDerivAt_id z'))
  have hc1 := hF.comp_hasDerivAt x h1
  have hc2 := hF.comp_hasDerivAt y' h2
  have hc3 := hF.comp_hasDerivAt z' h3
  exact ⟨hc1.unique (hasDerivAt_exactPrimitiveH_x_all k x y' z'),
    hc2.unique (hasDerivAt_exactPrimitiveH_y'_all k x y' z' hk),
    hc3.unique (hasDerivAt_exactPrimitiveH_z'_of_y'_pos k x y' z' hk hy)⟩

/-- For $k \ne 0$, $(x, y', z') \mapsto \frac{\partial H}{\partial y'}(x, y', z')$ is $C^1$ on
$\{ (x, y', z') \in \mathbb{R}^3 \mid y' > 0 \}$ (including across the plane $z' = 0$). -/
theorem contDiffOn_exactDy'H_of_y'_pos (k : ℝ) (hk : k ≠ 0) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ exactDy'H k q.1 q.2.1 q.2.2)
      { q : ℝ × ℝ × ℝ | 0 < q.2.1 } := by
  have hopen : IsOpen { q : ℝ × ℝ × ℝ | 0 < q.2.1 } :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  rw [hopen.contDiffOn_iff]; intro ⟨x, y', z'⟩ hq
  have hfderiv_cd : ContDiffAt ℝ 1
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ exactPrimitiveH k p.1 p.2.1 p.2.2)) (x, y', z') :=
    ((contDiffOn_exactPrimitiveH_of_y'_pos k hk).contDiffAt (hopen.mem_nhds hq)).fderiv_right
      (m := 1) (by norm_num)
  refine ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp
    (x, y', z') hfderiv_cd).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hq] with p hp
  exact (fderiv_exactPrimitiveH_basis k p.1 p.2.1 p.2.2 hk hp).2.1.symm

/-- Total Fréchet derivative of `exactDy'H` with respect to $(x, y', z')$ for $k \ne 0$
and $y' > 0$ (covering $z' = 0$). -/
theorem hasFDerivAt_exactDy'H_of_y'_pos (k x y' z' : ℝ) (hk : k ≠ 0) (hy : 0 < y') :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ exactDy'H k q.1 q.2.1 q.2.2)
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ exactDy'H k q.1 q.2.1 q.2.2) (x, y', z')) (x, y', z') := by
  have hopen : IsOpen { q : ℝ × ℝ × ℝ | 0 < q.2.1 } :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  exact ((contDiffOn_exactDy'H_of_y'_pos k hk).contDiffAt
    (hopen.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt

/-- Exact $y'$-derivative of `exactDy'H` for $k \ne 0$ and all $x, y', z' \in \mathbb{R}$
(covering $z' = 0$). -/
theorem hasDerivAt_exactDy'H_y'_all (k x y' z' : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ exactDy'H k x y z') (exactDy'2H k x y' z') y' := by
  by_cases hz : z' = 0
  · subst hz; simp only [exactDy'H_zero_z, exactDy'2H_zero_z]; exact hasDerivAt_const y' 0
  · exact hasDerivAt_exactDy'H_y' k x y' z' hk hz

private lemma exactDy'H_schwarz_eval (k x y' z' : ℝ) (hk : k ≠ 0) (hy : 0 < y')
    (v : ℝ × ℝ × ℝ) (g : ℝ → ℂ) (Dval : ℂ) (hfg : ∀ qy : ℝ, 0 < qy →
      fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ exactPrimitiveH k p.1 p.2.1 p.2.2) (x, qy, z') v = g qy)
    (hg_deriv : HasDerivAt g Dval y') :
    fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ exactDy'H k q.1 q.2.1 q.2.2) (x, y', z') v = Dval := by
  have hopen : IsOpen { q : ℝ × ℝ × ℝ | 0 < q.2.1 } :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  let H : (ℝ × ℝ × ℝ) → ℂ := fun q ↦ exactPrimitiveH k q.1 q.2.1 q.2.2
  have hmem : (x, y', z') ∈ { q : ℝ × ℝ × ℝ | 0 < q.2.1 } := hy
  have hcd : ContDiffAt ℝ 2 H (x, y', z') :=
    (contDiffOn_exactPrimitiveH_of_y'_pos k hk).contDiffAt (hopen.mem_nhds hmem)
  have hf1 := (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h_fderiv_eq : fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ exactDy'H k q.1 q.2.1 q.2.2) (x, y', z') =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ H q (0, 1, 0)) (x, y', z') :=
    Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [hopen.mem_nhds hy] with ⟨qx, qy, qz⟩ hq
      exact (fderiv_exactPrimitiveH_basis k qx qy qz hk hq).2.1.symm)
  have h_clm : fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ H q (0, 1, 0)) (x, y', z') v =
      fderiv ℝ (fderiv ℝ H) (x, y', z') v (0, 1, 0) :=
    DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
      (x, y', z') hf1.hasFDerivAt).fderiv v
  have hv_eq : (fun y : ℝ ↦ fderiv ℝ H (x, y, z') v) =ᶠ[𝓝 y'] g := by
    filter_upwards [Ioi_mem_nhds hy] with y hy_pos; exact hfg y hy_pos
  have hfderiv_y_clm : HasDerivAt (fun y : ℝ ↦ fderiv ℝ H (x, y, z') v)
      (fderiv ℝ (fderiv ℝ H) (x, y', z') (0, 1, 0) v) y' := (ContinuousLinearMap.apply ℝ ℂ
    v).hasFDerivAt.comp_hasDerivAt y' (hf1.hasFDerivAt.comp_hasDerivAt y'
      ((hasDerivAt_const y' x).prodMk ((hasDerivAt_id y').prodMk (hasDerivAt_const y' z'))))
  rw [h_fderiv_eq, h_clm, hcd.isSymmSndFDerivAt (by simp) v (0, 1, 0)]
  exact hfderiv_y_clm.unique (hg_deriv.congr_of_eventuallyEq hv_eq)

/-- Exact $x$-derivative of `exactDy'H` for $k \ne 0$ and $y' > 0$ (covering $z' = 0$). -/
theorem hasDerivAt_exactDy'H_x_of_y'_pos (k x y' z' : ℝ) (hk : k ≠ 0) (hy : 0 < y') :
    HasDerivAt (fun t : ℝ ↦ exactDy'H k t y' z') (exactDxy'H k x y' z') x := by
  have hx_path : HasDerivAt (fun t : ℝ ↦ (t, y', z')) (1, 0, 0) x :=
    (hasDerivAt_id x).prodMk ((hasDerivAt_const x y').prodMk (hasDerivAt_const x z'))
  refine ((hasFDerivAt_exactDy'H_of_y'_pos k x y' z' hk hy).comp_hasDerivAt x
    hx_path).congr_deriv ?_
  have hDx_y_deriv : HasDerivAt (fun y : ℝ ↦ exactDxH k x y z') (exactDxy'H k x y' z') y' := by
    by_cases hz : z' = 0
    · subst hz; simp only [exactDxH_zero_z, exactDxy'H_zero_z]; exact hasDerivAt_const y' 0
    · exact hasDerivAt_exactDxH_y' k x y' z' hk hz
  exact exactDy'H_schwarz_eval k x y' z' hk hy (1, 0, 0) (fun y ↦ exactDxH k x y z')
    (exactDxy'H k x y' z') (fun qy hq ↦ (fderiv_exactPrimitiveH_basis k x qy z' hk hq).1)
    hDx_y_deriv

private lemma hasDerivAt_rAux_abs_y (t y' : ℝ) (hy : 0 < y') :
    HasDerivAt (fun y : ℝ ↦ rAux t |y|) (y' / rAux t |y'|) y' := by
  have heq : (fun y : ℝ ↦ rAux t |y|) =ᶠ[𝓝 y'] fun y : ℝ ↦ r3D t y 0 := by
    filter_upwards [Ioi_mem_nhds hy] with y _; rw [r3D_zero_z]
  have h1 : HasDerivAt (fun y : ℝ ↦ r3D t y 0) (y' / r3D t y' 0) y' := by
    have hne : t ^ 2 + y' ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by linarith [sq_nonneg t, sq_pos_of_pos hy]
    have hsq : HasDerivAt (fun y : ℝ ↦ t ^ 2 + y ^ 2 + (0 : ℝ) ^ 2) (2 * y') y' := by
      simpa using (((hasDerivAt_id y').pow 2).const_add (t ^ 2)).add_const ((0 : ℝ) ^ 2)
    refine (hsq.sqrt hne).congr_deriv ?_; rw [r3D_def]; field_simp
  rw [r3D_zero_z] at h1; exact h1.congr_of_eventuallyEq heq

private lemma hasDerivAt_auxT_zero_z_y' (k x y' : ℝ) (hk : k ≠ 0) (hy : 0 < y') :
    HasDerivAt (fun y : ℝ ↦ auxT k x y 0) (auxP k x y' 0) y' := by
  by_cases hx : x = 0
  · subst hx; simp_rw [show ∀ y : ℝ, auxT k 0 y 0 = 0 from fun y ↦ by rw [auxT_def]; simp,
      show auxP k 0 y' 0 = 0 from by rw [auxP_def]; simp]; exact hasDerivAt_const y' 0
  · have hr_deriv : HasDerivAt (fun y : ℝ ↦ r3D x y 0) (y' / r3D x y' 0) y' := by
      rw [funext (r3D_zero_z x), r3D_zero_z]; exact hasDerivAt_rAux_abs_y x y' hy
    have hcexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)))
        (Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ)) * (Complex.I * (k : ℂ))) y' := by
      have hyc : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 y' := by
        simpa using (hasDerivAt_id y').ofReal_comp
      simpa using (hyc.const_mul (Complex.I * (k : ℂ))).cexp
    have hsub := ((((hr_deriv.ofReal_comp).const_mul (Complex.I * (k : ℂ))).cexp).fun_sub
      hcexp).div_const ((x : ℂ) ^ 2 + ((0 : ℝ) : ℂ) ^ 2)
      |>.const_mul (1 / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ)))
    rw [funext (fun y ↦ auxT_def k x y 0)]; refine hsub.congr_deriv ?_
    have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk; have hI := Complex.I_ne_zero
    have h4pi := c_four_pi_ne_zero; have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have hr_c : (r3D x y' 0 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (r3D_pos_of_y_ne_zero x hy.ne' 0).ne'
    rw [auxP_def]; push_cast; field_simp

private lemma hasDerivAt_exactDz'H_y'_at_zero_z (k x y' : ℝ) (hk : k ≠ 0) (hy : 0 < y') :
    HasDerivAt (fun y : ℝ ↦ exactDz'H k x y 0) (exactDz'y'H k x y' 0) y' := by
  rw [funext (fun y ↦ exactDz'H_def k x y 0)]
  let δ : ℝ := y' / 2; have hδ : 0 < δ := half_pos hy
  let K := Metric.closedBall y' δ ×ˢ Set.uIcc 0 x
  have hy_ball : ∀ y ∈ Metric.closedBall y' δ, 0 < y := fun y hymem ↦ by
    have hdist : |y - y'| ≤ y' / 2 := by simpa [δ, Real.dist_eq] using hymem
    linarith [abs_sub_le_iff.mp hdist]
  let F : ℝ → ℝ → ℂ := fun y t ↦
    Complex.exp (Complex.I * (k : ℂ) * (r3D t y 0 : ℂ)) / (r3D t y 0 : ℂ)
  let F' : ℝ → ℝ → ℂ := fun y t ↦ (y : ℂ) * dy'H_g2 k y 0 t
  have hr_ne_ball : ∀ q ∈ K, (r3D q.2 q.1 0 : ℂ) ≠ 0 :=
    fun q hq ↦ Complex.ofReal_ne_zero.mpr (r3D_pos_of_y_ne_zero q.2 (hy_ball q.1 hq.1).ne' 0).ne'
  have hrC : ContinuousOn (fun q : ℝ × ℝ ↦ (r3D q.2 q.1 0 : ℂ)) K := (Complex.continuous_ofReal.comp
    (by simp_rw [r3D_def]; fun_prop : Continuous (fun p : ℝ × ℝ ↦ r3D p.2 p.1 0))).continuousOn
  have hF_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2) K :=
    (continuousOn_const.mul hrC).cexp.div hrC hr_ne_ball
  have hF'_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F' q.1 q.2) K :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
      (((continuousOn_const.div (hrC.pow 2) (fun q hq ↦ pow_ne_zero 2 (hr_ne_ball q hq))).sub
        (continuousOn_const.div (hrC.pow 3)
          (fun q hq ↦ pow_ne_zero 3 (hr_ne_ball q hq)))).mul (continuousOn_const.mul hrC).cexp)
  have hdiff : ∀ y ∈ Metric.ball y' δ, ∀ t ∈ Set.uIcc 0 x, HasDerivAt (F · t) (F' y t) y := by
    intro y hymem t _; have hy_pos : 0 < y := hy_ball y (Metric.ball_subset_closedBall hymem)
    have hr_deriv : HasDerivAt (fun u : ℝ ↦ r3D t u 0) (y / r3D t y 0) y := by
      rw [funext (r3D_zero_z t), r3D_zero_z]; exact hasDerivAt_rAux_abs_y t y hy_pos
    have hr_ne : (r3D t y 0 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (r3D_pos_of_y_ne_zero t hy_pos.ne' 0).ne'
    refine (((hr_deriv.ofReal_comp.const_mul (Complex.I * (k : ℂ))).cexp).div
      hr_deriv.ofReal_comp hr_ne).congr_deriv ?_
    simp only [F', dy'H_g2]; push_cast; field_simp
  have hI_deriv := hasDerivAt_intervalIntegral_of_continuousOn F F' x y' δ hδ hF_cont hF'_cont hdiff
  refine (((hasDerivAt_auxT_zero_z_y' k x y' hk hy).const_mul (x : ℂ)).sub
    (hI_deriv.const_mul (1 / (4 * (Real.pi : ℂ))))).congr_deriv ?_
  rw [exactDz'y'H_def]; simp only [F', dy'H_g2]; rw [intervalIntegral.integral_const_mul]
  simp_rw [mul_assoc]; ring

/-- Exact $z'$-derivative of `exactDy'H` for $k \ne 0$ and $y' > 0$ (covering $z' = 0$). -/
theorem hasDerivAt_exactDy'H_z'_of_y'_pos (k x y' z' : ℝ) (hk : k ≠ 0) (hy : 0 < y') :
    HasDerivAt (fun z : ℝ ↦ exactDy'H k x y' z) (exactDz'y'H k x y' z') z' := by
  have hz_path : HasDerivAt (fun z : ℝ ↦ (x, y', z)) (0, 0, 1) z' :=
    (hasDerivAt_const z' x).prodMk ((hasDerivAt_const z' y').prodMk (hasDerivAt_id z'))
  refine ((hasFDerivAt_exactDy'H_of_y'_pos k x y' z' hk hy).comp_hasDerivAt z'
    hz_path).congr_deriv ?_
  have hDz_y_deriv : HasDerivAt (fun y : ℝ ↦ exactDz'H k x y z') (exactDz'y'H k x y' z') y' := by
    by_cases hz : z' = 0
    · subst hz; exact hasDerivAt_exactDz'H_y'_at_zero_z k x y' hk hy
    · exact hasDerivAt_exactDz'H_y' k x y' z' hk hz
  exact exactDy'H_schwarz_eval k x y' z' hk hy (0, 0, 1) (fun y ↦ exactDz'H k x y z')
    (exactDz'y'H k x y' z') (fun qy hq ↦ (fderiv_exactPrimitiveH_basis k x qy z' hk hq).2.2)
    hDz_y_deriv

end Papers.arxiv_2103_17196
