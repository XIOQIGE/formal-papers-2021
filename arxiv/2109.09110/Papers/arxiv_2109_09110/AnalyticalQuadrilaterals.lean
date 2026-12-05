module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Moczurad, Piotr Zgliczyński,
   "Central configurations on the plane with $N$ heavy and $k$ light bodies", arXiv:2109.09110
   (v1), https://arxiv.org/abs/2109.09110, DOI: https://doi.org/10.1016/j.cnsns.2022.106533.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2109_09110.AnisotropicCC

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytical Non-Collinear Four-Body Quadrilaterals in Anisotropic Space

Existence, uniqueness, and geometric characterization of two doubly-symmetric classes of
non-collinear equal-mass four-body ($k = 4$) central configurations in anisotropic space under
standard Lean axioms: the axis-vertex rhombus and axis-aligned rectangle, formalizing Section 6.4
and Appendices A.6–A.7 of Moczurad and Zgliczyński (`arXiv:2109.09110v1`).

## Main declarations

- `rhombusConfig`, `isAnisotropicCC_rhombusConfig_iff`, `rhombus_param_gt_nine_div_four`,
  `rhombusRatioFn`, `strictMonoOn_rhombusRatioFn`, `existsUnique_rhombusRatio`, `rhombusSideFn`,
  `strictAntiOn_rhombusSideFn`, `existsUnique_rhombusSide`,
  `existsUnique_rhombusSide_of_gt_asymptote`, `isAnisotropicCC_rhombusConfig_geom`,
  `existsUnique_rhombus_isAnisotropicCC`, `exists_rhombus_isAnisotropicCC`,
  `rhombus_isotropic_eq_square`: equal-mass symmetrical rhombus central configurations.
- `rectangleConfig`, `isAnisotropicCC_rectangleConfig_iff`, `rectangle_param_gt_half`,
  `counterexample_rectangle_nine_div_four_bound`, `rectangleAngleFn`,
  `strictMonoOn_rectangleAngleFn`, `existsUnique_rectangleAngle`, `rectangleRadiusFn`,
  `strictAntiOn_rectangleRadiusFn`, `existsUnique_rectangleRadius`,
  `existsUnique_rectangleRadius_of_gt_asymptote`, `isAnisotropicCC_rectangleConfig_geom`,
  `existsUnique_rectangle_isAnisotropicCC`, `exists_rectangle_isAnisotropicCC`,
  `rectangle_isotropic_eq_square`: equal-mass symmetrical rectangle central configurations.

## Source correspondence

- ``, ``, ``, ``,
  ``, ``, ``, ``, ``,
  ``, ``, `` (Section 6.4.1, Appendix
  A.6): `rhombusConfig`–`rhombus_isotropic_eq_square`.
- ``, ``, ``, ``,
  ``, ``, `` (Section 6.4.2, Appendix
  A.7): `rectangleConfig`–`rectangle_isotropic_eq_square`.

## Formalization Notes

- Appendix A.7 (``, lines 2624–2627 of `arXiv:2109.09110v1`): the display
  writes $\frac{\mu}{4}\left(\frac{1}{r^3} + \frac{1}{x^3}\right) > \frac{9\mu}{4r^3}$ and
  $\frac{\mu}{4}\left(\frac{1}{r^3} + \frac{1}{y^3}\right) > \frac{9\mu}{4r^3}$ (carried over from
  Appendix A.6, lines 2512–2516). At the unit-total-mass square $x = y = 1$, $r = \sqrt{2}$,
  $\mu_i = 1/4$, both $a$ and $b$ satisfy $a = b < \frac{9\mu}{4r^3}$
  (`counterexample_rectangle_nine_div_four_bound`). Using $0 < x < r$ and $0 < y < r$ gives the
  sharp bounds $a > \frac{\mu}{2r^3}$ and $b > \frac{\mu}{2r^3}$ (`rectangle_param_gt_half`), which
  yield $r > (\mu / (2 \min\{a, b\}))^{1/3}$ in ``
  (`isAnisotropicCC_rectangleConfig_geom`, `exists_rectangle_isAnisotropicCC`). On line 2643 of
  `arXiv:2109.09110v1`, the common asymptote domain where both denominators of $g_2(r)$ are
  positive is $r > (\mu / (4 \min\{a, b\}))^{1/3}$ (`existsUnique_rectangleRadius_of_gt_asymptote`).
-/

public section
namespace Papers.arxiv_2109_09110
open Dynamics

/-! ### Shared finite-index, real-power, and radial-function helpers -/

section RadialHelpers

private lemma forall_fin4 {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i; exacts [h0, h1, h2, h3]⟩
private lemma symm_norm_eq {E : Type*} [SeminormedAddCommGroup E] {u v : E} {d : ℝ}
    (h : ‖u - v‖ = d) : ‖v - u‖ = d := by rw [norm_sub_rev]; exact h
private lemma image_range_of_comp_perm {α : Type*} (f : α → α) (g : Fin 4 → α)
    (σ : Equiv.Perm (Fin 4)) (h : (fun i ↦ f (g i)) = g ∘ σ) : f '' Set.range g = Set.range g := by
  rw [← Set.range_comp]; change Set.range (fun i ↦ f (g i)) = _
  rw [h, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
private lemma not_collinear_of_wedge (g : Fin 4 → EuclideanSpace ℝ (Fin 2)) (i j k : Fin 4)
    (h : planarWedge (g j - g i) (g k - g i) ≠ 0) : ¬ Collinear ℝ (Set.range g) := by
  rw [collinear_iff_of_mem (Set.mem_range_self i)]; rintro ⟨d, hd⟩
  obtain ⟨t₁, ht₁⟩ := hd (g j) (Set.mem_range_self j)
  obtain ⟨t₂, ht₂⟩ := hd (g k) (Set.mem_range_self k); rw [ht₁, ht₂] at h; simp at h
private lemma sum_erase_fin4_coord (p : Fin 4 → EuclideanSpace ℝ (Fin 2)) (μ : ℝ) (i : Fin 4)
    (c : Fin 2) : (∑ j ∈ Finset.univ.erase i, μ * (p i c - p j c) / ‖p i - p j‖ ^ 3) =
      ∑ j : Fin 4, μ * (p i c - p j c) / ‖p i - p j‖ ^ 3 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), show μ * (p i c - p i c) / _ = 0 by simp,
    zero_add]
private lemma coord_cube_lt_sqrt_cube {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u ^ 3 < Real.sqrt (u ^ 2 + v ^ 2) ^ 3 ∧ v ^ 3 < Real.sqrt (u ^ 2 + v ^ 2) ^ 3 :=
  ⟨pow_lt_pow_left₀ (by
      nth_rw 1 [← Real.sqrt_sq hu.le]; exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith))
      hu.le (by decide),
   pow_lt_pow_left₀ (by
      nth_rw 1 [← Real.sqrt_sq hv.le]; exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith))
      hv.le (by decide)⟩
private lemma rpow_two_thirds_eq_sq_one_third {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((2 : ℝ) / 3) = (x ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
private lemma cube_rpow_one_third {x : ℝ} (hx : 0 ≤ x) : (x ^ 3) ^ ((1 : ℝ) / 3) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
private lemma cube_rpow_two_thirds {x : ℝ} (hx : 0 ≤ x) : (x ^ 3) ^ ((2 : ℝ) / 3) = x ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
private noncomputable def radialSumFn (α β C r : ℝ) : ℝ :=
  (C / (α * r ^ 3 - C)) ^ ((2 : ℝ) / 3) + (C / (β * r ^ 3 - C)) ^ ((2 : ℝ) / 3)
private lemma denom_pos_of_gt_asymptote {α β C r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C)
    (hr : (C / min α β) ^ ((1 : ℝ) / 3) < r) :
    0 < r ∧ 0 < α * r ^ 3 - C ∧ 0 < β * r ^ 3 - C := by
  have hmin : 0 < min α β := lt_min hα hβ; have hbase : 0 < C / min α β := div_pos hC hmin
  have hr0 : 0 < (C / min α β) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hbase _
  have hr_pos : 0 < r := lt_trans hr0 hr; have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr_pos.le 3
  have hcube : C / min α β < r ^ 3 := by
    rw [← rpow_one_third_cube hbase.le]; exact pow_lt_pow_left₀ hr hr0.le (by decide)
  have hmin_mul : C < min α β * r ^ 3 := by rwa [div_lt_iff₀ hmin, mul_comm] at hcube
  exact ⟨hr_pos, by linarith [mul_le_mul_of_nonneg_right (min_le_left α β) hr3],
    by linarith [mul_le_mul_of_nonneg_right (min_le_right α β) hr3]⟩
private lemma strictAntiOn_radialSumFn {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C) :
    StrictAntiOn (radialSumFn α β C) (Set.Ioi ((C / min α β) ^ ((1 : ℝ) / 3))) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  obtain ⟨hr₁_pos, hdα₁, hdβ₁⟩ := denom_pos_of_gt_asymptote hα hβ hC hr₁
  obtain ⟨_, hdα₂, hdβ₂⟩ := denom_pos_of_gt_asymptote hα hβ hC hr₂
  have hr3 : r₁ ^ 3 < r₂ ^ 3 := pow_lt_pow_left₀ hlt hr₁_pos.le (by decide)
  exact add_lt_add (Real.rpow_lt_rpow (div_pos hC hdα₂).le
      (div_lt_div_of_pos_left hC hdα₁ (by nlinarith)) (by norm_num))
    (Real.rpow_lt_rpow (div_pos hC hdβ₂).le
      (div_lt_div_of_pos_left hC hdβ₁ (by nlinarith)) (by norm_num))
private lemma continuousOn_radialSumFn {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C) :
    ContinuousOn (radialSumFn α β C) (Set.Ioi ((C / min α β) ^ ((1 : ℝ) / 3))) := by
  have hden : ∀ γ : ℝ, ContinuousOn (fun r : ℝ ↦ γ * r ^ 3 - C)
      (Set.Ioi ((C / min α β) ^ ((1 : ℝ) / 3))) := fun _ ↦
    ((continuous_const.mul (continuous_pow 3)).sub continuous_const).continuousOn
  refine ((continuousOn_const.div (hden α) fun _ hr ↦
      (denom_pos_of_gt_asymptote hα hβ hC hr).2.1.ne').rpow_const ?_).add
    ((continuousOn_const.div (hden β) fun _ hr ↦
      (denom_pos_of_gt_asymptote hα hβ hC hr).2.2.ne').rpow_const ?_) <;>
    exact fun _ _ ↦ Or.inr (by norm_num)
private lemma tendsto_radialSumFn_atTop {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (C : ℝ) :
    Filter.Tendsto (radialSumFn α β C) Filter.atTop (nhds 0) := by
  have hterm : ∀ {γ : ℝ}, 0 < γ → Filter.Tendsto (fun r : ℝ ↦ (C / (γ * r ^ 3 - C)) ^ ((2 : ℝ) / 3))
      Filter.atTop (nhds 0) := fun {γ} hγ ↦ by
    have hsub : Filter.Tendsto (fun r : ℝ ↦ γ * r ^ 3 - C) Filter.atTop Filter.atTop := by
      simpa only [sub_eq_add_neg] using Filter.Tendsto.atTop_add
        (Filter.Tendsto.const_mul_atTop hγ (Filter.tendsto_pow_atTop (by decide : 3 ≠ 0)))
        (tendsto_const_nhds (x := -C))
    have hcomp := (Real.continuousAt_rpow_const 0 (2 / 3) (Or.inr (by norm_num))).tendsto.comp
      ((tendsto_const_nhds (x := C)).div_atTop hsub)
    rwa [Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0)] at hcomp
  have hsum := (hterm hα).add (hterm hβ); rwa [add_zero] at hsum
private lemma r0_gt_asymptote {α β C s r₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C) (hs : 0 < s)
    (hr₀ : r₀ = (C * (1 + s⁻¹ ^ 3) / min α β) ^ ((1 : ℝ) / 3)) :
    (C / min α β) ^ ((1 : ℝ) / 3) < r₀ := by
  have hmin : 0 < min α β := lt_min hα hβ; have hs3 : 0 < C * s⁻¹ ^ 3 := by positivity
  rw [hr₀]; exact Real.rpow_lt_rpow (by positivity) ((div_lt_div_iff₀ hmin hmin).mpr (by nlinarith))
    (by norm_num)
private lemma sq_lt_radialSumFn_at_lb {α β C s r₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C)
    (hs : 0 < s) (hr₀ : r₀ = (C * (1 + s⁻¹ ^ 3) / min α β) ^ ((1 : ℝ) / 3)) :
    s ^ 2 < radialSumFn α β C r₀ := by
  have hle_case : ∀ {u v : ℝ}, 0 < u → u ≤ v →
      s ^ 2 < radialSumFn u v C ((C * (1 + s⁻¹ ^ 3) / u) ^ ((1 : ℝ) / 3)) := fun {u v} hu huv ↦ by
    rw [radialSumFn, rpow_one_third_cube (by positivity)]
    have hsub₁ : u * (C * (1 + s⁻¹ ^ 3) / u) - C = C * s⁻¹ ^ 3 := by field_simp [hu.ne']; ring
    have hsub₂ : 0 < v * (C * (1 + s⁻¹ ^ 3) / u) - C := by
      linarith [mul_le_mul_of_nonneg_right huv (by positivity : 0 ≤ C * (1 + s⁻¹ ^ 3) / u),
        show 0 < C * s⁻¹ ^ 3 by positivity]
    rw [hsub₁, show C / (C * s⁻¹ ^ 3) = s ^ 3 by field_simp [hC.ne', hs.ne'],
      cube_rpow_two_thirds hs.le]
    linarith [Real.rpow_pos_of_pos (div_pos hC hsub₂) ((2 : ℝ) / 3)]
  rw [hr₀]; rcases le_total α β with hle | hle
  · rw [min_eq_left hle]; exact hle_case hα hle
  · rw [min_eq_right hle, radialSumFn, add_comm]; exact hle_case hβ hle
private lemma existsUnique_radialSumFn_eq_sq {α β C s r₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hC : 0 < C) (hs : 0 < s) (hr₀_eq : r₀ = (C * (1 + s⁻¹ ^ 3) / min α β) ^ ((1 : ℝ) / 3)) :
    ∃! r : ℝ, r₀ < r ∧ radialSumFn α β C r = s ^ 2 := by
  have hr_asym_lt : (C / min α β) ^ ((1 : ℝ) / 3) < r₀ := r0_gt_asymptote hα hβ hC hs hr₀_eq
  have hr₀_gt : s ^ 2 < radialSumFn α β C r₀ := sq_lt_radialSumFn_at_lb hα hβ hC hs hr₀_eq
  obtain ⟨r₁, hr₁_lt, hr₀_lt_r₁⟩ := (((tendsto_radialSumFn_atTop hα hβ C).eventually
    (gt_mem_nhds (sq_pos_of_pos hs))).and (Filter.eventually_gt_atTop r₀)).exists
  obtain ⟨r, hr_Icc, hr_val⟩ := intermediate_value_Icc' hr₀_lt_r₁.le
    ((continuousOn_radialSumFn hα hβ hC).mono fun _ hx ↦ lt_of_lt_of_le hr_asym_lt hx.1)
    ⟨hr₁_lt.le, hr₀_gt.le⟩
  have hr_gt : r₀ < r := (eq_or_lt_of_le hr_Icc.1).resolve_left (by rintro rfl; linarith)
  exact ⟨r, ⟨hr_gt, hr_val⟩, fun r' ⟨hr'_gt, hr'_val⟩ ↦ (strictAntiOn_radialSumFn hα hβ hC).injOn
    (lt_trans hr_asym_lt hr'_gt) (lt_trans hr_asym_lt hr_gt) (hr'_val.trans hr_val.symm)⟩
private lemma radial_xy_forward {α β C s x y r₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C)
    (hs : 0 < s) (hx : 0 < x) (hy : 0 < y)
    (hr₀_eq : r₀ = (C * (1 + s⁻¹ ^ 3) / min α β) ^ ((1 : ℝ) / 3))
    (hα_eq : α = C * (1 / Real.sqrt (x ^ 2 + y ^ 2) ^ 3 + 1 / (s * x) ^ 3))
    (hβ_eq : β = C * (1 / Real.sqrt (x ^ 2 + y ^ 2) ^ 3 + 1 / (s * y) ^ 3)) :
    let r := Real.sqrt (x ^ 2 + y ^ 2); r₀ < r ∧ radialSumFn α β C r = s ^ 2 ∧
    x = (r / s) * (C / (α * r ^ 3 - C)) ^ ((1 : ℝ) / 3) ∧
    y = (r / s) * (C / (β * r ^ 3 - C)) ^ ((1 : ℝ) / 3) := by
  set r := Real.sqrt (x ^ 2 + y ^ 2); have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hcoord : ∀ {γ z : ℝ}, 0 < z → γ = C * (1 / r ^ 3 + 1 / (s * z) ^ 3) →
      0 < γ * r ^ 3 - C ∧ (C / (γ * r ^ 3 - C)) ^ ((1 : ℝ) / 3) = s * z / r := fun {γ z} hz hγ ↦ by
    have hd : γ * r ^ 3 - C = C * r ^ 3 / (s * z) ^ 3 := by
      rw [hγ]; field_simp [hr.ne', hs.ne', hz.ne']; ring
    have hc : (s * z / r) ^ 3 = C / (γ * r ^ 3 - C) := by
      rw [hd]; field_simp [hr.ne', hs.ne', hz.ne', hC.ne']
    exact ⟨by rw [hd]; positivity, by rw [← hc, cube_rpow_one_third (by positivity)]⟩
  obtain ⟨hdα, hu_eq⟩ := hcoord hx hα_eq; obtain ⟨hdβ, hv_eq⟩ := hcoord hy hβ_eq
  have hrad : radialSumFn α β C r = s ^ 2 := by
    rw [radialSumFn, rpow_two_thirds_eq_sq_one_third (by positivity),
      rpow_two_thirds_eq_sq_one_third (by positivity), hu_eq, hv_eq,
      show (s * x / r) ^ 2 + (s * y / r) ^ 2 = s ^ 2 * (x ^ 2 + y ^ 2) / r ^ 2 by ring,
      ← Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2),
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hr.ne')]
  have hr_asym : (C / min α β) ^ ((1 : ℝ) / 3) < r := by
    have hmin_r3 : C < min α β * r ^ 3 := by
      rcases min_cases α β with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
    rw [← cube_rpow_one_third hr.le]
    exact Real.rpow_lt_rpow (by positivity) ((div_lt_iff₀ (lt_min hα hβ)).mpr (by linarith))
      (by norm_num)
  have hr_lb : r₀ < r := by
    by_contra! hle
    linarith [(strictAntiOn_radialSumFn hα hβ hC).antitoneOn hr_asym
      (r0_gt_asymptote hα hβ hC hs hr₀_eq) hle, sq_lt_radialSumFn_at_lb hα hβ hC hs hr₀_eq]
  exact ⟨hr_lb, hrad, by rw [hu_eq]; field_simp [hr.ne', hs.ne'],
    by rw [hv_eq]; field_simp [hr.ne', hs.ne']⟩
private lemma radial_xy_existsUnique {α β C s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C)
    (hs : 0 < s) : ∃! xy : ℝ × ℝ, 0 < xy.1 ∧ 0 < xy.2 ∧
      α = C * (1 / Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2) ^ 3 + 1 / (s * xy.1) ^ 3) ∧
      β = C * (1 / Real.sqrt (xy.1 ^ 2 + xy.2 ^ 2) ^ 3 + 1 / (s * xy.2) ^ 3) := by
  obtain ⟨r, ⟨hr_gt, hr_eq⟩, hr_uniq⟩ := existsUnique_radialSumFn_eq_sq hα hβ hC hs rfl
  obtain ⟨hr_pos, hdα, hdβ⟩ :=
    denom_pos_of_gt_asymptote hα hβ hC (lt_trans (r0_gt_asymptote hα hβ hC hs rfl) hr_gt)
  let u := (C / (α * r ^ 3 - C)) ^ ((1 : ℝ) / 3); let v := (C / (β * r ^ 3 - C)) ^ ((1 : ℝ) / 3)
  let x := (r / s) * u; let y := (r / s) * v
  have huv_sq : u ^ 2 + v ^ 2 = s ^ 2 := by
    rwa [← rpow_two_thirds_eq_sq_one_third (by positivity),
      ← rpow_two_thirds_eq_sq_one_third (by positivity), ← radialSumFn]
  have hr_sqrt : Real.sqrt (x ^ 2 + y ^ 2) = r := by
    rw [show x ^ 2 + y ^ 2 = r ^ 2 by
      calc x ^ 2 + y ^ 2 = (r / s) ^ 2 * (u ^ 2 + v ^ 2) := by dsimp only [x, y]; ring
        _ = r ^ 2 := by rw [huv_sq]; field_simp [hs.ne'], Real.sqrt_sq hr_pos.le]
  have hsol : ∀ {γ w : ℝ}, 0 < γ * r ^ 3 - C →
      w = (r / s) * (C / (γ * r ^ 3 - C)) ^ ((1 : ℝ) / 3) →
      γ = C * (1 / r ^ 3 + 1 / (s * w) ^ 3) := fun {γ w} hd hw ↦ by
    have hsw : (s * w) ^ 3 = r ^ 3 * (C / (γ * r ^ 3 - C)) := by
      rw [hw, show (s * ((r / s) * (C / (γ * r ^ 3 - C)) ^ ((1 : ℝ) / 3))) ^ 3 =
        r ^ 3 * ((C / (γ * r ^ 3 - C)) ^ ((1 : ℝ) / 3)) ^ 3 by field_simp [hs.ne'],
        rpow_one_third_cube (by positivity)]
    rw [hsw]; field_simp [hr_pos.ne', hd.ne', hC.ne']; ring
  refine ⟨(x, y), ⟨mul_pos (div_pos hr_pos hs) (Real.rpow_pos_of_pos (div_pos hC hdα) _),
      mul_pos (div_pos hr_pos hs) (Real.rpow_pos_of_pos (div_pos hC hdβ) _),
      by dsimp only; rw [hr_sqrt]; exact hsol hdα rfl,
      by dsimp only; rw [hr_sqrt]; exact hsol hdβ rfl⟩,
    fun ⟨x', y'⟩ ⟨hx', hy', hα', hβ'⟩ ↦ ?_⟩
  dsimp only at hx' hy' hα' hβ'
  obtain ⟨hr'_lb, hr'_eq, hx'_eq, hy'_eq⟩ := radial_xy_forward hα hβ hC hs hx' hy' rfl hα' hβ'
  have hr'_r : Real.sqrt (x' ^ 2 + y' ^ 2) = r := hr_uniq _ ⟨hr'_lb, hr'_eq⟩
  rw [hr'_r] at hx'_eq hy'_eq; exact Prod.ext hx'_eq hy'_eq
end RadialHelpers

/-! ### Equal-mass $k = 4$ symmetrical rhombus -/

section Rhombus

/-- Doubly-symmetric four-body rhombus configuration $((x, 0), (0, y), (-x, 0), (0, -y))$. -/
noncomputable def rhombusConfig (x y : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![planarVec x 0, planarVec 0 y, planarVec (-x) 0, planarVec 0 (-y)]
lemma rhombusConfig_def (x y : ℝ) :
    rhombusConfig x y = ![planarVec x 0, planarVec 0 y, planarVec (-x) 0, planarVec 0 (-y)] := by
  rfl
@[simp, grind =] lemma rhombusConfig_zero (x y : ℝ) : rhombusConfig x y 0 = planarVec x 0 := by rfl
@[simp, grind =] lemma rhombusConfig_one (x y : ℝ) : rhombusConfig x y 1 = planarVec 0 y := by rfl
@[simp, grind =] lemma rhombusConfig_two (x y : ℝ) : rhombusConfig x y 2 = planarVec (-x) 0 := by
  rfl
@[simp, grind =] lemma rhombusConfig_three (x y : ℝ) : rhombusConfig x y 3 = planarVec 0 (-y) := by
  rfl

/-- Horizontal reflection swaps $0 \leftrightarrow 2$ and fixes $1, 3$ of `rhombusConfig`. -/
theorem planarReflectX_rhombusConfig (x y : ℝ) :
    (fun i ↦ planarReflectX (rhombusConfig x y i)) = rhombusConfig x y ∘ Equiv.swap 0 2 := by
  ext i c; fin_cases i <;> fin_cases c <;> simp [Equiv.swap_apply_of_ne_of_ne]
/-- Vertical reflection swaps $1 \leftrightarrow 3$ and fixes $0, 2$ of `rhombusConfig`. -/
theorem planarReflectY_rhombusConfig (x y : ℝ) :
    (fun i ↦ planarReflectY (rhombusConfig x y i)) = rhombusConfig x y ∘ Equiv.swap 1 3 := by
  ext i c; fin_cases i <;> fin_cases c <;> simp [Equiv.swap_apply_of_ne_of_ne]
/-- For $x > 0$ and $y > 0$, `rhombusConfig x y` is collision-free. -/
theorem isCollisionFree_rhombusConfig {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IsCollisionFree (rhombusConfig x y) := by
  rw [isCollisionFree_iff]; intro i j hij heq
  have h0 := congr_arg (· 0) heq; have h1 := congr_arg (· 1) heq
  fin_cases i <;> fin_cases j <;> simp at hij h0 h1 <;> linarith
/-- For $x > 0$ and $y > 0$, the four vertices of `rhombusConfig x y` are not collinear. -/
theorem not_collinear_rhombusConfig {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ¬ Collinear ℝ (Set.range (rhombusConfig x y)) :=
  not_collinear_of_wedge (rhombusConfig x y) 0 1 2 (ne_of_gt (by simp; nlinarith))
/-- All four sides of `rhombusConfig x y` have length $\sqrt{x^2 + y^2}$. -/
theorem rhombusConfig_side_norms (x y : ℝ) :
    ‖rhombusConfig x y 0 - rhombusConfig x y 1‖ = Real.sqrt (x ^ 2 + y ^ 2) ∧
    ‖rhombusConfig x y 1 - rhombusConfig x y 2‖ = Real.sqrt (x ^ 2 + y ^ 2) ∧
    ‖rhombusConfig x y 2 - rhombusConfig x y 3‖ = Real.sqrt (x ^ 2 + y ^ 2) ∧
    ‖rhombusConfig x y 3 - rhombusConfig x y 0‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [rhombusConfig_def]; simp only [Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, planarVec_sub, norm_planarVec]; congr 1; ring)
/-- Diagonal lengths $2x$ and $2y$ of `rhombusConfig x y` for $x \ge 0$ and $y \ge 0$. -/
theorem rhombusConfig_diag_norms {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖rhombusConfig x y 0 - rhombusConfig x y 2‖ = 2 * x ∧
    ‖rhombusConfig x y 1 - rhombusConfig x y 3‖ = 2 * y :=
  ⟨by rw [rhombusConfig_zero, rhombusConfig_two, planarVec_sub, norm_planarVec,
        show (x - -x) ^ 2 + (0 - 0) ^ 2 = (2 * x) ^ 2 by ring, Real.sqrt_sq (by linarith)],
   by rw [rhombusConfig_one, rhombusConfig_three, planarVec_sub, norm_planarVec,
        show (0 - 0) ^ 2 + (y - -y) ^ 2 = (2 * y) ^ 2 by ring, Real.sqrt_sq (by linarith)]⟩

/-- Algebraic force reduction for `rhombusConfig` at equal positive mass $\mu$ and $x, y > 0$. -/
theorem isAnisotropicCC_rhombusConfig_iff {μ a b x y : ℝ} (hμ : 0 < μ) (hx : 0 < x) (hy : 0 < y) :
    IsAnisotropicCC (fun _ : Fin 4 ↦ μ) a b (rhombusConfig x y) ↔
      a = μ * (2 / Real.sqrt (x ^ 2 + y ^ 2) ^ 3 + 1 / (4 * x ^ 3)) ∧
      b = μ * (2 / Real.sqrt (x ^ 2 + y ^ 2) ^ 3 + 1 / (4 * y ^ 3)) := by
  obtain ⟨hs01, hs12, hs23, hs30⟩ := rhombusConfig_side_norms x y
  obtain ⟨hd02, hd13⟩ := rhombusConfig_diag_norms hx.le hy.le
  set r := Real.sqrt (x ^ 2 + y ^ 2); have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hs10 := symm_norm_eq hs01; have hs21 := symm_norm_eq hs12
  have hs32 := symm_norm_eq hs23; have hs03 := symm_norm_eq hs30
  have hd20 := symm_norm_eq hd02; have hd31 := symm_norm_eq hd13
  rw [isAnisotropicCC_iff_of_pos (fun _ ↦ hμ)]; simp only [sum_erase_fin4_coord, Fin.sum_univ_four]
  refine ⟨fun ⟨_, h⟩ ↦ ?_,
    fun ⟨ha_eq, hb_eq⟩ ↦ ⟨isCollisionFree_rhombusConfig hx hy, forall_fin4.mpr ?_⟩⟩
  · have h0x := (h 0).1; have h1y := (h 1).2
    rw [hs01, hd02, hs03] at h0x; rw [hs10, hs12, hd13] at h1y
    simp only [rhombusConfig_zero, rhombusConfig_one, rhombusConfig_two, rhombusConfig_three,
      planarVec_apply_zero, planarVec_apply_one, sub_self, mul_zero, zero_div] at h0x h1y
    exact ⟨mul_right_cancel₀ hx.ne' (by rw [h0x]; field_simp [hx.ne', hr.ne']; ring),
      mul_right_cancel₀ hy.ne' (by rw [h1y]; field_simp [hy.ne', hr.ne']; ring)⟩
  · simp only [hs01, hs12, hs23, hs30, hd02, hd13, hs10, hs21, hs32, hs03, hd20, hd31]
    simp only [rhombusConfig_zero, rhombusConfig_one, rhombusConfig_two, rhombusConfig_three,
      planarVec_apply_zero, planarVec_apply_one, sub_self, mul_zero, zero_div]
    refine ⟨⟨?_, by ring⟩, ⟨by ring, ?_⟩, ⟨?_, by ring⟩, ⟨by ring, ?_⟩⟩ <;>
      (try rw [ha_eq]) <;> (try rw [hb_eq]) <;> field_simp [hx.ne', hy.ne', hr.ne'] <;> ring
/-- Sharp parameter lower bounds $9\mu / (4 r^3) < a$ and $9\mu / (4 r^3) < b$ for any positive
rhombus central configuration with side length $r = \sqrt{x^2 + y^2}$. -/
theorem rhombus_param_gt_nine_div_four {μ a b x y : ℝ} (hμ : 0 < μ) (hx : 0 < x) (hy : 0 < y)
    (hp : IsAnisotropicCC (fun _ : Fin 4 ↦ μ) a b (rhombusConfig x y)) :
    9 * μ / (4 * Real.sqrt (x ^ 2 + y ^ 2) ^ 3) < a ∧
    9 * μ / (4 * Real.sqrt (x ^ 2 + y ^ 2) ^ 3) < b := by
  obtain ⟨ha_eq, hb_eq⟩ := (isAnisotropicCC_rhombusConfig_iff hμ hx hy).mp hp
  set r := Real.sqrt (x ^ 2 + y ^ 2); have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hbound : ∀ {z : ℝ}, 0 < z → z ^ 3 < r ^ 3 →
      9 * μ / (4 * r ^ 3) < μ * (2 / r ^ 3 + 1 / (4 * z ^ 3)) := fun {z} hz hlt ↦ by
    have hdiv : 1 / (4 * r ^ 3) < 1 / (4 * z ^ 3) :=
      div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
    linarith [mul_lt_mul_of_pos_left (add_lt_add_left hdiv (2 / r ^ 3)) hμ,
      show 9 * μ / (4 * r ^ 3) = μ * (2 / r ^ 3 + 1 / (4 * r ^ 3)) by field_simp [hr.ne']; ring]
  exact ⟨ha_eq ▸ hbound hx (coord_cube_lt_sqrt_cube hx hy).1,
    hb_eq ▸ hbound hy (coord_cube_lt_sqrt_cube hx hy).2⟩

/-- Characteristic diagonal-ratio function of the anisotropic rhombus. -/
noncomputable def rhombusRatioFn (k : ℝ) : ℝ :=
  (8 * k ^ 3 + (k * Real.sqrt (1 + k ^ 2)) ^ 3) / (8 * k ^ 3 + Real.sqrt (1 + k ^ 2) ^ 3)
lemma rhombusRatioFn_def (k : ℝ) : rhombusRatioFn k =
    (8 * k ^ 3 + (k * Real.sqrt (1 + k ^ 2)) ^ 3) / (8 * k ^ 3 + Real.sqrt (1 + k ^ 2) ^ 3) := by
  rfl
@[simp, grind =] lemma rhombusRatioFn_zero : rhombusRatioFn 0 = 0 := by simp [rhombusRatioFn_def]
@[simp, grind =] lemma rhombusRatioFn_one : rhombusRatioFn 1 = 1 := by
  rw [rhombusRatioFn_def, one_pow, mul_one, one_mul, div_self]; positivity
private lemma rhombusRatioFn_eq_of_pos {k : ℝ} (hk : 0 < k) :
    rhombusRatioFn k = (8 + Real.sqrt (1 + k ^ 2) ^ 3) / (8 + Real.sqrt (k⁻¹ ^ 2 + 1) ^ 3) := by
  have hsqrt : Real.sqrt (k⁻¹ ^ 2 + 1) = Real.sqrt (1 + k ^ 2) / k := by
    rw [show k⁻¹ ^ 2 + 1 = (1 + k ^ 2) / k ^ 2 by field_simp [hk.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_sq hk.le]
  have hd₁ : 8 * k ^ 3 + Real.sqrt (1 + k ^ 2) ^ 3 ≠ 0 := by positivity
  have hd₂ : 8 + (Real.sqrt (1 + k ^ 2) / k) ^ 3 ≠ 0 := by positivity
  rw [rhombusRatioFn_def, hsqrt, mul_pow]; field_simp [hk.ne', hd₁, hd₂]
/-- Elementary derivative-free strict monotonicity of `rhombusRatioFn` on $[0, \infty)$. -/
theorem strictMonoOn_rhombusRatioFn : StrictMonoOn rhombusRatioFn (Set.Ici 0) := by
  intro k₁ hk₁ k₂ hk₂ hlt; rcases eq_or_lt_of_le (Set.mem_Ici.mp hk₁) with rfl | hk₁_pos
  · rw [rhombusRatioFn_zero, rhombusRatioFn_def]; positivity
  · have hk₂_pos : 0 < k₂ := lt_trans hk₁_pos hlt
    rw [rhombusRatioFn_eq_of_pos hk₁_pos, rhombusRatioFn_eq_of_pos hk₂_pos]
    have hup : Real.sqrt (1 + k₁ ^ 2) < Real.sqrt (1 + k₂ ^ 2) := Real.sqrt_lt_sqrt (by positivity)
      (by linarith [pow_lt_pow_left₀ hlt hk₁_pos.le (by decide : 2 ≠ 0)])
    have hdn : Real.sqrt (k₂⁻¹ ^ 2 + 1) < Real.sqrt (k₁⁻¹ ^ 2 + 1) :=
      Real.sqrt_lt_sqrt (by positivity) (by
        linarith [pow_lt_pow_left₀ (inv_strictAnti₀ hk₁_pos hlt) (inv_pos.mpr hk₂_pos).le
          (by decide : 2 ≠ 0)])
    exact div_lt_div₀ (by linarith [pow_lt_pow_left₀ hup (Real.sqrt_nonneg _) (by decide : 3 ≠ 0)])
      (by linarith [pow_lt_pow_left₀ hdn (Real.sqrt_nonneg _) (by decide : 3 ≠ 0)])
      (by positivity) (by positivity)
private lemma continuousOn_rhombusRatioFn : ContinuousOn rhombusRatioFn (Set.Ici 0) := by
  have hsqrt : Continuous fun k : ℝ ↦ Real.sqrt (1 + k ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
  refine (((continuous_const.mul (continuous_pow 3)).add
      ((continuous_id.mul hsqrt).pow 3)).continuousOn).div
    (((continuous_const.mul (continuous_pow 3)).add (hsqrt.pow 3)).continuousOn) fun k hk ↦ ?_
  have hk0 : 0 ≤ k := hk; have hs1 : 0 < Real.sqrt (1 + k ^ 2) := Real.sqrt_pos.mpr (by positivity)
  positivity
/-- `rhombusRatioFn k` tends to $+\infty$ as $k \to +\infty$. -/
theorem tendsto_rhombusRatioFn_atTop :
    Filter.Tendsto rhombusRatioFn Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 16) Filter.tendsto_id)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with k hk
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hge : k ≤ Real.sqrt (1 + k ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq hk0.le]; exact Real.sqrt_le_sqrt (by linarith)
  have hle : Real.sqrt (1 + k ^ 2) ≤ 2 * k := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * k)]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hnum : k ^ 6 ≤ 8 * k ^ 3 + (k * Real.sqrt (1 + k ^ 2)) ^ 3 := by
    nlinarith [pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hge hk0.le) 3,
      pow_pos hk0 3]
  have hden : 8 * k ^ 3 + Real.sqrt (1 + k ^ 2) ^ 3 ≤ 16 * k ^ 3 := by
    linarith [pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 3]
  rw [rhombusRatioFn_def]
  exact (show k / 16 ≤ k ^ 6 / (16 * k ^ 3) by
      rw [show k ^ 6 / (16 * k ^ 3) = k ^ 3 / 16 by field_simp [hk0.ne']]; nlinarith).trans
    ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
      (div_le_div_of_nonneg_right hnum (by positivity)))
/-- Existence and uniqueness of $k > 0$ solving `rhombusRatioFn k = a / b` for $a, b > 0$. -/
theorem existsUnique_rhombusRatio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃! k : ℝ, 0 < k ∧ rhombusRatioFn k = a / b := by
  obtain ⟨K, hK_val, hK_pos⟩ := ((tendsto_rhombusRatioFn_atTop.eventually_ge_atTop (a / b)).and
    (Filter.eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨k, hk_Icc, hk_eq⟩ := intermediate_value_Icc hK_pos.le
    (continuousOn_rhombusRatioFn.mono fun _ hx ↦ hx.1)
    ⟨by rw [rhombusRatioFn_zero]; exact (div_pos ha hb).le, hK_val⟩
  have hk_pos : 0 < k := (eq_or_lt_of_le hk_Icc.1).resolve_left
    (by rintro rfl; rw [rhombusRatioFn_zero] at hk_eq; linarith [div_pos ha hb])
  exact ⟨k, ⟨hk_pos, hk_eq⟩, fun k' ⟨hk'_pos, hk'_eq⟩ ↦
    strictMonoOn_rhombusRatioFn.injOn hk'_pos.le hk_pos.le (hk'_eq.trans hk_eq.symm)⟩

/-- Characteristic side-length function of the anisotropic rhombus. -/
noncomputable def rhombusSideFn (a b μ r : ℝ) : ℝ :=
  (2 * μ / (a * r ^ 3 - 2 * μ)) ^ ((2 : ℝ) / 3) + (2 * μ / (b * r ^ 3 - 2 * μ)) ^ ((2 : ℝ) / 3)
lemma rhombusSideFn_def (a b μ r : ℝ) : rhombusSideFn a b μ r =
    (2 * μ / (a * r ^ 3 - 2 * μ)) ^ ((2 : ℝ) / 3) +
      (2 * μ / (b * r ^ 3 - 2 * μ)) ^ ((2 : ℝ) / 3) := by rfl
private lemma rhombusSideFn_eq_radialSumFn (a b μ : ℝ) :
    rhombusSideFn a b μ = radialSumFn a b (2 * μ) := by rfl
private lemma rhombus_lb_eq (a b μ : ℝ) : (9 * μ / (4 * min a b)) ^ ((1 : ℝ) / 3) =
    ((2 * μ) * (1 + (2 : ℝ)⁻¹ ^ 3) / min a b) ^ ((1 : ℝ) / 3) := by congr 1; ring
/-- Strict decrease of `rhombusSideFn a b μ` above $r > (2 \mu / \min\{a, b\})^{1/3}$. -/
theorem strictAntiOn_rhombusSideFn {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    StrictAntiOn (rhombusSideFn a b μ) (Set.Ioi ((2 * μ / min a b) ^ ((1 : ℝ) / 3))) := by
  rw [rhombusSideFn_eq_radialSumFn]; exact strictAntiOn_radialSumFn ha hb (by positivity)
/-- The side-length lower bound lies strictly above the vertical asymptote. -/
theorem rhombus_lowerBound_gt_asymptote {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    (2 * μ / min a b) ^ ((1 : ℝ) / 3) < (9 * μ / (4 * min a b)) ^ ((1 : ℝ) / 3) :=
  r0_gt_asymptote ha hb (by positivity) two_pos (rhombus_lb_eq a b μ)
/-- At $r_0 = (9\mu / (4 \min\{a, b\}))^{1/3}$, `rhombusSideFn a b μ r₀ > 4`. -/
theorem four_lt_rhombusSideFn_at_lowerBound {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    4 < rhombusSideFn a b μ ((9 * μ / (4 * min a b)) ^ ((1 : ℝ) / 3)) := by
  rw [rhombusSideFn_eq_radialSumFn]; nth_rw 1 [show (4 : ℝ) = 2 ^ 2 by norm_num]
  exact sq_lt_radialSumFn_at_lb ha hb (by positivity) two_pos (rhombus_lb_eq a b μ)
/-- `rhombusSideFn a b μ r` tends to $0$ as $r \to +\infty$. -/
theorem tendsto_rhombusSideFn_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (μ : ℝ) :
    Filter.Tendsto (rhombusSideFn a b μ) Filter.atTop (nhds 0) := by
  rw [rhombusSideFn_eq_radialSumFn]; exact tendsto_radialSumFn_atTop ha hb (2 * μ)
/-- Unique rhombus side length $r > (9\mu / (4 \min\{a, b\}))^{1/3}$ solving `rhombusSideFn = 4`. -/
theorem existsUnique_rhombusSide {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    ∃! r : ℝ, (9 * μ / (4 * min a b)) ^ ((1 : ℝ) / 3) < r ∧ rhombusSideFn a b μ r = 4 := by
  have h := existsUnique_radialSumFn_eq_sq ha hb (by positivity) two_pos (rhombus_lb_eq a b μ)
  rwa [← rhombusSideFn_eq_radialSumFn, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
/-- Unique rhombus side length on the full asymptote range $r > (2\mu / \min\{a, b\})^{1/3}$. -/
theorem existsUnique_rhombusSide_of_gt_asymptote {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : 0 < μ) : ∃! r : ℝ, (2 * μ / min a b) ^ ((1 : ℝ) / 3) < r ∧ rhombusSideFn a b μ r = 4 := by
  obtain ⟨r, ⟨hr_gt, hr_eq⟩, _⟩ := existsUnique_rhombusSide ha hb hμ
  have hr_asym := lt_trans (rhombus_lowerBound_gt_asymptote ha hb hμ) hr_gt
  exact ⟨r, ⟨hr_asym, hr_eq⟩, fun r' ⟨hr'_asym, hr'_eq⟩ ↦
    (strictAntiOn_rhombusSideFn ha hb hμ).injOn hr'_asym hr_asym (hr'_eq.trans hr_eq.symm)⟩

/-- Geometric characterization of positive-parameter rhombus central configurations via unique
roots of `rhombusRatioFn` and `rhombusSideFn`. -/
theorem isAnisotropicCC_rhombusConfig_geom {a b μ x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ)
    (hx : 0 < x) (hy : 0 < y)
    (hp : IsAnisotropicCC (fun _ : Fin 4 ↦ μ) a b (rhombusConfig x y)) :
    let k := y / x; let r := ‖rhombusConfig x y 0 - rhombusConfig x y 1‖
    rhombusRatioFn k = a / b ∧ (∀ k' : ℝ, 0 < k' → rhombusRatioFn k' = a / b → k' = k) ∧
    (9 * μ / (4 * min a b)) ^ ((1 : ℝ) / 3) < r ∧ rhombusSideFn a b μ r = 4 ∧
    (∀ r' : ℝ, (9 * μ / (4 * min a b)) ^ ((1 : ℝ) / 3) < r' →
      rhombusSideFn a b μ r' = 4 → r' = r) := by
  obtain ⟨ha_eq, hb_eq⟩ := (isAnisotropicCC_rhombusConfig_iff hμ hx hy).mp hp
  set k := y / x; have hk_eq_y : y = k * x := (div_mul_cancel₀ y hx.ne').symm
  have hr_eq_k : Real.sqrt (x ^ 2 + y ^ 2) = x * Real.sqrt (1 + k ^ 2) := by
    rw [show x ^ 2 + y ^ 2 = x ^ 2 * (1 + k ^ 2) by rw [hk_eq_y]; ring,
      Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  have hratio : rhombusRatioFn k = a / b := by
    have hs_pos : 0 < Real.sqrt (1 + k ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hk_pos : 0 < k := div_pos hy hx
    rw [rhombusRatioFn_def, ha_eq, hb_eq, hr_eq_k, hk_eq_y]
    field_simp [hx.ne', hk_pos.ne', hs_pos.ne', hμ.ne']; ring
  obtain ⟨hr_lb, hside0, _, _⟩ := radial_xy_forward ha hb (by positivity) two_pos hx hy
    (rhombus_lb_eq a b μ) (by rw [ha_eq]; ring) (by rw [hb_eq]; ring)
  have hside : rhombusSideFn a b μ (Real.sqrt (x ^ 2 + y ^ 2)) = 4 := by
    rw [rhombusSideFn_eq_radialSumFn, hside0]; norm_num
  obtain ⟨_, _, hk_uniq⟩ := existsUnique_rhombusRatio ha hb
  obtain ⟨_, _, hr_uniq⟩ := existsUnique_rhombusSide ha hb hμ
  dsimp only; rw [(rhombusConfig_side_norms x y).1]
  exact ⟨hratio,
    fun k' hk' hk'_eq ↦ (hk_uniq k' ⟨hk', hk'_eq⟩).trans (hk_uniq k ⟨div_pos hy hx, hratio⟩).symm,
    hr_lb, hside,
    fun r' hr' hr'_eq ↦ (hr_uniq r' ⟨hr', hr'_eq⟩).trans (hr_uniq _ ⟨hr_lb, hside⟩).symm⟩
/-- Existence and uniqueness of positive $(x, y)$ solving `IsAnisotropicCC` on `rhombusConfig`. -/
theorem existsUnique_rhombus_isAnisotropicCC {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    ∃! xy : ℝ × ℝ, 0 < xy.1 ∧ 0 < xy.2 ∧
      IsAnisotropicCC (fun _ : Fin 4 ↦ μ) a b (rhombusConfig xy.1 xy.2) := by
  obtain ⟨xy, ⟨hx, hy, ha_eq, hb_eq⟩, huniq⟩ :=
    radial_xy_existsUnique ha hb (by positivity : 0 < 2 * μ) two_pos
  have hiff : ∀ {u v : ℝ}, 0 < u → 0 < v →
      (IsAnisotropicCC (fun _ : Fin 4 ↦ μ) a b (rhombusConfig u v) ↔
        a = (2 * μ) * (1 / Real.sqrt (u ^ 2 + v ^ 2) ^ 3 + 1 / (2 * u) ^ 3) ∧
        b = (2 * μ) * (1 / Real.sqrt (u ^ 2 + v ^ 2) ^ 3 + 1 / (2 * v) ^ 3)) := fun hu hv ↦ by
    rw [isAnisotropicCC_rhombusConfig_iff hμ hu hv]; exact and_congr (by ring_nf) (by ring_nf)
  exact ⟨xy, ⟨hx, hy, (hiff hx hy).mpr ⟨ha_eq, hb_eq⟩⟩, fun xy' ⟨hx', hy', hcc'⟩ ↦
    huniq xy' ⟨hx', hy', (hiff hx' hy').mp hcc'⟩⟩
/-- **Equal-mass four-body rhombus central configuration in anisotropic space** under unit total
mass $\sum_{i=1}^4 \mu_i = 1$ and $\mu_i = \mu$. -/
theorem exists_rhombus_isAnisotropicCC {a b μ : ℝ} {μVec : Fin 4 → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : ∑ i : Fin 4, μVec i = 1) (heq : ∀ i : Fin 4, μVec i = μ) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ IsAnisotropicCC μVec a b (rhombusConfig x y) ∧
      (∀ x' y' : ℝ, 0 < x' → 0 < y' →
        IsAnisotropicCC μVec a b (rhombusConfig x' y') → x' = x ∧ y' = y) ∧
      ¬ Collinear ℝ (Set.range (rhombusConfig x y)) ∧
      planarReflectX '' Set.range (rhombusConfig x y) = Set.range (rhombusConfig x y) ∧
      planarReflectY '' Set.range (rhombusConfig x y) = Set.range (rhombusConfig x y) ∧
      (let k := y / x; let r := ‖rhombusConfig x y 0 - rhombusConfig x y 1‖
       rhombusRatioFn k = a / b ∧ (∀ k' : ℝ, 0 < k' → rhombusRatioFn k' = a / b → k' = k) ∧
       (9 * μ / (4 * min a b)) ^ ((1 : ℝ) / 3) < r ∧ rhombusSideFn a b μ r = 4 ∧
       (∀ r' : ℝ, (9 * μ / (4 * min a b)) ^ ((1 : ℝ) / 3) < r' →
         rhombusSideFn a b μ r' = 4 → r' = r)) := by
  have hμVec_eq : μVec = fun _ : Fin 4 ↦ μ := funext heq; subst hμVec_eq
  have h4 : (4 : ℝ) * μ = 1 := by simpa [Fin.sum_univ_four] using hsum
  have hμ : 0 < μ := by linarith
  obtain ⟨⟨x, y⟩, ⟨hx, hy, hcc⟩, huniq⟩ := existsUnique_rhombus_isAnisotropicCC ha hb hμ
  exact ⟨x, y, hx, hy, hcc, fun x' y' hx' hy' hcc' ↦ Prod.mk.inj (huniq (x', y') ⟨hx', hy', hcc'⟩),
    not_collinear_rhombusConfig hx hy,
    image_range_of_comp_perm _ _ _ (planarReflectX_rhombusConfig x y),
    image_range_of_comp_perm _ _ _ (planarReflectY_rhombusConfig x y),
    isAnisotropicCC_rhombusConfig_geom ha hb hμ hx hy hcc⟩
/-- Isotropic square specialization ($a = b > 0$) of `rhombusConfig`: $y / x = 1$ and $x = y$. -/
theorem rhombus_isotropic_eq_square {a μ x y : ℝ} (ha : 0 < a) (hμ : 0 < μ) (hx : 0 < x)
    (hy : 0 < y) (hp : IsAnisotropicCC (fun _ : Fin 4 ↦ μ) a a (rhombusConfig x y)) :
    y / x = 1 ∧ x = y := by
  have hratio := (isAnisotropicCC_rhombusConfig_geom ha ha hμ hx hy hp).1
  rw [div_self ha.ne', ← rhombusRatioFn_one] at hratio
  have hk1 : y / x = 1 := strictMonoOn_rhombusRatioFn.injOn (div_pos hy hx).le zero_le_one hratio
  exact ⟨hk1, ((div_eq_one_iff_eq hx.ne').mp hk1).symm⟩

end Rhombus

/-! ### Equal-mass $k = 4$ symmetrical rectangle -/

section Rectangle

/-- Doubly-symmetric four-body rectangle configuration $((x, y), (x, -y), (-x, -y), (-x, y))$. -/
noncomputable def rectangleConfig (x y : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![planarVec x y, planarVec x (-y), planarVec (-x) (-y), planarVec (-x) y]
lemma rectangleConfig_def (x y : ℝ) : rectangleConfig x y =
    ![planarVec x y, planarVec x (-y), planarVec (-x) (-y), planarVec (-x) y] := by rfl
@[simp, grind =] lemma rectangleConfig_zero (x y : ℝ) : rectangleConfig x y 0 = planarVec x y := by
  rfl
@[simp, grind =] lemma rectangleConfig_one (x y : ℝ) :
    rectangleConfig x y 1 = planarVec x (-y) := by rfl
@[simp, grind =] lemma rectangleConfig_two (x y : ℝ) :
    rectangleConfig x y 2 = planarVec (-x) (-y) := by rfl
@[simp, grind =] lemma rectangleConfig_three (x y : ℝ) :
    rectangleConfig x y 3 = planarVec (-x) y := by rfl
/-- Horizontal reflection swaps $0 \leftrightarrow 3$ and $1 \leftrightarrow 2$. -/
theorem planarReflectX_rectangleConfig (x y : ℝ) :
    (fun i ↦ planarReflectX (rectangleConfig x y i)) =
      rectangleConfig x y ∘ ((Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) := by
  funext i; revert i; rw [forall_fin4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext c; fin_cases c <;> simp [Equiv.swap_apply_of_ne_of_ne])
/-- Vertical reflection swaps $0 \leftrightarrow 1$ and $2 \leftrightarrow 3$. -/
theorem planarReflectY_rectangleConfig (x y : ℝ) :
    (fun i ↦ planarReflectY (rectangleConfig x y i)) =
      rectangleConfig x y ∘ ((Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))) := by
  funext i; revert i; rw [forall_fin4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext c; fin_cases c <;> simp [Equiv.swap_apply_of_ne_of_ne])
/-- For $x > 0$ and $y > 0$, `rectangleConfig x y` is collision-free. -/
theorem isCollisionFree_rectangleConfig {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IsCollisionFree (rectangleConfig x y) := by
  rw [isCollisionFree_iff]; intro i j hij heq
  have h0 := congr_arg (· 0) heq; have h1 := congr_arg (· 1) heq
  fin_cases i <;> fin_cases j <;> simp at hij h0 h1 <;> linarith
/-- For $x > 0$ and $y > 0$, the four vertices of `rectangleConfig x y` are not collinear. -/
theorem not_collinear_rectangleConfig {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ¬ Collinear ℝ (Set.range (rectangleConfig x y)) :=
  not_collinear_of_wedge (rectangleConfig x y) 0 1 3 (ne_of_lt (by simp; nlinarith))
/-- Half-diagonal norm $\sqrt{x^2 + y^2}$ of each vertex of `rectangleConfig x y`. -/
@[simp, grind =] theorem norm_rectangleConfig (x y : ℝ) (i : Fin 4) :
    ‖rectangleConfig x y i‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  revert i; rw [forall_fin4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [norm_planarVec]
private lemma rectangleConfig_side_norms {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖rectangleConfig x y 0 - rectangleConfig x y 1‖ = 2 * y ∧
    ‖rectangleConfig x y 1 - rectangleConfig x y 2‖ = 2 * x ∧
    ‖rectangleConfig x y 2 - rectangleConfig x y 3‖ = 2 * y ∧
    ‖rectangleConfig x y 3 - rectangleConfig x y 0‖ = 2 * x := by
  have hy2 : Real.sqrt ((2 * y) ^ 2) = 2 * y := Real.sqrt_sq (by linarith)
  have hx2 : Real.sqrt ((2 * x) ^ 2) = 2 * x := Real.sqrt_sq (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [rectangleConfig_def]; simp only [Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, planarVec_sub, norm_planarVec])
  · rwa [show (x - x) ^ 2 + (y - -y) ^ 2 = (2 * y) ^ 2 by ring]
  · rwa [show (x - -x) ^ 2 + (-y - -y) ^ 2 = (2 * x) ^ 2 by ring]
  · rwa [show (-x - -x) ^ 2 + (-y - y) ^ 2 = (2 * y) ^ 2 by ring]
  · rwa [show (-x - x) ^ 2 + (y - y) ^ 2 = (2 * x) ^ 2 by ring]
/-- Diagonal lengths $d = 2 \sqrt{x^2 + y^2}$ of `rectangleConfig x y`. -/
theorem rectangleConfig_diag_norms (x y : ℝ) :
    ‖rectangleConfig x y 0 - rectangleConfig x y 2‖ = 2 * Real.sqrt (x ^ 2 + y ^ 2) ∧
    ‖rectangleConfig x y 1 - rectangleConfig x y 3‖ = 2 * Real.sqrt (x ^ 2 + y ^ 2) := by
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨by rw [rectangleConfig_zero, rectangleConfig_two, planarVec_sub, norm_planarVec,
      show (x - -x) ^ 2 + (y - -y) ^ 2 = 4 * (x ^ 2 + y ^ 2) by ring, Real.sqrt_mul (by norm_num),
      h4], by rw [rectangleConfig_one, rectangleConfig_three, planarVec_sub, norm_planarVec,
      show (x - -x) ^ 2 + (-y - y) ^ 2 = 4 * (x ^ 2 + y ^ 2) by ring, Real.sqrt_mul (by norm_num),
      h4]⟩

/-- Algebraic force reduction for `rectangleConfig` at equal positive mass $\mu$ and $x, y > 0$. -/
theorem isAnisotropicCC_rectangleConfig_iff {μ a b x y : ℝ} (hμ : 0 < μ) (hx : 0 < x)
    (hy : 0 < y) : IsAnisotropicCC (fun _ : Fin 4 ↦ μ) a b (rectangleConfig x y) ↔
      a = (μ / 4) * (1 / Real.sqrt (x ^ 2 + y ^ 2) ^ 3 + 1 / x ^ 3) ∧
      b = (μ / 4) * (1 / Real.sqrt (x ^ 2 + y ^ 2) ^ 3 + 1 / y ^ 3) := by
  obtain ⟨hs01, hs12, hs23, hs30⟩ := rectangleConfig_side_norms hx.le hy.le
  obtain ⟨hd02, hd13⟩ := rectangleConfig_diag_norms x y
  set r := Real.sqrt (x ^ 2 + y ^ 2); have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hs10 := symm_norm_eq hs01; have hs21 := symm_norm_eq hs12
  have hs32 := symm_norm_eq hs23; have hs03 := symm_norm_eq hs30
  have hd20 := symm_norm_eq hd02; have hd31 := symm_norm_eq hd13
  rw [isAnisotropicCC_iff_of_pos (fun _ ↦ hμ)]; simp only [sum_erase_fin4_coord, Fin.sum_univ_four]
  refine ⟨fun ⟨_, h⟩ ↦ ?_,
    fun ⟨ha_eq, hb_eq⟩ ↦ ⟨isCollisionFree_rectangleConfig hx hy, forall_fin4.mpr ?_⟩⟩
  · have h0x := (h 0).1; have h0y := (h 0).2; rw [hs01, hd02, hs03] at h0x h0y
    simp only [rectangleConfig_zero, rectangleConfig_one, rectangleConfig_two,
      rectangleConfig_three, planarVec_apply_zero, planarVec_apply_one, sub_self, mul_zero,
      zero_div] at h0x h0y
    exact ⟨mul_right_cancel₀ hx.ne' (by rw [h0x]; field_simp [hx.ne', hr.ne']; ring),
      mul_right_cancel₀ hy.ne' (by rw [h0y]; field_simp [hy.ne', hr.ne']; ring)⟩
  · simp only [hs01, hs12, hs23, hs30, hd02, hd13, hs10, hs21, hs32, hs03, hd20, hd31]
    simp only [rectangleConfig_zero, rectangleConfig_one, rectangleConfig_two,
      rectangleConfig_three, planarVec_apply_zero, planarVec_apply_one, sub_self, mul_zero,
      zero_div]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact ⟨by rw [ha_eq]; field_simp [hx.ne', hr.ne']; ring,
      by rw [hb_eq]; field_simp [hy.ne', hr.ne']; ring⟩
/-- Sharp parameter lower bounds $\mu / (2 r^3) < a$ and $\mu / (2 r^3) < b$ for any positive
rectangle central configuration with half-diagonal $r = \sqrt{x^2 + y^2}$. -/
theorem rectangle_param_gt_half {μ a b x y : ℝ} (hμ : 0 < μ) (hx : 0 < x) (hy : 0 < y)
    (hp : IsAnisotropicCC (fun _ : Fin 4 ↦ μ) a b (rectangleConfig x y)) :
    μ / (2 * Real.sqrt (x ^ 2 + y ^ 2) ^ 3) < a ∧
    μ / (2 * Real.sqrt (x ^ 2 + y ^ 2) ^ 3) < b := by
  obtain ⟨ha_eq, hb_eq⟩ := (isAnisotropicCC_rectangleConfig_iff hμ hx hy).mp hp
  set r := Real.sqrt (x ^ 2 + y ^ 2); have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hbound : ∀ {z : ℝ}, 0 < z → z ^ 3 < r ^ 3 →
      μ / (2 * r ^ 3) < (μ / 4) * (1 / r ^ 3 + 1 / z ^ 3) := fun {z} hz hlt ↦ by
    have hdiv : 1 / r ^ 3 < 1 / z ^ 3 := div_lt_div_of_pos_left zero_lt_one (pow_pos hz 3) hlt
    linarith [mul_lt_mul_of_pos_left (add_lt_add_left hdiv (1 / r ^ 3))
        (by positivity : 0 < μ / 4),
      show μ / (2 * r ^ 3) = (μ / 4) * (1 / r ^ 3 + 1 / r ^ 3) by field_simp [hr.ne']; ring]
  exact ⟨ha_eq ▸ hbound hx (coord_cube_lt_sqrt_cube hx hy).1,
    hb_eq ▸ hbound hy (coord_cube_lt_sqrt_cube hx hy).2⟩
/-- Unit-total-mass square benchmark ($\mu_i = 1/4$, $x = y = 1$, $r = \sqrt{2}$) showing that
a rectangle central configuration can satisfy $a = b < 9 \mu / (4 r^3)$ while obeying the sharp
bound $\mu / (2 r^3) < a$. -/
theorem counterexample_rectangle_nine_div_four_bound :
    let μVec : Fin 4 → ℝ := fun _ ↦ 1 / 4
    let r : ℝ := Real.sqrt (1 ^ 2 + 1 ^ 2)
    ∃ a : ℝ, 0 < a ∧ (∑ i : Fin 4, μVec i) = 1 ∧
      IsAnisotropicCC μVec a a (rectangleConfig 1 1) ∧ a < 9 * (1 / 4) / (4 * r ^ 3) := by
  dsimp only; set r := Real.sqrt (1 ^ 2 + 1 ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_lt : r < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr3_lt : r ^ 3 < 8 := by
    calc r ^ 3 < 2 ^ 3 := pow_lt_pow_left₀ hr_lt hr.le (by decide)
      _ = 8 := by norm_num
  refine ⟨((1 : ℝ) / 4 / 4) * (1 / r ^ 3 + 1 / 1 ^ 3), by positivity, by norm_num,
    (isAnisotropicCC_rectangleConfig_iff (by norm_num) zero_lt_one zero_lt_one).mpr ⟨rfl, rfl⟩, ?_⟩
  have hlt : (1 + r ^ 3) / (16 * r ^ 3) < 9 / (16 * r ^ 3) :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  linarith [show ((1 : ℝ) / 4 / 4) * (1 / r ^ 3 + 1 / 1 ^ 3) = (1 + r ^ 3) / (16 * r ^ 3) by
      field_simp [hr.ne']; ring,
    show 9 * ((1 : ℝ) / 4) / (4 * r ^ 3) = 9 / (16 * r ^ 3) by ring]

/-- Characteristic diagonal-angle function of the anisotropic rectangle. -/
noncomputable def rectangleAngleFn (φ : ℝ) : ℝ :=
  Real.tan φ ^ 3 * (Real.cos φ ^ 3 + 1) / (Real.sin φ ^ 3 + 1)
lemma rectangleAngleFn_def (φ : ℝ) :
    rectangleAngleFn φ = Real.tan φ ^ 3 * (Real.cos φ ^ 3 + 1) / (Real.sin φ ^ 3 + 1) := by rfl
@[simp, grind =] lemma rectangleAngleFn_zero : rectangleAngleFn 0 = 0 := by
  simp [rectangleAngleFn_def]
@[simp, grind =] lemma rectangleAngleFn_pi_div_four : rectangleAngleFn (Real.pi / 4) = 1 := by
  rw [rectangleAngleFn_def, Real.tan_pi_div_four, one_pow, one_mul, Real.cos_pi_div_four,
    Real.sin_pi_div_four, div_self]; have : 0 < Real.sqrt 2 / 2 := by positivity
  positivity
private lemma rectangleAngleFn_eq_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) :
    rectangleAngleFn φ = (1 + 1 / Real.cos φ ^ 3) * (1 - 1 / (Real.sin φ ^ 3 + 1)) := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
  have hd : Real.sin φ ^ 3 + 1 ≠ 0 := by positivity
  rw [rectangleAngleFn_def, Real.tan_eq_sin_div_cos]; field_simp [hcos.ne', hd]; ring
private lemma one_sub_inv_add_one_pos {u : ℝ} (hu : 0 < u) : 0 < 1 - 1 / (u ^ 3 + 1) := by
  have hd : (1 : ℝ) / (u ^ 3 + 1) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith [pow_pos hu 3])
  linarith
/-- Elementary derivative-free strict monotonicity of `rectangleAngleFn` on $[0, \pi / 2)$. -/
theorem strictMonoOn_rectangleAngleFn :
    StrictMonoOn rectangleAngleFn (Set.Ico 0 (Real.pi / 2)) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt; rcases eq_or_lt_of_le hφ₁.1 with rfl | hφ₁_pos
  · rw [rectangleAngleFn_zero, rectangleAngleFn_eq_of_mem_Ioo ⟨hlt, hφ₂.2⟩]
    have hcos : 0 < Real.cos φ₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₂.2⟩
    exact mul_pos (by positivity) (one_sub_inv_add_one_pos
      (Real.sin_pos_of_pos_of_lt_pi hlt (by linarith [hφ₂.2, Real.pi_pos])))
  · have hφ₂_pos : 0 < φ₂ := lt_trans hφ₁_pos hlt
    rw [rectangleAngleFn_eq_of_mem_Ioo ⟨hφ₁_pos, hφ₁.2⟩,
      rectangleAngleFn_eq_of_mem_Ioo ⟨hφ₂_pos, hφ₂.2⟩]
    have hc₁ : 0 < Real.cos φ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁.2⟩
    have hc₂ : 0 < Real.cos φ₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₂.2⟩
    have hs₁ : 0 < Real.sin φ₁ :=
      Real.sin_pos_of_pos_of_lt_pi hφ₁_pos (by linarith [hφ₁.2, Real.pi_pos])
    have hc3_lt : Real.cos φ₂ ^ 3 < Real.cos φ₁ ^ 3 :=
      pow_lt_pow_left₀ (Real.strictAntiOn_cos ⟨hφ₁_pos.le, by linarith [hφ₁.2, Real.pi_pos]⟩
        ⟨hφ₂_pos.le, by linarith [hφ₂.2, Real.pi_pos]⟩ hlt) hc₂.le (by decide)
    have hs3_lt : Real.sin φ₁ ^ 3 < Real.sin φ₂ ^ 3 :=
      pow_lt_pow_left₀ (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hφ₁.2.le⟩
        ⟨by linarith [Real.pi_pos], hφ₂.2.le⟩ hlt) hs₁.le (by decide)
    have hfac₁ : 1 + 1 / Real.cos φ₁ ^ 3 < 1 + 1 / Real.cos φ₂ ^ 3 := by
      linarith [div_lt_div_of_pos_left zero_lt_one (pow_pos hc₂ 3) hc3_lt]
    have hfac₂ : 1 - 1 / (Real.sin φ₁ ^ 3 + 1) < 1 - 1 / (Real.sin φ₂ ^ 3 + 1) := by
      linarith [div_lt_div_of_pos_left zero_lt_one (by positivity : 0 < Real.sin φ₁ ^ 3 + 1)
        (show Real.sin φ₁ ^ 3 + 1 < Real.sin φ₂ ^ 3 + 1 by linarith)]
    exact mul_lt_mul'' hfac₁ hfac₂ (by positivity) (one_sub_inv_add_one_pos hs₁).le
private lemma continuousOn_rectangleAngleFn :
    ContinuousOn rectangleAngleFn (Set.Ico 0 (Real.pi / 2)) := by
  have hdiv_cs : ContinuousOn (fun φ ↦ Real.sin φ / Real.cos φ) (Set.Ico 0 (Real.pi / 2)) :=
    Real.continuous_sin.continuousOn.div Real.continuous_cos.continuousOn fun φ hφ ↦
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩).ne'
  have htan : ContinuousOn Real.tan (Set.Ico 0 (Real.pi / 2)) :=
    hdiv_cs.congr fun φ _ ↦ Real.tan_eq_sin_div_cos φ
  refine ((htan.pow 3).mul ((Real.continuous_cos.pow 3).add continuous_const).continuousOn).div
    (((Real.continuous_sin.pow 3).add continuous_const).continuousOn) fun φ hφ ↦ ?_
  have hsin : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
  positivity
private lemma exists_rectangleAngleFn_gt (y : ℝ) :
    ∃ φ ∈ Set.Ioo 0 (Real.pi / 2), y < rectangleAngleFn φ := by
  let t : ℝ := max 2 (y + 1); have ht : 2 ≤ t := le_max_left _ _
  have hsin_nn : 0 ≤ Real.sin (Real.arctan t) := Real.sin_nonneg_of_nonneg_of_le_pi
    (Real.arctan_pos.mpr (by linarith)).le (by linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos])
  have hden : Real.sin (Real.arctan t) ^ 3 + 1 ≤ 2 := by
    linarith [pow_le_one₀ (n := 3) hsin_nn (Real.sin_le_one _)]
  have hnum : t ^ 3 ≤ t ^ 3 * (Real.cos (Real.arctan t) ^ 3 + 1) := by
    nlinarith [pow_pos (Real.cos_arctan_pos t) 3, pow_pos (by linarith : 0 < t) 3]
  have ht3 : 4 * t ≤ t ^ 3 := by
    simpa [pow_succ] using mul_le_mul_of_nonneg_right (by nlinarith : 4 ≤ t ^ 2) (by linarith)
  refine ⟨Real.arctan t, ⟨Real.arctan_pos.mpr (by linarith), Real.arctan_lt_pi_div_two t⟩, ?_⟩
  rw [rectangleAngleFn_def, Real.tan_arctan]
  exact (show y < t ^ 3 / 2 by linarith [le_max_right 2 (y + 1)]).trans_le
    ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
      (div_le_div_of_nonneg_right hnum (by positivity)))
/-- `rectangleAngleFn φ` tends to $+\infty$ as $\varphi \to (\pi / 2)^-$. -/
theorem tendsto_rectangleAngleFn_nhdsWithin_pi_div_two : Filter.Tendsto rectangleAngleFn
    (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro y; obtain ⟨φ₀, hφ₀_Ioo, hy_lt⟩ := exists_rectangleAngleFn_gt y
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hφ₀_Ioo.2)] with φ hlt hgt
  exact hy_lt.le.trans (strictMonoOn_rectangleAngleFn.monotoneOn ⟨hφ₀_Ioo.1.le, hφ₀_Ioo.2⟩
    ⟨(lt_trans hφ₀_Ioo.1 hgt).le, hlt⟩ hgt.le)
/-- Existence and uniqueness of $\varphi \in (0, \pi / 2)$ solving `rectangleAngleFn φ = a / b`. -/
theorem existsUnique_rectangleAngle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃! φ : ℝ, φ ∈ Set.Ioo 0 (Real.pi / 2) ∧ rectangleAngleFn φ = a / b := by
  obtain ⟨φ₁, hφ₁_Ioo, hφ₁_val⟩ := exists_rectangleAngleFn_gt (a / b)
  obtain ⟨φ, hφ_Icc, hφ_eq⟩ := intermediate_value_Icc hφ₁_Ioo.1.le
    (continuousOn_rectangleAngleFn.mono fun _ hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hφ₁_Ioo.2⟩)
    ⟨by rw [rectangleAngleFn_zero]; exact (div_pos ha hb).le, hφ₁_val.le⟩
  have hφ_Ioo : φ ∈ Set.Ioo 0 (Real.pi / 2) := ⟨(eq_or_lt_of_le hφ_Icc.1).resolve_left
    (by rintro rfl; rw [rectangleAngleFn_zero] at hφ_eq; linarith [div_pos ha hb]),
    lt_of_le_of_lt hφ_Icc.2 hφ₁_Ioo.2⟩
  exact ⟨φ, ⟨hφ_Ioo, hφ_eq⟩, fun φ' ⟨hφ'_Ioo, hφ'_eq⟩ ↦
    strictMonoOn_rectangleAngleFn.injOn ⟨hφ'_Ioo.1.le, hφ'_Ioo.2⟩ ⟨hφ_Ioo.1.le, hφ_Ioo.2⟩
      (hφ'_eq.trans hφ_eq.symm)⟩

/-- Characteristic half-diagonal function of the anisotropic rectangle. -/
noncomputable def rectangleRadiusFn (a b μ r : ℝ) : ℝ :=
  (μ / (4 * a * r ^ 3 - μ)) ^ ((2 : ℝ) / 3) + (μ / (4 * b * r ^ 3 - μ)) ^ ((2 : ℝ) / 3)
lemma rectangleRadiusFn_def (a b μ r : ℝ) : rectangleRadiusFn a b μ r =
    (μ / (4 * a * r ^ 3 - μ)) ^ ((2 : ℝ) / 3) +
      (μ / (4 * b * r ^ 3 - μ)) ^ ((2 : ℝ) / 3) := by rfl
private lemma rectangleRadiusFn_eq_radialSumFn (a b μ : ℝ) :
    rectangleRadiusFn a b μ = radialSumFn (4 * a) (4 * b) μ := by rfl
private lemma min_four_mul (a b : ℝ) : min (4 * a) (4 * b) = 4 * min a b :=
  (mul_min_of_nonneg a b (by norm_num : (0 : ℝ) ≤ 4)).symm
private lemma rectangle_lb_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (μ : ℝ) :
    (μ / (2 * min a b)) ^ ((1 : ℝ) / 3) =
      (μ * (1 + (1 : ℝ)⁻¹ ^ 3) / min (4 * a) (4 * b)) ^ ((1 : ℝ) / 3) := by
  rw [min_four_mul]; congr 1; field_simp [(lt_min ha hb).ne']; ring
/-- Strict decrease of `rectangleRadiusFn a b μ` above $r > (\mu / (4 \min\{a, b\}))^{1/3}$. -/
theorem strictAntiOn_rectangleRadiusFn {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    StrictAntiOn (rectangleRadiusFn a b μ) (Set.Ioi ((μ / (4 * min a b)) ^ ((1 : ℝ) / 3))) := by
  rw [rectangleRadiusFn_eq_radialSumFn, ← min_four_mul]
  exact strictAntiOn_radialSumFn (by positivity) (by positivity) hμ
/-- The half-diagonal lower bound lies strictly above the vertical asymptote. -/
theorem rectangle_lowerBound_gt_asymptote {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    (μ / (4 * min a b)) ^ ((1 : ℝ) / 3) < (μ / (2 * min a b)) ^ ((1 : ℝ) / 3) := by
  rw [show μ / (4 * min a b) = μ / min (4 * a) (4 * b) by rw [min_four_mul]]
  exact r0_gt_asymptote (by positivity) (by positivity) hμ one_pos (rectangle_lb_eq ha hb μ)
/-- At $r_0 = (\mu / (2 \min\{a, b\}))^{1/3}$, `rectangleRadiusFn a b μ r₀ > 1`. -/
theorem one_lt_rectangleRadiusFn_at_lowerBound {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    1 < rectangleRadiusFn a b μ ((μ / (2 * min a b)) ^ ((1 : ℝ) / 3)) := by
  rw [rectangleRadiusFn_eq_radialSumFn]; nth_rw 1 [show (1 : ℝ) = 1 ^ 2 by norm_num]
  exact sq_lt_radialSumFn_at_lb (by positivity) (by positivity) hμ one_pos (rectangle_lb_eq ha hb μ)
/-- `rectangleRadiusFn a b μ r` tends to $0$ as $r \to +\infty$. -/
theorem tendsto_rectangleRadiusFn_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (μ : ℝ) :
    Filter.Tendsto (rectangleRadiusFn a b μ) Filter.atTop (nhds 0) := by
  rw [rectangleRadiusFn_eq_radialSumFn]
  exact tendsto_radialSumFn_atTop (by positivity) (by positivity) μ
/-- Unique half-diagonal $r > (\mu / (2 \min\{a, b\}))^{1/3}$ solving `rectangleRadiusFn = 1`. -/
theorem existsUnique_rectangleRadius {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    ∃! r : ℝ, (μ / (2 * min a b)) ^ ((1 : ℝ) / 3) < r ∧ rectangleRadiusFn a b μ r = 1 := by
  have h := existsUnique_radialSumFn_eq_sq (by positivity) (by positivity) hμ one_pos
    (rectangle_lb_eq ha hb μ)
  rwa [← rectangleRadiusFn_eq_radialSumFn, one_pow] at h
/-- Unique half-diagonal on the asymptote range $r > (\mu / (4 \min\{a, b\}))^{1/3}$. -/
theorem existsUnique_rectangleRadius_of_gt_asymptote {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : 0 < μ) :
    ∃! r : ℝ, (μ / (4 * min a b)) ^ ((1 : ℝ) / 3) < r ∧ rectangleRadiusFn a b μ r = 1 := by
  obtain ⟨r, ⟨hr_gt, hr_eq⟩, _⟩ := existsUnique_rectangleRadius ha hb hμ
  have hr_asym := lt_trans (rectangle_lowerBound_gt_asymptote ha hb hμ) hr_gt
  exact ⟨r, ⟨hr_asym, hr_eq⟩, fun r' ⟨hr'_asym, hr'_eq⟩ ↦
    (strictAntiOn_rectangleRadiusFn ha hb hμ).injOn hr'_asym hr_asym (hr'_eq.trans hr_eq.symm)⟩

/-- Polar characterization of positive-parameter rectangle central configurations via unique roots
of `rectangleAngleFn` and `rectangleRadiusFn`. -/
theorem isAnisotropicCC_rectangleConfig_geom {a b μ x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ)
    (hx : 0 < x) (hy : 0 < y)
    (hp : IsAnisotropicCC (fun _ : Fin 4 ↦ μ) a b (rectangleConfig x y)) :
    let r := Real.sqrt (x ^ 2 + y ^ 2); let φ := Real.arccos (x / r)
    φ ∈ Set.Ioo 0 (Real.pi / 2) ∧ x = r * Real.cos φ ∧ y = r * Real.sin φ ∧
    rectangleAngleFn φ = a / b ∧
    (∀ φ' : ℝ, φ' ∈ Set.Ioo 0 (Real.pi / 2) → rectangleAngleFn φ' = a / b → φ' = φ) ∧
    (μ / (2 * min a b)) ^ ((1 : ℝ) / 3) < r ∧ rectangleRadiusFn a b μ r = 1 ∧
    (∀ r' : ℝ, (μ / (2 * min a b)) ^ ((1 : ℝ) / 3) < r' →
      rectangleRadiusFn a b μ r' = 1 → r' = r) := by
  obtain ⟨ha_eq, hb_eq⟩ := (isAnisotropicCC_rectangleConfig_iff hμ hx hy).mp hp
  set r := Real.sqrt (x ^ 2 + y ^ 2); set φ := Real.arccos (x / r)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hxr_lt_one : x / r < 1 := (div_lt_one hr).mpr (by
    rw [← Real.sqrt_sq hx.le]; exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith))
  have hφ_Ioo : φ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arccos_pos.mpr hxr_lt_one, Real.arccos_lt_pi_div_two.mpr (div_pos hx hr)⟩
  have hcos_φ : Real.cos φ = x / r := Real.cos_arccos (by linarith [div_pos hx hr]) hxr_lt_one.le
  have hsin_φ : Real.sin φ = y / r := by
    rw [show φ = Real.arccos (x / r) from rfl, Real.sin_arccos,
      show 1 - (x / r) ^ 2 = (y / r) ^ 2 by field_simp [hr.ne']; linarith,
      Real.sqrt_sq (div_pos hy hr).le]
  have hangle : rectangleAngleFn φ = a / b := by
    rw [rectangleAngleFn_eq_of_mem_Ioo hφ_Ioo, hcos_φ, hsin_φ, ha_eq, hb_eq]
    field_simp [hx.ne', hy.ne', hr.ne', hμ.ne']; ring
  obtain ⟨hr_lb, hrad0, _, _⟩ := radial_xy_forward (by positivity) (by positivity) hμ
    one_pos hx hy (rectangle_lb_eq ha hb μ) (by rw [ha_eq]; ring) (by rw [hb_eq]; ring)
  have hrad : rectangleRadiusFn a b μ r = 1 := by
    simpa [rectangleRadiusFn_eq_radialSumFn] using hrad0
  obtain ⟨_, _, hφ_uniq⟩ := existsUnique_rectangleAngle ha hb
  obtain ⟨_, _, hr_uniq⟩ := existsUnique_rectangleRadius ha hb hμ
  exact ⟨hφ_Ioo, by rw [hcos_φ, mul_div_cancel₀ x hr.ne'],
    by rw [hsin_φ, mul_div_cancel₀ y hr.ne'], hangle,
    fun φ' hφ' hφ'_eq ↦ (hφ_uniq φ' ⟨hφ', hφ'_eq⟩).trans (hφ_uniq φ ⟨hφ_Ioo, hangle⟩).symm,
    hr_lb, hrad,
    fun r' hr' hr'_eq ↦ (hr_uniq r' ⟨hr', hr'_eq⟩).trans (hr_uniq r ⟨hr_lb, hrad⟩).symm⟩
/-- Existence and uniqueness of positive $(x, y)$ solving `IsAnisotropicCC` on `rectangleConfig`. -/
theorem existsUnique_rectangle_isAnisotropicCC {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    ∃! xy : ℝ × ℝ, 0 < xy.1 ∧ 0 < xy.2 ∧
      IsAnisotropicCC (fun _ : Fin 4 ↦ μ) a b (rectangleConfig xy.1 xy.2) := by
  obtain ⟨xy, ⟨hx, hy, ha_eq, hb_eq⟩, huniq⟩ :=
    radial_xy_existsUnique (by positivity : 0 < 4 * a) (by positivity : 0 < 4 * b) hμ one_pos
  have hiff : ∀ {u v : ℝ}, 0 < u → 0 < v →
      (IsAnisotropicCC (fun _ : Fin 4 ↦ μ) a b (rectangleConfig u v) ↔
        4 * a = μ * (1 / Real.sqrt (u ^ 2 + v ^ 2) ^ 3 + 1 / (1 * u) ^ 3) ∧
        4 * b = μ * (1 / Real.sqrt (u ^ 2 + v ^ 2) ^ 3 + 1 / (1 * v) ^ 3)) := fun hu hv ↦ by
    rw [isAnisotropicCC_rectangleConfig_iff hμ hu hv]
    exact and_congr ⟨fun h ↦ by linear_combination 4 * h, fun h ↦ by linear_combination h / 4⟩
      ⟨fun h ↦ by linear_combination 4 * h, fun h ↦ by linear_combination h / 4⟩
  exact ⟨xy, ⟨hx, hy, (hiff hx hy).mpr ⟨ha_eq, hb_eq⟩⟩, fun xy' ⟨hx', hy', hcc'⟩ ↦
    huniq xy' ⟨hx', hy', (hiff hx' hy').mp hcc'⟩⟩
/-- **Equal-mass four-body rectangle central configuration in anisotropic space** under unit total
mass $\sum_{i=1}^4 \mu_i = 1$ and $\mu_i = \mu$. -/
theorem exists_rectangle_isAnisotropicCC {a b μ : ℝ} {μVec : Fin 4 → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : ∑ i : Fin 4, μVec i = 1) (heq : ∀ i : Fin 4, μVec i = μ) :
    ∃ x y r φ : ℝ, 0 < x ∧ 0 < y ∧ 0 < r ∧ φ ∈ Set.Ioo 0 (Real.pi / 2) ∧
      x = r * Real.cos φ ∧ y = r * Real.sin φ ∧
      ‖rectangleConfig x y 0 - rectangleConfig x y 2‖ = 2 * r ∧
      IsAnisotropicCC μVec a b (rectangleConfig x y) ∧
      (∀ x' y' : ℝ, 0 < x' → 0 < y' →
        IsAnisotropicCC μVec a b (rectangleConfig x' y') → x' = x ∧ y' = y) ∧
      ¬ Collinear ℝ (Set.range (rectangleConfig x y)) ∧
      planarReflectX '' Set.range (rectangleConfig x y) = Set.range (rectangleConfig x y) ∧
      planarReflectY '' Set.range (rectangleConfig x y) = Set.range (rectangleConfig x y) ∧
      rectangleAngleFn φ = a / b ∧
      (∀ φ' : ℝ, φ' ∈ Set.Ioo 0 (Real.pi / 2) → rectangleAngleFn φ' = a / b → φ' = φ) ∧
      (μ / (2 * min a b)) ^ ((1 : ℝ) / 3) < r ∧ rectangleRadiusFn a b μ r = 1 ∧
      (∀ r' : ℝ, (μ / (2 * min a b)) ^ ((1 : ℝ) / 3) < r' →
        rectangleRadiusFn a b μ r' = 1 → r' = r) := by
  have hμVec_eq : μVec = fun _ : Fin 4 ↦ μ := funext heq; subst hμVec_eq
  have h4 : (4 : ℝ) * μ = 1 := by simpa [Fin.sum_univ_four] using hsum
  have hμ : 0 < μ := by linarith
  obtain ⟨⟨x, y⟩, ⟨hx, hy, hcc⟩, huniq⟩ := existsUnique_rectangle_isAnisotropicCC ha hb hμ
  obtain ⟨hφ_Ioo, hx_p, hy_p, hangle, hφ_u, hr_lb, hrad, hr_u⟩ :=
    isAnisotropicCC_rectangleConfig_geom ha hb hμ hx hy hcc
  exact ⟨x, y, Real.sqrt (x ^ 2 + y ^ 2), Real.arccos (x / Real.sqrt (x ^ 2 + y ^ 2)),
    hx, hy, Real.sqrt_pos.mpr (by positivity), hφ_Ioo, hx_p, hy_p,
    (rectangleConfig_diag_norms x y).1, hcc,
    fun x' y' hx' hy' hcc' ↦ Prod.mk.inj (huniq (x', y') ⟨hx', hy', hcc'⟩),
    not_collinear_rectangleConfig hx hy,
    image_range_of_comp_perm _ _ _ (planarReflectX_rectangleConfig x y),
    image_range_of_comp_perm _ _ _ (planarReflectY_rectangleConfig x y),
    hangle, hφ_u, hr_lb, hrad, hr_u⟩
/-- Isotropic square specialization ($a = b > 0$) of `rectangleConfig`: $\varphi = \pi / 4$ and
$x = y$. -/
theorem rectangle_isotropic_eq_square {a μ x y : ℝ} (ha : 0 < a) (hμ : 0 < μ) (hx : 0 < x)
    (hy : 0 < y) (hp : IsAnisotropicCC (fun _ : Fin 4 ↦ μ) a a (rectangleConfig x y)) :
    Real.arccos (x / Real.sqrt (x ^ 2 + y ^ 2)) = Real.pi / 4 ∧ x = y := by
  obtain ⟨hφ_Ioo, hx_polar, hy_polar, hangle, _, _, _, _⟩ :=
    isAnisotropicCC_rectangleConfig_geom ha ha hμ hx hy hp
  rw [div_self ha.ne', ← rectangleAngleFn_pi_div_four] at hangle
  have hφ_eq : Real.arccos (x / Real.sqrt (x ^ 2 + y ^ 2)) = Real.pi / 4 :=
    strictMonoOn_rectangleAngleFn.injOn ⟨hφ_Ioo.1.le, hφ_Ioo.2⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hangle
  refine ⟨hφ_eq, ?_⟩
  calc x = Real.sqrt (x ^ 2 + y ^ 2) * Real.cos (Real.pi / 4) := by rw [← hφ_eq]; exact hx_polar
    _ = Real.sqrt (x ^ 2 + y ^ 2) * Real.sin (Real.pi / 4) := by
        rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    _ = y := by rw [← hφ_eq]; exact hy_polar.symm

end Rectangle

end Papers.arxiv_2109_09110
