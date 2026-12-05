module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Amal Nathan, "$\pi$ and Arc-Length",
   arXiv:2104.09788 (v1), https://arxiv.org/abs/2104.09788. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09788.CavexMeasures
public import Papers.arxiv_2104_09788.PartitionRefinement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rectification of Cavex Segments and Secant/Tangent Convergence

Formalizes Lemma 3, Theorem 2, and Corollaries 2–4 of Section 4 of
Joseph Amal Nathan, *"$\pi$ and Arc-Length"* (`arXiv:2104.09788v1`).

## Main declarations

- `slopeAt_continuousOn_of_cavex`, `tendsto_secantSlope_and_tangentSlope_of_cavex`,
  `strictMono_angles_of_strictCavex`: Lemma 3 (`Fig-4.pdf`), showing secant and
  tangent lines converge to the tangent at $P$.
- `tangentMeasure_sub_secantMeasure_le`: global excess bound
  $0 \le T(f, \Omega) - S(f, \Omega) \le \mathrm{mesh}(\Omega) |f'(d) - f'(c)|$.
- `cavex_rectifiable_and_sandwich`, `cavex_arcLength_eq_sSup_sInf`,
  `cavex_tendsto_measures_of_mesh_zero`: Theorem 2.
- `cavex_rectifiable_and_strict_sandwich`: Corollary 2.
- `cavex_arcLength_eq_sSup_secantMeasure`: Corollary 3.
- `chord_le_cavex_arcLength`, `chord_lt_strictCavex_arcLength`, `limit_sin_div_x_eq_one`:
  Corollary 4 and its trigonometric limit application.

## Source correspondence

- Lemma 3 (`pi-rnl-rev_3.tex:127-140`, `Fig-4.pdf`).
- Theorem 2 (`pi-rnl-rev_3.tex:141-146`).
- Corollaries 2–4 (`pi-rnl-rev_3.tex:148-167`).

## Formalization notes

- Theorem 2 implicitly assumes the mesh of the nested partition sequence tends to zero (otherwise a
  sequence refining only half the interval fails to shrink every subinterval); we state vanishing
  mesh `Tendsto (fun n ↦ partitionMesh (Ω n)) atTop (𝓝 0)` explicitly.
- Strict inequalities in Corollaries 2 and 4 require strict convexity/concavity; we prove both
  non-strict and strict versions.
-/

public section

namespace Papers.arxiv_2104_09788

open Real Filter Topology Set

/-! ### Lemma 3: Slope Continuity and Convergence of Secants and Tangents -/

/-- On a cavex segment $[c, d]$, `slopeAt f c d` is monotone (for convex) or antitone (for
concave). -/
lemma slopeAt_mono_or_anti {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d) :
    MonotoneOn (slopeAt f c d) (Set.Icc c d) ∨ AntitoneOn (slopeAt f c d) (Set.Icc c d) := by
  rcases hf.2.1 with hconv | hconc
  · left
    intro u hu v hv huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · obtain ⟨h1, h2⟩ := convex_slope_bounds hconv hf.2.2 hu hv hlt
      exact h1.trans h2
  · right
    intro u hu v hv huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · obtain ⟨h1, h2⟩ := concave_slope_bounds hconc hf.2.2 hu hv hlt
      exact h1.trans h2

/-- Helper: a monotone differentiable function on $[c, d]$ has continuous `derivWithin` on
$[c, d]$. -/
private lemma continuousOn_slopeAt_of_convex {f : ℝ → ℝ} {c d : ℝ} (_hcd : c < d)
    (hconv : ConvexOn ℝ (Set.Icc c d) f) (hdiff : DifferentiableOn ℝ f (Set.Icc c d)) :
    ContinuousOn (slopeAt f c d) (Set.Icc c d) := by
  intro x₀ hx₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hmono : MonotoneOn (slopeAt f c d) (Set.Icc c d) := by
    intro u hu v hv huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · obtain ⟨h1, h2⟩ := convex_slope_bounds hconv hdiff hu hv hlt
      exact h1.trans h2
  have hderiv := (hdiff x₀ hx₀).hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds] at hderiv
  obtain ⟨δ₀, hδ₀, hball⟩ := hderiv ε hε
  have hleft : ∃ δ₁ > 0, ∀ y ∈ Set.Icc c d, x₀ - δ₁ < y → y ≤ x₀ →
      slopeAt f c d x₀ - ε < slopeAt f c d y := by
    by_cases hcx : c = x₀
    · refine ⟨1, zero_lt_one, fun y hy _ hyx ↦ ?_⟩
      have : y = x₀ := le_antisymm hyx (hcx ▸ hy.1)
      subst this; linarith
    · have hlt : c < x₀ := lt_of_le_of_ne hx₀.1 hcx
      let d₁ := min (x₀ - c) (δ₀ / 2)
      have hd₁ : 0 < d₁ := lt_min (sub_pos.mpr hlt) (half_pos hδ₀)
      let t₁ := x₀ - d₁
      have ht₁_mem : t₁ ∈ Set.Icc c d :=
        ⟨by linarith [min_le_left (x₀ - c) (δ₀ / 2)], by linarith [hx₀.2]⟩
      have ht₁_lt : t₁ < x₀ := by dsimp [t₁]; linarith
      have ht₁_dist : dist t₁ x₀ < δ₀ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt)]
        linarith [min_le_right (x₀ - c) (δ₀ / 2)]
      have hsec := hball ⟨ht₁_mem, ht₁_lt.ne⟩ ht₁_dist
      rw [Real.dist_eq, slope_def_field] at hsec
      have hsec_gt : slopeAt f c d x₀ - ε < (f x₀ - f t₁) / (x₀ - t₁) := by
        rw [← neg_sub (f t₁) (f x₀), ← neg_sub t₁ x₀, neg_div_neg_eq]
        change derivWithin f (Set.Icc c d) x₀ - ε < (f t₁ - f x₀) / (t₁ - x₀)
        linarith [(abs_sub_lt_iff.mp hsec).2]
      have hcont_l : ContinuousWithinAt (fun y ↦ (f y - f t₁) / (y - t₁)) (Set.Icc c d) x₀ := by
        refine ((hdiff.continuousOn x₀ hx₀).sub continuousWithinAt_const).div
          (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr ht₁_lt.ne')
      have hopen : ∀ᶠ y in 𝓝[Set.Icc c d] x₀,
          slopeAt f c d x₀ - ε < (f y - f t₁) / (y - t₁) ∧ t₁ < y :=
        (hcont_l.eventually (eventually_gt_nhds hsec_gt)).and
          (continuousWithinAt_id.eventually (eventually_gt_nhds ht₁_lt))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hopen
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hopen
      refine ⟨δ₁, hδ₁, fun y hy hylt hyx ↦ ?_⟩
      rcases eq_or_lt_of_le hyx with hy_eq | hy_lt
      · rw [hy_eq]; linarith
      · have hdist_y : dist y x₀ < δ₁ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]; linarith
        obtain ⟨hgt_y, ht₁y⟩ := hδ₁_spec hdist_y hy
        exact hgt_y.trans_le (convex_slope_bounds hconv hdiff ht₁_mem hy ht₁y).2
  have hright : ∃ δ₂ > 0, ∀ y ∈ Set.Icc c d, x₀ ≤ y → y < x₀ + δ₂ →
      slopeAt f c d y < slopeAt f c d x₀ + ε := by
    by_cases hxd : x₀ = d
    · refine ⟨1, zero_lt_one, fun y hy hyx _ ↦ ?_⟩
      have : y = x₀ := le_antisymm (hxd ▸ hy.2) hyx
      subst this; linarith
    · have hlt : x₀ < d := lt_of_le_of_ne hx₀.2 hxd
      let d₂ := min (d - x₀) (δ₀ / 2)
      have hd₂ : 0 < d₂ := lt_min (sub_pos.mpr hlt) (half_pos hδ₀)
      let t₂ := x₀ + d₂
      have ht₂_mem : t₂ ∈ Set.Icc c d :=
        ⟨by linarith [hx₀.1], by linarith [min_le_left (d - x₀) (δ₀ / 2)]⟩
      have ht₂_gt : x₀ < t₂ := by dsimp [t₂]; linarith
      have ht₂_dist : dist t₂ x₀ < δ₀ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂_gt)]
        linarith [min_le_right (d - x₀) (δ₀ / 2)]
      have hsec := hball ⟨ht₂_mem, ht₂_gt.ne'⟩ ht₂_dist
      rw [Real.dist_eq, slope_def_field] at hsec
      have hsec_lt : (f t₂ - f x₀) / (t₂ - x₀) < slopeAt f c d x₀ + ε := by
        change (f t₂ - f x₀) / (t₂ - x₀) < derivWithin f (Set.Icc c d) x₀ + ε
        linarith [(abs_sub_lt_iff.mp hsec).1]
      have hcont_r : ContinuousWithinAt (fun y ↦ (f t₂ - f y) / (t₂ - y)) (Set.Icc c d) x₀ := by
        refine (continuousWithinAt_const.sub (hdiff.continuousOn x₀ hx₀)).div
          (continuousWithinAt_const.sub continuousWithinAt_id) (sub_ne_zero.mpr ht₂_gt.ne')
      have hopen : ∀ᶠ y in 𝓝[Set.Icc c d] x₀,
          (f t₂ - f y) / (t₂ - y) < slopeAt f c d x₀ + ε ∧ y < t₂ :=
        (hcont_r.eventually (eventually_lt_nhds hsec_lt)).and
          (continuousWithinAt_id.eventually (eventually_lt_nhds ht₂_gt))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hopen
      obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := hopen
      refine ⟨δ₂, hδ₂, fun y hy hyx hygt ↦ ?_⟩
      rcases eq_or_lt_of_le hyx with hy_eq | hx_lt
      · rw [← hy_eq]; linarith
      · have hdist_y : dist y x₀ < δ₂ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx_lt)]; linarith
        obtain ⟨hlt_y, hyt₂⟩ := hδ₂_spec hdist_y hy
        exact (convex_slope_bounds hconv hdiff hy ht₂_mem hyt₂).1.trans_lt hlt_y
  obtain ⟨δ₁, hδ₁, hl⟩ := hleft
  obtain ⟨δ₂, hδ₂, hr⟩ := hright
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have h1 : x₀ - δ₁ < y := by linarith [min_le_left δ₁ δ₂]
  have h2 : y < x₀ + δ₂ := by linarith [min_le_right δ₁ δ₂]
  rcases le_total y x₀ with hyx | hxy
  · exact ⟨by linarith [hl y hy h1 hyx], by linarith [hmono hy hx₀ hyx]⟩
  · exact ⟨by linarith [hmono hx₀ hy hxy], by linarith [hr y hy hxy h2]⟩

/-- Continuity of the tangent slope $f'(x)$ along any cavex segment $[c, d]$. -/
theorem slopeAt_continuousOn_of_cavex {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d) :
    ContinuousOn (slopeAt f c d) (Set.Icc c d) := by
  rcases hf.2.1 with hconv | hconc
  · exact continuousOn_slopeAt_of_convex hf.1 hconv hf.2.2
  · have hdiff_neg : DifferentiableOn ℝ (-f) (Set.Icc c d) := hf.2.2.neg
    have hneg := continuousOn_slopeAt_of_convex hf.1 hconc.neg hdiff_neg
    have heq : Set.EqOn (slopeAt f c d) (fun x ↦ -slopeAt (-f) c d x) (Set.Icc c d) := by
      intro x hx
      have hsl : slopeAt (-f) c d x = -slopeAt f c d x :=
        ((hf.2.2 x hx).hasDerivWithinAt.neg).derivWithin (uniqueDiffOn_Icc hf.1 x hx)
      change slopeAt f c d x = -slopeAt (-f) c d x
      rw [hsl, neg_neg]
    exact hneg.neg.congr heq

/-- Lemma 3 (`Fig-4.pdf`): as a point $R_n = (x_n, f(x_n))$ on a cavex segment
approaches $P = (x_0, f(x_0))$ ($x_n \to x_0$, $x_n \ne x_0$), both the tangent slope $f'(x_n)$
and the secant slope $\frac{f(x_n) - f(x_0)}{x_n - x_0}$ converge to $f'(x_0)$, and the tangent
angle $\alpha_n = \arctan(f'(x_n))$ and secant angle $\beta_n = \arctan((f(x_n) - f(x_0)) /
(x_n - x_0))$ converge to $\theta = \arctan(f'(x_0))$. -/
theorem tendsto_secantSlope_and_tangentSlope_of_cavex {f : ℝ → ℝ} {c d : ℝ}
    (hf : IsCavexOn f c d) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc c d) {x : ℕ → ℝ}
    (hx_mem : ∀ n, x n ∈ Set.Icc c d) (hx_ne : ∀ n, x n ≠ x₀)
    (hx_tend : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ slopeAt f c d (x n)) atTop (𝓝 (slopeAt f c d x₀)) ∧
      Tendsto (fun n ↦ (f (x n) - f x₀) / (x n - x₀)) atTop (𝓝 (slopeAt f c d x₀)) ∧
      Tendsto (fun n ↦ Real.arctan (slopeAt f c d (x n))) atTop
        (𝓝 (Real.arctan (slopeAt f c d x₀))) ∧
      Tendsto (fun n ↦ Real.arctan ((f (x n) - f x₀) / (x n - x₀))) atTop
        (𝓝 (Real.arctan (slopeAt f c d x₀))) := by
  have hx_nhds : Tendsto x atTop (𝓝[Set.Icc c d] x₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend
      (Eventually.of_forall hx_mem)
  have ht : Tendsto (fun n ↦ slopeAt f c d (x n)) atTop (𝓝 (slopeAt f c d x₀)) :=
    (slopeAt_continuousOn_of_cavex hf x₀ hx₀).tendsto.comp hx_nhds
  have hs : Tendsto (fun n ↦ (f (x n) - f x₀) / (x n - x₀)) atTop (𝓝 (slopeAt f c d x₀)) := by
    have hderiv := (hf.2.2 x₀ hx₀).hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope] at hderiv
    have hx_nhds' : Tendsto x atTop (𝓝[Set.Icc c d \ {x₀}] x₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend
        (Eventually.of_forall fun n ↦ ⟨hx_mem n, hx_ne n⟩)
    rw [slopeAt_def]
    have hcomp := hderiv.comp hx_nhds'
    convert hcomp using 1
    ext n
    simp only [Function.comp_apply, slope_def_field]
  exact ⟨ht, hs, (Real.continuous_arctan.tendsto _).comp ht,
    (Real.continuous_arctan.tendsto _).comp hs⟩

/-- Strict monotonicity of the angles $\alpha_n, \beta_n$ and slopes $\tan \alpha_n, \tan \beta_n$
in Lemma 3 (`Fig-4.pdf`) when $x_n$ approaches $x_0$ strictly monotonically on a strictly cavex
segment. -/
theorem strictMono_angles_of_strictCavex {f : ℝ → ℝ} {c d : ℝ} (hf : IsStrictCavexOn f c d)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc c d) {x : ℕ → ℝ} (hx_mem : ∀ n, x n ∈ Set.Icc c d)
    (hx_lt : ∀ n, x n < x₀) (hx_mono : StrictMono x) :
    (StrictMono (fun n ↦ slopeAt f c d (x n)) ∧
      StrictMono (fun n ↦ (f (x n) - f x₀) / (x n - x₀)) ∧
      StrictMono (fun n ↦ Real.arctan (slopeAt f c d (x n))) ∧
      StrictMono (fun n ↦ Real.arctan ((f (x n) - f x₀) / (x n - x₀)))) ∨
    (StrictAnti (fun n ↦ slopeAt f c d (x n)) ∧
      StrictAnti (fun n ↦ (f (x n) - f x₀) / (x n - x₀)) ∧
      StrictAnti (fun n ↦ Real.arctan (slopeAt f c d (x n))) ∧
      StrictAnti (fun n ↦ Real.arctan ((f (x n) - f x₀) / (x n - x₀)))) := by
  have heq_slope : ∀ n, (f (x n) - f x₀) / (x n - x₀) = (f x₀ - f (x n)) / (x₀ - x n) := by
    intro n; rw [← neg_sub (f x₀) (f (x n)), ← neg_sub x₀ (x n), neg_div_neg_eq]
  rcases hf.2.1 with hconv | hconc
  · left
    have hsm1 : StrictMono (fun n ↦ slopeAt f c d (x n)) := by
      intro m n hmn
      obtain ⟨h1, h2⟩ := strictConvex_slope_bounds hconv hf.2.2 (hx_mem m) (hx_mem n) (hx_mono hmn)
      exact h1.trans h2
    have hsm2 : StrictMono (fun n ↦ (f (x n) - f x₀) / (x n - x₀)) := by
      intro m n hmn
      dsimp only
      rw [heq_slope m, heq_slope n]
      have h1 := (strictConvex_slope_bounds hconv hf.2.2 (hx_mem m) (hx_mem n) (hx_mono hmn)).2
      have h2 := (strictConvex_slope_bounds hconv hf.2.2 (hx_mem n) hx₀ (hx_lt n)).1
      have hlt_mn : 0 < x n - x m := sub_pos.mpr (hx_mono hmn)
      have hlt_n0 : 0 < x₀ - x n := sub_pos.mpr (hx_lt n)
      have hlt_m0 : 0 < x₀ - x m := sub_pos.mpr ((hx_mono hmn).trans (hx_lt n))
      have hsl : (f (x n) - f (x m)) / (x n - x m) < (f x₀ - f (x n)) / (x₀ - x n) := h1.trans h2
      rw [div_lt_div_iff₀ hlt_mn hlt_n0] at hsl
      rw [div_lt_div_iff₀ hlt_m0 hlt_n0]
      nlinarith
    exact ⟨hsm1, hsm2, Real.arctan_strictMono.comp hsm1, Real.arctan_strictMono.comp hsm2⟩
  · right
    have hsa1 : StrictAnti (fun n ↦ slopeAt f c d (x n)) := by
      intro m n hmn
      obtain ⟨h1, h2⟩ := strictConcave_slope_bounds hconc hf.2.2 (hx_mem m) (hx_mem n) (hx_mono hmn)
      exact h1.trans h2
    have hsa2 : StrictAnti (fun n ↦ (f (x n) - f x₀) / (x n - x₀)) := by
      intro m n hmn
      dsimp only
      rw [heq_slope m, heq_slope n]
      have h1 := (strictConcave_slope_bounds hconc hf.2.2 (hx_mem m) (hx_mem n) (hx_mono hmn)).1
      have h2 := (strictConcave_slope_bounds hconc hf.2.2 (hx_mem n) hx₀ (hx_lt n)).2
      have hlt_mn : 0 < x n - x m := sub_pos.mpr (hx_mono hmn)
      have hlt_n0 : 0 < x₀ - x n := sub_pos.mpr (hx_lt n)
      have hlt_m0 : 0 < x₀ - x m := sub_pos.mpr ((hx_mono hmn).trans (hx_lt n))
      have hsl : (f x₀ - f (x n)) / (x₀ - x n) < (f (x n) - f (x m)) / (x n - x m) := h2.trans h1
      rw [div_lt_div_iff₀ hlt_n0 hlt_mn] at hsl
      rw [div_lt_div_iff₀ hlt_n0 hlt_m0]
      nlinarith
    exact ⟨hsa1, hsa2, fun _ _ h ↦ Real.arctan_strictMono (hsa1 h),
      fun _ _ h ↦ Real.arctan_strictMono (hsa2 h)⟩

/-! ### Global Excess Bound and Theorem 2 -/

/-- Helper: $x \mapsto \sqrt{1 + x^2}$ is 1-Lipschitz on $\mathbb{R}$. -/
private lemma abs_sqrt_one_add_sq_sub_le (a b : ℝ) :
    |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| ≤ |a - b| := by
  have ha : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsum : 0 < Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2) := add_pos ha hb
  have hprod : (Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)) *
      (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) = (a - b) * (a + b) := by
    have h1 : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (1 + b ^ 2) ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
    linarith [show (Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)) *
      (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) =
      Real.sqrt (1 + a ^ 2) ^ 2 - Real.sqrt (1 + b ^ 2) ^ 2 by ring]
  have habs_prod : |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| *
      (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) = |a - b| * |a + b| := by
    rw [← abs_of_pos hsum, ← abs_mul, hprod, abs_mul]
  have hle_den : |a + b| ≤ Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2) := by
    have ha1 : |a| ≤ Real.sqrt (1 + a ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have hb1 : |b| ≤ Real.sqrt (1 + b ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    exact (abs_add_le a b).trans (add_le_add ha1 hb1)
  nlinarith [abs_nonneg (Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)), abs_nonneg (a - b)]

/-- Global excess bound: for any cavex segment $f$ on $[c, d]$ and any partition $\Omega$,
$0 \le T(f, \Omega) - S(f, \Omega) \le \mathrm{mesh}(\Omega) |f'(d) - f'(c)|$. -/
theorem tangentMeasure_sub_secantMeasure_le {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d)
    (Ω : IntervalPartition c d) :
    0 ≤ tangentMeasure f Ω - secantMeasure f Ω ∧
      tangentMeasure f Ω - secantMeasure f Ω ≤
        partitionMesh Ω * |slopeAt f c d d - slopeAt f c d c| := by
  refine ⟨sub_nonneg.mpr (secantMeasure_le_tangentMeasure f Ω), ?_⟩
  have hterm : ∀ j : Fin Ω.steps,
      tangentChordLen f c d (Ω.pts j.castSucc) (Ω.pts j.succ) -
        dist (graphCurve f (Ω.pts j.castSucc)) (graphCurve f (Ω.pts j.succ)) ≤
        partitionMesh Ω *
          |slopeAt f c d (Ω.pts j.succ) - slopeAt f c d (Ω.pts j.castSucc)| := by
    intro j
    set u := Ω.pts j.castSucc
    set v := Ω.pts j.succ
    have hu := Ω.pts_mem_Icc j.castSucc
    have hv := Ω.pts_mem_Icc j.succ
    have huv : u < v := Ω.strictMono (@Fin.castSucc_lt_succ _ j)
    have hdx : 0 < v - u := sub_pos.mpr huv
    set m₁ := slopeAt f c d u
    set m₂ := slopeAt f c d v
    set mbar := (f v - f u) / (v - u)
    obtain ⟨huV, hVv, _, _, htV⟩ := tangentMeet_properties hf hu hv huv
    set V := tangentMeet f c d u v
    have hsV : dist (graphCurve f u) (graphCurve f v) = (v - u) * Real.sqrt (1 + mbar ^ 2) := by
      rw [dist_graphCurve]
      have hfy : f v - f u = mbar * (v - u) := (div_eq_iff hdx.ne').mp rfl
      have hsq : (u - v) ^ 2 + (f u - f v) ^ 2 = (v - u) ^ 2 * (1 + mbar ^ 2) := by
        have : f u - f v = -mbar * (v - u) := by linarith
        rw [this]; ring
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdx.le]
    have hm_between : |m₁ - mbar| ≤ |m₂ - m₁| ∧ |m₂ - mbar| ≤ |m₂ - m₁| := by
      rcases hf.2.1 with hconv | hconc
      · obtain ⟨h1, h2⟩ := convex_slope_bounds hconv hf.2.2 hu hv huv
        rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonneg (sub_nonneg.mpr h2),
          abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨h1, h2⟩ := concave_slope_bounds hconc hf.2.2 hu hv huv
        rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonpos (sub_nonpos.mpr h1),
          abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
        exact ⟨by linarith, by linarith⟩
    have hd1 : Real.sqrt (1 + m₁ ^ 2) - Real.sqrt (1 + mbar ^ 2) ≤ |m₂ - m₁| :=
      (le_abs_self _).trans ((abs_sqrt_one_add_sq_sub_le m₁ mbar).trans hm_between.1)
    have hd2 : Real.sqrt (1 + m₂ ^ 2) - Real.sqrt (1 + mbar ^ 2) ≤ |m₂ - m₁| :=
      (le_abs_self _).trans ((abs_sqrt_one_add_sq_sub_le m₂ mbar).trans hm_between.2)
    have hsplit : (v - u) * Real.sqrt (1 + mbar ^ 2) =
        (V 0 - u) * Real.sqrt (1 + mbar ^ 2) + (v - V 0) * Real.sqrt (1 + mbar ^ 2) := by ring
    have hmesh : v - u ≤ partitionMesh Ω :=
      Finset.le_sup' (fun k : Fin Ω.steps ↦ Ω.pts k.succ - Ω.pts k.castSucc) (Finset.mem_univ j)
    calc
      tangentChordLen f c d u v - dist (graphCurve f u) (graphCurve f v)
          = (V 0 - u) * (Real.sqrt (1 + m₁ ^ 2) - Real.sqrt (1 + mbar ^ 2)) +
              (v - V 0) * (Real.sqrt (1 + m₂ ^ 2) - Real.sqrt (1 + mbar ^ 2)) := by
            rw [htV, hsV, hsplit]; ring
      _ ≤ (V 0 - u) * |m₂ - m₁| + (v - V 0) * |m₂ - m₁| :=
            add_le_add (mul_le_mul_of_nonneg_left hd1 (sub_nonneg.mpr huV))
              (mul_le_mul_of_nonneg_left hd2 (sub_nonneg.mpr hVv))
      _ = (v - u) * |m₂ - m₁| := by ring
      _ ≤ partitionMesh Ω * |m₂ - m₁| :=
            mul_le_mul_of_nonneg_right hmesh (abs_nonneg _)
  have htel : ∑ j : Fin Ω.steps,
      |slopeAt f c d (Ω.pts j.succ) - slopeAt f c d (Ω.pts j.castSucc)| =
      |slopeAt f c d d - slopeAt f c d c| := by
    rcases slopeAt_mono_or_anti hf with hmono | hanti
    · have habs : ∀ j : Fin Ω.steps,
          |slopeAt f c d (Ω.pts j.succ) - slopeAt f c d (Ω.pts j.castSucc)| =
            slopeAt f c d (Ω.pts j.succ) - slopeAt f c d (Ω.pts j.castSucc) := fun j ↦
        abs_of_nonneg (sub_nonneg.mpr (hmono (Ω.pts_mem_Icc j.castSucc) (Ω.pts_mem_Icc j.succ)
          (Ω.strictMono.monotone (Fin.castSucc_le_succ j))))
      simp_rw [habs]
      rw [Ω.sum_sub_eq (slopeAt f c d),
        abs_of_nonneg (sub_nonneg.mpr (hmono ⟨le_rfl, hf.1.le⟩ ⟨hf.1.le, le_rfl⟩ hf.1.le))]
    · have habs : ∀ j : Fin Ω.steps,
          |slopeAt f c d (Ω.pts j.succ) - slopeAt f c d (Ω.pts j.castSucc)| =
            -(slopeAt f c d (Ω.pts j.succ) - slopeAt f c d (Ω.pts j.castSucc)) := fun j ↦
        abs_of_nonpos (sub_nonpos.mpr (hanti (Ω.pts_mem_Icc j.castSucc) (Ω.pts_mem_Icc j.succ)
          (Ω.strictMono.monotone (Fin.castSucc_le_succ j))))
      simp_rw [habs, Finset.sum_neg_distrib]
      rw [Ω.sum_sub_eq (slopeAt f c d),
        abs_of_nonpos (sub_nonpos.mpr (hanti ⟨le_rfl, hf.1.le⟩ ⟨hf.1.le, le_rfl⟩ hf.1.le))]
  rw [tangentMeasure_def, secantMeasure_def, polygonalLength_def, ← Finset.sum_sub_distrib]
  calc
    ∑ j : Fin Ω.steps,
        (tangentChordLen f c d (Ω.pts j.castSucc) (Ω.pts j.succ) -
          dist (graphCurve f (Ω.pts j.castSucc)) (graphCurve f (Ω.pts j.succ)))
        ≤ ∑ j : Fin Ω.steps,
            partitionMesh Ω *
              |slopeAt f c d (Ω.pts j.succ) - slopeAt f c d (Ω.pts j.castSucc)| :=
          Finset.sum_le_sum fun j _ ↦ hterm j
    _ = partitionMesh Ω *
          ∑ j : Fin Ω.steps,
            |slopeAt f c d (Ω.pts j.succ) - slopeAt f c d (Ω.pts j.castSucc)| := by
          rw [Finset.mul_sum]
    _ = partitionMesh Ω * |slopeAt f c d d - slopeAt f c d c| := by rw [htel]

/-- Trivial one-interval partition $\{c < d\}$ of $[c, d]$. -/
def trivialPartition (c d : ℝ) (hcd : c < d) : IntervalPartition c d where
  steps := 1
  steps_pos := zero_lt_one
  pts := ![c, d]
  strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact hcd
  left_eq := rfl
  right_eq := rfl

/-- Regular $n$-subinterval partition $c + j \frac{d - c}{n}$ ($n \ge 1$) of $[c, d]$. -/
@[expose] noncomputable def regularPartition (c d : ℝ) (hcd : c < d) (n : ℕ) (hn : 0 < n) :
    IntervalPartition c d where
  steps := n
  steps_pos := hn
  pts := fun i ↦ c + (i.1 : ℝ) * ((d - c) / (n : ℝ))
  strictMono := by
    intro a b hab
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hstep : 0 < (d - c) / (n : ℝ) := div_pos (sub_pos.mpr hcd) hn0
    have hab' : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr hab
    nlinarith
  left_eq := by simp
  right_eq := by
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    simp only [Fin.val_last]
    field_simp [hn0]
    ring

lemma regularPartition_pts (c d : ℝ) (hcd : c < d) (n : ℕ) (hn : 0 < n)
    (i : Fin ((regularPartition c d hcd n hn).steps + 1)) :
    (regularPartition c d hcd n hn).pts i = c + (i.1 : ℝ) * ((d - c) / (n : ℝ)) := rfl

lemma partitionMesh_regularPartition (c d : ℝ) (hcd : c < d) (n : ℕ) (hn : 0 < n) :
    partitionMesh (regularPartition c d hcd n hn) = (d - c) / (n : ℝ) := by
  rw [partitionMesh_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [regularPartition_pts, regularPartition_pts]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    linarith
  · have h0 : 0 < (regularPartition c d hcd n hn).steps := hn
    have hle := Finset.le_sup' (f := fun j : Fin (regularPartition c d hcd n hn).steps ↦
        (regularPartition c d hcd n hn).pts j.succ - (regularPartition c d hcd n hn).pts j.castSucc)
      (Finset.mem_univ (⟨0, h0⟩ : Fin (regularPartition c d hcd n hn).steps))
    rw [regularPartition_pts, regularPartition_pts] at hle
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_zero, zero_add,
      Nat.cast_one, zero_mul, add_zero, one_mul, add_sub_cancel_left] at hle
    exact hle

/-- Common refinement of two partitions $\Omega_1, \Omega_2$ of $[c, d]$. -/
noncomputable def commonRefinement {c d : ℝ} (Ω₁ Ω₂ : IntervalPartition c d) :
    IntervalPartition c d := by
  classical
  let S : Finset ℝ := Finset.image Ω₁.pts Finset.univ ∪ Finset.image Ω₂.pts Finset.univ
  have hsub : (Finset.image Ω₁.pts Finset.univ) ⊆ S := Finset.subset_union_left
  have hcard1 : (Finset.image Ω₁.pts Finset.univ).card = Ω₁.steps + 1 := by
    rw [Finset.card_image_of_injective _ Ω₁.strictMono.injective, Finset.card_fin]
  have hcard_ge : 2 ≤ S.card := by
    have := Ω₁.steps_pos
    linarith [Finset.card_le_card hsub]
  let m := S.card - 1
  have hm_pos : 0 < m := by omega
  have hm_eq : S.card = m + 1 := by omega
  let emb := S.orderEmbOfFin hm_eq
  have hS_sub : (S : Set ℝ) ⊆ Set.Icc c d := by
    intro x hx
    simp only [S, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Ω₁.pts_mem_Icc i
    · exact Ω₂.pts_mem_Icc j
  have hemb0 : emb 0 = c := by
    apply le_antisymm
    · have hcS : c ∈ S := by
        apply hsub; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Ω₁.left_eq⟩
      let qc := (S.orderIsoOfFin hm_eq).symm ⟨c, hcS⟩
      have h0 : emb 0 ≤ emb ⟨qc.1, qc.2⟩ := emb.monotone (Fin.zero_le _)
      exact h0.trans_eq (congrArg Subtype.val ((S.orderIsoOfFin hm_eq).apply_symm_apply ⟨c, hcS⟩))
    · exact (hS_sub (Finset.orderEmbOfFin_mem S hm_eq 0)).1
  have hemb_last : emb (Fin.last m) = d := by
    apply le_antisymm
    · exact (hS_sub (Finset.orderEmbOfFin_mem S hm_eq (Fin.last m))).2
    · have hdS : d ∈ S := by
        apply hsub; exact Finset.mem_image.mpr ⟨Fin.last Ω₁.steps, Finset.mem_univ _, Ω₁.right_eq⟩
      let qd := (S.orderIsoOfFin hm_eq).symm ⟨d, hdS⟩
      have h1 : emb ⟨qd.1, qd.2⟩ ≤ emb (Fin.last m) := emb.monotone (Fin.le_last _)
      exact (congrArg Subtype.val
        ((S.orderIsoOfFin hm_eq).apply_symm_apply ⟨d, hdS⟩)).symm.trans_le h1
  exact {
    steps := m
    steps_pos := hm_pos
    pts := emb
    strictMono := emb.strictMono
    left_eq := hemb0
    right_eq := hemb_last
  }

lemma refines_commonRefinement {c d : ℝ} (Ω₁ Ω₂ : IntervalPartition c d) :
    refines Ω₁ (commonRefinement Ω₁ Ω₂) ∧ refines Ω₂ (commonRefinement Ω₁ Ω₂) := by
  classical
  let S : Finset ℝ := Finset.image Ω₁.pts Finset.univ ∪ Finset.image Ω₂.pts Finset.univ
  have hsub : (Finset.image Ω₁.pts Finset.univ) ⊆ S := Finset.subset_union_left
  have hcard1 : (Finset.image Ω₁.pts Finset.univ).card = Ω₁.steps + 1 := by
    rw [Finset.card_image_of_injective _ Ω₁.strictMono.injective, Finset.card_fin]
  have hcard_ge : 2 ≤ S.card := by
    have := Ω₁.steps_pos
    linarith [Finset.card_le_card hsub]
  have hm_eq : S.card = (S.card - 1) + 1 := by omega
  have hpts_eq : (commonRefinement Ω₁ Ω₂).pts = S.orderEmbOfFin hm_eq := rfl
  rw [refines_def, refines_def, hpts_eq]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    have hxS : Ω₁.pts i ∈ S := by simp [S]
    let q := (S.orderIsoOfFin hm_eq).symm ⟨Ω₁.pts i, hxS⟩
    exact ⟨⟨q.1, q.2⟩,
      congrArg Subtype.val ((S.orderIsoOfFin hm_eq).apply_symm_apply ⟨Ω₁.pts i, hxS⟩)⟩
  · rintro _ ⟨j, rfl⟩
    have hxS : Ω₂.pts j ∈ S := by simp [S]
    let q := (S.orderIsoOfFin hm_eq).symm ⟨Ω₂.pts j, hxS⟩
    exact ⟨⟨q.1, q.2⟩,
      congrArg Subtype.val ((S.orderIsoOfFin hm_eq).apply_symm_apply ⟨Ω₂.pts j, hxS⟩)⟩

/-- Any two partitions $\Omega_1, \Omega_2$ of a cavex segment satisfy
$S(\Omega_1) \le T(\Omega_2)$. -/
theorem secantMeasure_le_tangentMeasure_any {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d)
    (Ω₁ Ω₂ : IntervalPartition c d) :
    secantMeasure f Ω₁ ≤ tangentMeasure f Ω₂ := by
  let Ω := commonRefinement Ω₁ Ω₂
  obtain ⟨h1, h2⟩ := refines_commonRefinement Ω₁ Ω₂
  calc
    secantMeasure f Ω₁ ≤ secantMeasure f Ω := (measures_mono_of_refines hf h1).1
    _ ≤ tangentMeasure f Ω := secantMeasure_le_tangentMeasure f Ω
    _ ≤ tangentMeasure f Ω₂ := (measures_mono_of_refines hf h2).2

/-- Theorem 2 (part 1) & Corollary 2: every cavex segment is
rectifiable, and its arc-length $\mathcal{L}$ satisfies $S(\Omega) \le \mathcal{L} \le T(\Omega)$
for every partition $\Omega$ (with strict inequalities under `IsStrictCavexOn`). -/
theorem cavex_rectifiable_and_sandwich {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d) :
    IsRectifiableGraph f c d ∧
      ∀ Ω : IntervalPartition c d,
        secantMeasure f Ω ≤ graphArcLength f c d ∧ graphArcLength f c d ≤ tangentMeasure f Ω := by
  let Ω₀ := trivialPartition c d hf.1
  have hrect : IsRectifiableGraph f c d := by
    rw [isRectifiableGraph_iff_exists_bound hf.1]
    refine ⟨tangentMeasure f Ω₀ + 1, ?_, fun Ω ↦ ?_⟩
    · have h0 : 0 ≤ secantMeasure f Ω₀ := by
        rw [secantMeasure_def, polygonalLength_def]
        exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
      linarith [secantMeasure_le_tangentMeasure_any hf Ω₀ Ω₀]
    · have hle := secantMeasure_le_tangentMeasure_any hf Ω Ω₀
      rw [secantMeasure_def] at hle
      linarith
  refine ⟨hrect, fun Ω ↦ ⟨polygonalLength_le_graphArcLength hrect Ω, ?_⟩⟩
  rw [graphArcLength_def]
  have hle_enn :
      eVariationOn (graphCurve f) (Set.Icc c d) ≤ ENNReal.ofReal (tangentMeasure f Ω) := by
    rw [eVariationOn.eVariationOn_eq_strictMonoOn]
    apply iSup_le
    rintro ⟨n, u, hu_mono, hu_mem⟩
    simp only
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · let S : Finset ℝ :=
        insert c (insert d (Finset.image (fun i : Fin (n + 1) ↦ u i) Finset.univ))
      have hS_sub : (S : Set ℝ) ⊆ Set.Icc c d := by
        intro x hx
        simp only [S, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Set.mem_insert_iff, Set.mem_range] at hx
        rcases hx with rfl | rfl | ⟨i, rfl⟩
        · exact ⟨le_rfl, hf.1.le⟩
        · exact ⟨hf.1.le, le_rfl⟩
        · exact hu_mem i (Nat.lt_succ_iff.mp i.2)
      have hS_card : 2 ≤ S.card := by
        have hsub : ({c, d} : Finset ℝ) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [S]
        linarith [Finset.card_le_card hsub, Finset.card_pair hf.1.ne]
      let m := S.card - 1
      have hm_pos : 0 < m := by omega
      have hm_eq : S.card = m + 1 := by omega
      let emb := S.orderEmbOfFin hm_eq
      have hemb0 : emb 0 = c := by
        apply le_antisymm
        · have hcS : c ∈ S := by simp [S]
          let qc := (S.orderIsoOfFin hm_eq).symm ⟨c, hcS⟩
          have h0 : emb 0 ≤ emb ⟨qc.1, qc.2⟩ := emb.monotone (Fin.zero_le _)
          exact h0.trans_eq
            (congrArg Subtype.val ((S.orderIsoOfFin hm_eq).apply_symm_apply ⟨c, hcS⟩))
        · exact (hS_sub (Finset.orderEmbOfFin_mem S hm_eq 0)).1
      have hemb_last : emb (Fin.last m) = d := by
        apply le_antisymm
        · exact (hS_sub (Finset.orderEmbOfFin_mem S hm_eq (Fin.last m))).2
        · have hdS : d ∈ S := by simp [S]
          let qd := (S.orderIsoOfFin hm_eq).symm ⟨d, hdS⟩
          have h1 : emb ⟨qd.1, qd.2⟩ ≤ emb (Fin.last m) := emb.monotone (Fin.le_last _)
          exact (congrArg Subtype.val
            ((S.orderIsoOfFin hm_eq).apply_symm_apply ⟨d, hdS⟩)).symm.trans_le h1
      let Ωu : IntervalPartition c d := {
        steps := m, steps_pos := hm_pos, pts := emb, strictMono := emb.strictMono,
        left_eq := hemb0, right_eq := hemb_last
      }
      have hidx : ∀ i : Fin (n + 1), ∃ k : Fin (m + 1), emb k = u i := by
        intro i
        have hui : u i ∈ S := by
          simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
          right; right; exact ⟨i, rfl⟩
        let q := (S.orderIsoOfFin hm_eq).symm ⟨u i, hui⟩
        refine ⟨⟨q.1, q.2⟩, ?_⟩
        exact congrArg Subtype.val ((S.orderIsoOfFin hm_eq).apply_symm_apply ⟨u i, hui⟩)
      choose idx hidx_eq using hidx
      have hidx_mono : StrictMono idx := fun a b hab ↦
        emb.lt_iff_lt.mp (by
          rw [hidx_eq a, hidx_eq b]
          exact hu_mono (Nat.lt_succ_iff.mp a.2) (Nat.lt_succ_iff.mp b.2) hab)
      let ptsNat : ℕ → ℝ := fun k ↦ if hk : k < m + 1 then emb ⟨k, hk⟩ else d
      have hseg : ∀ i : Fin n,
          dist (graphCurve f (u (i + 1))) (graphCurve f (u i)) ≤
            ∑ k ∈ Finset.Ico (idx i.castSucc).1 (idx i.succ).1,
              dist (graphCurve f (ptsNat (k + 1))) (graphCurve f (ptsNat k)) := by
        intro i
        have hlt : (idx i.castSucc).1 < (idx i.succ).1 := hidx_mono (@Fin.castSucc_lt_succ _ i)
        have htri := dist_le_Ico_sum_dist (fun k ↦ graphCurve f (ptsNat k)) hlt.le
        have h0 : ptsNat (idx i.castSucc).1 = u i := by
          simp only [ptsNat, dite_eq_left (idx i.castSucc).2]
          exact hidx_eq i.castSucc
        have h1 : ptsNat (idx i.succ).1 = u (i + 1) := by
          simp only [ptsNat, dite_eq_left (idx i.succ).2]
          exact hidx_eq i.succ
        rw [dist_comm, h0, h1] at htri
        refine htri.trans_eq (Finset.sum_congr rfl fun k _ ↦ dist_comm _ _)
      have hdisj : (Finset.univ : Finset (Fin n)).biUnion
          (fun i ↦ Finset.Ico (idx i.castSucc).1 (idx i.succ).1) ⊆ Finset.range m := by
        intro k hk
        rw [Finset.mem_biUnion] at hk; rcases hk with ⟨i, _, hk⟩; rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range]; have hsucc_lt : (idx i.succ).1 < m + 1 := (idx i.succ).2; omega
      have hpw : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
          (fun i ↦ Finset.Ico (idx i.castSucc).1 (idx i.succ).1) := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro k hka hkb; rw [Finset.mem_Ico] at hka hkb
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have hle := hidx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
          have hle' : (idx a.succ).1 ≤ (idx b.castSucc).1 := hle
          omega
        · have hle := hidx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
          have hle' : (idx b.succ).1 ≤ (idx a.castSucc).1 := hle
          omega
      simp_rw [edist_dist]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg), ← Fin.sum_univ_eq_sum_range]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        ∑ i : Fin n, dist (graphCurve f (u (i + 1))) (graphCurve f (u i))
            ≤ ∑ i : Fin n, ∑ k ∈ Finset.Ico (idx i.castSucc).1 (idx i.succ).1,
                dist (graphCurve f (ptsNat (k + 1))) (graphCurve f (ptsNat k)) :=
              Finset.sum_le_sum fun i _ ↦ hseg i
        _ = ∑ k ∈ (Finset.univ : Finset (Fin n)).biUnion
              (fun i ↦ Finset.Ico (idx i.castSucc).1 (idx i.succ).1),
              dist (graphCurve f (ptsNat (k + 1))) (graphCurve f (ptsNat k)) :=
            (Finset.sum_biUnion hpw).symm
        _ ≤ ∑ k ∈ Finset.range m,
              dist (graphCurve f (ptsNat (k + 1))) (graphCurve f (ptsNat k)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hdisj (fun _ _ _ ↦ dist_nonneg)
        _ = secantMeasure f Ωu := by
            rw [secantMeasure_def, polygonalLength_def, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk0 : (k : ℕ) < m + 1 := Nat.lt_succ_of_lt k.2
            have hk1 : (k : ℕ) + 1 < m + 1 := Nat.succ_lt_succ k.2
            simp only [ptsNat, dite_eq_left hk0, dite_eq_left hk1]
            exact dist_comm _ _
        _ ≤ tangentMeasure f Ω := secantMeasure_le_tangentMeasure_any hf Ωu Ω
  have ht_nonneg : 0 ≤ tangentMeasure f Ω :=
    (secantMeasure_le_tangentMeasure f Ω).trans'
      (by
        rw [secantMeasure_def, polygonalLength_def]
        exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
    (ENNReal.toReal_ofReal ht_nonneg)

/-- Theorem 2 (sequence convergence): for any sequence of partitions $\{\Omega_n\}$
of a cavex segment with $\mathrm{mesh}(\Omega_n) \to 0$, both $S(\Omega_n)$ and $T(\Omega_n)$
converge to the arc-length $\mathcal{L}$. -/
theorem cavex_tendsto_measures_of_mesh_zero {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d)
    (Ω : ℕ → IntervalPartition c d)
    (hmesh : Tendsto (fun n ↦ partitionMesh (Ω n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ secantMeasure f (Ω n)) atTop (𝓝 (graphArcLength f c d)) ∧
      Tendsto (fun n ↦ tangentMeasure f (Ω n)) atTop (𝓝 (graphArcLength f c d)) := by
  have hdiff0 : Tendsto (fun n ↦ tangentMeasure f (Ω n) - secantMeasure f (Ω n)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ partitionMesh (Ω n) * |slopeAt f c d d - slopeAt f c d c|)
        atTop (𝓝 0) := by
      simpa using hmesh.mul_const |slopeAt f c d d - slopeAt f c d c|
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun n ↦ (tangentMeasure_sub_secantMeasure_le hf (Ω n)).1)
      (fun n ↦ (tangentMeasure_sub_secantMeasure_le hf (Ω n)).2)
  have hsand := (cavex_rectifiable_and_sandwich hf).2
  have hS : Tendsto (fun n ↦ secantMeasure f (Ω n)) atTop (𝓝 (graphArcLength f c d)) := by
    have h0 : Tendsto (fun n ↦ graphArcLength f c d - secantMeasure f (Ω n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff0
        (fun n ↦ sub_nonneg.mpr (hsand (Ω n)).1)
        (fun n ↦ by linarith [(hsand (Ω n)).2])
    have hsub :
        Tendsto (fun n ↦ graphArcLength f c d - (graphArcLength f c d - secantMeasure f (Ω n)))
          atTop (𝓝 (graphArcLength f c d - 0)) := tendsto_const_nhds.sub h0
    simpa only [sub_sub_cancel, sub_zero] using hsub
  have hT : Tendsto (fun n ↦ tangentMeasure f (Ω n)) atTop (𝓝 (graphArcLength f c d)) := by
    have h0 : Tendsto (fun n ↦ tangentMeasure f (Ω n) - graphArcLength f c d) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff0
        (fun n ↦ sub_nonneg.mpr (hsand (Ω n)).2)
        (fun n ↦ by linarith [(hsand (Ω n)).1])
    have hadd :
        Tendsto (fun n ↦ (tangentMeasure f (Ω n) - graphArcLength f c d) + graphArcLength f c d)
          atTop (𝓝 (0 + graphArcLength f c d)) := h0.add tendsto_const_nhds
    simpa only [sub_add_cancel, zero_add] using hadd
  exact ⟨hS, hT⟩

/-- Theorem 2 & Corollary 3: for any cavex segment,
$\mathrm{LUB}(\{S(\Omega)\}) = \mathrm{GLB}(\{T(\Omega)\}) = \mathcal{L}$. -/
theorem cavex_arcLength_eq_sSup_sInf {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d) :
    sSup (Set.range (secantMeasure f (c := c) (d := d))) = graphArcLength f c d ∧
      sInf (Set.range (tangentMeasure f (c := c) (d := d))) = graphArcLength f c d := by
  have hsand := (cavex_rectifiable_and_sandwich hf).2
  let Ωreg : ℕ → IntervalPartition c d := fun n ↦
    regularPartition c d hf.1 (n + 1) (Nat.succ_pos n)
  have hmesh : Tendsto (fun n ↦ partitionMesh (Ωreg n)) atTop (𝓝 0) := by
    simp_rw [Ωreg, partitionMesh_regularPartition]
    have hpow : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop hpow
  obtain ⟨hS_lim, hT_lim⟩ := cavex_tendsto_measures_of_mesh_zero hf Ωreg hmesh
  have hneS : (Set.range (secantMeasure f (c := c) (d := d))).Nonempty := ⟨_, ⟨Ωreg 0, rfl⟩⟩
  have hbddS : BddAbove (Set.range (secantMeasure f (c := c) (d := d))) :=
    ⟨graphArcLength f c d, by rintro _ ⟨Ω, rfl⟩; exact (hsand Ω).1⟩
  have hneT : (Set.range (tangentMeasure f (c := c) (d := d))).Nonempty := ⟨_, ⟨Ωreg 0, rfl⟩⟩
  have hbddT : BddBelow (Set.range (tangentMeasure f (c := c) (d := d))) :=
    ⟨graphArcLength f c d, by rintro _ ⟨Ω, rfl⟩; exact (hsand Ω).2⟩
  refine ⟨le_antisymm (csSup_le hneS (by rintro _ ⟨Ω, rfl⟩; exact (hsand Ω).1)) ?_,
    le_antisymm ?_ (le_csInf hneT (by rintro _ ⟨Ω, rfl⟩; exact (hsand Ω).2))⟩
  · exact le_of_tendsto hS_lim (Eventually.of_forall fun n ↦
      le_csSup hbddS (Set.mem_range_self (Ωreg n)))
  · exact ge_of_tendsto hT_lim (Eventually.of_forall fun n ↦
      csInf_le hbddT (Set.mem_range_self (Ωreg n)))

/-- Corollary 2 (strict version): for a strictly cavex segment,
$S(\Omega) < \mathcal{L} < T(\Omega)$ for every partition $\Omega$. -/
theorem cavex_rectifiable_and_strict_sandwich {f : ℝ → ℝ} {c d : ℝ}
    (hf : IsStrictCavexOn f c d) (Ω : IntervalPartition c d) :
    secantMeasure f Ω < graphArcLength f c d ∧ graphArcLength f c d < tangentMeasure f Ω := by
  have hcav := hf.isCavexOn
  let idx1 : Fin (Ω.steps + 1) := ⟨1, Nat.succ_lt_succ Ω.steps_pos⟩
  let p := (Ω.pts 0 + Ω.pts idx1) / 2
  have h01 : Ω.pts 0 < Ω.pts idx1 := Ω.strictMono (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
  have hp_not : p ∉ Set.range Ω.pts := by
    rintro ⟨i, hi⟩
    dsimp only [p] at hi
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · linarith
    · have hj : idx1 ≤ j.succ := Fin.mk_le_mk.mpr (Nat.succ_le_succ (Nat.zero_le j.1))
      have := Ω.strictMono.monotone hj
      linarith
  have hp_mem : p ∈ Set.Icc c d := by
    have h0 := Ω.pts_mem_Icc 0
    have h1 := Ω.pts_mem_Icc idx1
    dsimp only [p]
    exact ⟨by linarith [h0.1, h1.1], by linarith [h0.2, h1.2]⟩
  let Ω' := insertPoint Ω p hp_mem hp_not
  obtain ⟨hS_lt, hT_lt⟩ := insertPoint_measures_strict hf Ω p hp_mem hp_not
  obtain ⟨hS_le, hT_le⟩ := (cavex_rectifiable_and_sandwich hcav).2 Ω'
  exact ⟨lt_of_lt_of_le hS_lt hS_le, lt_of_le_of_lt hT_le hT_lt⟩

/-- Corollary 3: for a cavex segment, the LUB of the secant-measures equals the
arc-length. -/
theorem cavex_arcLength_eq_sSup_secantMeasure {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d) :
    sSup (Set.range (secantMeasure f (c := c) (d := d))) = graphArcLength f c d :=
  (cavex_arcLength_eq_sSup_sInf hf).1

/-- Corollary 4 (non-strict and strict): among a chord and a cavex segment between two points,
the chord length is smaller. -/
theorem chord_le_cavex_arcLength {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d) :
    secantChordLen f c d ≤ graphArcLength f c d := by
  have h1 := (cavex_rectifiable_and_sandwich hf).2 (trivialPartition c d hf.1)
  have heq : secantMeasure f (trivialPartition c d hf.1) = secantChordLen f c d := by
    simp [secantMeasure_def, polygonalLength_def, trivialPartition, secantChordLen_def]
  linarith

/-- Corollary 4 (strict): for a strictly cavex segment between $(c, f(c))$ and $(d, f(d))$, the
Euclidean chord length is strictly smaller than the arc-length. -/
theorem chord_lt_strictCavex_arcLength {f : ℝ → ℝ} {c d : ℝ} (hf : IsStrictCavexOn f c d) :
    secantChordLen f c d < graphArcLength f c d := by
  have h1 := cavex_rectifiable_and_strict_sandwich hf (trivialPartition c d hf.1)
  have heq : secantMeasure f (trivialPartition c d hf.1) = secantChordLen f c d := by
    simp [secantMeasure_def, polygonalLength_def, trivialPartition, secantChordLen_def]
  linarith

/-- Application noted after Corollary 4 (`pi-rnl-rev_3.tex:165`):
$\lim_{x \to 0} \frac{\sin x}{x} = 1$. -/
theorem limit_sin_div_x_eq_one :
    Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) :=
  Real.tendsto_sin_div_nhdsNE_zero

end Papers.arxiv_2104_09788
