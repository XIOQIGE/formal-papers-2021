module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Connor Paul Wilson,
"On the Baire class of n-Dimensional Boundary Functions", arXiv:2101.12580 (v1),
https://arxiv.org/abs/2101.12580. Original paper copyright (c) 2021 Connor Paul Wilson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.SetTheory.Descriptive.TransfiniteBaire
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Rat.Denumerable
public import Papers.arxiv_2101_12580.ArcGeometry

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Papers.arxiv_2101_12580.PlanarCrossing

/-!
# First-Hit Monotonicity, Sharpness Witnesses, and Euclidean Sphere Lifting

This module formalizes the Section 3 first-hit coordinate monotonicity and planar norm projection
from Connor Paul Wilson, *On the Baire class of $n$-Dimensional Boundary Functions*
(`arXiv:2101.12580v1`), together with concrete intended-domain sharpness and non-vacuity witnesses
showing that a Baire class `1` (non-continuous) map on the upper half-plane $H$ can admit a
boundary function on $X = \mathrm{fr}(H)$ of exact Baire class `2` (strictly not Baire class `1`),
both on $\mathbb{R}$, in arbitrary nondegenerate path-connected subsets $Y \subseteq \mathbb{R}^n$,
on $\mathbb{R}^n$ (`1 ≤ n`), and on the curved unit sphere $S^2 \subseteq \mathbb{R}^3$.

## Main declarations

- **Section 3 first-hit monotonicity & planar norm projection**:
  - `Papers.arxiv_2101_12580.strictMonoOn_re_arcFirstHitPoint`
  - `Papers.arxiv_2101_12580.planarNormProj`, `Papers.arxiv_2101_12580.planarNormProj_def`,
    `Papers.arxiv_2101_12580.planarNormProj_toLp_zero`,
    `Papers.arxiv_2101_12580.strictMonoOn_planarNormProj_arcFirstHitPoint`,
    `Papers.arxiv_2101_12580.strictMonoOn_planarNormProj_xy_arcFirstHitPoint`,
    `Papers.arxiv_2101_12580.planarNormProj_lift_arcFirstHitPoint_lt`,
    `Papers.arxiv_2101_12580.exists_witness_planarNormProj_nonneg_re`,
    `Papers.arxiv_2101_12580.exists_counterexample_planarNormProj_of_neg_re`
- **Sharpness of the $\xi + 1$ bound on $H$ and $\mathrm{fr}(H)$**:
  - `Papers.arxiv_2101_12580.ratEnum`, `Papers.arxiv_2101_12580.ratEnum_def`,
    `Papers.arxiv_2101_12580.rationalSpikeSet`,
    `Papers.arxiv_2101_12580.rationalSpikeSet_def`,
    `Papers.arxiv_2101_12580.mem_rationalSpikeSet_iff`,
    `Papers.arxiv_2101_12580.nonempty_rationalSpikeSet`,
    `Papers.arxiv_2101_12580.isClosed_rationalSpikeSet`
  - `Papers.arxiv_2101_12580.rationalSpikeFunction`,
    `Papers.arxiv_2101_12580.rationalSpikeFunction_def`,
    `Papers.arxiv_2101_12580.isBaireClass_one_rationalSpikeFunction`,
    `Papers.arxiv_2101_12580.not_continuous_rationalSpikeFunction`
  - `Papers.arxiv_2101_12580.frontierRationalIndicator`,
    `Papers.arxiv_2101_12580.frontierRationalIndicator_def`,
    `Papers.arxiv_2101_12580.isBoundaryFunction_rationalSpikeFunction`,
    `Papers.arxiv_2101_12580.isBaireClass_two_frontierRationalIndicator`,
    `Papers.arxiv_2101_12580.not_isBaireClass_one_frontierRationalIndicator`
- **Euclidean $\mathbb{R}^n$ and curved sphere $S^2 \subseteq \mathbb{R}^3$ witnesses**:
  - `Papers.arxiv_2101_12580.exists_sharp_boundary_witness_of_isPathConnected`,
    `Papers.arxiv_2101_12580.isPathConnected_unitSphere_fin_three`,
    `Papers.arxiv_2101_12580.exists_distinct_mem_unitSphere_fin_three`,
    `Papers.arxiv_2101_12580.exists_sharp_boundary_witness_unitSphere_fin_three`,
    `Papers.arxiv_2101_12580.exists_sharp_boundary_witness_fin`

## Source correspondence

- `arXiv:2101.12580v1`, Section 3 (`wilson.tex` lines 179–183):
  `Papers.arxiv_2101_12580.strictMonoOn_re_arcFirstHitPoint`,
  `Papers.arxiv_2101_12580.planarNormProj`,
  `Papers.arxiv_2101_12580.strictMonoOn_planarNormProj_arcFirstHitPoint`,
  `Papers.arxiv_2101_12580.strictMonoOn_planarNormProj_xy_arcFirstHitPoint`,
  `Papers.arxiv_2101_12580.planarNormProj_lift_arcFirstHitPoint_lt`.
- `arXiv:2101.12580v1`, Sections 2–3 (`wilson.tex` lines 95–97, 184–186) sharpness & non-vacuity:
  `Papers.arxiv_2101_12580.rationalSpikeFunction`,
  `Papers.arxiv_2101_12580.frontierRationalIndicator`,
  `Papers.arxiv_2101_12580.isBoundaryFunction_rationalSpikeFunction`,
  `Papers.arxiv_2101_12580.exists_sharp_boundary_witness_of_isPathConnected`,
  `Papers.arxiv_2101_12580.isPathConnected_unitSphere_fin_three`,
  `Papers.arxiv_2101_12580.exists_sharp_boundary_witness_unitSphere_fin_three`,
  `Papers.arxiv_2101_12580.exists_sharp_boundary_witness_fin`.
-/

public section

namespace Papers.arxiv_2101_12580

open Complex Filter Function Metric Set Topology

universe w

/-! ### 1. First-hit horizontal monotonicity and planar norm projection -/

/-- **First-Hit Horizontal Monotonicity**: if `1 ≤ n` and `{γ x | x ∈ S}` is a family of
upper-half-plane arcs at `(x : ℂ)` reaching `upperHalfPlaneLine n` such that distinct members
never meet in `closure (upperHalfPlaneStrip n)`, then the horizontal coordinate
`(arcFirstHitPoint ...).re` is strictly increasing on `S`. -/
theorem strictMonoOn_re_arcFirstHitPoint {S : Set ℝ} {γ : ℝ → Set ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hγ : ∀ x ∈ S, IsUpperHalfPlaneArcAt (x : ℂ) (γ x))
    (hne : ∀ x ∈ S, (γ x ∩ upperHalfPlaneLine n).Nonempty)
    (hno_meet : ∀ ⦃x y : ℝ⦄, x ∈ S → y ∈ S → x ≠ y →
      ¬ ArcsMeetInStrip (γ x) (x : ℂ) (γ y) (y : ℂ) n) :
    ∀ ⦃x : ℝ⦄ (hx : x ∈ S) ⦃y : ℝ⦄ (hy : y ∈ S), x < y →
      (arcFirstHitPoint (hγ x hx) hn (hne x hx)).re <
        (arcFirstHitPoint (hγ y hy) hn (hne y hy)).re :=
  fun _ hx _ hy hxy ↦
    re_arcFirstHitPoint_lt_of_not_arcsMeetInStrip hn hxy (hγ _ hx) (hγ _ hy) (hne _ hx) (hne _ hy)
      (hno_meet hx hy hxy.ne)

/-- Planar Euclidean norm projection `π(p) = √(p₀² + p₁²)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def planarNormProj (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (p 0 ^ 2 + p 1 ^ 2)

/-- Definitional unfolding of `planarNormProj`. -/
theorem planarNormProj_def (p : EuclideanSpace ℝ (Fin 3)) :
    planarNormProj p = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by rfl

@[simp, grind =]
theorem planarNormProj_toLp_zero {x z : ℝ} (hx : 0 ≤ x) :
    planarNormProj !₂[x, 0, z] = x := by
  rw [planarNormProj_def]
  change Real.sqrt (x ^ 2 + 0 ^ 2) = x
  simp [Real.sqrt_sq hx]

/-- Lifting the first-hit points `p_n(x)` to `EuclideanSpace ℝ (Fin 3)` as
`!₂[(arcFirstHitPoint ...).re, 0, (n : ℝ)⁻¹]` makes `planarNormProj ∘ lift` strictly increasing on
`{x : ↥S | 0 ≤ (arcFirstHitPoint ...).re}`. -/
theorem strictMonoOn_planarNormProj_arcFirstHitPoint
    {S : Set ℝ} {γ : ℝ → Set ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hγ : ∀ x ∈ S, IsUpperHalfPlaneArcAt (x : ℂ) (γ x))
    (hne : ∀ x ∈ S, (γ x ∩ upperHalfPlaneLine n).Nonempty)
    (hno_meet : ∀ ⦃x y : ℝ⦄, x ∈ S → y ∈ S → x ≠ y →
      ¬ ArcsMeetInStrip (γ x) (x : ℂ) (γ y) (y : ℂ) n) :
    StrictMonoOn
      (planarNormProj ∘ fun x : ↥S ↦
        !₂[(arcFirstHitPoint (hγ x.1 x.2) hn (hne x.1 x.2)).re, 0, (n : ℝ)⁻¹])
      {x : ↥S | 0 ≤ (arcFirstHitPoint (hγ x.1 x.2) hn (hne x.1 x.2)).re} := by
  intro x hx y hy hxy
  have hlt := strictMonoOn_re_arcFirstHitPoint hn hγ hne hno_meet x.2 y.2 hxy
  have hx0 : 0 ≤ (arcFirstHitPoint (hγ x.1 x.2) hn (hne x.1 x.2)).re := hx
  have hy0 : 0 ≤ (arcFirstHitPoint (hγ y.1 y.2) hn (hne y.1 y.2)).re := hy
  simp only [Function.comp_apply, planarNormProj_toLp_zero hx0, planarNormProj_toLp_zero hy0]
  exact hlt

/-- Lifting the first-hit points `p_n(x)` to `ℝ² × {0} ⊆ EuclideanSpace ℝ (Fin 3)` as
`!₂[(arcFirstHitPoint ...).re, (n : ℝ)⁻¹, 0]` makes `planarNormProj ∘ lift` strictly increasing on
`{x : ↥S | 0 ≤ (arcFirstHitPoint ...).re}`. -/
theorem strictMonoOn_planarNormProj_xy_arcFirstHitPoint
    {S : Set ℝ} {γ : ℝ → Set ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hγ : ∀ x ∈ S, IsUpperHalfPlaneArcAt (x : ℂ) (γ x))
    (hne : ∀ x ∈ S, (γ x ∩ upperHalfPlaneLine n).Nonempty)
    (hno_meet : ∀ ⦃x y : ℝ⦄, x ∈ S → y ∈ S → x ≠ y →
      ¬ ArcsMeetInStrip (γ x) (x : ℂ) (γ y) (y : ℂ) n) :
    StrictMonoOn
      (planarNormProj ∘ fun x : ↥S ↦
        !₂[(arcFirstHitPoint (hγ x.1 x.2) hn (hne x.1 x.2)).re, (n : ℝ)⁻¹, 0])
      {x : ↥S | 0 ≤ (arcFirstHitPoint (hγ x.1 x.2) hn (hne x.1 x.2)).re} := by
  intro x hx y _ hxy
  have hlt := strictMonoOn_re_arcFirstHitPoint hn hγ hne hno_meet x.2 y.2 hxy
  have hx0 : 0 ≤ (arcFirstHitPoint (hγ x.1 x.2) hn (hne x.1 x.2)).re := hx
  simp only [Function.comp_apply, planarNormProj_def]
  change Real.sqrt ((arcFirstHitPoint (hγ x.1 x.2) hn (hne x.1 x.2)).re ^ 2 + ((n : ℝ)⁻¹) ^ 2) <
    Real.sqrt ((arcFirstHitPoint (hγ y.1 y.2) hn (hne y.1 y.2)).re ^ 2 + ((n : ℝ)⁻¹) ^ 2)
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- Dependent elementwise form of `strictMonoOn_planarNormProj_arcFirstHitPoint`: for `x, y ∈ S`
with `x < y` and `0 ≤ (arcFirstHitPoint (hγ x hx) hn (hne x hx)).re`, `planarNormProj` strictly
increases on the lifted first-hit points. -/
theorem planarNormProj_lift_arcFirstHitPoint_lt
    {S : Set ℝ} {γ : ℝ → Set ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hγ : ∀ x ∈ S, IsUpperHalfPlaneArcAt (x : ℂ) (γ x))
    (hne : ∀ x ∈ S, (γ x ∩ upperHalfPlaneLine n).Nonempty)
    (hno_meet : ∀ ⦃x y : ℝ⦄, x ∈ S → y ∈ S → x ≠ y →
      ¬ ArcsMeetInStrip (γ x) (x : ℂ) (γ y) (y : ℂ) n)
    {x : ℝ} (hx : x ∈ S) {y : ℝ} (hy : y ∈ S)
    (hx0 : 0 ≤ (arcFirstHitPoint (hγ x hx) hn (hne x hx)).re) (hxy : x < y) :
    planarNormProj !₂[(arcFirstHitPoint (hγ x hx) hn (hne x hx)).re, 0, (n : ℝ)⁻¹] <
      planarNormProj !₂[(arcFirstHitPoint (hγ y hy) hn (hne y hy)).re, 0, (n : ℝ)⁻¹] := by
  have hlt := strictMonoOn_re_arcFirstHitPoint hn hγ hne hno_meet hx hy hxy
  have hy0 : 0 ≤ (arcFirstHitPoint (hγ y hy) hn (hne y hy)).re := hx0.trans hlt.le
  rw [planarNormProj_toLp_zero hx0, planarNormProj_toLp_zero hy0]
  exact hlt

/-- **Non-Vacuity Witness for Section 3 Planar Norm Projection**: on `S = {1, 2}` with vertical
segments `verticalSegment x 1` reaching `upperHalfPlaneLine 2`, the arcs are disjoint, the
first-hit points satisfy `0 ≤ (arcFirstHitPoint ...).re`, and `planarNormProj` strictly increases
on both 3D lifts `!₂[p.re, 0, (2 : ℝ)⁻¹]` and `!₂[p.re, (2 : ℝ)⁻¹, 0]`. -/
theorem exists_witness_planarNormProj_nonneg_re :
    ∃ (S : Set ℝ) (γ : ℝ → Set ℂ) (n : ℕ) (hn : 1 ≤ n)
      (hγ : ∀ x ∈ S, IsUpperHalfPlaneArcAt (x : ℂ) (γ x))
      (hne : ∀ x ∈ S, (γ x ∩ upperHalfPlaneLine n).Nonempty),
      (∀ ⦃x y : ℝ⦄, x ∈ S → y ∈ S → x ≠ y →
        ¬ ArcsMeetInStrip (γ x) (x : ℂ) (γ y) (y : ℂ) n) ∧
      ∃ x₁ x₂ : ↥S, x₁ < x₂ ∧
        0 ≤ (arcFirstHitPoint (hγ x₁.1 x₁.2) hn (hne x₁.1 x₁.2)).re ∧
        0 ≤ (arcFirstHitPoint (hγ x₂.1 x₂.2) hn (hne x₂.1 x₂.2)).re ∧
        planarNormProj
            !₂[(arcFirstHitPoint (hγ x₁.1 x₁.2) hn (hne x₁.1 x₁.2)).re, 0, (n : ℝ)⁻¹] <
          planarNormProj
            !₂[(arcFirstHitPoint (hγ x₂.1 x₂.2) hn (hne x₂.1 x₂.2)).re, 0, (n : ℝ)⁻¹] ∧
        planarNormProj
            !₂[(arcFirstHitPoint (hγ x₁.1 x₁.2) hn (hne x₁.1 x₁.2)).re, (n : ℝ)⁻¹, 0] <
          planarNormProj
            !₂[(arcFirstHitPoint (hγ x₂.1 x₂.2) hn (hne x₂.1 x₂.2)).re, (n : ℝ)⁻¹, 0] := by
  let S : Set ℝ := {(1 : ℝ), 2}
  let γ : ℝ → Set ℂ := fun x ↦ verticalSegment x 1
  have hγ : ∀ x ∈ S, IsUpperHalfPlaneArcAt (x : ℂ) (γ x) := fun x _ ↦
    isUpperHalfPlaneArcAt_verticalSegment x zero_lt_one
  have hne : ∀ x ∈ S, (γ x ∩ upperHalfPlaneLine 2).Nonempty := fun x _ ↦
    ⟨(x : ℂ) + (2⁻¹ : ℂ) * I,
      mem_verticalSegment_iff.mpr ⟨2⁻¹, ⟨by norm_num, by norm_num⟩, by push_cast; rfl⟩,
      by simp⟩
  have hdisj : ∀ ⦃x y : ℝ⦄, x ≠ y → Disjoint (γ x) (γ y) := fun x y hxy ↦
    disjoint_left.mpr fun z hzx hzy ↦ by
      obtain ⟨t₁, _, rfl⟩ := mem_verticalSegment_iff.mp hzx
      obtain ⟨t₂, _, htz⟩ := mem_verticalSegment_iff.mp hzy
      have hre : y = x := by simpa using congrArg re htz
      exact hxy hre.symm
  have hno_meet : ∀ ⦃x y : ℝ⦄, x ∈ S → y ∈ S → x ≠ y →
      ¬ ArcsMeetInStrip (γ x) (x : ℂ) (γ y) (y : ℂ) 2 := fun _ _ _ _ hxy ↦
    not_arcsMeetInStrip_of_disjoint (hdisj hxy)
  have hx₁ : (1 : ℝ) ∈ S := by simp [S]
  have hx₂ : (2 : ℝ) ∈ S := by simp [S]
  have hfirst_re {x : ℝ} (hx : x ∈ S) :
      (arcFirstHitPoint (hγ x hx) (by norm_num : 1 ≤ 2) (hne x hx)).re = x := by
    obtain ⟨t, _, htz⟩ := mem_verticalSegment_iff.mp
      (arcFirstHitPoint_mem (hγ x hx) (by norm_num : 1 ≤ 2) (hne x hx))
    simpa using (congrArg re htz).symm
  let p₁ : ↥S := ⟨1, hx₁⟩
  let p₂ : ↥S := ⟨2, hx₂⟩
  have hp₁_nonneg :
      0 ≤ (arcFirstHitPoint (hγ p₁.1 p₁.2) (by norm_num : 1 ≤ 2) (hne p₁.1 p₁.2)).re := by
    rw [hfirst_re hx₁]; norm_num
  have hp₂_nonneg :
      0 ≤ (arcFirstHitPoint (hγ p₂.1 p₂.2) (by norm_num : 1 ≤ 2) (hne p₂.1 p₂.2)).re := by
    rw [hfirst_re hx₂]; norm_num
  have hlt12 : p₁ < p₂ := Subtype.mk_lt_mk.mpr (by norm_num)
  refine ⟨S, γ, 2, by norm_num, hγ, hne, hno_meet, p₁, p₂, hlt12, hp₁_nonneg, hp₂_nonneg, ?_, ?_⟩
  · exact strictMonoOn_planarNormProj_arcFirstHitPoint
      (by norm_num : 1 ≤ 2) hγ hne hno_meet hp₁_nonneg hp₂_nonneg hlt12
  · exact strictMonoOn_planarNormProj_xy_arcFirstHitPoint
      (by norm_num : 1 ≤ 2) hγ hne hno_meet hp₁_nonneg hp₂_nonneg hlt12

private noncomputable def negReSlantedPath (x₀ : ℝ) :
    Path (x₀ : ℂ) (((x₀ - 2⁻¹ : ℝ) : ℂ) + (2⁻¹ : ℂ) * I) where
  toFun t := (((x₀ - (t : ℝ) * 2⁻¹ : ℝ) : ℂ) + (((t : ℝ) * 2⁻¹ : ℝ) : ℂ) * I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private lemma injective_negReSlantedPath (x₀ : ℝ) : Injective (negReSlantedPath x₀) := by
  intro s t hst
  have him : ((s : ℝ) * 2⁻¹ : ℝ) = (t : ℝ) * 2⁻¹ := by
    simpa [negReSlantedPath] using congrArg im hst
  exact Subtype.ext (by linarith)

private lemma isUpperHalfPlaneArcAt_negReSlantedPath (x₀ : ℝ) :
    IsUpperHalfPlaneArcAt (x₀ : ℂ) (range (negReSlantedPath x₀)) := by
  refine isUpperHalfPlaneArcAt_iff.mpr ⟨ofReal_mem_frontier_upperHalfPlaneSet x₀,
    _, negReSlantedPath x₀, injective_negReSlantedPath x₀, rfl, ?_⟩
  rintro z ⟨⟨t, rfl⟩, hzx⟩
  change 0 < (negReSlantedPath x₀ t).im
  have ht_ne : t ≠ 0 := fun ht0 ↦ hzx (by simp [ht0, negReSlantedPath])
  have ht_pos : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h ↦ ht_ne (Subtype.ext h.symm)
  simp only [negReSlantedPath, Path.coe_mk_mk, add_im, ofReal_im, mul_im, ofReal_re, I_im,
    mul_one, I_re, mul_zero, add_zero, zero_add]
  positivity

private lemma negReSlantedPath_subset_closedBall (x₀ : ℝ) :
    range (negReSlantedPath x₀) ⊆ {z : ℂ | ‖z - (x₀ : ℂ)‖ ≤ 1} := by
  rintro _ ⟨t, rfl⟩
  change ‖negReSlantedPath x₀ t - (x₀ : ℂ)‖ ≤ 1
  have hsub : negReSlantedPath x₀ t - (x₀ : ℂ) =
      (((-(t : ℝ) * 2⁻¹ : ℝ) : ℂ) + (((t : ℝ) * 2⁻¹ : ℝ) : ℂ) * I) := by
    dsimp [negReSlantedPath]
    push_cast
    ring
  rw [hsub]
  calc
    ‖((-(t : ℝ) * 2⁻¹ : ℝ) : ℂ) + (((t : ℝ) * 2⁻¹ : ℝ) : ℂ) * I‖
      ≤ ‖((-(t : ℝ) * 2⁻¹ : ℝ) : ℂ)‖ + ‖(((t : ℝ) * 2⁻¹ : ℝ) : ℂ) * I‖ := norm_add_le _ _
    _ = |-(t : ℝ) * 2⁻¹| + |(t : ℝ) * 2⁻¹| := by
      simp [Complex.norm_real]
    _ = (t : ℝ) := by
      rw [abs_of_nonpos (by linarith [t.2.1]), abs_of_nonneg (by linarith [t.2.1])]
      ring
    _ ≤ 1 := t.2.2

private lemma negReSlantedPath_inter_line_two (x₀ : ℝ) :
    range (negReSlantedPath x₀) ∩ upperHalfPlaneLine 2 =
      {((x₀ - 2⁻¹ : ℝ) : ℂ) + (2⁻¹ : ℂ) * I} := by
  ext z
  simp only [mem_inter_iff, mem_range, mem_upperHalfPlaneLine_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨t, rfl⟩, him⟩
    have him' : (t : ℝ) * 2⁻¹ = (2 : ℝ)⁻¹ := by
      simpa [negReSlantedPath] using him
    have ht1 : t = 1 := Subtype.ext (by change (t : ℝ) = (1 : ℝ); linarith)
    subst ht1
    simp [negReSlantedPath]
  · rintro rfl
    refine ⟨⟨1, by simp [negReSlantedPath]⟩, by simp⟩

/-- **Sharpness Counterexample for Section 3 Planar Norm Projection**: without the nonnegativity
guard `0 ≤ (arcFirstHitPoint ...).re`, `planarNormProj` composed with either 3D lift
`!₂[p.re, 0, (n : ℝ)⁻¹]` or `!₂[p.re, (n : ℝ)⁻¹, 0]` can fail to be strictly increasing (and even
fail to be monotone) on a positive subset `S = {1 / 8, 1 / 4} ⊆ (0, ∞)` of boundary points with
disjoint unit-ball upper-half-plane arcs hitting `upperHalfPlaneLine 2` in the left half-plane.
Thus the nonnegativity hypothesis in `strictMonoOn_planarNormProj_arcFirstHitPoint` and
`strictMonoOn_planarNormProj_xy_arcFirstHitPoint` is sharp, whereas
`strictMonoOn_re_arcFirstHitPoint` holds unconditionally. -/
theorem exists_counterexample_planarNormProj_of_neg_re :
    ∃ (S : Set ℝ) (γ : ℝ → Set ℂ) (n : ℕ) (hn : 1 ≤ n)
      (hγ : ∀ x ∈ S, IsUpperHalfPlaneArcAt (x : ℂ) (γ x))
      (hne : ∀ x ∈ S, (γ x ∩ upperHalfPlaneLine n).Nonempty),
      (∀ ⦃x y : ℝ⦄, x ∈ S → y ∈ S → x ≠ y →
        ¬ ArcsMeetInStrip (γ x) (x : ℂ) (γ y) (y : ℂ) n) ∧
      (∀ x ∈ S, 0 < x) ∧
      (∀ x ∈ S, γ x ⊆ {z : ℂ | ‖z - (x : ℂ)‖ ≤ 1}) ∧
      ¬ StrictMonoOn
          (planarNormProj ∘ fun x : ↥S ↦
            !₂[(arcFirstHitPoint (hγ x.1 x.2) hn (hne x.1 x.2)).re, 0, (n : ℝ)⁻¹])
          Set.univ ∧
      ¬ StrictMonoOn
          (planarNormProj ∘ fun x : ↥S ↦
            !₂[(arcFirstHitPoint (hγ x.1 x.2) hn (hne x.1 x.2)).re, (n : ℝ)⁻¹, 0])
          Set.univ := by
  let S : Set ℝ := {1 / 8, 1 / 4}
  let γ : ℝ → Set ℂ := fun x ↦ range (negReSlantedPath x)
  have hγ : ∀ x ∈ S, IsUpperHalfPlaneArcAt (x : ℂ) (γ x) := fun x _ ↦
    isUpperHalfPlaneArcAt_negReSlantedPath x
  have hne : ∀ x ∈ S, (γ x ∩ upperHalfPlaneLine 2).Nonempty := fun x _ ↦ by
    rw [negReSlantedPath_inter_line_two]; exact singleton_nonempty _
  have hdisj : ∀ ⦃x y : ℝ⦄, x ≠ y → Disjoint (γ x) (γ y) := fun x y hxy ↦
    disjoint_left.mpr fun z ⟨s, hs⟩ ⟨t, ht⟩ ↦ by
      have hst : negReSlantedPath x s = negReSlantedPath y t := hs.trans ht.symm
      have him : ((s : ℝ) * 2⁻¹ : ℝ) = (t : ℝ) * 2⁻¹ := by
        simpa [negReSlantedPath] using congrArg im hst
      have hs_eq : (s : ℝ) = (t : ℝ) := by linarith
      have hre : x - (s : ℝ) * 2⁻¹ = y - (t : ℝ) * 2⁻¹ := by
        simpa [negReSlantedPath] using congrArg re hst
      exact hxy (by linarith)
  have hno_meet : ∀ ⦃x y : ℝ⦄, x ∈ S → y ∈ S → x ≠ y →
      ¬ ArcsMeetInStrip (γ x) (x : ℂ) (γ y) (y : ℂ) 2 := fun _ _ _ _ hxy ↦
    not_arcsMeetInStrip_of_disjoint (hdisj hxy)
  have hfirstHit {x : ℝ} (hx : x ∈ S) :
      arcFirstHitPoint (hγ x hx) (by norm_num : 1 ≤ 2) (hne x hx) =
        ((x - 2⁻¹ : ℝ) : ℂ) + (2⁻¹ : ℂ) * I := by
    have hmem : arcFirstHitPoint (hγ x hx) (by norm_num : 1 ≤ 2) (hne x hx) ∈
        γ x ∩ upperHalfPlaneLine 2 :=
      ⟨arcFirstHitPoint_mem (hγ x hx) (by norm_num) (hne x hx),
        arcFirstHitPoint_mem_upperHalfPlaneLine (hγ x hx) (by norm_num) (hne x hx)⟩
    rwa [negReSlantedPath_inter_line_two, mem_singleton_iff] at hmem
  have hx₁ : (1 / 8 : ℝ) ∈ S := by simp [S]
  have hx₂ : (1 / 4 : ℝ) ∈ S := by simp [S]
  have hre₁ : (arcFirstHitPoint (hγ (1 / 8) hx₁) (by norm_num : 1 ≤ 2) (hne (1 / 8) hx₁)).re =
      -(3 / 8 : ℝ) := by
    rw [hfirstHit hx₁]; simp; norm_num
  have hre₂ : (arcFirstHitPoint (hγ (1 / 4) hx₂) (by norm_num : 1 ≤ 2) (hne (1 / 4) hx₂)).re =
      -(1 / 4 : ℝ) := by
    rw [hfirstHit hx₂]; simp; norm_num
  refine ⟨S, γ, 2, by norm_num, hγ, hne, hno_meet, ?_, ?_, ?_, ?_⟩
  · rintro x (rfl | rfl) <;> norm_num
  · intro x _
    exact negReSlantedPath_subset_closedBall x
  · intro hsm
    have hlt := hsm (mem_univ (⟨1 / 8, hx₁⟩ : ↥S)) (mem_univ (⟨1 / 4, hx₂⟩ : ↥S))
      (Subtype.mk_lt_mk.mpr (by norm_num))
    simp only [Function.comp_apply, hre₁, hre₂, planarNormProj_def] at hlt
    change Real.sqrt ((-(3 / 8 : ℝ)) ^ 2 + 0 ^ 2) < Real.sqrt ((-(1 / 4 : ℝ)) ^ 2 + 0 ^ 2) at hlt
    have hsq := (Real.sqrt_lt_sqrt_iff (by positivity)).mp hlt
    norm_num at hsq
  · intro hsm
    have hlt := hsm (mem_univ (⟨1 / 8, hx₁⟩ : ↥S)) (mem_univ (⟨1 / 4, hx₂⟩ : ↥S))
      (Subtype.mk_lt_mk.mpr (by norm_num))
    simp only [Function.comp_apply, hre₁, hre₂, planarNormProj_def] at hlt
    change Real.sqrt ((-(3 / 8 : ℝ)) ^ 2 + ((2 : ℕ) : ℝ)⁻¹ ^ 2) <
        Real.sqrt ((-(1 / 4 : ℝ)) ^ 2 + ((2 : ℕ) : ℝ)⁻¹ ^ 2) at hlt
    have hsq := (Real.sqrt_lt_sqrt_iff (by positivity)).mp hlt
    norm_num at hsq

/-! ### 2. Rational spike function on $H$ and sharpness of the $\xi + 1$ bound -/

/-- Canonical enumeration `ℕ ≃ ℚ` obtained from `(Denumerable.eqv ℚ).symm`. -/
noncomputable def ratEnum : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm

/-- Definitional unfolding of `ratEnum`. -/
theorem ratEnum_def : ratEnum = (Denumerable.eqv ℚ).symm := by rfl

/-- Closed rational-spike set in the upper half-plane: the union of vertical segments over
`(ratEnum m : ℝ)` of height `((m : ℝ) + 1)⁻¹`. -/
def rationalSpikeSet : Set ↥UpperHalfPlane.upperHalfPlaneSet :=
  {z | ∃ m : ℕ, (z : ℂ).re = (ratEnum m : ℝ) ∧ (z : ℂ).im ≤ ((m : ℝ) + 1)⁻¹}

/-- Definitional unfolding of `rationalSpikeSet`. -/
theorem rationalSpikeSet_def :
    rationalSpikeSet =
      {z : ↥UpperHalfPlane.upperHalfPlaneSet |
        ∃ m : ℕ, (z : ℂ).re = (ratEnum m : ℝ) ∧ (z : ℂ).im ≤ ((m : ℝ) + 1)⁻¹} := by
  rfl

@[simp, grind =]
theorem mem_rationalSpikeSet_iff {z : ↥UpperHalfPlane.upperHalfPlaneSet} :
    z ∈ rationalSpikeSet ↔
      ∃ m : ℕ, (z : ℂ).re = (ratEnum m : ℝ) ∧ (z : ℂ).im ≤ ((m : ℝ) + 1)⁻¹ := by
  rfl

private lemma baseSpikePoint_im_pos :
    0 < ((ratEnum 0 : ℂ) + (2⁻¹ : ℂ) * I).im := by
  simp

/-- `rationalSpikeSet` is nonempty. -/
theorem nonempty_rationalSpikeSet : rationalSpikeSet.Nonempty := by
  refine ⟨⟨(ratEnum 0 : ℂ) + (2⁻¹ : ℂ) * I, baseSpikePoint_im_pos⟩, ?_⟩
  rw [mem_rationalSpikeSet_iff]
  exact ⟨0, by simp, by norm_num⟩

/-- `rationalSpikeSet` is closed in `↥UpperHalfPlane.upperHalfPlaneSet`. -/
theorem isClosed_rationalSpikeSet : IsClosed rationalSpikeSet := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z₀ hz₀
  set v₀ : ℝ := (z₀ : ℂ).im
  have hv₀_pos : 0 < v₀ := z₀.2
  obtain ⟨M, hM⟩ := exists_nat_gt (v₀ / 2)⁻¹
  let U₀ : Set ↥UpperHalfPlane.upperHalfPlaneSet := {z | v₀ / 2 < (z : ℂ).im}
  have hU₀_open : IsOpen U₀ :=
    isOpen_lt continuous_const (continuous_im.comp continuous_subtype_val)
  have hz₀_U₀ : z₀ ∈ U₀ := half_lt_self hv₀_pos
  let piece : ℕ → Set ↥UpperHalfPlane.upperHalfPlaneSet :=
    fun m ↦ {z | (z : ℂ).re = (ratEnum m : ℝ) ∧ (z : ℂ).im ≤ ((m : ℝ) + 1)⁻¹}
  have hpiece_closed (m : ℕ) : IsClosed (piece m) :=
    (isClosed_eq (continuous_re.comp continuous_subtype_val) continuous_const).inter
      (isClosed_le (continuous_im.comp continuous_subtype_val) continuous_const)
  let F : Set ↥UpperHalfPlane.upperHalfPlaneSet := ⋃ m ∈ Finset.range (M + 1), piece m
  have hF_closed : IsClosed F :=
    isClosed_biUnion_finset fun m _ ↦ hpiece_closed m
  have hF_sub : F ⊆ rationalSpikeSet := by
    intro z hz
    obtain ⟨m, _, hz_re, hz_im⟩ := mem_iUnion₂.mp hz
    exact mem_rationalSpikeSet_iff.mpr ⟨m, hz_re, hz_im⟩
  have hz₀_Fc : z₀ ∈ Fᶜ := fun hz₀F ↦ hz₀ (hF_sub hz₀F)
  refine Filter.mem_of_superset ((hU₀_open.inter hF_closed.isOpen_compl).mem_nhds ⟨hz₀_U₀, hz₀_Fc⟩)
    fun z ⟨hzU₀, hzFc⟩ hz_spike ↦ ?_
  obtain ⟨m, hzm_re, hzm_im⟩ := mem_rationalSpikeSet_iff.mp hz_spike
  have hm_le : m ≤ M := by
    by_contra! hm_gt
    have hv₀_half : 0 < v₀ / 2 := half_pos hv₀_pos
    have hM_lt_m : (v₀ / 2)⁻¹ < (m : ℝ) + 1 := by
      have hcast : (M : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_gt
      linarith
    have him_lt : ((m : ℝ) + 1)⁻¹ < v₀ / 2 :=
      (inv_lt_comm₀ hv₀_half (by positivity)).mp hM_lt_m
    have hz_gt : v₀ / 2 < (z : ℂ).im := hzU₀
    linarith
  exact hzFc (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le), hzm_re, hzm_im⟩)

/-- Indicator function `Set.indicator rationalSpikeSet 1` on `↥UpperHalfPlane.upperHalfPlaneSet`.
It is of Baire class `1`, non-continuous, and admits Dirichlet's rational indicator on the frontier
as a boundary function. -/
noncomputable def rationalSpikeFunction : ↥UpperHalfPlane.upperHalfPlaneSet → ℝ :=
  Set.indicator rationalSpikeSet 1

/-- Definitional unfolding of `rationalSpikeFunction`. -/
theorem rationalSpikeFunction_def :
    rationalSpikeFunction = Set.indicator rationalSpikeSet 1 := by rfl

/-- `rationalSpikeFunction` belongs to `Descriptive.IsBaireClass 1`. -/
theorem isBaireClass_one_rationalSpikeFunction :
    Descriptive.IsBaireClass (1 : Ordinal.{w}) rationalSpikeFunction := by
  rw [Descriptive.isBaireClass_one_iff, isBaireClassOne_iff]
  let g : ℕ → ↥UpperHalfPlane.upperHalfPlaneSet → ℝ :=
    fun k z ↦ max 0 (1 - ((k : ℝ) + 1) * Metric.infDist z rationalSpikeSet)
  refine ⟨g, fun k ↦ ?_, fun z ↦ ?_⟩
  · exact continuous_const.max
      (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt rationalSpikeSet)))
  · rw [rationalSpikeFunction_def]
    by_cases hz : z ∈ rationalSpikeSet
    · have hinf : Metric.infDist z rationalSpikeSet = 0 :=
        (isClosed_rationalSpikeSet.mem_iff_infDist_zero nonempty_rationalSpikeSet).mp hz
      rw [Set.indicator_of_mem hz, Pi.one_apply]
      have hconst : (fun k : ℕ ↦ g k z) = fun _ ↦ (1 : ℝ) := by
        ext k; simp [g, hinf]
      rw [hconst]
      exact tendsto_const_nhds
    · have hpos : 0 < Metric.infDist z rationalSpikeSet :=
        (isClosed_rationalSpikeSet.notMem_iff_infDist_pos nonempty_rationalSpikeSet).mp hz
      rw [Set.indicator_of_notMem hz]
      obtain ⟨K, hK⟩ := exists_nat_gt (Metric.infDist z rationalSpikeSet)⁻¹
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop K] with k hk
      have hk_gt : (Metric.infDist z rationalSpikeSet)⁻¹ < (k : ℝ) + 1 := by
        have hcast : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hmul : 1 ≤ ((k : ℝ) + 1) * Metric.infDist z rationalSpikeSet := by
        have hinv := (inv_lt_iff_one_lt_mul₀ hpos).mp hk_gt
        linarith
      simp [g, hmul]

/-- `rationalSpikeFunction` is not continuous on `↥UpperHalfPlane.upperHalfPlaneSet`. -/
theorem not_continuous_rationalSpikeFunction : ¬ Continuous rationalSpikeFunction := by
  intro hc
  let z₀ : ↥UpperHalfPlane.upperHalfPlaneSet :=
    ⟨(ratEnum 0 : ℂ) + (2⁻¹ : ℂ) * I, baseSpikePoint_im_pos⟩
  have hz₀_mem : z₀ ∈ rationalSpikeSet :=
    mem_rationalSpikeSet_iff.mpr ⟨0, by simp [z₀], by simp [z₀]; norm_num⟩
  have hfz₀ : rationalSpikeFunction z₀ = 1 := by
    rw [rationalSpikeFunction_def, Set.indicator_of_mem hz₀_mem, Pi.one_apply]
  have him_seq (k : ℕ) :
      0 < ((((ratEnum 0 : ℝ) + Real.sqrt 2 / ((k : ℝ) + 2) : ℝ) : ℂ) + (2⁻¹ : ℂ) * I).im := by
    rw [add_im, ofReal_im, zero_add]
    simp only [mul_im, I_im, mul_one, I_re, mul_zero, add_zero]
    norm_num
  let z_seq : ℕ → ↥UpperHalfPlane.upperHalfPlaneSet :=
    fun k ↦ ⟨(((ratEnum 0 : ℝ) + Real.sqrt 2 / ((k : ℝ) + 2) : ℝ) : ℂ) + (2⁻¹ : ℂ) * I,
      him_seq k⟩
  have hfz_seq (k : ℕ) : rationalSpikeFunction (z_seq k) = 0 := by
    have hnot : z_seq k ∉ rationalSpikeSet := by
      rw [mem_rationalSpikeSet_iff]
      rintro ⟨m, hm, _⟩
      have hre : (ratEnum 0 : ℝ) + Real.sqrt 2 / ((k : ℝ) + 2) = (ratEnum m : ℝ) := by
        dsimp only [z_seq] at hm
        rw [add_re, ofReal_re] at hm
        simpa using hm
      have hcast_eq : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
      have hirr : Irrational ((ratEnum 0 : ℝ) + Real.sqrt 2 / ((k + 2 : ℕ) : ℝ)) :=
        (irrational_sqrt_two.div_natCast (m := k + 2) (by omega)).ratCast_add (ratEnum 0)
      rw [hcast_eq] at hirr
      exact hirr.ne_rat (ratEnum m) hre
    rw [rationalSpikeFunction_def, Set.indicator_of_notMem hnot]
  have hlim_seq : Tendsto z_seq atTop (𝓝 z₀) := by
    rw [tendsto_subtype_rng]
    have hdiv : Tendsto (fun k : ℕ ↦ Real.sqrt 2 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.div_atTop hden
    have hre : Tendsto (fun k : ℕ ↦ ((ratEnum 0 : ℝ) + Real.sqrt 2 / ((k : ℝ) + 2) : ℝ))
        atTop (𝓝 (ratEnum 0 : ℝ)) := by
      simpa using tendsto_const_nhds.add hdiv
    have hcoe : Tendsto (fun k : ℕ ↦
        ((((ratEnum 0 : ℝ) + Real.sqrt 2 / ((k : ℝ) + 2) : ℝ) : ℂ) + (2⁻¹ : ℂ) * I))
        atTop (𝓝 ((ratEnum 0 : ℂ) + (2⁻¹ : ℂ) * I)) := by
      simpa using (continuous_ofReal.tendsto (ratEnum 0 : ℝ)).comp hre |>.add tendsto_const_nhds
    exact hcoe
  have hflim :
      Tendsto (fun k ↦ rationalSpikeFunction (z_seq k)) atTop (𝓝 (rationalSpikeFunction z₀)) :=
    (hc.tendsto z₀).comp hlim_seq
  simp only [hfz_seq, hfz₀] at hflim
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ))) hflim)

/-- Dirichlet's rational indicator lifted to `↥(frontier UpperHalfPlane.upperHalfPlaneSet)`. -/
noncomputable def frontierRationalIndicator :
    ↥(frontier UpperHalfPlane.upperHalfPlaneSet) → ℝ :=
  fun x ↦ Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1 (x : ℂ).re

/-- Definitional unfolding of `frontierRationalIndicator`. -/
theorem frontierRationalIndicator_def (x : ↥(frontier UpperHalfPlane.upperHalfPlaneSet)) :
    frontierRationalIndicator x =
      Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1 (x : ℂ).re := by rfl

/-- `frontierRationalIndicator` is a boundary function for `rationalSpikeFunction`
on `frontier UpperHalfPlane.upperHalfPlaneSet`. -/
theorem isBoundaryFunction_rationalSpikeFunction :
    IsBoundaryFunction rationalSpikeFunction (frontier UpperHalfPlane.upperHalfPlaneSet)
      frontierRationalIndicator := by
  rw [isBoundaryFunction_iff_metric]
  intro x
  have hxim : (x : ℂ).im = 0 := by
    simpa [frontier_upperHalfPlaneSet] using x.2
  have hx_eq : (((x : ℂ).re : ℝ) : ℂ) = (x : ℂ) :=
    Complex.ext (ofReal_re _) ((ofReal_im _).trans hxim.symm)
  by_cases hq : (x : ℂ).re ∈ Set.range ((↑) : ℚ → ℝ)
  · obtain ⟨q, hq_eq⟩ := hq
    let m : ℕ := ratEnum.symm q
    have hm_eq : (ratEnum m : ℝ) = (x : ℂ).re := by
      simp [m, hq_eq]
    have hr_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    refine ⟨verticalSegment (x : ℂ).re ((m : ℝ) + 1)⁻¹,
      hx_eq ▸ isUpperHalfPlaneArcAt_verticalSegment (x : ℂ).re hr_pos, fun ε hε ↦ ⟨1, one_pos, ?_⟩⟩
    intro z hzγ _
    rw [mem_verticalSegment_iff] at hzγ
    obtain ⟨t, ht, htz⟩ := hzγ
    have hz_mem : z ∈ rationalSpikeSet := by
      rw [mem_rationalSpikeSet_iff]
      refine ⟨m, ?_, ?_⟩
      · have hre : (z : ℂ).re = (x : ℂ).re := by
          simpa using (congrArg re htz).symm
        exact hre.trans hm_eq.symm
      · have him : (z : ℂ).im = t := by
          simpa using (congrArg im htz).symm
        exact him.symm ▸ ht.2
    have hfz : rationalSpikeFunction z = 1 := by
      rw [rationalSpikeFunction_def, Set.indicator_of_mem hz_mem, Pi.one_apply]
    have hq_mem : (x : ℂ).re ∈ Set.range ((↑) : ℚ → ℝ) := ⟨q, hq_eq⟩
    have hφx : frontierRationalIndicator x = 1 := by
      rw [frontierRationalIndicator_def, Set.indicator_of_mem hq_mem, Pi.one_apply]
    simpa [hfz, hφx] using hε
  · refine ⟨verticalSegment (x : ℂ).re 1,
      hx_eq ▸ isUpperHalfPlaneArcAt_verticalSegment (x : ℂ).re zero_lt_one,
      fun ε hε ↦ ⟨1, one_pos, ?_⟩⟩
    intro z hzγ _
    rw [mem_verticalSegment_iff] at hzγ
    obtain ⟨t, _, htz⟩ := hzγ
    have hz_not : z ∉ rationalSpikeSet := by
      rw [mem_rationalSpikeSet_iff]
      rintro ⟨m, hm, _⟩
      have hre : (z : ℂ).re = (x : ℂ).re := by
        simpa using (congrArg re htz).symm
      exact hq ⟨ratEnum m, hm.symm.trans hre⟩
    have hfz : rationalSpikeFunction z = 0 := by
      rw [rationalSpikeFunction_def, Set.indicator_of_notMem hz_not]
    have hφx : frontierRationalIndicator x = 0 := by
      rw [frontierRationalIndicator_def, Set.indicator_of_notMem hq]
    simpa [hfz, hφx] using hε

/-- `frontierRationalIndicator` belongs to `Descriptive.IsBaireClass 2`. -/
theorem isBaireClass_two_frontierRationalIndicator :
    Descriptive.IsBaireClass (2 : Ordinal.{w}) frontierRationalIndicator := by
  have heq : frontierRationalIndicator =
      (Set.indicator (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ)) ∘
        realHomeomorphFrontierUpperHalfPlane.symm := by
    ext x
    rw [frontierRationalIndicator_def, Function.comp_apply,
      realHomeomorphFrontierUpperHalfPlane_symm_apply]
  rw [heq]
  exact Descriptive.isBaireClass_two_indicator_rat_range.comp_continuous
    realHomeomorphFrontierUpperHalfPlane.symm.continuous

/-- `frontierRationalIndicator` does not belong to `Descriptive.IsBaireClass 1`. -/
theorem not_isBaireClass_one_frontierRationalIndicator :
    ¬ Descriptive.IsBaireClass (1 : Ordinal.{w}) frontierRationalIndicator := by
  intro h
  have heq : Set.indicator (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) =
      frontierRationalIndicator ∘ realHomeomorphFrontierUpperHalfPlane := by
    ext x
    rw [Function.comp_apply, frontierRationalIndicator_def,
      realHomeomorphFrontierUpperHalfPlane_apply]
    simp
  have hrat : Descriptive.IsBaireClass (1 : Ordinal.{w})
      (Set.indicator (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ)) :=
    heq ▸ h.comp_continuous realHomeomorphFrontierUpperHalfPlane.continuous
  exact Descriptive.not_isBaireClass_one_indicator_rat_range hrat

/-! ### 3. Euclidean $\mathbb{R}^n$ and curved unit sphere $S^2 \subseteq \mathbb{R}^3$ witnesses -/

/-- **General Path-Connected Lifting Witness**: for any path-connected subset
`Y ⊆ EuclideanSpace ℝ (Fin n)` containing two distinct points, there exists a Baire class `1`,
non-continuous map `f : ↥UpperHalfPlane.upperHalfPlaneSet → ↥Y` admitting a boundary function
`φ : ↥(frontier UpperHalfPlane.upperHalfPlaneSet) → ↥Y` that is not of Baire class `1`. -/
theorem exists_sharp_boundary_witness_of_isPathConnected {n : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} (hY : IsPathConnected Y)
    (hpair : ∃ y₀ ∈ Y, ∃ y₁ ∈ Y, y₀ ≠ y₁) :
    ∃ (f : ↥UpperHalfPlane.upperHalfPlaneSet → ↥Y)
      (φ : ↥(frontier UpperHalfPlane.upperHalfPlaneSet) → ↥Y),
      Descriptive.IsBaireClass (1 : Ordinal.{w}) f ∧ ¬ Continuous f ∧
        IsBoundaryFunction f (frontier UpperHalfPlane.upperHalfPlaneSet) φ ∧
        ¬ Descriptive.IsBaireClass (1 : Ordinal.{w}) φ := by
  obtain ⟨y₀, hy₀, y₁, hy₁, hne⟩ := hpair
  let γ_Y : Path (⟨y₀, hy₀⟩ : ↥Y) ⟨y₁, hy₁⟩ :=
    (joinedIn_iff_joined hy₀ hy₁).mp (hY.joinedIn y₀ hy₀ y₁ hy₁) |>.somePath
  let f : ↥UpperHalfPlane.upperHalfPlaneSet → ↥Y :=
    γ_Y.extend ∘ rationalSpikeFunction
  let φ : ↥(frontier UpperHalfPlane.upperHalfPlaneSet) → ↥Y :=
    γ_Y.extend ∘ frontierRationalIndicator
  have hd_pos : 0 < dist y₁ y₀ := dist_pos.mpr hne.symm
  let ψ : ↥Y → ℝ := fun w ↦ dist (w : EuclideanSpace ℝ (Fin n)) y₀ / dist y₁ y₀
  have hψ_cont : Continuous ψ := (continuous_subtype_val.dist continuous_const).div_const _
  have hψ_zero : ψ ⟨y₀, hy₀⟩ = 0 := by simp [ψ]
  have hψ_one : ψ ⟨y₁, hy₁⟩ = 1 := by simp [ψ, div_self hd_pos.ne']
  have hψ_f : ψ ∘ f = rationalSpikeFunction := by
    ext z
    rw [Function.comp_apply, rationalSpikeFunction_def]
    by_cases hz : z ∈ rationalSpikeSet
    · simp [f, rationalSpikeFunction_def, hz, hψ_one]
    · simp [f, rationalSpikeFunction_def, hz, hψ_zero]
  have hψ_φ : ψ ∘ φ = frontierRationalIndicator := by
    ext x
    rw [Function.comp_apply, frontierRationalIndicator_def]
    by_cases hx : (x : ℂ).re ∈ Set.range ((↑) : ℚ → ℝ)
    · simp [φ, frontierRationalIndicator_def, hx, hψ_one]
    · simp [φ, frontierRationalIndicator_def, hx, hψ_zero]
  refine ⟨f, φ,
    γ_Y.continuous_extend.comp_isBaireClass isBaireClass_one_rationalSpikeFunction,
    ?_, ?_, ?_⟩
  · intro hf_cont
    exact not_continuous_rationalSpikeFunction (hψ_f ▸ hψ_cont.comp hf_cont)
  · rw [isBoundaryFunction_iff]
    intro x
    obtain ⟨γ, hγ, hlim⟩ := isBoundaryFunction_iff.mp
      isBoundaryFunction_rationalSpikeFunction x
    exact ⟨γ, hγ, (γ_Y.continuous_extend.tendsto (frontierRationalIndicator x)).comp hlim⟩
  · intro hφ_b1
    exact not_isBaireClass_one_frontierRationalIndicator
      (hψ_φ ▸ hψ_cont.comp_isBaireClass hφ_b1)

/-- The unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` in `ℝ³` is path-connected. -/
theorem isPathConnected_unitSphere_fin_three :
    IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact isPathConnected_sphere hrank 0 zero_le_one

/-- Antipodal unit vectors `EuclideanSpace.single 0 1` and `-EuclideanSpace.single 0 1` form a
pair of distinct points on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem exists_distinct_mem_unitSphere_fin_three :
    ∃ y₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ y₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, y₀ ≠ y₁ := by
  refine ⟨EuclideanSpace.single 0 (1 : ℝ), ?_, -EuclideanSpace.single 0 (1 : ℝ), ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    simp [PiLp.norm_single]
  · rw [mem_sphere_zero_iff_norm, norm_neg]
    simp [PiLp.norm_single]
  · intro heq
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    simp at hcoord
    linarith

/-- Sharpness witness on the curved unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem exists_sharp_boundary_witness_unitSphere_fin_three :
    ∃ (f : ↥UpperHalfPlane.upperHalfPlaneSet → ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (φ : ↥(frontier UpperHalfPlane.upperHalfPlaneSet) →
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      Descriptive.IsBaireClass (1 : Ordinal.{w}) f ∧ ¬ Continuous f ∧
        IsBoundaryFunction f (frontier UpperHalfPlane.upperHalfPlaneSet) φ ∧
        ¬ Descriptive.IsBaireClass (1 : Ordinal.{w}) φ :=
  exists_sharp_boundary_witness_of_isPathConnected isPathConnected_unitSphere_fin_three
    exists_distinct_mem_unitSphere_fin_three

/-- Sharpness witness directly into `EuclideanSpace ℝ (Fin n)` for every `1 ≤ n`. -/
theorem exists_sharp_boundary_witness_fin {n : ℕ} (hn : 1 ≤ n) :
    ∃ (f : ↥UpperHalfPlane.upperHalfPlaneSet → EuclideanSpace ℝ (Fin n))
      (φ : ↥(frontier UpperHalfPlane.upperHalfPlaneSet) → EuclideanSpace ℝ (Fin n)),
      Descriptive.IsBaireClass (1 : Ordinal.{w}) f ∧ ¬ Continuous f ∧
        IsBoundaryFunction f (frontier UpperHalfPlane.upperHalfPlaneSet) φ ∧
        ¬ Descriptive.IsBaireClass (1 : Ordinal.{w}) φ := by
  let Y : Set (EuclideanSpace ℝ (Fin n)) := Set.univ
  have hY : IsPathConnected Y := convex_univ.isPathConnected Set.univ_nonempty
  let i₀ : Fin n := ⟨0, hn⟩
  have hpair : ∃ y₀ ∈ Y, ∃ y₁ ∈ Y, y₀ ≠ y₁ := by
    refine ⟨0, mem_univ _, EuclideanSpace.single i₀ (1 : ℝ), mem_univ _, ?_⟩
    intro heq
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) heq
    simp at hcoord
  obtain ⟨f₀, φ₀, hf₀_b1, hf₀_nc, hbd, hφ₀_nb1⟩ :=
    exists_sharp_boundary_witness_of_isPathConnected.{w} hY hpair
  let e : ↥Y ≃ₜ EuclideanSpace ℝ (Fin n) := Homeomorph.Set.univ (EuclideanSpace ℝ (Fin n))
  refine ⟨e ∘ f₀, e ∘ φ₀, (e.isBaireClass_comp_iff).mpr hf₀_b1, ?_, ?_, ?_⟩
  · intro hc
    exact hf₀_nc (by simpa [← Function.comp_assoc] using e.symm.continuous.comp hc)
  · rw [isBoundaryFunction_iff] at hbd ⊢
    intro x
    obtain ⟨γ, hγ, hlim⟩ := hbd x
    exact ⟨γ, hγ, (e.continuous.tendsto (φ₀ x)).comp hlim⟩
  · exact mt (e.isBaireClass_comp_iff).mp hφ₀_nb1

end Papers.arxiv_2101_12580

end
