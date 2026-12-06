module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nail A. Gumerov, Ramani Duraiswami,
   "Analytical computation of boundary integrals for the Helmholtz equation in three
   dimensions", arXiv:2103.17196v1, https://arxiv.org/abs/2103.17196. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2103_17196.PatchSeriesConvergence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Quantitative Factorial Error Bounds for Flat-Polygon Patch Series

Formalizes explicit factorial remainder bounds for the $p$-term truncated Helmholtz layer
potential series (`patchSingleLayerSeries`, `patchDoubleLayerSeriesPos`/`Neg`,
`patchGradSingleLayerSeriesPos`/`Neg`, `patchGradDoubleLayerSeriesPos`/`Neg`) with canonical
vertex reference distances $r_{0, j} = \|\mathbf{r} - \mathbf{v}_j\|$, including off-patch
in-plane evaluation ($h = 0$, $\mathbf{r} \notin \overline{\Delta}$), together with unit-square
convergence witnesses (off-plane, off-patch in-plane, and singular self-panel center), for
`arXiv:2103.17196v1` (`BEM_Helmholtz_integrals.tex`, Eqs. `(8)`–`(11)`, `(12)`–`(13)`,
`(14)`–`(19)`).
-/

public section

namespace Papers.arxiv_2103_17196

open Real Finset Filter Topology InnerProductSpace

/-! ### Segment and frame-norm error helpers -/

private lemma toCVec3_apply (v : Vec3) (i : Fin 3) : toCVec3 v i = (v i : ℂ) := rfl

private lemma norm_toCVec3 (v : Vec3) : ‖toCVec3 v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [toCVec3_apply, Complex.norm_real]

private lemma abs_sub_edge_coords (l x' : ℝ) (hl : 0 < l) : |(l - x') - (-x')| = l := by
  rw [show (l - x') - (-x') = l by ring, abs_of_pos hl]

private lemma segmentJPos_eq (a b : ℂ) : segmentJPos a b = -(a - b) := by
  rw [segmentJPos_def, kernelKPos_def, kernelKPos_def]; ring

private lemma segmentJNeg_eq (a b : ℂ) : segmentJNeg a b = a - b := by
  rw [segmentJNeg_def, kernelKNeg_def, kernelKNeg_def]

private lemma segmentGradI'Pos_eq (ex ey ez : Vec3) (dx₂ dy₂ dz₂ dx₁ dy₁ dz₁ : ℂ) :
    segmentGradI'Pos ex ey ez dx₂ dy₂ dz₂ dx₁ dy₁ dz₁ =
      (-(dx₂ - dx₁)) • toCVec3 ex + (dy₂ - dy₁) • toCVec3 ey + (dz₂ - dz₁) • toCVec3 ez := by
  simp only [segmentGradI'Pos_def, gradHPos_def]; module

private lemma segmentGradI'Neg_eq (ex ey ez : Vec3) (dx₂ dy₂ dz₂ dx₁ dy₁ dz₁ : ℂ) :
    segmentGradI'Neg ex ey ez dx₂ dy₂ dz₂ dx₁ dy₁ dz₁ =
      (-(dx₂ - dx₁)) • toCVec3 ex - (dy₂ - dy₁) • toCVec3 ey + (dz₂ - dz₁) • toCVec3 ez := by
  simp only [segmentGradI'Neg_def, gradHNeg_def]; module

private lemma segmentGradJ'Pos_eq (ex ey ez : Vec3) (dxy₂ dy2₂ dzy₂ dxy₁ dy2₁ dzy₁ : ℂ) :
    segmentGradJ'Pos ex ey ez dxy₂ dy2₂ dzy₂ dxy₁ dy2₁ dzy₁ =
      (dxy₂ - dxy₁) • toCVec3 ex - (dy2₂ - dy2₁) • toCVec3 ey - (dzy₂ - dzy₁) • toCVec3 ez := by
  simp only [segmentGradJ'Pos_def, gradKPos_def]; module

private lemma segmentGradJ'Neg_eq (ex ey ez : Vec3) (dxy₂ dy2₂ dzy₂ dxy₁ dy2₁ dzy₁ : ℂ) :
    segmentGradJ'Neg ex ey ez dxy₂ dy2₂ dzy₂ dxy₁ dy2₁ dzy₁ = (-(dxy₂ - dxy₁)) • toCVec3 ex -
      (dy2₂ - dy2₁) • toCVec3 ey + (dzy₂ - dzy₁) • toCVec3 ez := by
  simp only [segmentGradJ'Neg_def, gradKNeg_def]; module

private lemma norm_frameVec_sub_le {ex ey ez : Vec3} (hey : ‖ey‖ = 1) (hez : ‖ez‖ = 1)
    (a : ℂ) {sy sz : ℂ} (hsy : ‖sy‖ = 1) (hsz : ‖sz‖ = 1) (b₁ b₂ c₁ c₂ : ℂ) :
    ‖(a • toCVec3 ex + sy • (b₁ • toCVec3 ey) + sz • (c₁ • toCVec3 ez)) -
      (a • toCVec3 ex + sy • (b₂ • toCVec3 ey) + sz • (c₂ • toCVec3 ez))‖ ≤
      ‖b₁ - b₂‖ + ‖c₁ - c₂‖ := by
  rw [show (a • toCVec3 ex + sy • (b₁ • toCVec3 ey) + sz • (c₁ • toCVec3 ez)) -
      (a • toCVec3 ex + sy • (b₂ • toCVec3 ey) + sz • (c₂ • toCVec3 ez)) =
      (sy * (b₁ - b₂)) • toCVec3 ey + (sz * (c₁ - c₂)) • toCVec3 ez by module]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, norm_mul, norm_toCVec3, hey, hez, hsy, hsz, one_mul, mul_one, le_refl]

private lemma norm_segH_sub_le (p : ℕ) {k : ℝ} (hk : k ≠ 0) (x₁ x₂ y' z' r₀ M : ℝ)
    (hM : ∀ t ∈ Set.uIcc x₁ x₂, |r3D t y' z' - r₀| ≤ M)
    (hsmall : |k| * M / (p.succ : ℝ) ≤ 1 / 2) :
    ‖(exactPrimitiveH k x₂ y' z' - exactPrimitiveH k x₁ y' z') -
        (seriesH p k x₂ y' z' r₀ - seriesH p k x₁ y' z' r₀)‖ ≤
      (if z' = 0 then 0 else |x₂ - x₁| / (2 * Real.pi * |k| * |z'|)) *
        ((|k| * M) ^ p / (p.factorial : ℝ)) := by
  split_ifs with hz
  · subst hz
    have h2 := (series_vanish_of_z_eq_zero p k x₂ y' r₀).1
    have h1 := (series_vanish_of_z_eq_zero p k x₁ y' r₀).1
    simp [h2, h1]
  · exact norm_seriesH_sub_le p hk x₁ x₂ y' hz r₀ M hM hsmall

private lemma norm_segDy'H_sub_le (p : ℕ) (k x₁ x₂ y' z' r₀ M : ℝ)
    (hM : ∀ t ∈ Set.uIcc x₁ x₂, |r3D t y' z' - r₀| ≤ M)
    (hsmall : |k| * M / (p.succ : ℝ) ≤ 1 / 2) :
    ‖(exactDy'H k x₂ y' z' - exactDy'H k x₁ y' z') -
        (seriesDy'H p k x₂ y' z' r₀ - seriesDy'H p k x₁ y' z' r₀)‖ ≤
      (if z' = 0 then 0 else |y'| * |x₂ - x₁| / (2 * Real.pi * z' ^ 2)) *
        ((|k| * M) ^ p / (p.factorial : ℝ)) := by
  split_ifs with hz
  · subst hz
    have h2 := (series_vanish_of_z_eq_zero p k x₂ y' r₀).2.2.1
    have h1 := (series_vanish_of_z_eq_zero p k x₁ y' r₀).2.2.1
    simp [h2, h1]
  · exact norm_seriesDy'H_sub_le p k x₁ x₂ y' hz r₀ M hM hsmall

private lemma norm_segDy'2H_sub_le (p : ℕ) (k x₁ x₂ y' z' r₀ M : ℝ)
    (hM : ∀ t ∈ Set.uIcc x₁ x₂, |r3D t y' z' - r₀| ≤ M)
    (hsmall : |k| * M / (p.succ : ℝ) ≤ 1 / 2) :
    ‖(exactDy'2H k x₂ y' z' - exactDy'2H k x₁ y' z') -
        (seriesDy'2H p k x₂ y' z' r₀ - seriesDy'2H p k x₁ y' z' r₀)‖ ≤
      (if z' = 0 then 0 else (|k| / (2 * Real.pi * |z'|) + |z'| * (|k| / Real.sqrt
        (y' ^ 2 + z' ^ 2) ^ 2 + 1 / Real.sqrt (y' ^ 2 + z' ^ 2) ^ 3) / (2 * Real.pi)) *
        |x₂ - x₁|) * ((|k| * M) ^ p / (p.factorial : ℝ)) := by
  split_ifs with hz
  · subst hz
    have h2 := (series_vanish_of_z_eq_zero p k x₂ y' r₀).2.2.2.2
    have h1 := (series_vanish_of_z_eq_zero p k x₁ y' r₀).2.2.2.2
    simp [h2, h1]
  · exact norm_seriesDy'2H_sub_le p k x₁ x₂ y' hz r₀ M hM hsmall

private lemma norm_edge_gradI_sub_le (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (j : Fin n) (k : ℝ) (r : Vec3)
    {y' : ℝ} (hy_nonneg : 0 ≤ y') (hy_abs : |patchHeight P r| = y')
    (hyz : y' ^ 2 + localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ^ 2 ≠ 0)
    {sy : ℂ} (hsy : ‖sy‖ = 1) (hsmall : |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) :
    let l := P.edgeLength j; let x' := localX (P.vertex3D j) (P.vertex3D (j + 1)) r
    let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
    ‖((-(exactDxH k (l - x') y' z' - exactDxH k (-x') y' z')) • toCVec3 (P.edgeUnitTangent j) +
        sy • ((exactDy'H k (l - x') y' z' - exactDy'H k (-x') y' z') • toCVec3 P.frame.normal) +
        (1 : ℂ) • ((exactDz'H k (l - x') y' z' - exactDz'H k (-x') y' z') •
          toCVec3 (P.edgeOutNormal j))) -
      ((-(seriesDxH k (l - x') y' z' - seriesDxH k (-x') y' z')) • toCVec3 (P.edgeUnitTangent j) +
        sy • ((seriesDy'H p k (l - x') y' z' ‖r - P.vertex3D j‖ -
          seriesDy'H p k (-x') y' z' ‖r - P.vertex3D j‖) • toCVec3 P.frame.normal) +
        (1 : ℂ) • ((seriesDz'H p k (l - x') y' z' ‖r - P.vertex3D j‖ -
          seriesDz'H p k (-x') y' z' ‖r - P.vertex3D j‖) • toCVec3 (P.edgeOutNormal j)))‖ ≤
      ((if z' = 0 then 0 else y' * l / (2 * Real.pi * z' ^ 2)) +
        l / (2 * Real.pi * Real.sqrt (y' ^ 2 + z' ^ 2))) *
        ((|k| * l) ^ p / (p.factorial : ℝ)) := by
  dsimp only; simp_rw [← exactDxH_eq_seriesDxH]
  refine (norm_frameVec_sub_le P.frame.norm_normal (P.norm_edgeOutNormal j) _ hsy norm_one
    _ _ _ _).trans ?_
  rw [add_mul]
  have hM : ∀ t ∈ Set.uIcc (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r),
      |r3D t y' (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) -
        ‖r - P.vertex3D j‖| ≤ P.edgeLength j :=
    fun _ ht ↦ hy_abs ▸ abs_r3D_sub_vertex3D_le P j r ht
  refine add_le_add ?_ ?_
  · have hb := norm_segDy'H_sub_le p k _ _ y' _ ‖r - P.vertex3D j‖ (P.edgeLength j) hM hsmall
    rwa [abs_sub_edge_coords (P.edgeLength j) _ (P.edgeLength_pos j), abs_of_nonneg hy_nonneg]
      at hb
  · have hb := norm_seriesDz'H_sub_le p k _ _ y' _ hyz ‖r - P.vertex3D j‖ (P.edgeLength j) hM
      hsmall
    rwa [abs_sub_edge_coords (P.edgeLength j) _ (P.edgeLength_pos j)] at hb

private lemma norm_edge_gradJ_sub_le (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (j : Fin n) (k : ℝ) (r : Vec3)
    {y' : ℝ} (hy_nonneg : 0 ≤ y') (hy_abs : |patchHeight P r| = y')
    (hyz : y' ^ 2 + localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ^ 2 ≠ 0)
    {sx sz : ℂ} (hsz : ‖sz‖ = 1) (hsmall : |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) :
    let l := P.edgeLength j; let x' := localX (P.vertex3D j) (P.vertex3D (j + 1)) r
    let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
    let ρ := Real.sqrt (y' ^ 2 + z' ^ 2)
    ‖(sx * (exactDxy'H k (l - x') y' z' - exactDxy'H k (-x') y' z')) •
          toCVec3 (P.edgeUnitTangent j) +
        (-1 : ℂ) • ((exactDy'2H k (l - x') y' z' - exactDy'2H k (-x') y' z') •
          toCVec3 P.frame.normal) +
        sz • ((exactDz'y'H k (l - x') y' z' - exactDz'y'H k (-x') y' z') •
          toCVec3 (P.edgeOutNormal j)) -
      ((sx * (seriesDxy'H k (l - x') y' z' - seriesDxy'H k (-x') y' z')) •
          toCVec3 (P.edgeUnitTangent j) +
        (-1 : ℂ) • ((seriesDy'2H p k (l - x') y' z' ‖r - P.vertex3D j‖ -
          seriesDy'2H p k (-x') y' z' ‖r - P.vertex3D j‖) • toCVec3 P.frame.normal) +
        sz • ((seriesDz'y'H p k (l - x') y' z' ‖r - P.vertex3D j‖ -
          seriesDz'y'H p k (-x') y' z' ‖r - P.vertex3D j‖) • toCVec3 (P.edgeOutNormal j)))‖ ≤
      ((if z' = 0 then 0 else (|k| / (2 * Real.pi * |z'|) + |z'| * (|k| / ρ ^ 2 + 1 / ρ ^ 3) /
          (2 * Real.pi)) * l) + y' * (|k| / ρ ^ 2 + 1 / ρ ^ 3) * l / (2 * Real.pi)) *
        ((|k| * l) ^ p / (p.factorial : ℝ)) := by
  dsimp only; simp_rw [← exactDxy'H_eq_seriesDxy'H]
  refine (norm_frameVec_sub_le P.frame.norm_normal (P.norm_edgeOutNormal j) _
    (by simp : ‖(-1 : ℂ)‖ = 1) hsz _ _ _ _).trans ?_
  rw [add_mul]
  have hM : ∀ t ∈ Set.uIcc (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r),
      |r3D t y' (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) -
        ‖r - P.vertex3D j‖| ≤ P.edgeLength j :=
    fun _ ht ↦ hy_abs ▸ abs_r3D_sub_vertex3D_le P j r ht
  refine add_le_add ?_ ?_
  · have hb := norm_segDy'2H_sub_le p k _ _ y' _ ‖r - P.vertex3D j‖ (P.edgeLength j) hM hsmall
    rwa [abs_sub_edge_coords (P.edgeLength j) _ (P.edgeLength_pos j)] at hb
  · have hb := norm_seriesDz'y'H_sub_le p k _ _ y' _ hyz ‖r - P.vertex3D j‖ (P.edgeLength j) hM
      hsmall
    rwa [abs_sub_edge_coords (P.edgeLength j) _ (P.edgeLength_pos j), abs_of_nonneg hy_nonneg]
      at hb

/-! ### Explicit quantitative factorial error bounds for `r₀ j = ‖r - P.vertex3D j‖` -/

/-- Explicit factorial error bound for `patchSingleLayerSeries` with vertex reference distances
$r_{0, j} = \|\mathbf{r} - \mathbf{v}_j\|$ for all evaluation points `r : Vec3` (including $h = 0$
and self-panel evaluation `r ∈ P.surface3D`). -/
theorem norm_patchSingleLayerSeries_sub_le (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hsmall : ∀ j : Fin n, |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) :
    ‖patchSingleLayer P k r -
        patchSingleLayerSeries p P k r (fun j ↦ ‖r - P.vertex3D j‖)‖ ≤
      ∑ j : Fin n,
        let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
        (if z' = 0 then 0 else P.edgeLength j / (2 * Real.pi * |k| * |z'|)) *
          ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ)) := by
  rw [patchSingleLayer_eq_sum_exactPrimitiveH P hk r, patchSingleLayerSeries_def,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_); dsimp only
  have hb := norm_segH_sub_le p hk (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
    (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r) |patchHeight P r|
    (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) ‖r - P.vertex3D j‖
    (P.edgeLength j) (fun _ ht ↦ abs_r3D_sub_vertex3D_le P j r ht) (hsmall j)
  rwa [abs_sub_edge_coords (P.edgeLength j) _ (P.edgeLength_pos j)] at hb

/-- Explicit factorial error bound for `patchDoubleLayerSeriesPos` ($h > 0$) with
$r_{0, j} = \|\mathbf{r} - \mathbf{v}_j\|$. -/
theorem norm_patchDoubleLayerSeriesPos_sub_le (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hpos : 0 < patchHeight P r)
    (hsmall : ∀ j : Fin n, |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) :
    ‖patchDoubleLayer P k r -
        patchDoubleLayerSeriesPos p P k r (fun j ↦ ‖r - P.vertex3D j‖)‖ ≤
      ∑ j : Fin n,
        let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
        (if z' = 0 then 0 else patchHeight P r * P.edgeLength j / (2 * Real.pi * z' ^ 2)) *
          ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ)) := by
  rw [patchDoubleLayer_eq_sum_pos P hk r hpos, patchDoubleLayerSeriesPos_def,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_); dsimp only
  rw [segmentJPos_eq, segmentJPos_eq, show ∀ u v : ℂ, -u - -v = -(u - v) from fun _ _ ↦ by ring,
    norm_neg]
  have hb := norm_segDy'H_sub_le p k _ _ (patchHeight P r) _ ‖r - P.vertex3D j‖ (P.edgeLength j)
    (fun _ ht ↦ abs_of_pos hpos ▸ abs_r3D_sub_vertex3D_le P j r ht) (hsmall j)
  rwa [abs_sub_edge_coords (P.edgeLength j) _ (P.edgeLength_pos j), abs_of_pos hpos] at hb

/-- Explicit factorial error bound for `patchDoubleLayerSeriesPos` at $h = 0$ away from the patch
closure ($\mathbf{r} \notin \overline{\Delta}$). -/
theorem norm_patchDoubleLayerSeriesPos_sub_le_zero_offPatch (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hh : patchHeight P r = 0)
    (hout : patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ))) :
    ‖patchDoubleLayer P k r -
        patchDoubleLayerSeriesPos p P k r (fun j ↦ ‖r - P.vertex3D j‖)‖ ≤ 0 := by
  rw [patchDoubleLayer_eq_sum_zero_offPatch P hk r hh hout, patchDoubleLayerSeriesPos_def, hh]
  have heq : ∀ j : Fin n, ∀ x z' : ℝ,
      exactDy'H k x 0 z' = seriesDy'H p k x 0 z' ‖r - P.vertex3D j‖ := fun j x z' ↦ by
    simp [exactDy'H_def, seriesDy'H_def, auxV_def]
  have hsum : (∑ j : Fin n, segmentJPos
      (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r) 0
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r) 0
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))) =
      ∑ j : Fin n, segmentJPos
      (seriesDy'H p k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r) 0
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) ‖r - P.vertex3D j‖)
      (seriesDy'H p k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r) 0
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) ‖r - P.vertex3D j‖) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [heq j, heq j]
  rw [hsum, sub_self, norm_zero]

/-- Explicit factorial error bound for `patchDoubleLayerSeriesPos` ($h \ge 0$ away from the patch
closure) with $r_{0, j} = \|\mathbf{r} - \mathbf{v}_j\|$. -/
theorem norm_patchDoubleLayerSeriesPos_sub_le_nonneg (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hnonneg : 0 ≤ patchHeight P r)
    (hdom : patchHeight P r ≠ 0 ∨ patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)))
    (hsmall : ∀ j : Fin n, |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) :
    ‖patchDoubleLayer P k r -
        patchDoubleLayerSeriesPos p P k r (fun j ↦ ‖r - P.vertex3D j‖)‖ ≤
      ∑ j : Fin n,
        let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
        (if z' = 0 then 0 else patchHeight P r * P.edgeLength j / (2 * Real.pi * z' ^ 2)) *
          ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ)) := by
  rcases eq_or_lt_of_le hnonneg with hh0 | hpos
  · rcases hdom with hne | hout
    · exact absurd hh0.symm hne
    · refine (norm_patchDoubleLayerSeriesPos_sub_le_zero_offPatch p P hk r hh0.symm hout).trans ?_
      rw [← hh0]
      simp
  · exact norm_patchDoubleLayerSeriesPos_sub_le p P hk r hpos hsmall

/-- Explicit factorial error bound for `patchDoubleLayerSeriesNeg` ($h < 0$) with
$r_{0, j} = \|\mathbf{r} - \mathbf{v}_j\|$. -/
theorem norm_patchDoubleLayerSeriesNeg_sub_le (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hneg : patchHeight P r < 0)
    (hsmall : ∀ j : Fin n, |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) :
    ‖patchDoubleLayer P k r -
        patchDoubleLayerSeriesNeg p P k r (fun j ↦ ‖r - P.vertex3D j‖)‖ ≤
      ∑ j : Fin n,
        let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
        (if z' = 0 then 0 else |patchHeight P r| * P.edgeLength j / (2 * Real.pi * z' ^ 2)) *
          ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ)) := by
  rw [patchDoubleLayer_eq_sum_neg P hk r hneg, patchDoubleLayerSeriesNeg_def,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_); dsimp only
  rw [segmentJNeg_eq, segmentJNeg_eq]
  have hb := norm_segDy'H_sub_le p k _ _ |patchHeight P r| _ ‖r - P.vertex3D j‖ (P.edgeLength j)
    (fun _ ht ↦ abs_r3D_sub_vertex3D_le P j r ht) (hsmall j)
  rwa [abs_sub_edge_coords (P.edgeLength j) _ (P.edgeLength_pos j), abs_abs] at hb

/-- Explicit factorial error bound for `patchGradSingleLayerSeriesPos` ($h > 0$) with
$r_{0, j} = \|\mathbf{r} - \mathbf{v}_j\|$. -/
theorem norm_patchGradSingleLayerSeriesPos_sub_le (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hpos : 0 < patchHeight P r)
    (hsmall : ∀ j : Fin n, |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) :
    ‖patchGradSingleLayer P k r -
        patchGradSingleLayerSeriesPos p P k r (fun j ↦ ‖r - P.vertex3D j‖)‖ ≤
      ∑ j : Fin n,
        let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
        ((if z' = 0 then 0 else patchHeight P r * P.edgeLength j / (2 * Real.pi * z' ^ 2)) +
          P.edgeLength j / (2 * Real.pi * Real.sqrt (patchHeight P r ^ 2 + z' ^ 2))) *
          ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ)) := by
  rw [patchGradSingleLayer_eq_sum_pos P hk r hpos, patchGradSingleLayerSeriesPos_def,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hyz : patchHeight P r ^ 2 +
      localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hpos.ne') (sq_nonneg _)).ne'
  simpa only [segmentGradI'Pos_eq, one_smul] using
    norm_edge_gradI_sub_le p P j k r hpos.le (abs_of_pos hpos) hyz norm_one (hsmall j)

/-- Explicit factorial error bound for `patchGradSingleLayerSeriesPos` at $h = 0$ away from the
patch closure and extended edge lines ($\mathbf{r} \notin \overline{\Delta}$ and
$\forall j, z_j' \ne 0$). -/
theorem norm_patchGradSingleLayerSeriesPos_sub_le_zero_offPatch (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hh : patchHeight P r = 0)
    (hout : patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)))
    (hz : ∀ j : Fin n, localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ≠ 0)
    (hsmall : ∀ j : Fin n, |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) :
    ‖patchGradSingleLayer P k r -
        patchGradSingleLayerSeriesPos p P k r (fun j ↦ ‖r - P.vertex3D j‖)‖ ≤
      ∑ j : Fin n,
        let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
        ((if z' = 0 then 0 else patchHeight P r * P.edgeLength j / (2 * Real.pi * z' ^ 2)) +
          P.edgeLength j / (2 * Real.pi * Real.sqrt (patchHeight P r ^ 2 + z' ^ 2))) *
          ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ)) := by
  rw [patchGradSingleLayer_eq_sum_zero_offPatch P hk r hh hout hz,
    patchGradSingleLayerSeriesPos_def, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hyz : patchHeight P r ^ 2 +
      localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (hz j))).ne'
  simpa only [segmentGradI'Pos_eq, one_smul] using
    norm_edge_gradI_sub_le p P j k r hh.symm.le (by rw [hh, abs_zero]) hyz norm_one (hsmall j)

/-- Explicit factorial error bound for `patchGradSingleLayerSeriesPos` for $h \ge 0$ away from the
patch closure and extended edge lines ($h > 0$, or $h = 0$ with
$\mathbf{r} \notin \overline{\Delta}$ and $\forall j, z_j' \ne 0$). -/
theorem norm_patchGradSingleLayerSeriesPos_sub_le_nonneg (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hnonneg : 0 ≤ patchHeight P r)
    (hdom : patchHeight P r ≠ 0 ∨
      (patchOriginW P r ∉ TauCeti.filledHull
        (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)) ∧
       ∀ j : Fin n, localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ≠ 0))
    (hsmall : ∀ j : Fin n, |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) :
    ‖patchGradSingleLayer P k r -
        patchGradSingleLayerSeriesPos p P k r (fun j ↦ ‖r - P.vertex3D j‖)‖ ≤
      ∑ j : Fin n,
        let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
        ((if z' = 0 then 0 else patchHeight P r * P.edgeLength j / (2 * Real.pi * z' ^ 2)) +
          P.edgeLength j / (2 * Real.pi * Real.sqrt (patchHeight P r ^ 2 + z' ^ 2))) *
          ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ)) := by
  rcases eq_or_lt_of_le hnonneg with hh0 | hpos
  · rcases hdom with hne | ⟨hout, hz⟩
    · exact absurd hh0.symm hne
    · exact norm_patchGradSingleLayerSeriesPos_sub_le_zero_offPatch p P hk r hh0.symm hout hz
        hsmall
  · exact norm_patchGradSingleLayerSeriesPos_sub_le p P hk r hpos hsmall

/-- Explicit factorial error bound for `patchGradSingleLayerSeriesNeg` ($h < 0$) with
$r_{0, j} = \|\mathbf{r} - \mathbf{v}_j\|$. -/
theorem norm_patchGradSingleLayerSeriesNeg_sub_le (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hneg : patchHeight P r < 0)
    (hsmall : ∀ j : Fin n, |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) :
    ‖patchGradSingleLayer P k r -
        patchGradSingleLayerSeriesNeg p P k r (fun j ↦ ‖r - P.vertex3D j‖)‖ ≤
      ∑ j : Fin n,
        let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
        ((if z' = 0 then 0 else |patchHeight P r| * P.edgeLength j / (2 * Real.pi * z' ^ 2)) +
          P.edgeLength j / (2 * Real.pi * Real.sqrt (|patchHeight P r| ^ 2 + z' ^ 2))) *
          ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ)) := by
  rw [patchGradSingleLayer_eq_sum_neg P hk r hneg, patchGradSingleLayerSeriesNeg_def,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hyz : |patchHeight P r| ^ 2 +
      localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (abs_ne_zero.mpr hneg.ne)) (sq_nonneg _)).ne'
  simpa only [segmentGradI'Neg_eq, neg_one_smul, one_smul, sub_eq_add_neg] using
    norm_edge_gradI_sub_le p P j k r (abs_nonneg _) rfl hyz (by simp : ‖(-1 : ℂ)‖ = 1) (hsmall j)

/-- Explicit factorial error bound for `patchGradDoubleLayerSeriesPos` ($h > 0$) with
$r_{0, j} = \|\mathbf{r} - \mathbf{v}_j\|$. -/
theorem norm_patchGradDoubleLayerSeriesPos_sub_le (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hpos : 0 < patchHeight P r)
    (hsmall : ∀ j : Fin n, |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) :
    ‖patchGradDoubleLayer P k r -
        patchGradDoubleLayerSeriesPos p P k r (fun j ↦ ‖r - P.vertex3D j‖)‖ ≤
      ∑ j : Fin n,
        let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
        let ρ := Real.sqrt (patchHeight P r ^ 2 + z' ^ 2)
        ((if z' = 0 then 0 else (|k| / (2 * Real.pi * |z'|) + |z'| * (|k| / ρ ^ 2 + 1 / ρ ^ 3) /
            (2 * Real.pi)) * P.edgeLength j) +
          patchHeight P r * (|k| / ρ ^ 2 + 1 / ρ ^ 3) * P.edgeLength j / (2 * Real.pi)) *
          ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ)) := by
  rw [patchGradDoubleLayer_eq_sum_pos P hk r hpos, patchGradDoubleLayerSeriesPos_def,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hyz : patchHeight P r ^ 2 +
      localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hpos.ne') (sq_nonneg _)).ne'
  simpa only [segmentGradJ'Pos_eq, one_mul, neg_one_smul, sub_eq_add_neg] using
    norm_edge_gradJ_sub_le p P j k r hpos.le (abs_of_pos hpos) hyz (sx := 1)
      (by simp : ‖(-1 : ℂ)‖ = 1) (hsmall j)

/-- Explicit factorial error bound for `patchGradDoubleLayerSeriesPos` at $h = 0$ away from the
patch closure and extended edge lines ($\mathbf{r} \notin \overline{\Delta}$ and
$\forall j, z_j' \ne 0$). -/
theorem norm_patchGradDoubleLayerSeriesPos_sub_le_zero_offPatch (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hh : patchHeight P r = 0)
    (hout : patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)))
    (hz : ∀ j : Fin n, localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ≠ 0)
    (hsmall : ∀ j : Fin n, |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) :
    ‖patchGradDoubleLayer P k r -
        patchGradDoubleLayerSeriesPos p P k r (fun j ↦ ‖r - P.vertex3D j‖)‖ ≤
      ∑ j : Fin n,
        let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
        ((|k| / (2 * Real.pi * |z'|) + |z'| * (|k| / z' ^ 2 + 1 / |z'| ^ 3) / (2 * Real.pi)) *
            P.edgeLength j) *
          ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ)) := by
  rw [patchGradDoubleLayer_eq_sum_zero_offPatch P hk r hh hout hz,
    patchGradDoubleLayerSeriesPos_def, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hyz : patchHeight P r ^ 2 +
      localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (hz j))).ne'
  have hb := norm_edge_gradJ_sub_le p P j k r hh.symm.le (by rw [hh, abs_zero]) hyz (sx := 1)
    (by simp : ‖(-1 : ℂ)‖ = 1) (hsmall j)
  dsimp only at hb
  simp only [hh, hz j, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, Real.sqrt_sq_eq_abs, sq_abs, zero_mul, zero_div, add_zero] at hb
  simpa only [hh, segmentGradJ'Pos_eq, one_mul, neg_one_smul, sub_eq_add_neg] using hb

/-- Explicit factorial error bound for `patchGradDoubleLayerSeriesPos` for $h \ge 0$ away from the
patch closure and extended edge lines ($h > 0$, or $h = 0$ with
$\mathbf{r} \notin \overline{\Delta}$ and $\forall j, z_j' \ne 0$). -/
theorem norm_patchGradDoubleLayerSeriesPos_sub_le_nonneg (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hnonneg : 0 ≤ patchHeight P r)
    (hdom : patchHeight P r ≠ 0 ∨
      (patchOriginW P r ∉ TauCeti.filledHull
        (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)) ∧
       ∀ j : Fin n, localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ≠ 0))
    (hsmall : ∀ j : Fin n, |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) :
    ‖patchGradDoubleLayer P k r -
        patchGradDoubleLayerSeriesPos p P k r (fun j ↦ ‖r - P.vertex3D j‖)‖ ≤
      ∑ j : Fin n,
        let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
        let ρ := Real.sqrt (patchHeight P r ^ 2 + z' ^ 2)
        ((if z' = 0 then 0 else (|k| / (2 * Real.pi * |z'|) + |z'| * (|k| / ρ ^ 2 + 1 / ρ ^ 3) /
            (2 * Real.pi)) * P.edgeLength j) +
          patchHeight P r * (|k| / ρ ^ 2 + 1 / ρ ^ 3) * P.edgeLength j / (2 * Real.pi)) *
          ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ)) := by
  rcases eq_or_lt_of_le hnonneg with hh0 | hpos
  · rcases hdom with hne | ⟨hout, hz⟩
    · exact absurd hh0.symm hne
    · refine (norm_patchGradDoubleLayerSeriesPos_sub_le_zero_offPatch p P hk r hh0.symm hout hz
        hsmall).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      simp only [← hh0, hz j, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add, Real.sqrt_sq_eq_abs, sq_abs, zero_mul, zero_div, add_zero]
  · exact norm_patchGradDoubleLayerSeriesPos_sub_le p P hk r hpos hsmall

/-- Explicit factorial error bound for `patchGradDoubleLayerSeriesNeg` ($h < 0$) with
$r_{0, j} = \|\mathbf{r} - \mathbf{v}_j\|$. -/
theorem norm_patchGradDoubleLayerSeriesNeg_sub_le (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hneg : patchHeight P r < 0)
    (hsmall : ∀ j : Fin n, |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) :
    ‖patchGradDoubleLayer P k r -
        patchGradDoubleLayerSeriesNeg p P k r (fun j ↦ ‖r - P.vertex3D j‖)‖ ≤
      ∑ j : Fin n,
        let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
        let ρ := Real.sqrt (|patchHeight P r| ^ 2 + z' ^ 2)
        ((if z' = 0 then 0 else (|k| / (2 * Real.pi * |z'|) + |z'| * (|k| / ρ ^ 2 + 1 / ρ ^ 3) /
            (2 * Real.pi)) * P.edgeLength j) +
          |patchHeight P r| * (|k| / ρ ^ 2 + 1 / ρ ^ 3) * P.edgeLength j / (2 * Real.pi)) *
          ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ)) := by
  rw [patchGradDoubleLayer_eq_sum_neg P hk r hneg, patchGradDoubleLayerSeriesNeg_def,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hyz : |patchHeight P r| ^ 2 +
      localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (abs_ne_zero.mpr hneg.ne)) (sq_nonneg _)).ne'
  simpa only [segmentGradJ'Neg_eq, neg_one_mul, neg_one_smul, one_smul, sub_eq_add_neg] using
    norm_edge_gradJ_sub_le p P j k r (abs_nonneg _) rfl hyz (sx := -1) norm_one (hsmall j)

/-! ### Non-vacuity witness on the unit square -/

/-- Non-vacuity witness on `[0, 1] × [0, 1]` at `r = (2, 3, 1)` ($h = 1 > 0$) proving
$p \to \infty$ convergence and explicit factorial error bounds for all four series layer
potentials with $r_{0, j} = \|\mathbf{r} - \mathbf{v}_j\|$. -/
theorem unitSquare_patchSeries_convergence_witness {k : ℝ} (hk : k ≠ 0) :
    ∃ P : BoundaryElement.FlatPolygonPatch 4,
      let r : Vec3 := WithLp.toLp 2 ![2, 3, 1]
      let r₀ : Fin 4 → ℝ := fun j ↦ ‖r - P.vertex3D j‖
      patchHeight P r = 1 ∧
      Tendsto (fun p : ℕ ↦ patchSingleLayerSeries p P k r r₀) atTop
        (nhds (patchSingleLayer P k r)) ∧
      Tendsto (fun p : ℕ ↦ patchGradSingleLayerSeriesPos p P k r r₀) atTop
        (nhds (patchGradSingleLayer P k r)) ∧
      Tendsto (fun p : ℕ ↦ patchDoubleLayerSeriesPos p P k r r₀) atTop
        (nhds (patchDoubleLayer P k r)) ∧
      Tendsto (fun p : ℕ ↦ patchGradDoubleLayerSeriesPos p P k r r₀) atTop
        (nhds (patchGradDoubleLayer P k r)) ∧
      (∀ p : ℕ, (∀ j : Fin 4, |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) →
        ‖patchSingleLayer P k r - patchSingleLayerSeries p P k r r₀‖ ≤
          (∑ j : Fin 4,
            let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
            (if z' = 0 then 0 else P.edgeLength j / (2 * Real.pi * |k| * |z'|)) *
              ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ))) ∧
        ‖patchGradSingleLayer P k r - patchGradSingleLayerSeriesPos p P k r r₀‖ ≤
          (∑ j : Fin 4,
            let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
            ((if z' = 0 then 0 else patchHeight P r * P.edgeLength j / (2 * Real.pi * z' ^ 2)) +
              P.edgeLength j / (2 * Real.pi * Real.sqrt (patchHeight P r ^ 2 + z' ^ 2))) *
              ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ))) ∧
        ‖patchDoubleLayer P k r - patchDoubleLayerSeriesPos p P k r r₀‖ ≤
          (∑ j : Fin 4,
            let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
            (if z' = 0 then 0 else patchHeight P r * P.edgeLength j / (2 * Real.pi * z' ^ 2)) *
              ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ))) ∧
        ‖patchGradDoubleLayer P k r - patchGradDoubleLayerSeriesPos p P k r r₀‖ ≤
          (∑ j : Fin 4,
            let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
            let ρ := Real.sqrt (patchHeight P r ^ 2 + z' ^ 2)
            ((if z' = 0 then 0 else (|k| / (2 * Real.pi * |z'|) + |z'| * (|k| / ρ ^ 2 +
                1 / ρ ^ 3) / (2 * Real.pi)) * P.edgeLength j) +
              patchHeight P r * (|k| / ρ ^ 2 + 1 / ρ ^ 3) * P.edgeLength j / (2 * Real.pi)) *
              ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ)))) := by
  obtain ⟨P, horig, hnorm, _⟩ := BoundaryElement.exists_flatPolygonPatch_unitSquare
  let r : Vec3 := WithLp.toLp 2 ![2, 3, 1]
  have hh : patchHeight P r = 1 := by
    rw [patchHeight_def, localH_def, horig, hnorm, sub_zero,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [r, dotProduct, Fin.sum_univ_three]
  have hpos : 0 < patchHeight P r := hh ▸ zero_lt_one
  exact ⟨P, hh, tendsto_patchSingleLayerSeries_atTop P hk r _,
    tendsto_patchGradSingleLayerSeriesPos_atTop P hk r hpos _,
    tendsto_patchDoubleLayerSeriesPos_atTop P hk r hpos _,
    tendsto_patchGradDoubleLayerSeriesPos_atTop P hk r hpos _,
    fun p hp ↦ ⟨norm_patchSingleLayerSeries_sub_le p P hk r hp,
      norm_patchGradSingleLayerSeriesPos_sub_le p P hk r hpos hp,
      norm_patchDoubleLayerSeriesPos_sub_le p P hk r hpos hp,
      norm_patchGradDoubleLayerSeriesPos_sub_le p P hk r hpos hp⟩⟩

/-- Non-vacuity off-patch in-plane witness on `[0, 1] × [0, 1]` at `r = (2, 3, 0)` ($h = 0$,
$\mathbf{r} \notin \overline{\Delta}$, $\forall j, z_j' \ne 0$) proving $p \to \infty$ convergence
and explicit factorial error bounds for all four series layer potentials with
$r_{0, j} = \|\mathbf{r} - \mathbf{v}_j\|$. -/
theorem unitSquare_patchSeries_inPlane_witness {k : ℝ} (hk : k ≠ 0) :
    ∃ P : BoundaryElement.FlatPolygonPatch 4,
      let r : Vec3 := WithLp.toLp 2 ![2, 3, 0]
      let r₀ : Fin 4 → ℝ := fun j ↦ ‖r - P.vertex3D j‖
      patchHeight P r = 0 ∧
      patchOriginW P r ∉ TauCeti.filledHull
        (BoundaryElement.polygonalLoop 4 P.hn P.vertices2D '' Set.Icc 0 (4 : ℝ)) ∧
      (∀ j : Fin 4, localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ≠ 0) ∧
      Tendsto (fun p : ℕ ↦ patchSingleLayerSeries p P k r r₀) atTop
        (nhds (patchSingleLayer P k r)) ∧
      Tendsto (fun p : ℕ ↦ patchGradSingleLayerSeriesPos p P k r r₀) atTop
        (nhds (patchGradSingleLayer P k r)) ∧
      Tendsto (fun p : ℕ ↦ patchDoubleLayerSeriesPos p P k r r₀) atTop
        (nhds (patchDoubleLayer P k r)) ∧
      Tendsto (fun p : ℕ ↦ patchGradDoubleLayerSeriesPos p P k r r₀) atTop
        (nhds (patchGradDoubleLayer P k r)) ∧
      (∀ p : ℕ, (∀ j : Fin 4, |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) →
        ‖patchSingleLayer P k r - patchSingleLayerSeries p P k r r₀‖ ≤
          (∑ j : Fin 4,
            let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
            (if z' = 0 then 0 else P.edgeLength j / (2 * Real.pi * |k| * |z'|)) *
              ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ))) ∧
        ‖patchGradSingleLayer P k r - patchGradSingleLayerSeriesPos p P k r r₀‖ ≤
          (∑ j : Fin 4,
            let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
            ((if z' = 0 then 0 else patchHeight P r * P.edgeLength j / (2 * Real.pi * z' ^ 2)) +
              P.edgeLength j / (2 * Real.pi * Real.sqrt (patchHeight P r ^ 2 + z' ^ 2))) *
              ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ))) ∧
        ‖patchDoubleLayer P k r - patchDoubleLayerSeriesPos p P k r r₀‖ ≤ 0 ∧
        ‖patchGradDoubleLayer P k r - patchGradDoubleLayerSeriesPos p P k r r₀‖ ≤
          (∑ j : Fin 4,
            let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
            ((|k| / (2 * Real.pi * |z'|) + |z'| * (|k| / z' ^ 2 + 1 / |z'| ^ 3) /
                (2 * Real.pi)) * P.edgeLength j) *
              ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ)))) := by
  obtain ⟨P, hh, hout, hz, _⟩ := unitSquare_layerPotentials_inPlane_witness hk
  let r : Vec3 := WithLp.toLp 2 ![2, 3, 0]
  exact ⟨P, hh, hout, hz, tendsto_patchSingleLayerSeries_atTop P hk r _,
    tendsto_patchGradSingleLayerSeriesPos_zero_offPatch_atTop P hk r hh hout hz _,
    tendsto_patchDoubleLayerSeriesPos_zero_offPatch_atTop P hk r hh hout _,
    tendsto_patchGradDoubleLayerSeriesPos_zero_offPatch_atTop P hk r hh hout hz _,
    fun p hp ↦ ⟨norm_patchSingleLayerSeries_sub_le p P hk r hp,
      norm_patchGradSingleLayerSeriesPos_sub_le_zero_offPatch p P hk r hh hout hz hp,
      norm_patchDoubleLayerSeriesPos_sub_le_zero_offPatch p P hk r hh hout,
      norm_patchGradDoubleLayerSeriesPos_sub_le_zero_offPatch p P hk r hh hout hz hp⟩⟩

/-- Non-vacuity off-patch in-plane witness on `[0, 1] × [0, 1]` at `r = (2, 3, 0)` ($h = 0$,
`patchOriginW P r ∉ filledHull`) proving $p \to \infty$ convergence and the explicit factorial
error bound for `patchSingleLayerSeries`. -/
theorem unitSquare_patchSingleLayer_inPlane_witness {k : ℝ} (hk : k ≠ 0) :
    ∃ P : BoundaryElement.FlatPolygonPatch 4,
      let r : Vec3 := WithLp.toLp 2 ![2, 3, 0]
      let r₀ : Fin 4 → ℝ := fun j ↦ ‖r - P.vertex3D j‖
      patchHeight P r = 0 ∧
      patchOriginW P r ∉ TauCeti.filledHull
        (BoundaryElement.polygonalLoop 4 P.hn P.vertices2D '' Set.Icc 0 (4 : ℝ)) ∧
      Tendsto (fun p : ℕ ↦ patchSingleLayerSeries p P k r r₀) atTop
        (nhds (patchSingleLayer P k r)) ∧
      ∀ p : ℕ, (∀ j : Fin 4, |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) →
        ‖patchSingleLayer P k r - patchSingleLayerSeries p P k r r₀‖ ≤
          ∑ j : Fin 4,
            let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
            (if z' = 0 then 0 else P.edgeLength j / (2 * Real.pi * |k| * |z'|)) *
              ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ)) := by
  obtain ⟨P, horig, hnorm, hv0, hv1, hv2, hv3⟩ := BoundaryElement.exists_flatPolygonPatch_unitSquare
  let r : Vec3 := WithLp.toLp 2 ![2, 3, 0]
  have hh : patchHeight P r = 0 := by
    rw [patchHeight_def, localH_def, horig, hnorm, sub_zero,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [r, dotProduct, Fin.sum_univ_three]
  let K : Set ℂ := BoundaryElement.polygonalLoop 4 P.hn P.vertices2D '' Set.Icc 0 (4 : ℝ)
  have hK_ne : K.Nonempty := ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hverts : ∀ j : Fin 4, ‖P.vertices2D j‖ ≤ 2 := fun j ↦ match j with
    | 0 => by rw [hv0, norm_zero]; norm_num
    | 1 => by rw [hv1, norm_one]; norm_num
    | 2 => by rw [hv2]; exact (norm_add_le _ _).trans (by rw [norm_one, Complex.norm_I]; norm_num)
    | 3 => by rw [hv3, Complex.norm_I]; norm_num
  have hK_sub : K ⊆ Metric.closedBall (0 : ℂ) 2 := by
    rintro _ ⟨t, ht, rfl⟩
    have hseg : ∃ j : Fin 4, t ∈ Set.Icc (j.1 : ℝ) ((j.1 : ℝ) + 1) := by
      by_cases h1 : t ≤ 1
      · exact ⟨0, ⟨by norm_num; exact ht.1, by norm_num; exact h1⟩⟩
      · by_cases h2 : t ≤ 2
        · exact ⟨1, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
        · by_cases h3 : t ≤ 3
          · exact ⟨2, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
          · exact ⟨3, ⟨by norm_num; linarith, by norm_num; exact ht.2⟩⟩
    obtain ⟨j, hj⟩ := hseg
    rw [Metric.mem_closedBall, dist_zero_right,
      BoundaryElement.polygonalLoop_eq_on_segment 4 P.hn P.vertices2D j hj]
    let s : ℝ := t - (j.1 : ℝ)
    have hs0 : 0 ≤ s := sub_nonneg.mpr hj.1
    have hs1 : s ≤ 1 := sub_le_iff_le_add'.mpr hj.2
    rw [show P.vertices2D j + (s : ℂ) * (P.vertices2D (j + 1) - P.vertices2D j) =
      ((1 - s : ℝ) : ℂ) * P.vertices2D j + (s : ℂ) * P.vertices2D (j + 1) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0]
    nlinarith [hverts j, hverts (j + 1)]
  have hnorm_w : ‖patchOriginW P r‖ ^ 2 = 13 := by
    have hn0 : inner ℝ P.frame.normal (r - P.origin) = 0 := by
      simpa only [patchHeight_def, localH_def] using hh
    have hdec := frame_orthonormal_decomp P.frame (r - P.origin)
    rw [hn0, zero_smul, add_zero] at hdec
    have hr_sq : ‖r - P.origin‖ ^ 2 =
        inner ℝ P.frame.e₁ (r - P.origin) ^ 2 + inner ℝ P.frame.e₂ (r - P.origin) ^ 2 := by
      conv_lhs => rw [hdec]
      rw [norm_add_sq_real, norm_smul, norm_smul, P.frame.norm_e₁, P.frame.norm_e₂,
        real_inner_smul_left, real_inner_smul_right, P.frame.inner_e₁_e₂]
      simp [Real.norm_eq_abs, sq_abs]
    have hw_sq : ‖patchOriginW P r‖ ^ 2 =
        inner ℝ P.frame.e₁ (r - P.origin) ^ 2 + inner ℝ P.frame.e₂ (r - P.origin) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, patchOriginW_def]
      ring
    have hr13 : ‖r - P.origin‖ ^ 2 = 13 := by
      rw [horig, sub_zero, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp [r, dotProduct, Fin.sum_univ_three]
      norm_num
    linarith
  have hout : patchOriginW P r ∉ TauCeti.filledHull K := by
    intro hmem
    have hsub := (TauCeti.filledHull_subset_closedConvexHull hK_ne).trans
      (closedConvexHull_min hK_sub (convex_closedBall 0 2) Metric.isClosed_closedBall)
    have hle : ‖patchOriginW P r‖ ≤ 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hsub hmem
    nlinarith [norm_nonneg (patchOriginW P r)]
  exact ⟨P, hh, hout, tendsto_patchSingleLayerSeries_atTop P hk r _,
    fun p hp ↦ norm_patchSingleLayerSeries_sub_le p P hk r hp⟩

/-- Non-vacuity singular self-panel witness on `[0, 1] × [0, 1]` at the center point
`r = (1/2, 1/2, 0) ∈ P.surface3D` ($h = 0$) proving $p \to \infty$ convergence and the explicit
factorial error bound for `patchSingleLayerSeries`. -/
theorem unitSquare_patchSingleLayer_center_witness {k : ℝ} (hk : k ≠ 0) :
    ∃ P : BoundaryElement.FlatPolygonPatch 4,
      let r : Vec3 := WithLp.toLp 2 ![1 / 2, 1 / 2, 0]
      let r₀ : Fin 4 → ℝ := fun j ↦ ‖r - P.vertex3D j‖
      r ∈ P.surface3D ∧
      patchHeight P r = 0 ∧
      Tendsto (fun p : ℕ ↦ patchSingleLayerSeries p P k r r₀) atTop
        (nhds (patchSingleLayer P k r)) ∧
      ∀ p : ℕ, (∀ j : Fin 4, |k| * P.edgeLength j / (p.succ : ℝ) ≤ 1 / 2) →
        ‖patchSingleLayer P k r - patchSingleLayerSeries p P k r r₀‖ ≤
          ∑ j : Fin 4,
            let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
            (if z' = 0 then 0 else P.edgeLength j / (2 * Real.pi * |k| * |z'|)) *
              ((|k| * P.edgeLength j) ^ p / (p.factorial : ℝ)) := by
  obtain ⟨P, hr_surf, hh, _, _, _⟩ := unitSquare_selfPanel_patchSingleLayer_eq_sum hk
  let r : Vec3 := WithLp.toLp 2 ![1 / 2, 1 / 2, 0]
  exact ⟨P, hr_surf, hh, tendsto_patchSingleLayerSeries_atTop P hk r _,
    fun p hp ↦ norm_patchSingleLayerSeries_sub_le p P hk r hp⟩

end Papers.arxiv_2103_17196
