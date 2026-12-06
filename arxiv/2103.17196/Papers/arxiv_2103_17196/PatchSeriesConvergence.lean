module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nail A. Gumerov, Ramani Duraiswami,
   "Analytical computation of boundary integrals for the Helmholtz equation in three
   dimensions", arXiv:2103.17196v1, https://arxiv.org/abs/2103.17196. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2103_17196.LayerPotentialDerivatives
public import Papers.arxiv_2103_17196.SeriesApproximation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.MulAction

/-!
# Flat-Polygon Patch Series Approximations and $p \to \infty$ Convergence ($L, L', M, M'$)

Formalizes the 3D triangle-inequality phase bound (Eq. `(12)`), truncated $p$-term series
approximations to all four single-patch Helmholtz layer potentials ($L_{k\Delta}$,
$\mathbf{L}_{k\Delta}'$, $M_{k\Delta}$, $\mathbf{M}_{k\Delta}'$), unconditional $p \to \infty$
convergence of `patchSingleLayerSeries` for all $\mathbf{r} \in \mathbb{R}^3$ (including $h = 0$
and self-panel evaluation $\mathbf{r} \in \Delta$, with no nonvanishing $z_j' \ne 0$ restriction),
and unconditional $p \to \infty$ convergence of the gradient and double-layer series away from the
patch plane ($h \ne 0$) and at off-patch in-plane points ($h = 0$, $\mathbf{r} \notin
\overline{\Delta}$) for Nail A. Gumerov and Ramani Duraiswami, *Analytical computation of boundary
integrals for the Helmholtz equation in three dimensions*, `arXiv:2103.17196v1`
(`BEM_Helmholtz_integrals.tex`, Eqs. `(8)`–`(11)`, `(12)`–`(13)`, `(14)`–`(19)`).
-/

public section

namespace Papers.arxiv_2103_17196

open Real Finset Filter Topology InnerProductSpace

/-! ### Truncated $p$-term series layer potentials on `FlatPolygonPatch` -/

/-- Truncated $p$-term series approximation to $L_{k\Delta}(\mathbf{r})$ on a flat polygon patch
for edge reference distances `r₀ : Fin n → ℝ`. -/
noncomputable def patchSingleLayerSeries (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) (r₀ : Fin n → ℝ) : ℂ :=
  ∑ j : Fin n,
    let x' := localX (P.vertex3D j) (P.vertex3D (j + 1)) r
    let y' := |patchHeight P r|
    let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
    seriesH p k (P.edgeLength j - x') y' z' (r₀ j) - seriesH p k (-x') y' z' (r₀ j)

theorem patchSingleLayerSeries_def (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) (r₀ : Fin n → ℝ) :
    patchSingleLayerSeries p P k r r₀ = ∑ j : Fin n,
      (seriesH p k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)
          (r₀ j) -
        seriesH p k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r) |patchHeight P r|
          (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j)) := by
  unfold patchSingleLayerSeries; rfl

/-- Truncated $p$-term series approximation to $\mathbf{L}_{k\Delta}'(\mathbf{r})$ for $h \ge 0$
(Eqs. `(8)`–`(9)`). -/
noncomputable def patchGradSingleLayerSeriesPos (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) (r₀ : Fin n → ℝ) : CVec3 :=
  ∑ j : Fin n,
    let l := P.edgeLength j; let x' := localX (P.vertex3D j) (P.vertex3D (j + 1)) r
    let h := patchHeight P r; let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
    segmentGradI'Pos (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
      (seriesDxH k (l - x') h z') (seriesDy'H p k (l - x') h z' (r₀ j))
      (seriesDz'H p k (l - x') h z' (r₀ j)) (seriesDxH k (-x') h z')
      (seriesDy'H p k (-x') h z' (r₀ j)) (seriesDz'H p k (-x') h z' (r₀ j))

theorem patchGradSingleLayerSeriesPos_def (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) (r₀ : Fin n → ℝ) :
    patchGradSingleLayerSeriesPos p P k r r₀ = ∑ j : Fin n, segmentGradI'Pos
      (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
      (seriesDxH k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (seriesDy'H p k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j))
      (seriesDz'H p k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j))
      (seriesDxH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (seriesDy'H p k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j))
      (seriesDz'H p k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r) (patchHeight P r)
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j)) := by
  unfold patchGradSingleLayerSeriesPos; rfl

/-- Truncated $p$-term series approximation to $\mathbf{L}_{k\Delta}'(\mathbf{r})$ for $h < 0$
(Eqs. `(10)`–`(11)`). -/
noncomputable def patchGradSingleLayerSeriesNeg (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) (r₀ : Fin n → ℝ) : CVec3 :=
  ∑ j : Fin n,
    let l := P.edgeLength j; let x' := localX (P.vertex3D j) (P.vertex3D (j + 1)) r
    let y' := |patchHeight P r|
    let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
    segmentGradI'Neg (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
      (seriesDxH k (l - x') y' z') (seriesDy'H p k (l - x') y' z' (r₀ j))
      (seriesDz'H p k (l - x') y' z' (r₀ j)) (seriesDxH k (-x') y' z')
      (seriesDy'H p k (-x') y' z' (r₀ j)) (seriesDz'H p k (-x') y' z' (r₀ j))

theorem patchGradSingleLayerSeriesNeg_def (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) (r₀ : Fin n → ℝ) :
    patchGradSingleLayerSeriesNeg p P k r r₀ = ∑ j : Fin n, segmentGradI'Neg
      (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
      (seriesDxH k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (seriesDy'H p k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j))
      (seriesDz'H p k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j))
      (seriesDxH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (seriesDy'H p k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j))
      (seriesDz'H p k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r) |patchHeight P r|
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j)) := by
  unfold patchGradSingleLayerSeriesNeg; rfl

/-- Truncated $p$-term series approximation to $M_{k\Delta}(\mathbf{r})$ for $h \ge 0$
(Eqs. `(8)`–`(9)`). -/
noncomputable def patchDoubleLayerSeriesPos (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) (r₀ : Fin n → ℝ) : ℂ :=
  ∑ j : Fin n,
    let x' := localX (P.vertex3D j) (P.vertex3D (j + 1)) r; let h := patchHeight P r
    let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
    segmentJPos (seriesDy'H p k (P.edgeLength j - x') h z' (r₀ j))
      (seriesDy'H p k (-x') h z' (r₀ j))

theorem patchDoubleLayerSeriesPos_def (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) (r₀ : Fin n → ℝ) :
    patchDoubleLayerSeriesPos p P k r r₀ = ∑ j : Fin n, segmentJPos
      (seriesDy'H p k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j))
      (seriesDy'H p k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r) (patchHeight P r)
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j)) := by
  unfold patchDoubleLayerSeriesPos; rfl

/-- Truncated $p$-term series approximation to $M_{k\Delta}(\mathbf{r})$ for $h < 0$
(Eqs. `(10)`–`(11)`). -/
noncomputable def patchDoubleLayerSeriesNeg (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) (r₀ : Fin n → ℝ) : ℂ :=
  ∑ j : Fin n,
    let x' := localX (P.vertex3D j) (P.vertex3D (j + 1)) r; let y' := |patchHeight P r|
    let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
    segmentJNeg (seriesDy'H p k (P.edgeLength j - x') y' z' (r₀ j))
      (seriesDy'H p k (-x') y' z' (r₀ j))

theorem patchDoubleLayerSeriesNeg_def (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) (r₀ : Fin n → ℝ) :
    patchDoubleLayerSeriesNeg p P k r r₀ = ∑ j : Fin n, segmentJNeg
      (seriesDy'H p k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j))
      (seriesDy'H p k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r) |patchHeight P r|
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j)) := by
  unfold patchDoubleLayerSeriesNeg; rfl

/-- Truncated $p$-term series approximation to $\mathbf{M}_{k\Delta}'(\mathbf{r})$ for $h \ge 0$
(Eqs. `(8)`–`(9)`). -/
noncomputable def patchGradDoubleLayerSeriesPos (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) (r₀ : Fin n → ℝ) : CVec3 :=
  ∑ j : Fin n,
    let l := P.edgeLength j; let x' := localX (P.vertex3D j) (P.vertex3D (j + 1)) r
    let h := patchHeight P r; let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
    segmentGradJ'Pos (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
      (seriesDxy'H k (l - x') h z') (seriesDy'2H p k (l - x') h z' (r₀ j))
      (seriesDz'y'H p k (l - x') h z' (r₀ j)) (seriesDxy'H k (-x') h z')
      (seriesDy'2H p k (-x') h z' (r₀ j)) (seriesDz'y'H p k (-x') h z' (r₀ j))

theorem patchGradDoubleLayerSeriesPos_def (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) (r₀ : Fin n → ℝ) :
    patchGradDoubleLayerSeriesPos p P k r r₀ = ∑ j : Fin n, segmentGradJ'Pos
      (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
      (seriesDxy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (seriesDy'2H p k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j))
      (seriesDz'y'H p k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j))
      (seriesDxy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (seriesDy'2H p k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j))
      (seriesDz'y'H p k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r) (patchHeight P r)
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j)) := by
  unfold patchGradDoubleLayerSeriesPos; rfl

/-- Truncated $p$-term series approximation to $\mathbf{M}_{k\Delta}'(\mathbf{r})$ for $h < 0$
(Eqs. `(10)`–`(11)`). -/
noncomputable def patchGradDoubleLayerSeriesNeg (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) (r₀ : Fin n → ℝ) : CVec3 :=
  ∑ j : Fin n,
    let l := P.edgeLength j; let x' := localX (P.vertex3D j) (P.vertex3D (j + 1)) r
    let y' := |patchHeight P r|
    let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
    segmentGradJ'Neg (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
      (seriesDxy'H k (l - x') y' z') (seriesDy'2H p k (l - x') y' z' (r₀ j))
      (seriesDz'y'H p k (l - x') y' z' (r₀ j)) (seriesDxy'H k (-x') y' z')
      (seriesDy'2H p k (-x') y' z' (r₀ j)) (seriesDz'y'H p k (-x') y' z' (r₀ j))

theorem patchGradDoubleLayerSeriesNeg_def (p : ℕ) {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) (r : Vec3) (r₀ : Fin n → ℝ) :
    patchGradDoubleLayerSeriesNeg p P k r r₀ = ∑ j : Fin n, segmentGradJ'Neg
      (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
      (seriesDxy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (seriesDy'2H p k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j))
      (seriesDz'y'H p k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j))
      (seriesDxy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (seriesDy'2H p k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j))
      (seriesDz'y'H p k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r) |patchHeight P r|
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) (r₀ j)) := by
  unfold patchGradDoubleLayerSeriesNeg; rfl

/-! ### 3D triangle-inequality phase bound along patch edges (Eq. `(12)`) -/

private lemma edgeTangent_vertex3D_eq {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (j : Fin n) :
    edgeTangent (P.vertex3D j) (P.vertex3D (j + 1)) = P.edgeUnitTangent j := by
  rw [edgeTangent_def, ← P.edgeLength_def j, P.edgeUnitTangent_def]

/-- Distance along the $j$-th edge of `P` in local edge coordinates $(s - x', |h|, z')$. -/
theorem norm_sub_edgePoint_eq_r3D {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (j : Fin n) (r : Vec3) (s : ℝ) :
    ‖r - (P.vertex3D j + s • P.edgeUnitTangent j)‖ =
      r3D (s - localX (P.vertex3D j) (P.vertex3D (j + 1)) r) |patchHeight P r|
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) := by
  have horth : inner ℝ P.frame.normal (P.vertex3D (j + 1) - P.vertex3D j) = 0 := by
    have hsub : P.vertex3D (j + 1) - P.vertex3D j = P.edgeLength j • P.edgeUnitTangent j := by
      rw [P.edgeUnitTangent_def, smul_smul, one_div,
        mul_inv_cancel₀ (P.edgeLength_ne_zero j), one_smul]
    rw [hsub, inner_smul_right, P.inner_normal_edgeUnitTangent j, mul_zero]
  rw [← edgeTangent_vertex3D_eq P j,
    norm_sub_segment_eq_r3D P.frame.norm_normal (P.vertex3D_ne_succ j) horth r s,
    localY'_def, patchLocalH_eq]

/-- **Eq. `(12)`**: Reference vertex distance $r_0 = \|\mathbf{r} - \mathbf{v}_j\|$ in local
coordinates $r(-x', |h|, z') = \sqrt{x'^2 + y'^2 + z'^2}$. -/
theorem norm_sub_vertex3D_eq_r3D {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (j : Fin n) (r : Vec3) :
    ‖r - P.vertex3D j‖ =
      r3D (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r) |patchHeight P r|
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) := by
  simpa only [zero_smul, add_zero, zero_sub] using norm_sub_edgePoint_eq_r3D P j r 0

/-- **Eq. `(12)`**: Triangle-inequality phase bound along the $j$-th edge of `P`:
$|k| |r(\mathbf{r}'(s)) - r_0| \le |k| l_j$ for $s \in [0, l_j]$. -/
theorem patch_edge_phase_bound {n : ℕ}
    (P : BoundaryElement.FlatPolygonPatch n) (j : Fin n) (k : ℝ) (r : Vec3)
    {s : ℝ} (hs : s ∈ Set.Icc 0 (P.edgeLength j)) :
    |k| * |‖r - (P.vertex3D j + s • P.edgeUnitTangent j)‖ - ‖r - P.vertex3D j‖| ≤
      |k| * P.edgeLength j := by
  refine (triangle_phase_bound (abs_nonneg k) r (P.vertex3D j + s • P.edgeUnitTangent j)
    (P.vertex3D j)).trans ?_
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1,
    P.norm_edgeUnitTangent j, mul_one]
  exact mul_le_mul_of_nonneg_left hs.2 (abs_nonneg k)

/-- Radial variation bound $|r(t, |h|, z'_j) - \|\mathbf{r} - \mathbf{v}_j\|| \le l_j$ along the
local segment interval $[-x'_j, l_j - x'_j]$ (Eqs. `(12)`–`(13)`). -/
theorem abs_r3D_sub_vertex3D_le {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (j : Fin n) (r : Vec3)
    {t : ℝ} (ht : t ∈ Set.uIcc (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)) :
    |r3D t |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) -
        ‖r - P.vertex3D j‖| ≤ P.edgeLength j := by
  rw [norm_sub_vertex3D_eq_r3D P j r]
  refine (abs_r3D_sub_le_of_mem_uIcc Set.left_mem_uIcc ht).trans_eq ?_
  rw [show P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r -
      (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r) = P.edgeLength j by ring,
    abs_of_pos (P.edgeLength_pos j)]

/-! ### Segment convergence and vector-difference helpers -/

private lemma tendsto_finsetSum_loc {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {g : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun p ↦ ∑ i ∈ s, f i p) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_seriesH_sub (k x₁ x₂ y' z' r₀ : ℝ) :
    Tendsto (fun p : ℕ ↦ seriesH p k x₂ y' z' r₀ - seriesH p k x₁ y' z' r₀) atTop
      (𝓝 (exactPrimitiveH k x₂ y' z' - exactPrimitiveH k x₁ y' z')) := by
  by_cases hz : z' = 0
  · subst hz
    have h2 (p : ℕ) := (series_vanish_of_z_eq_zero p k x₂ y' r₀).1
    have h1 (p : ℕ) := (series_vanish_of_z_eq_zero p k x₁ y' r₀).1
    simp [h2, h1]
  · simpa only [sub_add_cancel, zero_add] using
      (tendsto_seriesH_sub_atTop k x₁ x₂ y' hz r₀).add_const
        (exactPrimitiveH k x₂ y' z' - exactPrimitiveH k x₁ y' z')

private lemma tendsto_seriesDy'H_sub (k x₁ x₂ y' z' r₀ : ℝ) :
    Tendsto (fun p : ℕ ↦ seriesDy'H p k x₂ y' z' r₀ - seriesDy'H p k x₁ y' z' r₀) atTop
      (𝓝 (exactDy'H k x₂ y' z' - exactDy'H k x₁ y' z')) := by
  by_cases hz : z' = 0
  · subst hz
    have h2 (p : ℕ) := (series_vanish_of_z_eq_zero p k x₂ y' r₀).2.2.1
    have h1 (p : ℕ) := (series_vanish_of_z_eq_zero p k x₁ y' r₀).2.2.1
    simp [h2, h1]
  · simpa only [sub_add_cancel, zero_add] using
      (tendsto_seriesDy'H_sub_atTop k x₁ x₂ y' hz r₀).add_const
        (exactDy'H k x₂ y' z' - exactDy'H k x₁ y' z')

private lemma tendsto_seriesDz'H_sub (k x₁ x₂ y' z' : ℝ) (hyz : y' ^ 2 + z' ^ 2 ≠ 0) (r₀ : ℝ) :
    Tendsto (fun p : ℕ ↦ seriesDz'H p k x₂ y' z' r₀ - seriesDz'H p k x₁ y' z' r₀) atTop
      (𝓝 (exactDz'H k x₂ y' z' - exactDz'H k x₁ y' z')) := by
  simpa only [sub_add_cancel, zero_add] using
    (tendsto_seriesDz'H_sub_atTop k x₁ x₂ y' z' hyz r₀).add_const
      (exactDz'H k x₂ y' z' - exactDz'H k x₁ y' z')

private lemma tendsto_seriesDy'2H_sub (k x₁ x₂ y' z' r₀ : ℝ) :
    Tendsto (fun p : ℕ ↦ seriesDy'2H p k x₂ y' z' r₀ - seriesDy'2H p k x₁ y' z' r₀) atTop
      (𝓝 (exactDy'2H k x₂ y' z' - exactDy'2H k x₁ y' z')) := by
  by_cases hz : z' = 0
  · subst hz
    have h2 (p : ℕ) := (series_vanish_of_z_eq_zero p k x₂ y' r₀).2.2.2.2
    have h1 (p : ℕ) := (series_vanish_of_z_eq_zero p k x₁ y' r₀).2.2.2.2
    simp [h2, h1]
  · simpa only [sub_add_cancel, zero_add] using
      (tendsto_seriesDy'2H_sub_atTop k x₁ x₂ y' hz r₀).add_const
        (exactDy'2H k x₂ y' z' - exactDy'2H k x₁ y' z')

private lemma tendsto_seriesDz'y'H_sub (k x₁ x₂ y' z' : ℝ) (hyz : y' ^ 2 + z' ^ 2 ≠ 0) (r₀ : ℝ) :
    Tendsto (fun p : ℕ ↦ seriesDz'y'H p k x₂ y' z' r₀ - seriesDz'y'H p k x₁ y' z' r₀) atTop
      (𝓝 (exactDz'y'H k x₂ y' z' - exactDz'y'H k x₁ y' z')) := by
  simpa only [sub_add_cancel, zero_add] using
    (tendsto_seriesDz'y'H_sub_atTop k x₁ x₂ y' z' hyz r₀).add_const
      (exactDz'y'H k x₂ y' z' - exactDz'y'H k x₁ y' z')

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

/-! ### Unconditional $p \to \infty$ convergence for all four layer potentials -/

/-- Unconditional $p \to \infty$ convergence of `patchSingleLayerSeries` to `patchSingleLayer`
for any $k \ne 0$, any evaluation point `r : Vec3` (including $h = 0$ and self-panel points
`r ∈ P.surface3D`, with no $z_j' \ne 0$ restriction), and arbitrary `r₀ : Fin n → ℝ`. -/
theorem tendsto_patchSingleLayerSeries_atTop {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (r₀ : Fin n → ℝ) :
    Tendsto (fun p : ℕ ↦ patchSingleLayerSeries p P k r r₀) atTop
      (𝓝 (patchSingleLayer P k r)) := by
  rw [patchSingleLayer_eq_sum_exactPrimitiveH P hk r]
  simp only [patchSingleLayerSeries_def]
  exact tendsto_finsetSum_loc Finset.univ fun j _ ↦ tendsto_seriesH_sub k _ _ _ _ (r₀ j)

/-- Unconditional $p \to \infty$ convergence of `patchDoubleLayerSeriesPos` to `patchDoubleLayer`
when $h > 0$. -/
theorem tendsto_patchDoubleLayerSeriesPos_atTop {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hpos : 0 < patchHeight P r) (r₀ : Fin n → ℝ) :
    Tendsto (fun p : ℕ ↦ patchDoubleLayerSeriesPos p P k r r₀) atTop
      (𝓝 (patchDoubleLayer P k r)) := by
  rw [patchDoubleLayer_eq_sum_pos P hk r hpos]
  simp only [patchDoubleLayerSeriesPos_def, segmentJPos_eq]
  exact tendsto_finsetSum_loc Finset.univ fun j _ ↦ (tendsto_seriesDy'H_sub k _ _ _ _ (r₀ j)).neg

/-- Unconditional $p \to \infty$ convergence of `patchDoubleLayerSeriesPos` to `patchDoubleLayer`
at $h = 0$ away from the patch closure ($\mathbf{r} \notin \overline{\Delta}$). -/
theorem tendsto_patchDoubleLayerSeriesPos_zero_offPatch_atTop {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hh : patchHeight P r = 0)
    (hout : patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)))
    (r₀ : Fin n → ℝ) :
    Tendsto (fun p : ℕ ↦ patchDoubleLayerSeriesPos p P k r r₀) atTop
      (𝓝 (patchDoubleLayer P k r)) := by
  rw [patchDoubleLayer_eq_sum_zero_offPatch P hk r hh hout]
  simp only [patchDoubleLayerSeriesPos_def, segmentJPos_eq]
  exact tendsto_finsetSum_loc Finset.univ fun j _ ↦ (tendsto_seriesDy'H_sub k _ _ _ _ (r₀ j)).neg

/-- Unconditional $p \to \infty$ convergence of `patchDoubleLayerSeriesPos` to `patchDoubleLayer`
for $h \ge 0$ away from the patch closure ($h > 0$, or $h = 0$ with
$\mathbf{r} \notin \overline{\Delta}$). -/
theorem tendsto_patchDoubleLayerSeriesPos_nonneg_atTop {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hnonneg : 0 ≤ patchHeight P r)
    (hdom : patchHeight P r ≠ 0 ∨ patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)))
    (r₀ : Fin n → ℝ) :
    Tendsto (fun p : ℕ ↦ patchDoubleLayerSeriesPos p P k r r₀) atTop
      (𝓝 (patchDoubleLayer P k r)) := by
  rw [patchDoubleLayer_eq_sum_nonneg P hk r hnonneg hdom]
  simp only [patchDoubleLayerSeriesPos_def, segmentJPos_eq]
  exact tendsto_finsetSum_loc Finset.univ fun j _ ↦ (tendsto_seriesDy'H_sub k _ _ _ _ (r₀ j)).neg

/-- Unconditional $p \to \infty$ convergence of `patchDoubleLayerSeriesNeg` to `patchDoubleLayer`
when $h < 0$. -/
theorem tendsto_patchDoubleLayerSeriesNeg_atTop {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hneg : patchHeight P r < 0) (r₀ : Fin n → ℝ) :
    Tendsto (fun p : ℕ ↦ patchDoubleLayerSeriesNeg p P k r r₀) atTop
      (𝓝 (patchDoubleLayer P k r)) := by
  rw [patchDoubleLayer_eq_sum_neg P hk r hneg]
  simp only [patchDoubleLayerSeriesNeg_def, segmentJNeg_eq]
  exact tendsto_finsetSum_loc Finset.univ fun j _ ↦ tendsto_seriesDy'H_sub k _ _ _ _ (r₀ j)

/-- Unconditional $p \to \infty$ convergence of `patchGradSingleLayerSeriesPos` to
`patchGradSingleLayer` when $h > 0$. -/
theorem tendsto_patchGradSingleLayerSeriesPos_atTop {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hpos : 0 < patchHeight P r) (r₀ : Fin n → ℝ) :
    Tendsto (fun p : ℕ ↦ patchGradSingleLayerSeriesPos p P k r r₀) atTop
      (𝓝 (patchGradSingleLayer P k r)) := by
  rw [patchGradSingleLayer_eq_sum_pos P hk r hpos]
  simp only [patchGradSingleLayerSeriesPos_def, segmentGradI'Pos_eq, ← exactDxH_eq_seriesDxH]
  exact tendsto_finsetSum_loc Finset.univ fun j _ ↦
    (tendsto_const_nhds.add ((tendsto_seriesDy'H_sub k _ _ _ _ (r₀ j)).smul_const _)).add
      ((tendsto_seriesDz'H_sub k _ _ _ _
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hpos.ne') (sq_nonneg _)).ne'
        (r₀ j)).smul_const _)

/-- Unconditional $p \to \infty$ convergence of `patchGradSingleLayerSeriesPos` to
`patchGradSingleLayer` at $h = 0$ away from the patch closure and extended edge lines
($\mathbf{r} \notin \overline{\Delta}$ and $\forall j, z_j' \ne 0$). -/
theorem tendsto_patchGradSingleLayerSeriesPos_zero_offPatch_atTop {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hh : patchHeight P r = 0)
    (hout : patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)))
    (hz : ∀ j : Fin n, localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ≠ 0)
    (r₀ : Fin n → ℝ) :
    Tendsto (fun p : ℕ ↦ patchGradSingleLayerSeriesPos p P k r r₀) atTop
      (𝓝 (patchGradSingleLayer P k r)) := by
  rw [patchGradSingleLayer_eq_sum_zero_offPatch P hk r hh hout hz]
  simp only [patchGradSingleLayerSeriesPos_def, segmentGradI'Pos_eq, ← exactDxH_eq_seriesDxH]
  exact tendsto_finsetSum_loc Finset.univ fun j _ ↦
    (tendsto_const_nhds.add ((tendsto_seriesDy'H_sub k _ _ _ _ (r₀ j)).smul_const _)).add
      ((tendsto_seriesDz'H_sub k _ _ _ _
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (hz j))).ne'
        (r₀ j)).smul_const _)

/-- Unconditional $p \to \infty$ convergence of `patchGradSingleLayerSeriesPos` to
`patchGradSingleLayer` for $h \ge 0$ away from the patch closure and extended edge lines
($h > 0$, or $h = 0$ with $\mathbf{r} \notin \overline{\Delta}$ and $\forall j, z_j' \ne 0$). -/
theorem tendsto_patchGradSingleLayerSeriesPos_nonneg_atTop {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hnonneg : 0 ≤ patchHeight P r)
    (hdom : patchHeight P r ≠ 0 ∨
      (patchOriginW P r ∉ TauCeti.filledHull
        (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)) ∧
       ∀ j : Fin n, localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ≠ 0))
    (r₀ : Fin n → ℝ) :
    Tendsto (fun p : ℕ ↦ patchGradSingleLayerSeriesPos p P k r r₀) atTop
      (𝓝 (patchGradSingleLayer P k r)) := by
  rcases eq_or_lt_of_le hnonneg with hh0 | hpos
  · rcases hdom with hne | ⟨hout, hz⟩
    · exact absurd hh0.symm hne
    · exact tendsto_patchGradSingleLayerSeriesPos_zero_offPatch_atTop P hk r hh0.symm hout hz r₀
  · exact tendsto_patchGradSingleLayerSeriesPos_atTop P hk r hpos r₀

/-- Unconditional $p \to \infty$ convergence of `patchGradSingleLayerSeriesNeg` to
`patchGradSingleLayer` when $h < 0$. -/
theorem tendsto_patchGradSingleLayerSeriesNeg_atTop {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hneg : patchHeight P r < 0) (r₀ : Fin n → ℝ) :
    Tendsto (fun p : ℕ ↦ patchGradSingleLayerSeriesNeg p P k r r₀) atTop
      (𝓝 (patchGradSingleLayer P k r)) := by
  rw [patchGradSingleLayer_eq_sum_neg P hk r hneg]
  simp only [patchGradSingleLayerSeriesNeg_def, segmentGradI'Neg_eq, ← exactDxH_eq_seriesDxH]
  exact tendsto_finsetSum_loc Finset.univ fun j _ ↦
    (tendsto_const_nhds.sub ((tendsto_seriesDy'H_sub k _ _ _ _ (r₀ j)).smul_const _)).add
      ((tendsto_seriesDz'H_sub k _ _ _ _
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (abs_ne_zero.mpr hneg.ne))
          (sq_nonneg _)).ne'
        (r₀ j)).smul_const _)

/-- Unconditional $p \to \infty$ convergence of `patchGradDoubleLayerSeriesPos` to
`patchGradDoubleLayer` when $h > 0$. -/
theorem tendsto_patchGradDoubleLayerSeriesPos_atTop {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hpos : 0 < patchHeight P r) (r₀ : Fin n → ℝ) :
    Tendsto (fun p : ℕ ↦ patchGradDoubleLayerSeriesPos p P k r r₀) atTop
      (𝓝 (patchGradDoubleLayer P k r)) := by
  rw [patchGradDoubleLayer_eq_sum_pos P hk r hpos]
  simp only [patchGradDoubleLayerSeriesPos_def, segmentGradJ'Pos_eq, ← exactDxy'H_eq_seriesDxy'H]
  exact tendsto_finsetSum_loc Finset.univ fun j _ ↦
    (tendsto_const_nhds.sub ((tendsto_seriesDy'2H_sub k _ _ _ _ (r₀ j)).smul_const _)).sub
      ((tendsto_seriesDz'y'H_sub k _ _ _ _
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hpos.ne') (sq_nonneg _)).ne'
        (r₀ j)).smul_const _)

/-- Unconditional $p \to \infty$ convergence of `patchGradDoubleLayerSeriesPos` to
`patchGradDoubleLayer` at $h = 0$ away from the patch closure and extended edge lines
($\mathbf{r} \notin \overline{\Delta}$ and $\forall j, z_j' \ne 0$). -/
theorem tendsto_patchGradDoubleLayerSeriesPos_zero_offPatch_atTop {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hh : patchHeight P r = 0)
    (hout : patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)))
    (hz : ∀ j : Fin n, localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ≠ 0)
    (r₀ : Fin n → ℝ) :
    Tendsto (fun p : ℕ ↦ patchGradDoubleLayerSeriesPos p P k r r₀) atTop
      (𝓝 (patchGradDoubleLayer P k r)) := by
  rw [patchGradDoubleLayer_eq_sum_zero_offPatch P hk r hh hout hz]
  simp only [patchGradDoubleLayerSeriesPos_def, segmentGradJ'Pos_eq, ← exactDxy'H_eq_seriesDxy'H]
  exact tendsto_finsetSum_loc Finset.univ fun j _ ↦
    (tendsto_const_nhds.sub ((tendsto_seriesDy'2H_sub k _ _ _ _ (r₀ j)).smul_const _)).sub
      ((tendsto_seriesDz'y'H_sub k _ _ _ _
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (hz j))).ne'
        (r₀ j)).smul_const _)

/-- Unconditional $p \to \infty$ convergence of `patchGradDoubleLayerSeriesPos` to
`patchGradDoubleLayer` for $h \ge 0$ away from the patch closure and extended edge lines
($h > 0$, or $h = 0$ with $\mathbf{r} \notin \overline{\Delta}$ and $\forall j, z_j' \ne 0$). -/
theorem tendsto_patchGradDoubleLayerSeriesPos_nonneg_atTop {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hnonneg : 0 ≤ patchHeight P r)
    (hdom : patchHeight P r ≠ 0 ∨
      (patchOriginW P r ∉ TauCeti.filledHull
        (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)) ∧
       ∀ j : Fin n, localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ≠ 0))
    (r₀ : Fin n → ℝ) :
    Tendsto (fun p : ℕ ↦ patchGradDoubleLayerSeriesPos p P k r r₀) atTop
      (𝓝 (patchGradDoubleLayer P k r)) := by
  rcases eq_or_lt_of_le hnonneg with hh0 | hpos
  · rcases hdom with hne | ⟨hout, hz⟩
    · exact absurd hh0.symm hne
    · exact tendsto_patchGradDoubleLayerSeriesPos_zero_offPatch_atTop P hk r hh0.symm hout hz r₀
  · exact tendsto_patchGradDoubleLayerSeriesPos_atTop P hk r hpos r₀

/-- Unconditional $p \to \infty$ convergence of `patchGradDoubleLayerSeriesNeg` to
`patchGradDoubleLayer` when $h < 0$. -/
theorem tendsto_patchGradDoubleLayerSeriesNeg_atTop {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hneg : patchHeight P r < 0) (r₀ : Fin n → ℝ) :
    Tendsto (fun p : ℕ ↦ patchGradDoubleLayerSeriesNeg p P k r r₀) atTop
      (𝓝 (patchGradDoubleLayer P k r)) := by
  rw [patchGradDoubleLayer_eq_sum_neg P hk r hneg]
  simp only [patchGradDoubleLayerSeriesNeg_def, segmentGradJ'Neg_eq, ← exactDxy'H_eq_seriesDxy'H]
  exact tendsto_finsetSum_loc Finset.univ fun j _ ↦
    (tendsto_const_nhds.sub ((tendsto_seriesDy'2H_sub k _ _ _ _ (r₀ j)).smul_const _)).add
      ((tendsto_seriesDz'y'H_sub k _ _ _ _
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (abs_ne_zero.mpr hneg.ne))
          (sq_nonneg _)).ne'
        (r₀ j)).smul_const _)

end Papers.arxiv_2103_17196
