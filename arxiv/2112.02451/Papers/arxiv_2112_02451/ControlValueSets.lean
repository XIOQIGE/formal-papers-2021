module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horacio Leyva, B. Aguirre-Hernández, Jesús
   F. Espinoza, "Stabilization of affine systems with polytopic control value sets",
   arXiv:2112.02451 (arXiv:2112.02451v2), https://arxiv.org/abs/2112.02451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PositivelyHomogeneousGauge
public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Geometry.Convex.Polar
import PaperLib.Geometry.Convex.Polytope.SimplicialDuality

/-!
# Control Value Sets, Gauges, Polytopic Duality, and Radial Normalization

This module formalizes under standard Lean axioms the convex-analytic and polyhedral geometry of
control value sets (CVS) in `EuclideanSpace ℝ (Fin m)` and admissible feedback control laws on
`EuclideanSpace ℝ (Fin n)` from Horacio Leyva, Baltazar Aguirre-Hernández, and Jesús F. Espinoza,
*Stabilization of affine systems with polytopic control value sets* (`arXiv:2112.02451v2`):

1. **Sublevel control value sets and admissible feedback controls**: the unit sublevel set
   `cvsSublevel φ = {u | φ u ≤ 1}` of a function `φ : EuclideanSpace ℝ (Fin m) → ℝ` and the space
   `admissibleControls U n = {u | Continuous u ∧ ∀ x, u x ∈ U}` of continuous feedback laws valued
   in `U`, together with continuity, convexity, closedness, interior `{u | φ u < 1}`, boundary
   `{u | φ u = 1}`, compactness characterization `IsCompact (cvsSublevel φ) ↔ ∀ u ≠ 0, 0 < φ u`,
   zero-locus triviality `φ u = 0 ↔ u = 0`, reverse order monotonicity under sublevel inclusion,
   and frontier lower bounds `1 ≤ φ u` for gauges `Convex.IsGauge φ`.
2. **Radial gauge normalization**: the radial projection `gaugeNormalize φ` mapping `u` to `u` when
   `φ u ≤ 1` and to `(φ u)⁻¹ • u` otherwise, its unified formula `(max 1 (φ u))⁻¹ • u`, global
   continuity, image containment in `cvsSublevel φ`, boundary attainment
   `φ (gaugeNormalize φ u) = 1` when `1 ≤ φ u`, preservation of boundary values from any ambient
   superset `H ⊇ cvsSublevel φ`, and lifting of continuous controls into
   `admissibleControls (cvsSublevel φ) n`.
3. **Concrete control value set families and polytopic gauge representation**:
   - the positively weighted `ℓ¹` cross-polytope gauge `weightedL1Gauge L u = ∑ i, L i * |u i|`,
     proving gauge axioms, compactness, central symmetry, and exact convex-hull representation by
     the `2m` signed scaled coordinate-axis vertices `±(L i)⁻¹ eᵢ`;
   - the positive-definite quadratic form `quadEllipsoidFun Q u = uᵀ Q u` and its square-root
     Euclidean-ellipsoid gauge `ellipsoidGauge Q u = √(uᵀ Q u)`, proving sublevel coincidence,
     the Cauchy–Schwarz gauge inequality, compactness, and central symmetry;
   - the piecewise-linear polyhedral maximum `polyhedralMaxFun v u = maxᵢ ⟪v i, u⟫`, its sharp
     compactness and gauge criterion `∀ u ≠ 0, ∃ i, 0 < ⟪v i, u⟫`, and the polar-duality
     polytope representation theorem showing every convex polytope `P` with `0 ∈ interior P` has
     the form `P = cvsSublevel (polyhedralMaxFun v)` for a compact polyhedral gauge.
4. **Asymmetric hyperboxes and gauge maximum bounds**: the coordinate hyperbox
   `hyperbox rNeg rPos = ∏ᵢ [-rNeg i, rPos i]`, its directional radius `hyperboxDirRadius` and
   piecewise-linear gauge `hyperboxGauge`, exact sublevel identification
   `cvsSublevel (hyperboxGauge rNeg rPos) = hyperbox rNeg rPos`, attainment of
   `hyperboxMaxGauge rNeg rPos φ = sSup (φ '' hyperbox rNeg rPos)`, the bound `1 ≤ M` whenever a
   compact gauge sublevel set lies inside `hyperbox rNeg rPos` (`m ≥ 1`), and the drift-scaling
   inequalities `a / M ≤ a / φ u ≤ a`.

## Main declarations

* `Papers.arxiv_2112_02451.cvsSublevel`, `Papers.arxiv_2112_02451.admissibleControls`,
  `Papers.arxiv_2112_02451.interior_cvsSublevel_eq`,
  `Papers.arxiv_2112_02451.frontier_cvsSublevel_eq`,
  `Papers.arxiv_2112_02451.isCompact_cvsSublevel_iff_forall_ne_zero_pos`,
  `Papers.arxiv_2112_02451.eq_zero_iff_of_isCompact_cvsSublevel`,
  `Papers.arxiv_2112_02451.le_of_cvsSublevel_subset`,
  `Papers.arxiv_2112_02451.one_le_of_mem_frontier_of_cvsSublevel_subset`.
* `Papers.arxiv_2112_02451.gaugeNormalize`,
  `Papers.arxiv_2112_02451.gaugeNormalize_eq_inv_max_smul`,
  `Papers.arxiv_2112_02451.continuous_gaugeNormalize`,
  `Papers.arxiv_2112_02451.gaugeNormalize_mem_cvsSublevel`,
  `Papers.arxiv_2112_02451.apply_gaugeNormalize_of_one_le`,
  `Papers.arxiv_2112_02451.gaugeNormalize_mem_frontier_of_mem_frontier`.
* `Papers.arxiv_2112_02451.weightedL1Gauge`,
  `Papers.arxiv_2112_02451.isGauge_weightedL1Gauge`,
  `Papers.arxiv_2112_02451.isCompact_cvsSublevel_weightedL1Gauge`,
  `Papers.arxiv_2112_02451.cvsSublevel_weightedL1Gauge_eq_convexHull_signedAxes`,
  `Papers.arxiv_2112_02451.extremePoints_cvsSublevel_weightedL1Gauge_eq`,
  `Papers.arxiv_2112_02451.card_signedAxes_eq_two_mul`,
  `Papers.arxiv_2112_02451.erratum_weightedL1_vertex_count_counterexample`,
  `Papers.arxiv_2112_02451.quadEllipsoidFun`, `Papers.arxiv_2112_02451.ellipsoidGauge`,
  `Papers.arxiv_2112_02451.not_isPositivelyHomogeneous_quadEllipsoidFun_one`,
  `Papers.arxiv_2112_02451.cvsSublevel_ellipsoidGauge_eq`,
  `Papers.arxiv_2112_02451.isGauge_ellipsoidGauge`,
  `Papers.arxiv_2112_02451.isCompact_cvsSublevel_ellipsoidGauge`.
* `Papers.arxiv_2112_02451.polyhedralMaxFun`,
  `Papers.arxiv_2112_02451.erratum_polyhedralMaxFun_noncompact_counterexample`,
  `Papers.arxiv_2112_02451.erratum_polyhedralMaxFun_neg_counterexample`,
  `Papers.arxiv_2112_02451.isCompact_cvsSublevel_polyhedralMaxFun_iff`,
  `Papers.arxiv_2112_02451.isGauge_polyhedralMaxFun`,
  `Papers.arxiv_2112_02451.exists_polyhedralMaxFun_of_isPolytope`.
* `Papers.arxiv_2112_02451.hyperbox`, `Papers.arxiv_2112_02451.hyperboxDirRadius`,
  `Papers.arxiv_2112_02451.hyperboxGauge`, `Papers.arxiv_2112_02451.isGauge_hyperboxGauge`,
  `Papers.arxiv_2112_02451.cvsSublevel_hyperboxGauge_eq`,
  `Papers.arxiv_2112_02451.hyperboxMaxGauge`,
  `Papers.arxiv_2112_02451.exists_isMaxOn_hyperbox_eq_hyperboxMaxGauge`,
  `Papers.arxiv_2112_02451.le_hyperboxMaxGauge_of_mem_hyperbox`,
  `Papers.arxiv_2112_02451.one_le_hyperboxMaxGauge`,
  `Papers.arxiv_2112_02451.div_hyperboxMaxGauge_le_div_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.02451v2`):
- Section 1, lines 80–90: `cvsSublevel`, `admissibleControls`, `interior_cvsSublevel_eq`,
  `frontier_cvsSublevel_eq`, `zero_mem_interior_cvsSublevel`.
- Section 2.1, lines 129–156: `weightedL1Gauge`, `quadEllipsoidFun`, `ellipsoidGauge`,
  `polyhedralMaxFun`, `cvsSublevel_weightedL1Gauge_eq_convexHull_signedAxes`,
  `extremePoints_cvsSublevel_weightedL1Gauge_eq`, `card_signedAxes_eq_two_mul`,
  `isCompact_cvsSublevel_polyhedralMaxFun_iff`, `exists_polyhedralMaxFun_of_isPolytope`.
- Section 2.2, lines 194–208: `hyperbox`, `hyperboxDirRadius`, `hyperboxGauge`,
  `isGauge_hyperboxGauge`, `cvsSublevel_hyperboxGauge_eq`.
- Section 3, lines 250–294 and 325–331: `hyperboxMaxGauge`, `le_hyperboxMaxGauge_of_mem_hyperbox`,
  `one_le_hyperboxMaxGauge`, `div_hyperboxMaxGauge_le_div_le`, `gaugeNormalize`,
  `continuous_gaugeNormalize`, `gaugeNormalize_mem_cvsSublevel`,
  `gaugeNormalize_mem_frontier_of_mem_frontier`.

## Formalization Notes

In `arXiv:2112.02451v2`, Section 2.1 (lines 129–145):
- **Weighted `ℓ¹` cross-polytope vertex count**: line 145 describes `U_{φ₁}` as having `2ᵐ`
  vertices; in fact its extreme points are precisely the `2m` signed scaled coordinate-axis
  vectors `±(lᵢ)⁻¹ eᵢ` (`extremePoints_cvsSublevel_weightedL1Gauge_eq`,
  `card_signedAxes_eq_two_mul`), which equals `6 ≠ 2³ = 8` already in dimension `m = 3`
  (`erratum_weightedL1_vertex_count_counterexample`).
- **Quadratic ellipsoid homogeneity**: line 132 lists `φ₂(u) = uᵀ Q u` (`Q` positive definite) as an
  instance of the Section 1–3 gauge framework (`φ` positively homogeneous of degree `1`, so that
  `(φ(u))⁻¹ u ∈ ∂U_φ` whenever `φ(u) ≥ 1`, lines 83 and 291–293). Because `uᵀ Q u` is homogeneous
  of degree `2`, `(φ₂(u))⁻¹ u` does not lie on `∂U_{φ₂}` when `φ₂(u) > 1`
  (`not_isPositivelyHomogeneous_quadEllipsoidFun_one`). Passing to the square-root gauge
  `ellipsoidGauge Q u = √(uᵀ Q u)` preserves the ellipsoid `{u | uᵀ Q u ≤ 1}`
  (`cvsSublevel_ellipsoidGauge_eq`) while satisfying `Convex.IsGauge` (`isGauge_ellipsoidGauge`).
- **Polyhedral maximum compactness and nonnegativity**: lines 133 and 141–145 state for nonzero
  vectors `v₁, ..., vₖ ∈ ℝᵐ` with `0 ∈ int U_{φ₃}` that `φ₃(u) = maxᵢ vᵢᵀ u` satisfies
  `φ₃(u) = 0 → u = 0` and defines a compact set `U_{φ₃}`. In fact `0 ∈ int U_{φ₃}` holds for every
  finite family `vᵢ` (since `vᵢᵀ 0 = 0 < 1`); for `k = 1, m = 1`, `φ₃` takes negative values
  (`erratum_polyhedralMaxFun_neg_counterexample`), and for `v₁ = e₁, v₂ = -e₁` in `ℝ²`, `φ₃(u) =
  |u₁| ≥ 0` satisfies `0 ∈ int U_{φ₃}` yet vanishes on `e₂ ≠ 0` with `U_{φ₃} = [-1, 1] × ℝ`
  non-compact (`erratum_polyhedralMaxFun_noncompact_counterexample`). The exact necessary and
  sufficient condition for compactness (which also forces `Convex.IsGauge (polyhedralMaxFun v)` and
  `φ₃(u) = 0 ↔ u = 0`) is positive conic spanning `∀ u ≠ 0, ∃ i, 0 < ⟪v i, u⟫`
  (`isCompact_cvsSublevel_polyhedralMaxFun_iff`, `isGauge_polyhedralMaxFun`).
-/

public section

namespace Papers.arxiv_2112_02451

open Set Filter Topology
open scoped RealInnerProductSpace Pointwise Matrix

/-! ### 1. Sublevel Control Value Sets and Admissible Feedback Controls -/

/-- The unit sublevel control value set `{u ∈ ℝᵐ | φ u ≤ 1}` associated with a function
`φ : EuclideanSpace ℝ (Fin m) → ℝ`. -/
def cvsSublevel {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | φ u ≤ 1}

/-- Definitional expansion of `cvsSublevel`. -/
theorem cvsSublevel_def {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    cvsSublevel φ = {u | φ u ≤ 1} := by rfl

/-- Membership characterization for `cvsSublevel`. -/
@[simp, grind =]
theorem mem_cvsSublevel_iff {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ cvsSublevel φ ↔ φ u ≤ 1 := by exact Iff.rfl

/-- The set of admissible continuous state-feedback controls
`u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` taking values in a control value set
`U`. -/
def admissibleControls {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (n : ℕ) :
    Set (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :=
  {u | Continuous u ∧ ∀ x, u x ∈ U}

/-- Definitional expansion of `admissibleControls`. -/
theorem admissibleControls_def {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (n : ℕ) :
    admissibleControls U n = {u | Continuous u ∧ ∀ x, u x ∈ U} := by rfl

/-- Membership characterization for `admissibleControls`. -/
@[simp, grind =]
theorem mem_admissibleControls_iff {m n : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    u ∈ admissibleControls U n ↔ Continuous u ∧ ∀ x, u x ∈ U := by exact Iff.rfl

/-- Inclusion of control value sets induces inclusion of admissible feedback control spaces. -/
theorem admissibleControls_mono {m n : ℕ} {U₁ U₂ : Set (EuclideanSpace ℝ (Fin m))}
    (hU : U₁ ⊆ U₂) : admissibleControls U₁ n ⊆ admissibleControls U₂ n :=
  fun _ ⟨hu_cont, hu_mem⟩ ↦ ⟨hu_cont, fun x ↦ hU (hu_mem x)⟩

/-- Every convex positively homogeneous gauge on `EuclideanSpace ℝ (Fin m)` is continuous. -/
theorem continuous_of_isGauge {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Convex.IsGauge φ) : Continuous φ :=
  hφ.continuous_of_finiteDimensional

/-- For a gauge `φ`, the sublevel control value set `cvsSublevel φ` is convex. -/
theorem convex_cvsSublevel {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Convex.IsGauge φ) : Convex ℝ (cvsSublevel φ) := by
  intro u hu v hv a b ha hb hab
  rw [mem_cvsSublevel_iff] at hu hv ⊢
  have hconv := hφ.convexOn.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  simp only [smul_eq_mul] at hconv
  calc
    φ (a • u + b • v) ≤ a * φ u + b * φ v := hconv
    _ ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    _ = 1 := by linarith

/-- For a gauge `φ`, the sublevel control value set `cvsSublevel φ` is closed. -/
theorem isClosed_cvsSublevel {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Convex.IsGauge φ) : IsClosed (cvsSublevel φ) :=
  isClosed_le (continuous_of_isGauge hφ) continuous_const

/-- For a gauge `φ`, the origin belongs to `cvsSublevel φ`. -/
theorem zero_mem_cvsSublevel {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Convex.IsGauge φ) : (0 : EuclideanSpace ℝ (Fin m)) ∈ cvsSublevel φ := by
  rw [mem_cvsSublevel_iff, hφ.map_zero]
  exact zero_le_one

/-- For a gauge `φ`, the sublevel control value set `cvsSublevel φ` is nonempty. -/
theorem cvsSublevel_nonempty {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Convex.IsGauge φ) : (cvsSublevel φ).Nonempty :=
  ⟨0, zero_mem_cvsSublevel hφ⟩

/-- For a gauge `φ`, the topological interior of `cvsSublevel φ` is the strict sublevel set
`{u | φ u < 1}`. -/
theorem interior_cvsSublevel_eq {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Convex.IsGauge φ) : interior (cvsSublevel φ) = {u | φ u < 1} := by
  refine Subset.antisymm (fun u hu ↦ ?_)
    (interior_maximal (fun _ (hlt : φ _ < 1) ↦ mem_cvsSublevel_iff.mpr hlt.le)
      (isOpen_lt (continuous_of_isGauge hφ) continuous_const))
  have hle : φ u ≤ 1 := interior_subset hu
  rw [Set.mem_ofPred_eq]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  let δ : ℝ := ε / (2 * (‖u‖ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hsub_u : (1 + δ) • u - u = δ • u := by rw [add_smul, one_smul, add_sub_cancel_left]
  have hmem_ball : (1 + δ) • u ∈ Metric.ball u ε := by
    rw [Metric.mem_ball, dist_eq_norm, hsub_u, norm_smul, Real.norm_of_nonneg hδ.le]
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖u‖ + 1))]
    nlinarith [norm_nonneg u]
  have hle' : φ ((1 + δ) • u) ≤ 1 := hball hmem_ball
  rw [hφ.posHom u (by linarith : 0 ≤ 1 + δ), heq, mul_one] at hle'
  linarith

/-- For a gauge `φ`, the origin lies in the interior of `cvsSublevel φ`. -/
theorem zero_mem_interior_cvsSublevel {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Convex.IsGauge φ) : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior (cvsSublevel φ) := by
  rw [interior_cvsSublevel_eq hφ, Set.mem_ofPred_eq, hφ.map_zero]
  exact zero_lt_one

/-- For a gauge `φ`, the topological frontier `frontier (cvsSublevel φ)` coincides with the unit
level set `{u | φ u = 1}`. -/
theorem frontier_cvsSublevel_eq {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Convex.IsGauge φ) : frontier (cvsSublevel φ) = {u | φ u = 1} := by
  rw [(isClosed_cvsSublevel hφ).frontier_eq, interior_cvsSublevel_eq hφ]
  ext u
  simp only [Set.mem_sdiff, mem_cvsSublevel_iff, Set.mem_ofPred_eq, not_lt]
  exact le_antisymm_iff.symm

/-- For a gauge `φ` on `EuclideanSpace ℝ (Fin m)`, the sublevel set `cvsSublevel φ` is compact if
and only if `φ` is strictly positive on every nonzero vector. -/
theorem isCompact_cvsSublevel_iff_forall_ne_zero_pos {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Convex.IsGauge φ) : IsCompact (cvsSublevel φ) ↔ ∀ u ≠ 0, 0 < φ u := by
  constructor
  · intro hcomp u hu
    refine lt_of_le_of_ne (hφ.nonneg u) fun hzero ↦ ?_
    obtain ⟨R, hR⟩ :=
      Metric.isBounded_iff_subset_closedBall (c := (0 : EuclideanSpace ℝ (Fin m))).mp
        hcomp.isBounded
    have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let t : ℝ := (max R 0 + 1) / ‖u‖
    have ht : 0 < t := div_pos (by positivity) hnu
    have ht_mem : t • u ∈ cvsSublevel φ := by
      rw [mem_cvsSublevel_iff, hφ.posHom u ht.le, ← hzero, mul_zero]
      exact zero_le_one
    have hnorm_le : ‖t • u‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR ht_mem
    rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ hnu.ne'] at hnorm_le
    linarith [le_max_left R 0]
  · intro hpos
    by_cases hm : m = 0
    · subst hm; exact (Set.toFinite (cvsSublevel φ)).isCompact
    · let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₀ 1
      have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (ι := Fin m) (𝕜 := ℝ)).1 i₀
      have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1).Nonempty :=
        ⟨e₀, by simp [he₀_norm]⟩
      obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).exists_isMinOn hsphere_ne
          (continuous_of_isGauge hφ).continuousOn
      have hv₀_norm : ‖v₀‖ = 1 := by simpa using hv₀_mem
      have hv₀_ne : v₀ ≠ 0 := fun h ↦ by simp [h] at hv₀_norm
      have hc_pos : 0 < φ v₀ := hpos v₀ hv₀_ne
      refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) (1 / φ v₀)).of_isClosed_subset
        (isClosed_cvsSublevel hφ) fun u hu ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      rcases eq_or_ne u 0 with rfl | hu_ne
      · simp [hc_pos.le]
      · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
        have hunit_mem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
          simp [norm_smul, inv_mul_cancel₀ hnu.ne']
        have hmin_le : φ v₀ ≤ φ (‖u‖⁻¹ • u) := isMinOn_iff.mp hv₀_min _ hunit_mem
        rw [hφ.posHom u (inv_nonneg.mpr hnu.le)] at hmin_le
        have hmul : φ v₀ * ‖u‖ ≤ φ u := by
          have h := mul_le_mul_of_nonneg_left hmin_le hnu.le
          rwa [← mul_assoc, mul_inv_cancel₀ hnu.ne', one_mul, mul_comm ‖u‖ (φ v₀)] at h
        exact (le_div_iff₀' hc_pos).mpr (hmul.trans hu)

/-- Under `Convex.IsGauge φ` and `IsCompact (cvsSublevel φ)`, `φ u = 0` holds if and only if
`u = 0`. -/
theorem eq_zero_iff_of_isCompact_cvsSublevel {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Convex.IsGauge φ) (hcomp : IsCompact (cvsSublevel φ))
    {u : EuclideanSpace ℝ (Fin m)} : φ u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ by_contra fun hu ↦ ?_, fun hu ↦ hu ▸ hφ.map_zero⟩
  exact ((isCompact_cvsSublevel_iff_forall_ne_zero_pos hφ).mp hcomp u hu).ne' h0

/-- Reverse order monotonicity of gauges with respect to unit sublevel inclusion: if
`cvsSublevel φ₁ ⊆ cvsSublevel φ₂`, then `φ₂ u ≤ φ₁ u` for every `u`. -/
theorem le_of_cvsSublevel_subset {m : ℕ} {φ₁ φ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ₁ : Convex.IsGauge φ₁) (hφ₂ : Convex.IsGauge φ₂)
    (hsub : cvsSublevel φ₁ ⊆ cvsSublevel φ₂) (u : EuclideanSpace ℝ (Fin m)) :
    φ₂ u ≤ φ₁ u := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let c : ℝ := φ₁ u + ε
  have hc_pos : 0 < c := add_pos_of_nonneg_of_pos (hφ₁.nonneg u) hε
  have hmem₁ : c⁻¹ • u ∈ cvsSublevel φ₁ := by
    rw [mem_cvsSublevel_iff, hφ₁.posHom u (inv_nonneg.mpr hc_pos.le), inv_mul_le_iff₀ hc_pos,
      mul_one]
    exact le_add_of_nonneg_right hε.le
  have hmem₂ : φ₂ (c⁻¹ • u) ≤ 1 := hsub hmem₁
  rw [hφ₂.posHom u (inv_nonneg.mpr hc_pos.le), inv_mul_le_iff₀ hc_pos, mul_one] at hmem₂
  exact hmem₂

/-- Any point `u` on the frontier of a set `H` containing `cvsSublevel φ` satisfies `1 ≤ φ u`. -/
theorem one_le_of_mem_frontier_of_cvsSublevel_subset {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {H : Set (EuclideanSpace ℝ (Fin m))}
    (hφ : Convex.IsGauge φ) (hsub : cvsSublevel φ ⊆ H)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ frontier H) :
    1 ≤ φ u := by
  have hnot_int : u ∉ interior (cvsSublevel φ) :=
    fun hint ↦ hu.2 (interior_mono hsub hint)
  rw [interior_cvsSublevel_eq hφ, Set.mem_ofPred_eq, not_lt] at hnot_int
  exact hnot_int

/-! ### 2. Radial Gauge Normalization Map -/

/-- Radial gauge normalization map sending `u` to `u` when `φ u ≤ 1` and to `(φ u)⁻¹ • u` when
`1 < φ u`. -/
noncomputable def gaugeNormalize {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  if φ u ≤ 1 then u else (φ u)⁻¹ • u

/-- Definitional expansion of `gaugeNormalize`. -/
theorem gaugeNormalize_def {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    gaugeNormalize φ u = if φ u ≤ 1 then u else (φ u)⁻¹ • u := by rfl

/-- On `{u | φ u ≤ 1}`, `gaugeNormalize φ` acts as the identity. -/
theorem gaugeNormalize_of_le_one {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {u : EuclideanSpace ℝ (Fin m)} (h : φ u ≤ 1) :
    gaugeNormalize φ u = u := by
  simp [gaugeNormalize_def, h]

/-- On `{u | 1 ≤ φ u}`, `gaugeNormalize φ u` equals `(φ u)⁻¹ • u` (agreeing with the identity
branch when `φ u = 1`). -/
theorem gaugeNormalize_of_ge_one {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {u : EuclideanSpace ℝ (Fin m)} (h : 1 ≤ φ u) :
    gaugeNormalize φ u = (φ u)⁻¹ • u := by
  rw [gaugeNormalize_def]
  split_ifs with hle
  · have heq : φ u = 1 := le_antisymm hle h
    simp [heq]
  · rfl

/-- Unified branch-free formula `gaugeNormalize φ u = (max 1 (φ u))⁻¹ • u`. -/
theorem gaugeNormalize_eq_inv_max_smul {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    gaugeNormalize φ u = (max 1 (φ u))⁻¹ • u := by
  by_cases h : φ u ≤ 1
  · rw [gaugeNormalize_of_le_one h, max_eq_left h, inv_one, one_smul]
  · have hge : 1 ≤ φ u := le_of_not_ge h
    rw [gaugeNormalize_of_ge_one hge, max_eq_right hge]

/-- For a gauge `φ`, `gaugeNormalize φ` fixes the origin. -/
@[grind =]
theorem gaugeNormalize_zero {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Convex.IsGauge φ) : gaugeNormalize φ 0 = 0 :=
  gaugeNormalize_of_le_one (by rw [hφ.map_zero]; exact zero_le_one)

/-- For a gauge `φ`, the radial normalization map `gaugeNormalize φ` is globally continuous. -/
theorem continuous_gaugeNormalize {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Convex.IsGauge φ) : Continuous (gaugeNormalize φ) := by
  have heq : gaugeNormalize φ = fun u ↦ (max 1 (φ u))⁻¹ • u :=
    funext (gaugeNormalize_eq_inv_max_smul φ)
  rw [heq]
  exact ((continuous_const.max (continuous_of_isGauge hφ)).inv₀
    fun u ↦ (lt_of_lt_of_le zero_lt_one (le_max_left 1 (φ u))).ne').smul continuous_id

/-- For a gauge `φ`, `gaugeNormalize φ u` always belongs to `cvsSublevel φ`. -/
theorem gaugeNormalize_mem_cvsSublevel {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Convex.IsGauge φ) (u : EuclideanSpace ℝ (Fin m)) :
    gaugeNormalize φ u ∈ cvsSublevel φ := by
  by_cases h : φ u ≤ 1
  · rw [gaugeNormalize_of_le_one h]
    exact h
  · have hge : 1 ≤ φ u := le_of_not_ge h
    have hpos : 0 < φ u := lt_of_lt_of_le zero_lt_one hge
    rw [gaugeNormalize_of_ge_one hge, mem_cvsSublevel_iff, hφ.posHom u (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']

/-- When `1 ≤ φ u` for a gauge `φ`, `gaugeNormalize φ u` has unit gauge value and lies on the
frontier of `cvsSublevel φ`. -/
theorem apply_gaugeNormalize_of_one_le {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Convex.IsGauge φ) {u : EuclideanSpace ℝ (Fin m)} (hu : 1 ≤ φ u) :
    φ (gaugeNormalize φ u) = 1 ∧ gaugeNormalize φ u ∈ frontier (cvsSublevel φ) := by
  have hpos : 0 < φ u := lt_of_lt_of_le zero_lt_one hu
  have hval : φ (gaugeNormalize φ u) = 1 := by
    rw [gaugeNormalize_of_ge_one hu, hφ.posHom u (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  exact ⟨hval, by rw [frontier_cvsSublevel_eq hφ, Set.mem_ofPred_eq, hval]⟩

/-- If `cvsSublevel φ ⊆ H` and `u ∈ frontier H`, then `gaugeNormalize φ u` lies on
`frontier (cvsSublevel φ)`. -/
theorem gaugeNormalize_mem_frontier_of_mem_frontier {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {H : Set (EuclideanSpace ℝ (Fin m))}
    (hφ : Convex.IsGauge φ) (hsub : cvsSublevel φ ⊆ H)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ frontier H) :
    gaugeNormalize φ u ∈ frontier (cvsSublevel φ) :=
  (apply_gaugeNormalize_of_one_le hφ
    (one_le_of_mem_frontier_of_cvsSublevel_subset hφ hsub hu)).2

/-- Post-composing any continuous control law with `gaugeNormalize φ` yields an admissible feedback
control valued in `cvsSublevel φ`. -/
theorem comp_gaugeNormalize_mem_admissibleControls {m n : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : Convex.IsGauge φ)
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hu : Continuous u) :
    (fun x ↦ gaugeNormalize φ (u x)) ∈ admissibleControls (cvsSublevel φ) n :=
  ⟨(continuous_gaugeNormalize hφ).comp hu, fun x ↦ gaugeNormalize_mem_cvsSublevel hφ (u x)⟩

/-! ### 3. Concrete CVS Families, Polytopic Representation, and Discrepancy Counterexamples -/

/-! #### 3.1 Weighted `ℓ¹` cross-polytope gauge -/

/-- Weighted `ℓ¹` gauge `φ₁(u) = ∑ i, L i * |u i|` on `EuclideanSpace ℝ (Fin m)`. -/
def weightedL1Gauge {m : ℕ} (L : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i, L i * |u i|

/-- Definitional expansion of `weightedL1Gauge`. -/
theorem weightedL1Gauge_def {m : ℕ} (L : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    weightedL1Gauge L u = ∑ i, L i * |u i| := by rfl

/-- Pointwise evaluation formula for `weightedL1Gauge`. -/
@[simp, grind =]
theorem weightedL1Gauge_apply {m : ℕ} (L : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    weightedL1Gauge L u = ∑ i, L i * |u i| := by rfl

/-- Evenness `weightedL1Gauge L (-u) = weightedL1Gauge L u`. -/
@[grind =]
theorem weightedL1Gauge_neg {m : ℕ} (L : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    weightedL1Gauge L (-u) = weightedL1Gauge L u := by
  simp [weightedL1Gauge_apply]

/-- Origin symmetry of `cvsSublevel (weightedL1Gauge L)`. -/
@[grind =]
theorem neg_mem_cvsSublevel_weightedL1Gauge_iff {m : ℕ} (L : Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    -u ∈ cvsSublevel (weightedL1Gauge L) ↔ u ∈ cvsSublevel (weightedL1Gauge L) := by
  simp [mem_cvsSublevel_iff]

/-- For positive weights `L i > 0`, `weightedL1Gauge L` is a convex positively homogeneous gauge. -/
theorem isGauge_weightedL1Gauge {m : ℕ} {L : Fin m → ℝ} (hL : ∀ i, 0 < L i) :
    Convex.IsGauge (weightedL1Gauge L) := by
  rw [Convex.isGauge_iff]
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩,
    fun x ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hL i).le (abs_nonneg _),
    Convex.isPositivelyHomogeneous_iff.mpr fun x t ht ↦ ?_⟩
  · simp only [weightedL1Gauge_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have habs : |a * x i + b * y i| ≤ a * |x i| + b * |y i| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    calc
      L i * |a * x i + b * y i| ≤ L i * (a * |x i| + b * |y i|) :=
        mul_le_mul_of_nonneg_left habs (hL i).le
      _ = a * (L i * |x i|) + b * (L i * |y i|) := by ring
  · simp only [weightedL1Gauge_apply, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- For positive weights `L i > 0`, the cross-polytope `cvsSublevel (weightedL1Gauge L)` is
compact. -/
theorem isCompact_cvsSublevel_weightedL1Gauge {m : ℕ} {L : Fin m → ℝ} (hL : ∀ i, 0 < L i) :
    IsCompact (cvsSublevel (weightedL1Gauge L)) := by
  rw [isCompact_cvsSublevel_iff_forall_ne_zero_pos (isGauge_weightedL1Gauge hL)]
  intro u hu
  have hex : ∃ i : Fin m, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (PiLp.ext h)
  obtain ⟨i, hi⟩ := hex
  exact lt_of_lt_of_le (mul_pos (hL i) (abs_pos.mpr hi))
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hL j).le (abs_nonneg _)) (Finset.mem_univ i))

private lemma sum_coord_single_eq {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin m, u i • EuclideanSpace.single i (1 : ℝ) = u := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- For `m ≥ 1` and positive weights `L i > 0`, `cvsSublevel (weightedL1Gauge L)` equals the convex
hull of the `2m` signed scaled coordinate basis vectors `±(L i)⁻¹ • EuclideanSpace.single i 1`. -/
theorem cvsSublevel_weightedL1Gauge_eq_convexHull_signedAxes {m : ℕ} [NeZero m]
    {L : Fin m → ℝ} (hL : ∀ i, 0 < L i) :
    cvsSublevel (weightedL1Gauge L) =
      convexHull ℝ {v : EuclideanSpace ℝ (Fin m) | ∃ (i : Fin m) (s : Bool),
        v = (if s then (L i)⁻¹ else -(L i)⁻¹) • EuclideanSpace.single i 1} := by
  set A : Set (EuclideanSpace ℝ (Fin m)) :=
    {v | ∃ (i : Fin m) (s : Bool),
      v = (if s then (L i)⁻¹ else -(L i)⁻¹) • EuclideanSpace.single i 1}
  have hA_sub : A ⊆ cvsSublevel (weightedL1Gauge L) := by
    rintro _ ⟨i, s, rfl⟩
    rw [mem_cvsSublevel_iff, weightedL1Gauge_apply]
    have hterm : ∀ j : Fin m,
        L j * |((if s then (L i)⁻¹ else -(L i)⁻¹) • EuclideanSpace.single i (1 : ℝ)) j| =
          if j = i then 1 else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji
        cases s <;>
          simp [abs_of_pos (inv_pos.mpr (hL j)), mul_inv_cancel₀ (hL j).ne']
      · cases s <;> simp [hji]
    simp_rw [hterm]
    simp
  refine Subset.antisymm (fun u hu ↦ ?_)
    (convexHull_min hA_sub (convex_cvsSublevel (isGauge_weightedL1Gauge hL)))
  have h0_mem : (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ A := by
    let vPos : EuclideanSpace ℝ (Fin m) := (L 0)⁻¹ • EuclideanSpace.single 0 1
    let vNeg : EuclideanSpace ℝ (Fin m) := -(L 0)⁻¹ • EuclideanSpace.single 0 1
    have hvPos : vPos ∈ convexHull ℝ A := subset_convexHull ℝ A ⟨0, true, rfl⟩
    have hvNeg : vNeg ∈ convexHull ℝ A := subset_convexHull ℝ A ⟨0, false, rfl⟩
    have hmid := (convex_convexHull ℝ A) hvPos hvNeg
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hzero : (1 / 2 : ℝ) • vPos + (1 / 2 : ℝ) • vNeg = 0 := by ext j; simp [vPos, vNeg]
    rwa [hzero] at hmid
  let w : Option (Fin m) → ℝ :=
    fun o ↦ o.elim (1 - weightedL1Gauge L u) (fun i ↦ L i * |u i|)
  let z : Option (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun o ↦ o.elim 0 (fun i ↦
      (if 0 ≤ u i then (L i)⁻¹ else -(L i)⁻¹) • EuclideanSpace.single i 1)
  have hw_nonneg : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))), 0 ≤ w o := by
    rintro (_ | i) _
    · exact sub_nonneg.mpr hu
    · exact mul_nonneg (hL i).le (abs_nonneg _)
  have hw_sum : ∑ o : Option (Fin m), w o = 1 := by
    simp [w, Fintype.sum_option]
  have hz_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))), z o ∈ convexHull ℝ A := by
    rintro (_ | i) _
    · exact h0_mem
    · refine subset_convexHull ℝ A ⟨i, decide (0 ≤ u i), ?_⟩
      by_cases hui : 0 ≤ u i <;> simp [z, hui]
  have hcomb_mem := (convex_convexHull ℝ A).sum_mem hw_nonneg hw_sum hz_mem
  have hcomb_eq : ∑ o : Option (Fin m), w o • z o = u := by
    rw [Fintype.sum_option]
    dsimp only [w, z, Option.elim_none, Option.elim_some]
    rw [smul_zero, zero_add]
    have hcoord : ∀ i : Fin m,
        (L i * |u i|) • ((if 0 ≤ u i then (L i)⁻¹ else -(L i)⁻¹) •
          EuclideanSpace.single i (1 : ℝ)) = u i • EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
      rcases le_or_gt 0 (u i) with hui | hui
      · simp [hui, abs_of_nonneg hui, smul_smul,
          mul_right_comm (L i) (u i) (L i)⁻¹, mul_inv_cancel₀ (hL i).ne']
      · have hnot : ¬ 0 ≤ u i := not_le.mpr hui
        simp [hnot, abs_of_neg hui, smul_smul]
        field_simp [(hL i).ne']
    simp_rw [hcoord]
    exact sum_coord_single_eq u
  rwa [hcomb_eq] at hcomb_mem

/-- For positive weights `L i > 0`, `cvsSublevel (weightedL1Gauge L)` is a convex polytope. -/
theorem isPolytope_cvsSublevel_weightedL1Gauge {m : ℕ} {L : Fin m → ℝ} (hL : ∀ i, 0 < L i) :
    Convex.IsPolytope (cvsSublevel (weightedL1Gauge L)) := by
  classical
  by_cases hm : m = 0
  · subst hm
    have heq : cvsSublevel (weightedL1Gauge L) = {0} := by
      ext u
      simp [Subsingleton.elim u 0, zero_mem_cvsSublevel (isGauge_weightedL1Gauge hL)]
    rw [heq]
    exact Convex.isPolytope_singleton 0
  · have : NeZero m := ⟨hm⟩
    rw [Convex.isPolytope_iff, cvsSublevel_weightedL1Gauge_eq_convexHull_signedAxes hL]
    let f : Fin m × Bool → EuclideanSpace ℝ (Fin m) :=
      fun p ↦ (if p.2 then (L p.1)⁻¹ else -(L p.1)⁻¹) • EuclideanSpace.single p.1 1
    refine ⟨Finset.univ.image f, ?_⟩
    congr 1
    ext v
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, f]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, hp.symm⟩, fun ⟨i, s, hv⟩ ↦ ⟨(i, s), hv.symm⟩⟩

/-- For positive weights `L i > 0`, the extreme points of `cvsSublevel (weightedL1Gauge L)` are
precisely the `2m` signed scaled coordinate-axis vectors `±(L i)⁻¹ • EuclideanSpace.single i 1`.
-/
theorem extremePoints_cvsSublevel_weightedL1Gauge_eq {m : ℕ} [NeZero m]
    {L : Fin m → ℝ} (hL : ∀ i, 0 < L i) :
    (cvsSublevel (weightedL1Gauge L)).extremePoints ℝ =
      {v : EuclideanSpace ℝ (Fin m) | ∃ (i : Fin m) (s : Bool),
        v = (if s then (L i)⁻¹ else -(L i)⁻¹) • EuclideanSpace.single i 1} := by
  refine Subset.antisymm ?_ ?_
  · rw [cvsSublevel_weightedL1Gauge_eq_convexHull_signedAxes hL]
    exact extremePoints_convexHull_subset
  · rintro v ⟨i, s, rfl⟩
    let v₀ : EuclideanSpace ℝ (Fin m) :=
      (if s then (L i)⁻¹ else -(L i)⁻¹) • EuclideanSpace.single i 1
    have hv₀_mem : v₀ ∈ cvsSublevel (weightedL1Gauge L) := by
      rw [mem_cvsSublevel_iff, weightedL1Gauge_apply]
      have hterm : ∀ j : Fin m, L j * |v₀ j| = if j = i then 1 else 0 := fun j ↦ by
        by_cases hji : j = i
        · subst hji
          cases s <;> simp [v₀, abs_of_pos (inv_pos.mpr (hL j)), mul_inv_cancel₀ (hL j).ne']
        · cases s <;> simp [v₀, hji]
      simp_rw [hterm]
      simp
    rw [mem_extremePoints]
    refine ⟨hv₀_mem, fun x₁ hx₁ x₂ hx₂ hv_seg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hv_seg
    have hle_inv : ∀ x ∈ cvsSublevel (weightedL1Gauge L), |x i| ≤ (L i)⁻¹ := fun x hx ↦ by
      have hterm_le : L i * |x i| ≤ 1 :=
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hL j).le (abs_nonneg _))
          (Finset.mem_univ i)).trans hx
      calc |x i| = (L i)⁻¹ * (L i * |x i|) := by field_simp [(hL i).ne']
        _ ≤ (L i)⁻¹ * 1 := mul_le_mul_of_nonneg_left hterm_le (inv_nonneg.mpr (hL i).le)
        _ = (L i)⁻¹ := mul_one _
    have hx₁_abs := hle_inv x₁ hx₁
    have hx₂_abs := hle_inv x₂ hx₂
    rw [abs_le] at hx₁_abs hx₂_abs
    have hi_comb : a * x₁ i + b * x₂ i = v₀ i := by
      have hc := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) hcomb
      change (a • x₁ + b • x₂) i = v₀ i at hc
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hc
    have hi_eq : x₁ i = v₀ i ∧ x₂ i = v₀ i := by
      cases s
      · have hv_val : v₀ i = -(L i)⁻¹ := by simp [v₀]
        rw [hv_val] at hi_comb ⊢
        constructor <;> nlinarith
      · have hv_val : v₀ i = (L i)⁻¹ := by simp [v₀]
        rw [hv_val] at hi_comb ⊢
        constructor <;> nlinarith
    have hcoord_zero : ∀ x ∈ cvsSublevel (weightedL1Gauge L),
        |x i| = (L i)⁻¹ → ∀ j ≠ i, x j = 0 := fun x hx hxi j hji ↦ by
      have hsum_ge : L i * |x i| + L j * |x j| ≤ weightedL1Gauge L x := by
        rw [weightedL1Gauge_apply]
        have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have hle : ∑ k ∈ ({i, j} : Finset (Fin m)), L k * |x k| ≤ ∑ k : Fin m, L k * |x k| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun k _ _ ↦ mul_nonneg (hL k).le (abs_nonneg _))
        rwa [Finset.sum_pair hji.symm] at hle
      have h1 : L i * |x i| = 1 := by rw [hxi, mul_inv_cancel₀ (hL i).ne']
      have hmem : weightedL1Gauge L x ≤ 1 := hx
      have hj_le : L j * |x j| ≤ 0 := by linarith
      have hj_nn : 0 ≤ L j * |x j| := mul_nonneg (hL j).le (abs_nonneg _)
      have hmul0 : L j * |x j| = 0 := le_antisymm hj_le hj_nn
      exact abs_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (hL j).ne')
    have hxi_abs : |v₀ i| = (L i)⁻¹ := by
      cases s <;> simp [v₀, abs_of_pos (inv_pos.mpr (hL i))]
    have hx₁_eq : x₁ = v₀ := by
      ext j
      by_cases hji : j = i
      · subst hji; exact hi_eq.1
      · have hvj : v₀ j = 0 := by cases s <;> simp [v₀, hji]
        rw [hvj]
        exact hcoord_zero x₁ hx₁ (by rw [hi_eq.1, hxi_abs]) j hji
    have hx₂_eq : x₂ = v₀ := by
      ext j
      by_cases hji : j = i
      · subst hji; exact hi_eq.2
      · have hvj : v₀ j = 0 := by cases s <;> simp [v₀, hji]
        rw [hvj]
        exact hcoord_zero x₂ hx₂ (by rw [hi_eq.2, hxi_abs]) j hji
    exact ⟨hx₁_eq, hx₂_eq⟩

/-- For `m : ℕ` and positive weights `L i > 0`, the signed scaled coordinate-axis vertices
`±(L i)⁻¹ • EuclideanSpace.single i 1` form a `Finset` of cardinality `2 * m` whose underlying
set equals `(cvsSublevel (weightedL1Gauge L)).extremePoints ℝ` (when `m ≥ 1`). -/
theorem card_signedAxes_eq_two_mul {m : ℕ} {L : Fin m → ℝ} (hL : ∀ i, 0 < L i) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin m)),
      S.card = 2 * m ∧
      (S : Set (EuclideanSpace ℝ (Fin m))) =
        {v : EuclideanSpace ℝ (Fin m) | ∃ (i : Fin m) (s : Bool),
          v = (if s then (L i)⁻¹ else -(L i)⁻¹) • EuclideanSpace.single i 1} := by
  classical
  let f : Fin m × Bool → EuclideanSpace ℝ (Fin m) :=
    fun p ↦ (if p.2 then (L p.1)⁻¹ else -(L p.1)⁻¹) • EuclideanSpace.single p.1 1
  have hf_inj : Function.Injective f := by
    rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ hEq
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z i₁) hEq
    have hleft : f (i₁, s₁) i₁ = if s₁ then (L i₁)⁻¹ else -(L i₁)⁻¹ := by
      cases s₁ <;> simp [f]
    have hright_ne : ∀ (hne : i₁ ≠ i₂), f (i₂, s₂) i₁ = 0 := fun hne ↦ by
      cases s₂ <;> simp [f, hne]
    have hi : i₁ = i₂ := by
      by_contra hne
      have hcoord' : (if s₁ then (L i₁)⁻¹ else -(L i₁)⁻¹) = 0 := by
        simpa [hleft, hright_ne hne] using hcoord
      cases s₁ <;> simp [(inv_pos.mpr (hL i₁)).ne'] at hcoord'
    subst hi
    have hs : s₁ = s₂ := by
      have hright_eq : f (i₁, s₂) i₁ = if s₂ then (L i₁)⁻¹ else -(L i₁)⁻¹ := by
        cases s₂ <;> simp [f]
      have hcoord' : (if s₁ then (L i₁)⁻¹ else -(L i₁)⁻¹) =
          (if s₂ then (L i₁)⁻¹ else -(L i₁)⁻¹) := by
        simpa [hleft, hright_eq] using hcoord
      cases s₁ <;> cases s₂
      · rfl
      · simp at hcoord'; linarith [inv_pos.mpr (hL i₁)]
      · simp at hcoord'; linarith [inv_pos.mpr (hL i₁)]
      · rfl
    exact Prod.ext rfl hs
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, mul_comm]
  · ext v
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, f]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, hp.symm⟩, fun ⟨i, s, hv⟩ ↦ ⟨(i, s), hv.symm⟩⟩

/-- Counterexample in `EuclideanSpace ℝ (Fin 3)` (`L = ![1, 1, 1]`): the unit cross-polytope
`cvsSublevel (weightedL1Gauge L)` is the convex hull of its extreme points, which has exact
cardinality `2 * 3 = 6 ≠ 2 ^ 3 = 8`. -/
theorem erratum_weightedL1_vertex_count_counterexample :
    let L : Fin 3 → ℝ := ![1, 1, 1]
    ∃ S : Finset (EuclideanSpace ℝ (Fin 3)),
      (S : Set (EuclideanSpace ℝ (Fin 3))) =
        (cvsSublevel (weightedL1Gauge L)).extremePoints ℝ ∧
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) = cvsSublevel (weightedL1Gauge L) ∧
      S.card = 6 ∧ S.card ≠ 2 ^ 3 := by
  intro L
  have hL : ∀ i, 0 < L i := fun i ↦ by fin_cases i <;> simp [L]
  obtain ⟨S, hcard, hS_eq⟩ := card_signedAxes_eq_two_mul hL
  refine ⟨S, ?_, ?_, hcard, ?_⟩
  · rw [hS_eq, extremePoints_cvsSublevel_weightedL1Gauge_eq hL]
  · rw [hS_eq, cvsSublevel_weightedL1Gauge_eq_convexHull_signedAxes hL]
  · rw [hcard]; norm_num

/-! #### 3.2 Quadratic ellipsoid function, Discrepancy 1a counterexample, and square-root gauge -/

/-- Positive-definite quadratic form `φ₂(u) = uᵀ Q u` on `EuclideanSpace ℝ (Fin m)`. -/
def quadEllipsoidFun {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  dotProduct u.ofLp (Q *ᵥ u.ofLp)

/-- Definitional expansion of `quadEllipsoidFun`. -/
theorem quadEllipsoidFun_def {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    quadEllipsoidFun Q u = dotProduct u.ofLp (Q *ᵥ u.ofLp) := by rfl

/-- Pointwise evaluation formula for `quadEllipsoidFun`. -/
@[simp, grind =]
theorem quadEllipsoidFun_apply {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    quadEllipsoidFun Q u = dotProduct u.ofLp (Q *ᵥ u.ofLp) := by rfl

/-- The square-root ellipsoid gauge `√(uᵀ Q u)` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def ellipsoidGauge {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (quadEllipsoidFun Q u)

/-- Definitional expansion of `ellipsoidGauge`. -/
theorem ellipsoidGauge_def {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    ellipsoidGauge Q u = Real.sqrt (quadEllipsoidFun Q u) := by rfl

/-- Pointwise evaluation formula for `ellipsoidGauge`. -/
@[simp, grind =]
theorem ellipsoidGauge_apply {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    ellipsoidGauge Q u = Real.sqrt (quadEllipsoidFun Q u) := by rfl

/-- Evenness `quadEllipsoidFun Q (-u) = quadEllipsoidFun Q u`. -/
@[grind =]
theorem quadEllipsoidFun_neg {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    quadEllipsoidFun Q (-u) = quadEllipsoidFun Q u := by
  simp [quadEllipsoidFun_apply, Matrix.mulVec_neg]

/-- Evenness `ellipsoidGauge Q (-u) = ellipsoidGauge Q u`. -/
@[grind =]
theorem ellipsoidGauge_neg {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    ellipsoidGauge Q (-u) = ellipsoidGauge Q u := by
  rw [ellipsoidGauge_apply, quadEllipsoidFun_neg, ← ellipsoidGauge_apply]

/-- Origin symmetry of `cvsSublevel (ellipsoidGauge Q)`. -/
@[grind =]
theorem neg_mem_cvsSublevel_ellipsoidGauge_iff {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    -u ∈ cvsSublevel (ellipsoidGauge Q) ↔ u ∈ cvsSublevel (ellipsoidGauge Q) := by
  rw [mem_cvsSublevel_iff, ellipsoidGauge_neg, mem_cvsSublevel_iff]

private lemma quadEllipsoidFun_nonneg {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (u : EuclideanSpace ℝ (Fin m)) : 0 ≤ quadEllipsoidFun Q u := by
  simpa [quadEllipsoidFun_apply] using hQ.posSemidef.dotProduct_mulVec_nonneg u.ofLp

private lemma quadEllipsoidFun_pos_of_ne_zero {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    0 < quadEllipsoidFun Q u := by
  have hu_lp : u.ofLp ≠ 0 := fun h ↦ hu (PiLp.ext (congrFun h))
  simpa [quadEllipsoidFun_apply] using hQ.dotProduct_mulVec_pos hu_lp

/-- The unit sublevel set of `ellipsoidGauge Q` coincides with the unit sublevel set of
`quadEllipsoidFun Q`. -/
theorem cvsSublevel_ellipsoidGauge_eq {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) :
    cvsSublevel (ellipsoidGauge Q) = cvsSublevel (quadEllipsoidFun Q) := by
  ext u
  simp only [mem_cvsSublevel_iff, ellipsoidGauge_apply]
  rw [Real.sqrt_le_left zero_le_one, one_pow]

/-- For any positive-definite matrix `Q`, `ellipsoidGauge Q` is a convex positively homogeneous
gauge on `EuclideanSpace ℝ (Fin m)`. -/
theorem isGauge_ellipsoidGauge {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) : Convex.IsGauge (ellipsoidGauge Q) := by
  have hposHom : Convex.IsPositivelyHomogeneous (ellipsoidGauge Q) := by
    rw [Convex.isPositivelyHomogeneous_iff]
    intro u t ht
    have hsmul : quadEllipsoidFun Q (t • u) = t ^ 2 * quadEllipsoidFun Q u := by
      simp only [quadEllipsoidFun_apply, WithLp.ofLp_smul, Matrix.mulVec_smul,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [ellipsoidGauge_apply, hsmul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht,
      ← ellipsoidGauge_apply]
  have hsubadd : ∀ u v : EuclideanSpace ℝ (Fin m),
      ellipsoidGauge Q (u + v) ≤ ellipsoidGauge Q u + ellipsoidGauge Q v := fun u v ↦ by
    have hnonneg_sum : 0 ≤ ellipsoidGauge Q u + ellipsoidGauge Q v :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [ellipsoidGauge_apply, Real.sqrt_le_iff]
    refine ⟨hnonneg_sum, ?_⟩
    have hcs := hQ.star_dotProduct_mulVec_mul_le u.ofLp v.ofLp
    simp only [star_trivial] at hcs
    have hcomm : v.ofLp ⬝ᵥ Q *ᵥ u.ofLp = u.ofLp ⬝ᵥ Q *ᵥ v.ofLp := by
      simpa [star_trivial] using hQ.isHermitian.star_dotProduct_mulVec_comm v.ofLp u.ofLp
    have hcross : u.ofLp ⬝ᵥ Q *ᵥ v.ofLp ≤ ellipsoidGauge Q u * ellipsoidGauge Q v := by
      calc
        u.ofLp ⬝ᵥ Q *ᵥ v.ofLp ≤ |u.ofLp ⬝ᵥ Q *ᵥ v.ofLp| := le_abs_self _
        _ = Real.sqrt ((u.ofLp ⬝ᵥ Q *ᵥ v.ofLp) * (u.ofLp ⬝ᵥ Q *ᵥ v.ofLp)) :=
          (Real.sqrt_mul_self_eq_abs _).symm
        _ ≤ Real.sqrt (quadEllipsoidFun Q u * quadEllipsoidFun Q v) := Real.sqrt_le_sqrt hcs
        _ = ellipsoidGauge Q u * ellipsoidGauge Q v :=
          Real.sqrt_mul (quadEllipsoidFun_nonneg hQ u) (quadEllipsoidFun Q v)
    have hexpand : quadEllipsoidFun Q (u + v) =
        quadEllipsoidFun Q u + 2 * (u.ofLp ⬝ᵥ Q *ᵥ v.ofLp) + quadEllipsoidFun Q v := by
      simp only [quadEllipsoidFun_apply, WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add,
        add_dotProduct, hcomm]
      ring
    have hsq_rhs : (ellipsoidGauge Q u + ellipsoidGauge Q v) ^ 2 =
        quadEllipsoidFun Q u + 2 * (ellipsoidGauge Q u * ellipsoidGauge Q v) +
          quadEllipsoidFun Q v := by
      have hsq_u : ellipsoidGauge Q u ^ 2 = quadEllipsoidFun Q u :=
        Real.sq_sqrt (quadEllipsoidFun_nonneg hQ u)
      have hsq_v : ellipsoidGauge Q v ^ 2 = quadEllipsoidFun Q v :=
        Real.sq_sqrt (quadEllipsoidFun_nonneg hQ v)
      nlinarith
    linarith
  rw [Convex.isGauge_iff]
  refine ⟨⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩,
    fun _ ↦ Real.sqrt_nonneg _, hposHom⟩
  calc
    ellipsoidGauge Q (a • u + b • v)
        ≤ ellipsoidGauge Q (a • u) + ellipsoidGauge Q (b • v) := hsubadd (a • u) (b • v)
    _ = a • ellipsoidGauge Q u + b • ellipsoidGauge Q v := by
        rw [Convex.isPositivelyHomogeneous_iff.mp hposHom u ha,
          Convex.isPositivelyHomogeneous_iff.mp hposHom v hb, smul_eq_mul, smul_eq_mul]

/-- For any positive-definite matrix `Q`, the ellipsoid `cvsSublevel (ellipsoidGauge Q)` is
compact. -/
theorem isCompact_cvsSublevel_ellipsoidGauge {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) : IsCompact (cvsSublevel (ellipsoidGauge Q)) := by
  rw [isCompact_cvsSublevel_iff_forall_ne_zero_pos (isGauge_ellipsoidGauge hQ)]
  exact fun u hu ↦ Real.sqrt_pos.mpr (quadEllipsoidFun_pos_of_ne_zero hQ hu)

/-- Counterexample for `Q = 1` on `EuclideanSpace ℝ (Fin 1)`: `Q` is positive definite and `0` lies
in the interior of `cvsSublevel (quadEllipsoidFun Q)`, yet `quadEllipsoidFun Q` is not positively
homogeneous and `(quadEllipsoidFun Q u)⁻¹ • u` fails to land on
`frontier (cvsSublevel (quadEllipsoidFun Q))` for `u = (2)`. -/
theorem not_isPositivelyHomogeneous_quadEllipsoidFun_one :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    Q.PosDef ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (cvsSublevel (quadEllipsoidFun Q)) ∧
      ¬ Convex.IsPositivelyHomogeneous (quadEllipsoidFun Q) ∧
      ∃ u : EuclideanSpace ℝ (Fin 1),
        1 < quadEllipsoidFun Q u ∧
          (quadEllipsoidFun Q u)⁻¹ • u ∉ frontier (cvsSublevel (quadEllipsoidFun Q)) := by
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hQ : Q.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ by
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    change 0 < star x ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x)
    simpa [dotProduct] using mul_self_pos.mpr hx0
  have hsub_eq : cvsSublevel (quadEllipsoidFun Q) = cvsSublevel (ellipsoidGauge Q) :=
    (cvsSublevel_ellipsoidGauge_eq Q).symm
  have h0_int : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (cvsSublevel (quadEllipsoidFun Q)) := by
    rw [hsub_eq]
    exact zero_mem_interior_cvsSublevel (isGauge_ellipsoidGauge hQ)
  have hnot_hom : ¬ Convex.IsPositivelyHomogeneous (quadEllipsoidFun Q) := fun hhom ↦ by
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have h2 := Convex.isPositivelyHomogeneous_iff.mp hhom e₀ (by norm_num : (0 : ℝ) ≤ 2)
    simp [quadEllipsoidFun_apply, Q, e₀] at h2
  refine ⟨hQ, h0_int, hnot_hom, EuclideanSpace.single 0 2, ?_, ?_⟩
  · simp [quadEllipsoidFun_apply]
    norm_num
  · rw [hsub_eq, frontier_cvsSublevel_eq (isGauge_ellipsoidGauge hQ), Set.mem_ofPred_eq,
      ellipsoidGauge_apply]
    have hval : quadEllipsoidFun Q
        ((quadEllipsoidFun Q (EuclideanSpace.single 0 2))⁻¹ • EuclideanSpace.single 0 2) =
          1 / 4 := by
      simp [quadEllipsoidFun_apply]
      norm_num
    rw [hval]
    intro heq
    have hsq := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hsq
    norm_num at hsq

/-! #### 3.3 Piecewise-linear polyhedral maximum, Discrepancy 1b, and polytope duality -/

/-- Piecewise-linear polyhedral maximum `φ₃(u) = max_{i : Fin k} ⟪v i, u⟫` on
`EuclideanSpace ℝ (Fin m)` for a nonempty family of vectors `v : Fin k → EuclideanSpace ℝ (Fin m)`.
-/
noncomputable def polyhedralMaxFun {m k : ℕ} [NeZero k]
    (v : Fin k → EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪v i, u⟫)

/-- Definitional expansion of `polyhedralMaxFun`. -/
theorem polyhedralMaxFun_def {m k : ℕ} [NeZero k]
    (v : Fin k → EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin m)) :
    polyhedralMaxFun v u = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪v i, u⟫) := by rfl

/-- Upper-bound characterization `polyhedralMaxFun v u ≤ c ↔ ∀ i, ⟪v i, u⟫ ≤ c`. -/
@[simp, grind =]
theorem polyhedralMaxFun_le_iff {m k : ℕ} [NeZero k]
    {v : Fin k → EuclideanSpace ℝ (Fin m)} {u : EuclideanSpace ℝ (Fin m)} {c : ℝ} :
    polyhedralMaxFun v u ≤ c ↔ ∀ i, ⟪v i, u⟫ ≤ c := by
  simp [polyhedralMaxFun_def, Finset.sup'_le_iff]

/-- Every linear term `⟪v i, u⟫` is bounded above by `polyhedralMaxFun v u`. -/
theorem le_polyhedralMaxFun {m k : ℕ} [NeZero k]
    (v : Fin k → EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin m)) (i : Fin k) :
    ⟪v i, u⟫ ≤ polyhedralMaxFun v u :=
  Finset.le_sup' (fun j ↦ ⟪v j, u⟫) (Finset.mem_univ i)

/-- Strict lower-bound characterization `c < polyhedralMaxFun v u ↔ ∃ i, c < ⟪v i, u⟫`. -/
@[simp, grind =]
theorem lt_polyhedralMaxFun_iff {m k : ℕ} [NeZero k]
    {v : Fin k → EuclideanSpace ℝ (Fin m)} {u : EuclideanSpace ℝ (Fin m)} {c : ℝ} :
    c < polyhedralMaxFun v u ↔ ∃ i, c < ⟪v i, u⟫ := by
  simp [polyhedralMaxFun_def, Finset.lt_sup'_iff]

/-- Membership criterion for `cvsSublevel (polyhedralMaxFun v)` as a finite intersection of closed
half-spaces `{u | ∀ i, ⟪v i, u⟫ ≤ 1}`. -/
@[grind =]
theorem mem_cvsSublevel_polyhedralMaxFun_iff {m k : ℕ} [NeZero k]
    {v : Fin k → EuclideanSpace ℝ (Fin m)} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ cvsSublevel (polyhedralMaxFun v) ↔ ∀ i, ⟪v i, u⟫ ≤ 1 := by
  rw [mem_cvsSublevel_iff, polyhedralMaxFun_le_iff]

/-- `polyhedralMaxFun v` maps `0` to `0`. -/
@[simp, grind =]
theorem polyhedralMaxFun_zero {m k : ℕ} [NeZero k]
    (v : Fin k → EuclideanSpace ℝ (Fin m)) : polyhedralMaxFun v 0 = 0 := by
  simp [polyhedralMaxFun_def]

private lemma convexOn_polyhedralMaxFun {m k : ℕ} [NeZero k]
    (v : Fin k → EuclideanSpace ℝ (Fin m)) : ConvexOn ℝ Set.univ (polyhedralMaxFun v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, polyhedralMaxFun_le_iff]
  intro i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_polyhedralMaxFun v x i) ha)
    (mul_le_mul_of_nonneg_left (le_polyhedralMaxFun v y i) hb)

private lemma isPositivelyHomogeneous_polyhedralMaxFun {m k : ℕ} [NeZero k]
    (v : Fin k → EuclideanSpace ℝ (Fin m)) :
    Convex.IsPositivelyHomogeneous (polyhedralMaxFun v) := by
  rw [Convex.isPositivelyHomogeneous_iff]
  intro u t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · refine le_antisymm ?_ ?_
    · rw [polyhedralMaxFun_le_iff]
      intro i
      rw [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (le_polyhedralMaxFun v u i) ht_pos.le
    · rw [← le_inv_mul_iff₀ ht_pos, polyhedralMaxFun_le_iff]
      intro i
      have h := mul_le_mul_of_nonneg_left (le_polyhedralMaxFun v (t • u) i) (inv_nonneg.mpr ht)
      rwa [real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul] at h

/-- Under positive conic spanning `∀ u ≠ 0, ∃ i, 0 < ⟪v i, u⟫`, `polyhedralMaxFun v` is a convex
positively homogeneous gauge. -/
theorem isGauge_polyhedralMaxFun {m k : ℕ} [NeZero k]
    {v : Fin k → EuclideanSpace ℝ (Fin m)}
    (hv : ∀ u ≠ 0, ∃ i, 0 < ⟪v i, u⟫) :
    Convex.IsGauge (polyhedralMaxFun v) := by
  rw [Convex.isGauge_iff]
  refine ⟨convexOn_polyhedralMaxFun v, fun u ↦ ?_, isPositivelyHomogeneous_polyhedralMaxFun v⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · obtain ⟨i, hi⟩ := hv u hu
    exact hi.le.trans (le_polyhedralMaxFun v u i)

/-- For any nonempty finite family `v : Fin k → EuclideanSpace ℝ (Fin m)`, the polyhedral sublevel
set `cvsSublevel (polyhedralMaxFun v)` is compact if and only if `∀ u ≠ 0, ∃ i, 0 < ⟪v i, u⟫`. -/
theorem isCompact_cvsSublevel_polyhedralMaxFun_iff {m k : ℕ} [NeZero k]
    {v : Fin k → EuclideanSpace ℝ (Fin m)} :
    IsCompact (cvsSublevel (polyhedralMaxFun v)) ↔ ∀ u ≠ 0, ∃ i, 0 < ⟪v i, u⟫ := by
  constructor
  · intro hcomp u hu
    by_contra hle
    push Not at hle
    obtain ⟨R, hR⟩ :=
      Metric.isBounded_iff_subset_closedBall (c := (0 : EuclideanSpace ℝ (Fin m))).mp
        hcomp.isBounded
    have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let t : ℝ := (max R 0 + 1) / ‖u‖
    have ht : 0 < t := div_pos (by positivity) hnu
    have ht_mem : t • u ∈ cvsSublevel (polyhedralMaxFun v) := by
      rw [mem_cvsSublevel_polyhedralMaxFun_iff]
      intro i
      rw [real_inner_smul_right]
      exact (mul_nonpos_of_nonneg_of_nonpos ht.le (hle i)).trans zero_le_one
    have hnorm_le : ‖t • u‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR ht_mem
    rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ hnu.ne'] at hnorm_le
    linarith [le_max_left R 0]
  · intro hv
    rw [isCompact_cvsSublevel_iff_forall_ne_zero_pos (isGauge_polyhedralMaxFun hv)]
    intro u hu
    rw [lt_polyhedralMaxFun_iff]
    exact hv u hu

/-- Under positive conic spanning `∀ u ≠ 0, ∃ i, 0 < ⟪v i, u⟫`, `polyhedralMaxFun v u = 0` holds
if and only if `u = 0`. -/
theorem polyhedralMaxFun_eq_zero_iff {m k : ℕ} [NeZero k]
    {v : Fin k → EuclideanSpace ℝ (Fin m)}
    (hv : ∀ u ≠ 0, ∃ i, 0 < ⟪v i, u⟫) {u : EuclideanSpace ℝ (Fin m)} :
    polyhedralMaxFun v u = 0 ↔ u = 0 :=
  eq_zero_iff_of_isCompact_cvsSublevel (isGauge_polyhedralMaxFun hv)
    (isCompact_cvsSublevel_polyhedralMaxFun_iff.mpr hv)

/-- Counterexample in `EuclideanSpace ℝ (Fin 2)` with `v = ![e₀, -e₀]`: every generator `v i` is
nonzero, `polyhedralMaxFun v` is nonnegative everywhere, and `0` lies in the interior of
`cvsSublevel (polyhedralMaxFun v)`, yet `polyhedralMaxFun v e₁ = 0` for `e₁ ≠ 0` and
`cvsSublevel (polyhedralMaxFun v)` is not compact. -/
theorem erratum_polyhedralMaxFun_noncompact_counterexample :
    ∃ v : Fin 2 → EuclideanSpace ℝ (Fin 2),
      (∀ i, v i ≠ 0) ∧
      (∀ u, 0 ≤ polyhedralMaxFun v u) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (cvsSublevel (polyhedralMaxFun v)) ∧
      (∃ u ≠ 0, polyhedralMaxFun v u = 0) ∧
      ¬ IsCompact (cvsSublevel (polyhedralMaxFun v)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀]
  have hv_eval : ∀ u : EuclideanSpace ℝ (Fin 2), polyhedralMaxFun v u = |u 0| := fun u ↦ by
    refine le_antisymm ?_ ?_
    · rw [polyhedralMaxFun_le_iff]
      intro i; fin_cases i
      · simpa [v, e₀, EuclideanSpace.inner_single_left] using le_abs_self (u 0)
      · simpa [v, e₀, inner_neg_left, EuclideanSpace.inner_single_left] using neg_le_abs (u 0)
    · rw [abs_le']
      exact ⟨by simpa [v, e₀, EuclideanSpace.inner_single_left] using le_polyhedralMaxFun v u 0,
        by simpa [v, e₀, inner_neg_left, EuclideanSpace.inner_single_left] using
          le_polyhedralMaxFun v u 1⟩
  have hv_ne : ∀ i, v i ≠ 0 := fun i ↦ by
    fin_cases i <;> intro h <;>
      simpa [v, e₀] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  have hv_nonneg : ∀ u, 0 ≤ polyhedralMaxFun v u := fun u ↦ by rw [hv_eval u]; exact abs_nonneg _
  have hv_gauge : Convex.IsGauge (polyhedralMaxFun v) :=
    Convex.isGauge_iff.mpr ⟨convexOn_polyhedralMaxFun v, hv_nonneg,
      isPositivelyHomogeneous_polyhedralMaxFun v⟩
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    simpa [e₁] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
  have he₁_zero : polyhedralMaxFun v e₁ = 0 := by simp [hv_eval, e₁]
  refine ⟨v, hv_ne, hv_nonneg, zero_mem_interior_cvsSublevel hv_gauge, ⟨e₁, he₁_ne, he₁_zero⟩,
    fun hcomp ↦ ?_⟩
  exact he₁_ne ((eq_zero_iff_of_isCompact_cvsSublevel hv_gauge hcomp).mp he₁_zero)

/-- Counterexample in `EuclideanSpace ℝ (Fin 1)` with `k = 1` and `v 0 = e₀ ≠ 0`: `0` lies in the
interior of `cvsSublevel (polyhedralMaxFun v)`, yet `polyhedralMaxFun v (-e₀) = -1 < 0`. -/
theorem erratum_polyhedralMaxFun_neg_counterexample :
    ∃ v : Fin 1 → EuclideanSpace ℝ (Fin 1),
      (∀ i, v i ≠ 0) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (cvsSublevel (polyhedralMaxFun v)) ∧
      polyhedralMaxFun v (-EuclideanSpace.single 0 1) < 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let v : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  have hv_eval : ∀ u : EuclideanSpace ℝ (Fin 1), polyhedralMaxFun v u = u 0 := fun u ↦ by
    refine le_antisymm ?_ ?_
    · rw [polyhedralMaxFun_le_iff]; intro _; simp [v, e₀, EuclideanSpace.inner_single_left]
    · simpa [v, e₀, EuclideanSpace.inner_single_left] using le_polyhedralMaxFun v u 0
  refine ⟨v, fun _ h ↦ by simpa [v, e₀] using congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h,
    ?_, ?_⟩
  · have hopen : IsOpen {u : EuclideanSpace ℝ (Fin 1) | u 0 < 1} :=
      isOpen_lt (EuclideanSpace.proj (0 : Fin 1) : StrongDual ℝ _).continuous continuous_const
    have hsub : {u : EuclideanSpace ℝ (Fin 1) | u 0 < 1} ⊆ cvsSublevel (polyhedralMaxFun v) :=
      fun u hu ↦ by rw [mem_cvsSublevel_iff, hv_eval]; exact le_of_lt hu
    exact interior_maximal hsub hopen (by simp)
  · rw [hv_eval]; simp

private lemma cvsSublevel_polyhedralMaxFun_eq_oneSidedPolar {m k : ℕ} [NeZero k]
    (v : Fin k → EuclideanSpace ℝ (Fin m)) :
    cvsSublevel (polyhedralMaxFun v) = InnerProductSpace.oneSidedPolar (Set.range v) := by
  ext u
  simp [InnerProductSpace.mem_oneSidedPolar]

/-- **Polytope gauge representation theorem**: every convex polytope `P` in
`EuclideanSpace ℝ (Fin m)` containing `0` in its interior can be represented as
`P = cvsSublevel (polyhedralMaxFun v)` for a finite nonempty family of vectors `v` defining a
compact polyhedral gauge. -/
theorem exists_polyhedralMaxFun_of_isPolytope {m : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin m))} (hP : Convex.IsPolytope P)
    (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior P) :
    ∃ (k : ℕ) (_ : NeZero k) (v : Fin k → EuclideanSpace ℝ (Fin m)),
      Convex.IsGauge (polyhedralMaxFun v) ∧
      IsCompact (cvsSublevel (polyhedralMaxFun v)) ∧
      P = cvsSublevel (polyhedralMaxFun v) := by
  obtain ⟨hP', h0', hbidual⟩ := Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  obtain ⟨S, hS⟩ := Convex.isPolytope_iff.mp hP'
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, convexHull_empty] at hS
    exact Set.notMem_empty 0 (hS ▸ interior_subset h0')
  let k : ℕ := S.card
  let hk : NeZero k := ⟨(Finset.card_pos.mpr hSne).ne'⟩
  let e : Fin k ≃ S := S.equivFin.symm
  let v : Fin k → EuclideanSpace ℝ (Fin m) := fun i ↦ (e i).1
  have hrange : Set.range v = (S : Set (EuclideanSpace ℝ (Fin m))) := by
    ext x; simp only [Set.mem_range, Finset.mem_coe, v]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hPeq : P = cvsSublevel (polyhedralMaxFun v) := by
    rw [cvsSublevel_polyhedralMaxFun_eq_oneSidedPolar v, hrange,
      ← InnerProductSpace.oneSidedPolar_convexHull, hS, hbidual]
  have hcomp : IsCompact (cvsSublevel (polyhedralMaxFun v)) := hPeq ▸ hP.isCompact
  have hgauge : Convex.IsGauge (polyhedralMaxFun v) :=
    isGauge_polyhedralMaxFun (isCompact_cvsSublevel_polyhedralMaxFun_iff.mp hcomp)
  exact ⟨k, hk, v, hgauge, hcomp, hPeq⟩

/-- Nonzero-generator refinement of `exists_polyhedralMaxFun_of_isPolytope` for `m ≥ 1`: every
convex polytope `P` in `EuclideanSpace ℝ (Fin m)` with `0 ∈ interior P` equals
`cvsSublevel (polyhedralMaxFun v)` for nonzero vectors `v i ≠ 0` defining a compact gauge. -/
theorem exists_ne_zero_polyhedralMaxFun_of_isPolytope {m : ℕ} [NeZero m]
    {P : Set (EuclideanSpace ℝ (Fin m))} (hP : Convex.IsPolytope P)
    (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior P) :
    ∃ (k : ℕ) (_ : NeZero k) (v : Fin k → EuclideanSpace ℝ (Fin m)),
      (∀ i, v i ≠ 0) ∧
      Convex.IsGauge (polyhedralMaxFun v) ∧
      IsCompact (cvsSublevel (polyhedralMaxFun v)) ∧
      P = cvsSublevel (polyhedralMaxFun v) := by
  classical
  obtain ⟨hP', h0', hbidual⟩ := Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  obtain ⟨S, hS⟩ := Convex.isPolytope_iff.mp hP'
  let S' : Finset (EuclideanSpace ℝ (Fin m)) := S.erase 0
  have hS'ne : S'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub0 : (S : Set (EuclideanSpace ℝ (Fin m))) ⊆ {0} := fun x hx ↦ by
      by_cases hx0 : x = 0
      · exact Set.mem_singleton_iff.mpr hx0
      · exact False.elim (Finset.notMem_empty x (hemp ▸ Finset.mem_erase.mpr ⟨hx0, hx⟩))
    have hpolar_sub : InnerProductSpace.oneSidedPolar P ⊆ {0} :=
      hS ▸ convexHull_min hsub0 (convex_singleton 0)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0')
    let w : EuclideanSpace ℝ (Fin m) := (ε / 2) • EuclideanSpace.single 0 1
    have hw_norm : ‖w‖ = ε / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (half_pos hε).le,
        (EuclideanSpace.orthonormal_single (ι := Fin m) (𝕜 := ℝ)).1 0, mul_one]
    have hw_mem : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ε := by
      rw [Metric.mem_ball, dist_zero_right, hw_norm]; exact half_lt_self hε
    have hw_zero : w = 0 := Set.mem_singleton_iff.mp (hpolar_sub (hball hw_mem))
    rw [hw_zero, norm_zero] at hw_norm
    linarith [half_pos hε]
  let k : ℕ := S'.card
  let hk : NeZero k := ⟨(Finset.card_pos.mpr hS'ne).ne'⟩
  let e : Fin k ≃ S' := S'.equivFin.symm
  let v : Fin k → EuclideanSpace ℝ (Fin m) := fun i ↦ (e i).1
  have hv_ne : ∀ i, v i ≠ 0 := fun i ↦ (Finset.mem_erase.mp (e i).2).1
  have hrange : Set.range v = (S' : Set (EuclideanSpace ℝ (Fin m))) := by
    ext x; simp only [Set.mem_range, Finset.mem_coe, v]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hpolar_eq :
      InnerProductSpace.oneSidedPolar (S' : Set (EuclideanSpace ℝ (Fin m))) =
        InnerProductSpace.oneSidedPolar (S : Set (EuclideanSpace ℝ (Fin m))) := by
    have hins : insert (0 : EuclideanSpace ℝ (Fin m)) (S' : Set _) = insert 0 (S : Set _) := by
      ext x; simp [S']
    calc
      InnerProductSpace.oneSidedPolar (S' : Set (EuclideanSpace ℝ (Fin m)))
          = InnerProductSpace.oneSidedPolar (insert 0 (S' : Set (EuclideanSpace ℝ (Fin m)))) :=
            (InnerProductSpace.oneSidedPolar_insert_zero _).symm
      _ = InnerProductSpace.oneSidedPolar (insert 0 (S : Set (EuclideanSpace ℝ (Fin m)))) := by
            rw [hins]
      _ = InnerProductSpace.oneSidedPolar (S : Set (EuclideanSpace ℝ (Fin m))) :=
            InnerProductSpace.oneSidedPolar_insert_zero _
  have hPeq : P = cvsSublevel (polyhedralMaxFun v) := by
    rw [cvsSublevel_polyhedralMaxFun_eq_oneSidedPolar v, hrange, hpolar_eq,
      ← InnerProductSpace.oneSidedPolar_convexHull, hS, hbidual]
  have hcomp : IsCompact (cvsSublevel (polyhedralMaxFun v)) := hPeq ▸ hP.isCompact
  have hgauge : Convex.IsGauge (polyhedralMaxFun v) :=
    isGauge_polyhedralMaxFun (isCompact_cvsSublevel_polyhedralMaxFun_iff.mp hcomp)
  exact ⟨k, hk, v, hv_ne, hgauge, hcomp, hPeq⟩

/-! ### 4. Asymmetric Hyperboxes, Hyperbox Gauge, and Gauge Maximum Bounds -/

/-- Asymmetric coordinate hyperbox `∏ᵢ [-rNeg i, rPos i]` in `EuclideanSpace ℝ (Fin m)`. -/
def hyperbox {m : ℕ} (rNeg rPos : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ i, -rNeg i ≤ u i ∧ u i ≤ rPos i}

/-- Definitional expansion of `hyperbox`. -/
theorem hyperbox_def {m : ℕ} (rNeg rPos : Fin m → ℝ) :
    hyperbox rNeg rPos = {u | ∀ i, -rNeg i ≤ u i ∧ u i ≤ rPos i} := by rfl

/-- Membership characterization for `hyperbox`. -/
@[simp, grind =]
theorem mem_hyperbox_iff {m : ℕ} {rNeg rPos : Fin m → ℝ} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ hyperbox rNeg rPos ↔ ∀ i, -rNeg i ≤ u i ∧ u i ≤ rPos i := by exact Iff.rfl

/-- Directional coordinate semi-radius `rᵢ(b)` of `hyperbox rNeg rPos`, equal to `rPos i` for
`0 ≤ b` and `rNeg i` for `b < 0`. -/
noncomputable def hyperboxDirRadius {m : ℕ} (rNeg rPos : Fin m → ℝ) (i : Fin m) (b : ℝ) : ℝ :=
  if 0 ≤ b then rPos i else rNeg i

/-- Definitional expansion of `hyperboxDirRadius`. -/
theorem hyperboxDirRadius_def {m : ℕ} (rNeg rPos : Fin m → ℝ) (i : Fin m) (b : ℝ) :
    hyperboxDirRadius rNeg rPos i b = if 0 ≤ b then rPos i else rNeg i := by rfl

/-- Evaluation of `hyperboxDirRadius` on nonnegative scalars `0 ≤ b`. -/
theorem hyperboxDirRadius_of_nonneg {m : ℕ} (rNeg rPos : Fin m → ℝ) (i : Fin m) {b : ℝ}
    (hb : 0 ≤ b) : hyperboxDirRadius rNeg rPos i b = rPos i := by
  simp [hyperboxDirRadius_def, hb]

/-- Evaluation of `hyperboxDirRadius` on negative scalars `b < 0`. -/
theorem hyperboxDirRadius_of_neg {m : ℕ} (rNeg rPos : Fin m → ℝ) (i : Fin m) {b : ℝ}
    (hb : b < 0) : hyperboxDirRadius rNeg rPos i b = rNeg i := by
  rw [hyperboxDirRadius_def, ite_eq_right_iff.mpr fun h ↦ absurd hb (not_lt.mpr h)]

/-- Asymmetric hyperbox gauge `maxᵢ (|u i| / rᵢ(u i))` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def hyperboxGauge {m : ℕ} (rNeg rPos : Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Finset.univ.fold max 0 (fun i ↦ |u i| / hyperboxDirRadius rNeg rPos i (u i))

/-- Definitional expansion of `hyperboxGauge`. -/
theorem hyperboxGauge_def {m : ℕ} (rNeg rPos : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    hyperboxGauge rNeg rPos u =
      Finset.univ.fold max 0 (fun i ↦ |u i| / hyperboxDirRadius rNeg rPos i (u i)) := by rfl

private lemma finset_fold_max_zero_le_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    s.fold max 0 f ≤ c ↔ 0 ≤ c ∧ ∀ i ∈ s, f i ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha, max_le_iff, ih, Finset.mem_insert, forall_eq_or_imp]
    tauto

private lemma nonneg_finset_fold_max_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max 0 f :=
  ((finset_fold_max_zero_le_iff s f (s.fold max 0 f)).mp le_rfl).1

private lemma le_finset_fold_max_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ) {i : ι}
    (hi : i ∈ s) : f i ≤ s.fold max 0 f :=
  ((finset_fold_max_zero_le_iff s f (s.fold max 0 f)).mp le_rfl).2 i hi

private lemma abs_div_hyperboxDirRadius_eq_max {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i) (i : Fin m) (b : ℝ) :
    |b| / hyperboxDirRadius rNeg rPos i b = max (b / rPos i) (-b / rNeg i) := by
  rcases le_or_gt 0 b with hb | hb
  · rw [hyperboxDirRadius_of_nonneg rNeg rPos i hb, abs_of_nonneg hb]
    exact (max_eq_left ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (hrNeg i).le).trans
      (div_nonneg hb (hrPos i).le))).symm
  · rw [hyperboxDirRadius_of_neg rNeg rPos i hb, abs_of_neg hb]
    exact (max_eq_right ((div_neg_of_neg_of_pos hb (hrPos i)).le.trans
      (div_nonneg (neg_nonneg.mpr hb.le) (hrNeg i).le))).symm

/-- For positive semi-radii `rNeg i > 0` and `rPos i > 0`, `hyperboxGauge rNeg rPos` is a convex
positively homogeneous gauge. -/
theorem isGauge_hyperboxGauge {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i) :
    Convex.IsGauge (hyperboxGauge rNeg rPos) := by
  let g : Fin m → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun i u ↦ |u i| / hyperboxDirRadius rNeg rPos i (u i)
  have hg_max : ∀ i u, g i u = max (u i / rPos i) (-u i / rNeg i) :=
    fun i u ↦ abs_div_hyperboxDirRadius_eq_max hrNeg hrPos i (u i)
  have hg_smul : ∀ i u {t : ℝ}, 0 ≤ t → g i (t • u) = t * g i u := fun i u t ht ↦ by
    rw [hg_max, hg_max, PiLp.smul_apply, smul_eq_mul, mul_max_of_nonneg _ _ ht]
    congr 1 <;> ring
  rw [Convex.isGauge_iff]
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩,
    fun u ↦ nonneg_finset_fold_max_zero Finset.univ (fun i ↦ g i u),
    Convex.isPositivelyHomogeneous_iff.mpr fun u t ht ↦ ?_⟩
  · simp only [smul_eq_mul, hyperboxGauge_def]
    have hnonneg_rhs : 0 ≤ a * hyperboxGauge rNeg rPos x + b * hyperboxGauge rNeg rPos y :=
      add_nonneg (mul_nonneg ha (nonneg_finset_fold_max_zero Finset.univ (fun i ↦ g i x)))
        (mul_nonneg hb (nonneg_finset_fold_max_zero Finset.univ (fun i ↦ g i y)))
    rw [finset_fold_max_zero_le_iff]
    refine ⟨hnonneg_rhs, fun i _ ↦ ?_⟩
    change g i (a • x + b • y) ≤ a * hyperboxGauge rNeg rPos x + b * hyperboxGauge rNeg rPos y
    have hgx : g i x ≤ hyperboxGauge rNeg rPos x :=
      le_finset_fold_max_zero Finset.univ (fun j ↦ g j x) (Finset.mem_univ i)
    have hgy : g i y ≤ hyperboxGauge rNeg rPos y :=
      le_finset_fold_max_zero Finset.univ (fun j ↦ g j y) (Finset.mem_univ i)
    rw [hg_max] at hgx hgy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine max_le ?_ ?_
    · calc
        (a * x i + b * y i) / rPos i = a * (x i / rPos i) + b * (y i / rPos i) := by ring
        _ ≤ a * max (x i / rPos i) (-x i / rNeg i) +
              b * max (y i / rPos i) (-y i / rNeg i) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
        _ ≤ a * hyperboxGauge rNeg rPos x + b * hyperboxGauge rNeg rPos y :=
          add_le_add (mul_le_mul_of_nonneg_left hgx ha) (mul_le_mul_of_nonneg_left hgy hb)
    · calc
        -(a * x i + b * y i) / rNeg i = a * (-x i / rNeg i) + b * (-y i / rNeg i) := by ring
        _ ≤ a * max (x i / rPos i) (-x i / rNeg i) +
              b * max (y i / rPos i) (-y i / rNeg i) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
        _ ≤ a * hyperboxGauge rNeg rPos x + b * hyperboxGauge rNeg rPos y :=
          add_le_add (mul_le_mul_of_nonneg_left hgx ha) (mul_le_mul_of_nonneg_left hgy hb)
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [zero_smul, zero_mul, hyperboxGauge_def]
      refine le_antisymm ?_ (nonneg_finset_fold_max_zero Finset.univ _)
      rw [finset_fold_max_zero_le_iff]
      exact ⟨le_rfl, fun i _ ↦ by simp⟩
    · refine le_antisymm ?_ ?_
      · rw [hyperboxGauge_def, finset_fold_max_zero_le_iff]
        refine ⟨mul_nonneg ht_pos.le (nonneg_finset_fold_max_zero Finset.univ (fun i ↦ g i u)),
          fun i _ ↦ ?_⟩
        change g i (t • u) ≤ t * hyperboxGauge rNeg rPos u
        rw [hg_smul i u ht_pos.le]
        exact mul_le_mul_of_nonneg_left
          (le_finset_fold_max_zero Finset.univ (fun j ↦ g j u) (Finset.mem_univ i)) ht_pos.le
      · rw [← le_inv_mul_iff₀ ht_pos, hyperboxGauge_def, finset_fold_max_zero_le_iff]
        refine ⟨mul_nonneg (inv_nonneg.mpr ht_pos.le)
            (nonneg_finset_fold_max_zero Finset.univ (fun i ↦ g i (t • u))),
          fun i _ ↦ ?_⟩
        change g i u ≤ t⁻¹ * hyperboxGauge rNeg rPos (t • u)
        have hgi : g i (t • u) ≤ hyperboxGauge rNeg rPos (t • u) :=
          le_finset_fold_max_zero Finset.univ (fun j ↦ g j (t • u)) (Finset.mem_univ i)
        have hmul := mul_le_mul_of_nonneg_left hgi (inv_nonneg.mpr ht_pos.le)
        rwa [hg_smul i u ht_pos.le, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul] at hmul

/-- For positive semi-radii `rNeg i > 0` and `rPos i > 0`, the unit sublevel set of
`hyperboxGauge rNeg rPos` equals `hyperbox rNeg rPos`. -/
theorem cvsSublevel_hyperboxGauge_eq {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i) :
    cvsSublevel (hyperboxGauge rNeg rPos) = hyperbox rNeg rPos := by
  ext u
  rw [mem_cvsSublevel_iff, hyperboxGauge_def, finset_fold_max_zero_le_iff]
  simp only [zero_le_one, true_and, Finset.mem_univ, forall_true_left, mem_hyperbox_iff]
  refine forall_congr' fun i ↦ ?_
  rw [abs_div_hyperboxDirRadius_eq_max hrNeg hrPos i (u i), max_le_iff,
    div_le_one (hrPos i), div_le_one (hrNeg i), neg_le, and_comm]

/-- Every coordinate hyperbox `hyperbox rNeg rPos` is convex. -/
theorem convex_hyperbox {m : ℕ} (rNeg rPos : Fin m → ℝ) :
    Convex ℝ (hyperbox rNeg rPos) := by
  intro u hu v hv a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · calc
      -rNeg i = a * (-rNeg i) + b * (-rNeg i) := by linear_combination -rNeg i * hab.symm
      _ ≤ a * u i + b * v i :=
        add_le_add (mul_le_mul_of_nonneg_left (hu i).1 ha) (mul_le_mul_of_nonneg_left (hv i).1 hb)
  · calc
      a * u i + b * v i ≤ a * rPos i + b * rPos i :=
        add_le_add (mul_le_mul_of_nonneg_left (hu i).2 ha) (mul_le_mul_of_nonneg_left (hv i).2 hb)
      _ = rPos i := by linear_combination rPos i * hab

/-- Every coordinate hyperbox `hyperbox rNeg rPos` is compact. -/
theorem isCompact_hyperbox {m : ℕ} (rNeg rPos : Fin m → ℝ) :
    IsCompact (hyperbox rNeg rPos) := by
  have heq : hyperbox rNeg rPos =
      (EuclideanSpace.equiv (Fin m) ℝ).symm ''
        Set.pi Set.univ (fun i ↦ Set.Icc (-rNeg i) (rPos i)) := by
    ext u
    simp only [mem_hyperbox_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_true_left]
    exact ⟨fun hu ↦ ⟨u.ofLp, hu, rfl⟩, fun ⟨x, hx, hxu⟩ ↦ hxu ▸ hx⟩
  rw [heq]
  exact (isCompact_univ_pi fun i ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous

/-- For positive semi-radii `rNeg i > 0` and `rPos i > 0`, `0` lies in the interior of
`hyperbox rNeg rPos`. -/
theorem zero_mem_interior_hyperbox {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ interior (hyperbox rNeg rPos) := by
  rw [← cvsSublevel_hyperboxGauge_eq hrNeg hrPos]
  exact zero_mem_interior_cvsSublevel (isGauge_hyperboxGauge hrNeg hrPos)

/-- For positive semi-radii `rNeg i > 0` and `rPos i > 0`, `hyperbox rNeg rPos` is nonempty. -/
theorem hyperbox_nonempty {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i) :
    (hyperbox rNeg rPos).Nonempty :=
  ⟨0, interior_subset (zero_mem_interior_hyperbox hrNeg hrPos)⟩

/-- Supremum `M = sSup (φ '' hyperbox rNeg rPos)` of a gauge `φ` over `hyperbox rNeg rPos`. -/
noncomputable def hyperboxMaxGauge {m : ℕ} (rNeg rPos : Fin m → ℝ)
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) : ℝ :=
  sSup (φ '' hyperbox rNeg rPos)

/-- Definitional expansion of `hyperboxMaxGauge`. -/
theorem hyperboxMaxGauge_def {m : ℕ} (rNeg rPos : Fin m → ℝ)
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    hyperboxMaxGauge rNeg rPos φ = sSup (φ '' hyperbox rNeg rPos) := by rfl

/-- Under `rNeg i > 0`, `rPos i > 0`, and `Convex.IsGauge φ`, `φ` attains its maximum
`hyperboxMaxGauge rNeg rPos φ` at a point of `hyperbox rNeg rPos`. -/
theorem exists_isMaxOn_hyperbox_eq_hyperboxMaxGauge {m : ℕ} {rNeg rPos : Fin m → ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    (hφ : Convex.IsGauge φ) :
    ∃ u ∈ hyperbox rNeg rPos,
      IsMaxOn φ (hyperbox rNeg rPos) u ∧ φ u = hyperboxMaxGauge rNeg rPos φ := by
  obtain ⟨u, hu_mem, hu_max⟩ :=
    (isCompact_hyperbox rNeg rPos).exists_isMaxOn (hyperbox_nonempty hrNeg hrPos)
      (continuous_of_isGauge hφ).continuousOn
  have hbdd : BddAbove (φ '' hyperbox rNeg rPos) :=
    ⟨φ u, by rintro _ ⟨v, hv, rfl⟩; exact isMaxOn_iff.mp hu_max v hv⟩
  have heq : φ u = hyperboxMaxGauge rNeg rPos φ :=
    le_antisymm (le_csSup hbdd (Set.mem_image_of_mem φ hu_mem))
      (csSup_le ((hyperbox_nonempty hrNeg hrPos).image φ)
        (by rintro _ ⟨v, hv, rfl⟩; exact isMaxOn_iff.mp hu_max v hv))
  exact ⟨u, hu_mem, hu_max, heq⟩

/-- Every `u ∈ hyperbox rNeg rPos` satisfies `0 ≤ φ u ≤ hyperboxMaxGauge rNeg rPos φ`. -/
theorem le_hyperboxMaxGauge_of_mem_hyperbox {m : ℕ} {rNeg rPos : Fin m → ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    (hφ : Convex.IsGauge φ) {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ hyperbox rNeg rPos) :
    0 ≤ φ u ∧ φ u ≤ hyperboxMaxGauge rNeg rPos φ := by
  obtain ⟨u_max, _, hmax, heq⟩ := exists_isMaxOn_hyperbox_eq_hyperboxMaxGauge hrNeg hrPos hφ
  exact ⟨hφ.nonneg u, heq ▸ isMaxOn_iff.mp hmax u hu⟩

/-- When `m ≥ 1` and a compact gauge sublevel set `cvsSublevel φ` is contained in
`hyperbox rNeg rPos`, the maximum gauge value satisfies `1 ≤ hyperboxMaxGauge rNeg rPos φ`. -/
theorem one_le_hyperboxMaxGauge {m : ℕ} [NeZero m] {rNeg rPos : Fin m → ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    (hφ : Convex.IsGauge φ) (hcomp : IsCompact (cvsSublevel φ))
    (hsub : cvsSublevel φ ⊆ hyperbox rNeg rPos) :
    1 ≤ hyperboxMaxGauge rNeg rPos φ := by
  let u₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single 0 1
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by
    simpa [u₀] using congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x 0) h
  have hpos : 0 < φ u₀ :=
    (isCompact_cvsSublevel_iff_forall_ne_zero_pos hφ).mp hcomp u₀ hu₀_ne
  let w : EuclideanSpace ℝ (Fin m) := (φ u₀)⁻¹ • u₀
  have hφw : φ w = 1 := by
    rw [hφ.posHom u₀ (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hw_box : w ∈ hyperbox rNeg rPos := hsub (by rw [mem_cvsSublevel_iff, hφw])
  have hle := (le_hyperboxMaxGauge_of_mem_hyperbox hrNeg hrPos hφ hw_box).2
  rwa [hφw] at hle

/-- Drift-scaling inequalities `a / M ≤ a / φ u ≤ a` for `a ≥ 0` and `u ∈ hyperbox rNeg rPos` with
`1 ≤ φ u`, where `M = hyperboxMaxGauge rNeg rPos φ`. -/
theorem div_hyperboxMaxGauge_le_div_le {m : ℕ} {rNeg rPos : Fin m → ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    (hφ : Convex.IsGauge φ) {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ hyperbox rNeg rPos)
    (h1 : 1 ≤ φ u) {a : ℝ} (ha : 0 ≤ a) :
    a / hyperboxMaxGauge rNeg rPos φ ≤ a / φ u ∧ a / φ u ≤ a := by
  have hφ_pos : 0 < φ u := lt_of_lt_of_le zero_lt_one h1
  have hM : φ u ≤ hyperboxMaxGauge rNeg rPos φ :=
    (le_hyperboxMaxGauge_of_mem_hyperbox hrNeg hrPos hφ hu).2
  exact ⟨div_le_div_of_nonneg_left ha hφ_pos hM,
    (div_le_iff₀ hφ_pos).mpr (le_mul_of_one_le_right ha h1)⟩

end Papers.arxiv_2112_02451
