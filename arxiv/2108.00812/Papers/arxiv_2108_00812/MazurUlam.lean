module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cabello Sánchez, José Navarro
   Garmendia, "Isometries of ultrametric normed spaces", arXiv:2108.00812,
   https://arxiv.org/abs/2108.00812. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_2108_00812.Fractality

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Non-Existence of Mazur–Ulam Type Theorems in Ultrametric Normed Spaces

This module formalizes Section 3.3 (and the headline classification announced in Section 1) of
Cabello Sánchez and Navarro Garmendia (`arXiv:2108.00812v1`) under standard Lean axioms.

In contrast with the classical Mazur–Ulam theorem for real normed spaces, radial gluing of sphere
isometries produces abundant non-linear centred surjective autoisometries on almost every
ultrametric normed space. Using sphere-localized inversion, sphere-localized translations, and
open-ball swaps, we establish the complete classification of ultrametric normed spaces whose
centred surjective autoisometries are linear (equivalently, whose surjective autoisometries are
affine): the zero space, one-dimensional spaces over $\mathbb{Z}/2\mathbb{Z}$ or
$\mathbb{Z}/3\mathbb{Z}$, and two-dimensional spaces over $\mathbb{Z}/2\mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2108_00812.sphereNegEquiv`, `Papers.arxiv_2108_00812.sphereAddRightEquiv`,
  `Papers.arxiv_2108_00812.sphereNegIsometry`, `Papers.arxiv_2108_00812.sphereTransIsometry`:
  sphere-localized inversion $f$ and sphere-localized translation $\widetilde{f}$ glued into global
  centred autoisometries.
* `Papers.arxiv_2108_00812.sphereNegIsometry_not_isLinearMap`,
  `Papers.arxiv_2108_00812.sphereNegIsometry_isLinearMap_iff`,
  `Papers.arxiv_2108_00812.sphereTransIsometry_not_isLinearMap_of_two_ne_zero`,
  `Papers.arxiv_2108_00812.sphereTransIsometry_not_isLinearMap_of_nontriviallyNormed`: sharp
  non-linearity criteria for $f$ and $\widetilde{f}$.
* `Papers.arxiv_2108_00812.F2WeightedSq`,
  `Papers.arxiv_2108_00812.zmodThree_sphereNegIsometry_counterexample`,
  `Papers.arxiv_2108_00812.f2WeightedSq_sphereTransIsometry_counterexample`: finite-field
  boundary counterexamples where $f$ and $\widetilde{f}$ are distinct from the identity yet linear.
* `Papers.arxiv_2108_00812.finite_normedField_norm_eq_one`,
  `Papers.arxiv_2108_00812.finite_normedField_isUltrametricDist`,
  `Papers.arxiv_2108_00812.equivToIsometryEquivFiniteField`,
  `Papers.arxiv_2108_00812.finrank_one_finite_field_trivial_norm`,
  `Papers.arxiv_2108_00812.finrank_one_finite_field_isUltrametricDist`,
  `Papers.arxiv_2108_00812.equivToIsometryEquivFinrankOne`: triviality of valuations on finite
  fields and norms on one-dimensional spaces over finite fields.
* `Papers.arxiv_2108_00812.mazur_ulam_classification`,
  `Papers.arxiv_2108_00812.forall_centered_isometry_isLinearMap_iff`,
  `Papers.arxiv_2108_00812.forall_isometry_isAffine_iff`: complete forward and bidirectional
  classification of ultrametric normed spaces possessing the Mazur–Ulam property.
* `Papers.arxiv_2108_00812.zmodTwo_centered_isometry_isLinearMap`,
  `Papers.arxiv_2108_00812.zmodThree_centered_isometry_isLinearMap`,
  `Papers.arxiv_2108_00812.f2WeightedSq_centered_isometry_isLinearMap`,
  `Papers.arxiv_2108_00812.galoisFieldFour_exists_nonlinear_centered_isometry`,
  `Papers.arxiv_2108_00812.padicThreeSq_exists_nonlinear_centered_isometry`: concrete positive
  and negative witnesses for all branches of the classification.

## Source correspondence

* Section 1, lines 98–99 & Section 3.3, Corollary 3.8 (``, lines 511–609):
  `mazur_ulam_classification`, `forall_centered_isometry_isLinearMap_iff`,
  `forall_isometry_isAffine_iff`, and the concrete finite-field / $3$-adic benchmarks.
* Section 3.3, Example 3.6 (lines 472–493): `sphereNegEquiv`, `sphereAddRightEquiv`,
  `sphereNegIsometry`, `sphereTransIsometry`, and their linearity characterizations.
* Section 3.3, Example 3.7 (lines 496–507): `finite_normedField_norm_eq_one`,
  `finite_normedField_isUltrametricDist`, `equivToIsometryEquivFiniteField`,
  `finrank_one_finite_field_trivial_norm`, `finrank_one_finite_field_isUltrametricDist`,
  `equivToIsometryEquivFinrankOne`.

## Formalization Notes

* In Section 3.3, Example 3.6 (line 492 of `NAIsometries.tex`, `arXiv:2108.00812v1`), the remark
  *"whenever they are distinct from the identity, $f$ and $\widetilde{f}$ are non-linear maps"*
  requires excluding the small finite-field boundary cases appearing in Corollary 3.8:
  1. For sphere-localized negation $f$ at radius $r = 1$ on $X = \mathbb{Z}/3\mathbb{Z}$ with the
     trivial valuation ($x_0 = 0 < 1 = r$), every nonzero vector lies on $S_X(1)$, so $f(x) = -x$
     globally; hence $f \neq \mathrm{id}$ while $f$ is $\mathbb{Z}/3\mathbb{Z}$-linear
     (`zmodThree_sphereNegIsometry_counterexample`; sharp criterion in
     `sphereNegIsometry_isLinearMap_iff`).
  2. For sphere-localized translation $\widetilde{f}$ on $X = (\mathbb{Z}/2\mathbb{Z})^2$ equipped
     with $\|(a, b)\| = \max\{|a|, 2|b|\}$ over trivially valued $\mathbb{Z}/2\mathbb{Z}$, taking
     $x_0 = (1, 0)$ and $r = 2 > 1 = \|x_0\|$ yields the linear shear $\widetilde{f}(a, b) =
     (a + b, b) \neq \mathrm{id}$ (`f2WeightedSq_sphereTransIsometry_counterexample`).
     Non-linearity holds whenever $2 \neq 0$ in $\mathbb{K}$
     (`sphereTransIsometry_not_isLinearMap_of_two_ne_zero`) or $\mathbb{K}$ is nontrivially valued
     (`sphereTransIsometry_not_isLinearMap_of_nontriviallyNormed`).
-/

public section

open Function Set

namespace Papers.arxiv_2108_00812

/-! ### Sphere-localized inversion and sphere-localized translation -/

/-- Antipodal inversion `x ↦ -x` restricted to `Metric.sphere (0 : X) r` as a surjective
autoisometry. -/
def sphereNegEquiv (X : Type*) [NormedAddCommGroup X] (r : ℝ) :
    Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : X) r where
  toFun x := ⟨-(x : X), by simpa only [mem_sphere_zero_iff_norm, norm_neg] using x.2⟩
  invFun x := ⟨-(x : X), by simpa only [mem_sphere_zero_iff_norm, norm_neg] using x.2⟩
  left_inv x := Subtype.ext (neg_neg (x : X))
  right_inv x := Subtype.ext (neg_neg (x : X))
  isometry_toFun := isometry_subtype_iff_norm_sub.mpr fun x y ↦ by
    change ‖-(y : X) - -(x : X)‖ = ‖(y : X) - (x : X)‖; rw [neg_sub_neg, norm_sub_rev]

/-- Underlying vector value of `sphereNegEquiv`. -/
@[simp]
theorem sphereNegEquiv_coe (X : Type*) [NormedAddCommGroup X] (r : ℝ)
    (x : Metric.sphere (0 : X) r) : (sphereNegEquiv X r x : X) = -(x : X) := by rfl

/-- `sphereNegEquiv` is its own inverse. -/
@[simp]
theorem sphereNegEquiv_symm (X : Type*) [NormedAddCommGroup X] (r : ℝ) :
    (sphereNegEquiv X r).symm = sphereNegEquiv X r := by rfl

/-- Right translation `x ↦ x + x₀` restricted to `Metric.sphere (0 : X) r` for `‖x₀‖ < r` in an
ultrametric normed group, forming a surjective sphere autoisometry. -/
def sphereAddRightEquiv {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] (x₀ : X)
    {r : ℝ} (hr : ‖x₀‖ < r) : Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : X) r where
  toFun x := ⟨(x : X) + x₀, by
    have hx : ‖(x : X)‖ = r := mem_sphere_zero_iff_norm.mp x.2
    rw [mem_sphere_zero_iff_norm, norm_add_eq_left_of_norm_lt (hx.symm ▸ hr), hx]⟩
  invFun x := ⟨(x : X) + -x₀, by
    have hx : ‖(x : X)‖ = r := mem_sphere_zero_iff_norm.mp x.2
    have hneg : ‖-x₀‖ < ‖(x : X)‖ := by simpa only [norm_neg, hx] using hr
    rw [mem_sphere_zero_iff_norm, norm_add_eq_left_of_norm_lt hneg, hx]⟩
  left_inv x := Subtype.ext (add_neg_cancel_right (x : X) x₀)
  right_inv x := Subtype.ext (neg_add_cancel_right (x : X) x₀)
  isometry_toFun := isometry_subtype_iff_norm_sub.mpr fun _ _ ↦ by
    simp only [add_sub_add_right_eq_sub]

/-- Underlying vector value of `sphereAddRightEquiv`. -/
@[simp]
theorem sphereAddRightEquiv_coe {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] (x₀ : X)
    {r : ℝ} (hr : ‖x₀‖ < r) (x : Metric.sphere (0 : X) r) :
    (sphereAddRightEquiv x₀ hr x : X) = (x : X) + x₀ := by rfl

/-- The inverse of `sphereAddRightEquiv x₀ hr` is sphere translation by `-x₀`. -/
@[simp]
theorem sphereAddRightEquiv_symm {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] (x₀ : X)
    {r : ℝ} (hr : ‖x₀‖ < r) :
    (sphereAddRightEquiv x₀ hr).symm =
      sphereAddRightEquiv (-x₀) (by simpa only [norm_neg] using hr) := by ext x; rfl

/-- Centred global autoisometry `X ≃ᵢ X` acting as `x ↦ -x` on `Metric.sphere (0 : X) r` and as the
identity outside `Metric.sphere (0 : X) r`, glued via `glueGlobalSphereIsometries` for `r > 0`. -/
noncomputable def sphereNegIsometry (X : Type*) [NormedAddCommGroup X] [IsUltrametricDist X]
    (r : ℝ) : X ≃ᵢ X :=
  let _ := Classical.propDecidable
  if _hr : 0 < r then
    glueGlobalSphereIsometries fun r' _ ↦
      if r' = r then sphereNegEquiv X r' else IsometryEquiv.refl (Metric.sphere (0 : X) r')
  else IsometryEquiv.refl X

/-- `sphereNegIsometry` fixes the origin. -/
@[simp]
theorem sphereNegIsometry_zero (X : Type*) [NormedAddCommGroup X] [IsUltrametricDist X] (r : ℝ) :
    sphereNegIsometry X r 0 = 0 := by
  dsimp only [sphereNegIsometry]; split_ifs
  · exact glueGlobalSphereIsometries_zero _
  · rfl

/-- On `Metric.sphere (0 : X) r`, `sphereNegIsometry X r` negates vectors (`x ↦ -x`). -/
theorem sphereNegIsometry_of_mem_sphere {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ} {x : X} (hx : x ∈ Metric.sphere (0 : X) r) : sphereNegIsometry X r x = -x := by
  have hnorm : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hx
  dsimp only [sphereNegIsometry]; split_ifs with hr
  · rw [glueGlobalSphereIsometries_of_mem_sphere _ hr hx, ite_eq_left rfl, sphereNegEquiv_coe]
  · have hx0 : x = 0 :=
      norm_eq_zero.mp (le_antisymm (hnorm.trans_le (not_lt.mp hr)) (norm_nonneg x))
    subst hx0; exact neg_zero.symm

/-- Outside `Metric.sphere (0 : X) r`, `sphereNegIsometry X r` acts as the identity. -/
theorem sphereNegIsometry_of_notMem_sphere {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ} {x : X} (hx : x ∉ Metric.sphere (0 : X) r) : sphereNegIsometry X r x = x := by
  by_cases hx0 : x = 0
  · subst hx0; exact sphereNegIsometry_zero X r
  · dsimp only [sphereNegIsometry]; split_ifs with hr
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hxs : x ∈ Metric.sphere (0 : X) ‖x‖ := mem_sphere_zero_iff_norm.mpr rfl
      have hne : ‖x‖ ≠ r := fun heq ↦ hx (mem_sphere_zero_iff_norm.mpr heq)
      rw [glueGlobalSphereIsometries_of_mem_sphere _ hpos hxs, ite_eq_right hne]; rfl
    · rfl

/-- Piecewise `ite` formula for `sphereNegIsometry`. -/
theorem sphereNegIsometry_apply {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] (r : ℝ)
    (x : X) [Decidable (x ∈ Metric.sphere (0 : X) r)] :
    sphereNegIsometry X r x = if x ∈ Metric.sphere (0 : X) r then -x else x := by
  split_ifs with hx
  · exact sphereNegIsometry_of_mem_sphere hx
  · exact sphereNegIsometry_of_notMem_sphere hx

/-- `sphereNegIsometry` preserves norms. -/
@[simp]
theorem norm_sphereNegIsometry {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] (r : ℝ)
    (x : X) : ‖sphereNegIsometry X r x‖ = ‖x‖ := by
  classical rw [sphereNegIsometry_apply]; split_ifs <;> simp

/-- Centred global autoisometry `X ≃ᵢ X` acting as `x ↦ x + x₀` on `Metric.sphere (0 : X) r`
(`‖x₀‖ < r`) and as the identity outside `Metric.sphere (0 : X) r`. -/
noncomputable def sphereTransIsometry {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    (x₀ : X) {r : ℝ} (hr : ‖x₀‖ < r) : X ≃ᵢ X :=
  let _ := Classical.propDecidable
  glueGlobalSphereIsometries fun r' _ ↦
    if h : r' = r then sphereAddRightEquiv x₀ (h ▸ hr)
    else IsometryEquiv.refl (Metric.sphere (0 : X) r')

/-- `sphereTransIsometry` fixes the origin. -/
@[simp]
theorem sphereTransIsometry_zero {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] (x₀ : X)
    {r : ℝ} (hr : ‖x₀‖ < r) : sphereTransIsometry x₀ hr 0 = 0 :=
  glueGlobalSphereIsometries_zero _

/-- On `Metric.sphere (0 : X) r`, `sphereTransIsometry x₀ hr` translates by `x₀`. -/
theorem sphereTransIsometry_of_mem_sphere {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    (x₀ : X) {r : ℝ} (hr : ‖x₀‖ < r) {x : X} (hx : x ∈ Metric.sphere (0 : X) r) :
    sphereTransIsometry x₀ hr x = x + x₀ := by
  have hr_pos : 0 < r := (norm_nonneg x₀).trans_lt hr
  dsimp only [sphereTransIsometry]
  rw [glueGlobalSphereIsometries_of_mem_sphere _ hr_pos hx, dite_eq_left rfl,
    sphereAddRightEquiv_coe]

/-- Outside `Metric.sphere (0 : X) r`, `sphereTransIsometry x₀ hr` acts as the identity. -/
theorem sphereTransIsometry_of_notMem_sphere {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] (x₀ : X) {r : ℝ} (hr : ‖x₀‖ < r) {x : X}
    (hx : x ∉ Metric.sphere (0 : X) r) : sphereTransIsometry x₀ hr x = x := by
  by_cases hx0 : x = 0
  · subst hx0; exact sphereTransIsometry_zero x₀ hr
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hxs : x ∈ Metric.sphere (0 : X) ‖x‖ := mem_sphere_zero_iff_norm.mpr rfl
    have hne : ‖x‖ ≠ r := fun heq ↦ hx (mem_sphere_zero_iff_norm.mpr heq)
    dsimp only [sphereTransIsometry]
    rw [glueGlobalSphereIsometries_of_mem_sphere _ hpos hxs, dite_eq_right hne]; rfl

/-- Piecewise `ite` formula for `sphereTransIsometry`. -/
theorem sphereTransIsometry_apply {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] (x₀ : X)
    {r : ℝ} (hr : ‖x₀‖ < r) (x : X) [Decidable (x ∈ Metric.sphere (0 : X) r)] :
    sphereTransIsometry x₀ hr x = if x ∈ Metric.sphere (0 : X) r then x + x₀ else x := by
  split_ifs with hx
  · exact sphereTransIsometry_of_mem_sphere x₀ hr hx
  · exact sphereTransIsometry_of_notMem_sphere x₀ hr hx

/-- `sphereTransIsometry` preserves norms. -/
@[simp]
theorem norm_sphereTransIsometry {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] (x₀ : X)
    {r : ℝ} (hr : ‖x₀‖ < r) (x : X) : ‖sphereTransIsometry x₀ hr x‖ = ‖x‖ :=
  norm_glueGlobalSphereIsometries _ x

/-! ### Sharp linearity analysis for sphere-localized autoisometries -/

/-- Whenever `sphereNegIsometry X r` is distinct from the identity and `X` contains at least one
nonzero vector outside `Metric.sphere (0 : X) r`, `sphereNegIsometry X r` is not `K`-linear. -/
theorem sphereNegIsometry_not_isLinearMap {K X : Type*} [NormedField K] [NormedAddCommGroup X]
    [IsUltrametricDist X] [NormedSpace K X] {r : ℝ}
    (hne : sphereNegIsometry X r ≠ IsometryEquiv.refl X)
    (hy : ∃ y : X, y ≠ 0 ∧ y ∉ Metric.sphere (0 : X) r) :
    ¬ IsLinearMap K (⇑(sphereNegIsometry X r)) := by
  intro hlin
  have hex : ∃ x : X, sphereNegIsometry X r x ≠ x := by
    by_contra h; push Not at h; exact hne (IsometryEquiv.ext h)
  obtain ⟨x, hfx⟩ := hex
  have hxs : x ∈ Metric.sphere (0 : X) r := by
    by_contra hnot; exact hfx (sphereNegIsometry_of_notMem_sphere hnot)
  have hnegx : -x ≠ x := by rwa [sphereNegIsometry_of_mem_sphere hxs] at hfx
  have hxr : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hxs
  obtain ⟨y, hy0, hys⟩ := hy
  have hyr : ‖y‖ ≠ r := fun heq ↦ hys (mem_sphere_zero_iff_norm.mpr heq)
  rcases lt_or_gt_of_ne hyr with hlt | hgt
  · have hxy_s : x + y ∈ Metric.sphere (0 : X) r := by
      rw [mem_sphere_zero_iff_norm, norm_add_eq_left_of_norm_lt (hxr.symm ▸ hlt), hxr]
    have hadd := hlin.map_add x y
    rw [sphereNegIsometry_of_mem_sphere hxy_s, sphereNegIsometry_of_mem_sphere hxs,
      sphereNegIsometry_of_notMem_sphere hys, neg_add] at hadd
    have h2y : (2 : K) • y = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (add_left_cancel hadd).symm
    have h2 : (2 : K) = 0 := (smul_eq_zero.mp h2y).resolve_right hy0
    have h2x : x + x = 0 := by rw [← two_smul K x, h2, zero_smul]
    exact hnegx (neg_eq_iff_add_eq_zero.mpr h2x)
  · have hyx_not : y + x ∉ Metric.sphere (0 : X) r := by
      rw [mem_sphere_zero_iff_norm, norm_add_eq_left_of_norm_lt (hxr.symm ▸ hgt)]; exact hgt.ne'
    have hadd := hlin.map_add y x
    rw [sphereNegIsometry_of_notMem_sphere hyx_not, sphereNegIsometry_of_notMem_sphere hys,
      sphereNegIsometry_of_mem_sphere hxs] at hadd
    exact hnegx (add_left_cancel hadd).symm

/-- Exact linearity characterization for `sphereNegIsometry X r`: it is `K`-linear if and only if
either it equals the identity or every nonzero element of `X` lies on `Metric.sphere (0 : X) r`. -/
theorem sphereNegIsometry_isLinearMap_iff {K X : Type*} [NormedField K] [NormedAddCommGroup X]
    [IsUltrametricDist X] [NormedSpace K X] (r : ℝ) :
    IsLinearMap K (⇑(sphereNegIsometry X r)) ↔
      sphereNegIsometry X r = IsometryEquiv.refl X ∨
        ∀ y : X, y ≠ 0 → y ∈ Metric.sphere (0 : X) r := by
  constructor
  · intro hlin; by_contra h; push Not at h
    exact sphereNegIsometry_not_isLinearMap h.1 h.2 hlin
  · rintro (heq | hall)
    · rw [heq]; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · have hfun : (⇑(sphereNegIsometry X r) : X → X) = Neg.neg := funext fun x ↦ by
        by_cases hx0 : x = 0
        · subst hx0; simp
        · exact sphereNegIsometry_of_mem_sphere (hall x hx0)
      rw [hfun]; exact IsLinearMap.isLinearMap_neg

/-- Over any normed field `K` with `(2 : K) ≠ 0`, `sphereTransIsometry x₀ hr` is non-linear whenever
`x₀ ≠ 0` and `Metric.sphere (0 : X) r` is nonempty. -/
theorem sphereTransIsometry_not_isLinearMap_of_two_ne_zero {K X : Type*} [NormedField K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] {x₀ : X} {r : ℝ}
    (h2 : (2 : K) ≠ 0) (hx₀ : x₀ ≠ 0) (hs : (Metric.sphere (0 : X) r).Nonempty)
    (hr : ‖x₀‖ < r) :
    ¬ IsLinearMap K (⇑(sphereTransIsometry x₀ hr)) := by
  intro hlin
  obtain ⟨x₁, hx₁⟩ := hs
  have hadd := hlin.map_add x₁ x₁
  rw [sphereTransIsometry_of_mem_sphere x₀ hr hx₁] at hadd
  by_cases h2x₁ : x₁ + x₁ ∈ Metric.sphere (0 : X) r
  · rw [sphereTransIsometry_of_mem_sphere x₀ hr h2x₁] at hadd
    have hsub := congr_arg (· - (x₁ + x₁ + x₀)) hadd
    have hsimp : ((x₁ + x₀) + (x₁ + x₀)) - (x₁ + x₁ + x₀) = x₀ := by abel
    rw [sub_self, hsimp] at hsub; exact hx₀ hsub.symm
  · rw [sphereTransIsometry_of_notMem_sphere x₀ hr h2x₁] at hadd
    have hsub := congr_arg (· - (x₁ + x₁)) hadd
    have hsimp : ((x₁ + x₀) + (x₁ + x₀)) - (x₁ + x₁) = x₀ + x₀ := by abel
    rw [sub_self, hsimp, ← two_smul K x₀] at hsub
    exact hx₀ ((smul_eq_zero.mp hsub.symm).resolve_left h2)

/-- Over any nontrivially normed field `K` (including characteristic `2`), `sphereTransIsometry`
is non-linear whenever `x₀ ≠ 0` and `Metric.sphere (0 : X) r` is nonempty. -/
theorem sphereTransIsometry_not_isLinearMap_of_nontriviallyNormed {K X : Type*}
    [NontriviallyNormedField K] [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    {x₀ : X} {r : ℝ} (hx₀ : x₀ ≠ 0) (hs : (Metric.sphere (0 : X) r).Nonempty)
    (hr : ‖x₀‖ < r) :
    ¬ IsLinearMap K (⇑(sphereTransIsometry x₀ hr)) := by
  intro hlin
  obtain ⟨x₁, hx₁⟩ := hs
  have hr_pos : 0 < r := (norm_nonneg x₀).trans_lt hr
  have hx₁_norm : ‖x₁‖ = r := mem_sphere_zero_iff_norm.mp hx₁
  obtain ⟨β, hβ⟩ := NontriviallyNormedField.non_trivial (α := K)
  have hβ0 : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ; linarith
  have hβx₁_not : β • x₁ ∉ Metric.sphere (0 : X) r := by
    rw [mem_sphere_zero_iff_norm, norm_smul, hx₁_norm]
    exact (lt_mul_of_one_lt_left hr_pos hβ).ne'
  have hsmul := hlin.map_smul β x₁
  rw [sphereTransIsometry_of_notMem_sphere x₀ hr hβx₁_not,
    sphereTransIsometry_of_mem_sphere x₀ hr hx₁, smul_add] at hsmul
  have hsub := congr_arg (· - β • x₁) hsmul
  have hsimp : (β • x₁ + β • x₀) - β • x₁ = β • x₀ := by abel
  rw [sub_self, hsimp] at hsub
  exact hx₀ ((smul_eq_zero.mp hsub.symm).resolve_left hβ0)

/-! ### Finite fields and one-dimensional spaces over finite fields -/

/-- Any nontrivial ultrametric normed space over a normed field `K` forces `K` itself to carry an
ultrametric distance. -/
theorem isUltrametricDist_of_nontrivial_normedSpace (K X : Type*) [NormedField K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] [Nontrivial X] :
    IsUltrametricDist K := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b ↦ ?_
  have hle : ‖a + b‖ * ‖v‖ ≤ max ‖a‖ ‖b‖ * ‖v‖ := by
    rw [← norm_smul, add_smul, max_mul_of_nonneg _ _ hv_pos.le, ← norm_smul, ← norm_smul]
    exact IsUltrametricDist.norm_add_le_max (a • v) (b • v)
  exact le_of_mul_le_mul_right hle hv_pos

/-- On any normed additive commutative group whose nonzero vectors all share a single norm `a`, the
metric is automatically ultrametric. -/
theorem isUltrametricDist_of_const_norm {X : Type*} [NormedAddCommGroup X] {a : ℝ}
    (hconst : ∀ x : X, x ≠ 0 → ‖x‖ = a) : IsUltrametricDist X := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y ↦ ?_
  by_cases hxy : x + y = 0
  · rw [hxy, norm_zero]; exact le_max_of_le_left (norm_nonneg x)
  · rw [hconst _ hxy]
    by_cases hx : x = 0
    · exact le_max_of_le_right (hconst y fun hy0 ↦ hxy (by simp [hx, hy0])).ge
    · exact le_max_of_le_left (hconst x hx).ge

/-- On any normed additive commutative group whose nonzero vectors all share a single norm `a`,
every bijection `e : X ≃ X` upgrades to a surjective isometry `X ≃ᵢ X`. -/
def equivToIsometryEquivOfConstNorm {X : Type*} [NormedAddCommGroup X] {a : ℝ}
    (hconst : ∀ x : X, x ≠ 0 → ‖x‖ = a) (e : X ≃ X) : X ≃ᵢ X where
  toEquiv := e
  isometry_toFun := isometry_iff_norm_sub.mpr fun x y ↦ by
    change ‖e y - e x‖ = ‖y - x‖
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [hconst _ (sub_ne_zero.mpr (e.injective.ne (Ne.symm hxy))),
        hconst _ (sub_ne_zero.mpr (Ne.symm hxy))]

@[simp]
theorem equivToIsometryEquivOfConstNorm_apply {X : Type*} [NormedAddCommGroup X] {a : ℝ}
    (hconst : ∀ x : X, x ≠ 0 → ‖x‖ = a) (e : X ≃ X) (x : X) :
    equivToIsometryEquivOfConstNorm hconst e x = e x := by
  rfl

@[simp]
theorem equivToIsometryEquivOfConstNorm_symm {X : Type*} [NormedAddCommGroup X] {a : ℝ}
    (hconst : ∀ x : X, x ≠ 0 → ‖x‖ = a) (e : X ≃ X) :
    (equivToIsometryEquivOfConstNorm hconst e).symm =
      equivToIsometryEquivOfConstNorm hconst e.symm := by
  rfl

/-- Every nonzero element of a finite normed field has norm `1`. -/
theorem finite_normedField_norm_eq_one {K : Type*} [NormedField K] [Finite K] {a : K}
    (ha : a ≠ 0) : ‖a‖ = 1 := by
  have : DiscreteTopology K := Finite.instDiscreteTopology
  exact NormedDivisionRing.norm_eq_one_iff_ne_zero_of_discrete.mpr ha

/-- Uniqueness of the norm on a finite field: any `NormedField` structure on a finite field `K`
agrees pointwise with `trivialUltrametricNormedField K`. -/
theorem finite_normedField_norm_eq_trivial {K : Type*} [NormedField K] [Finite K] (a : K) :
    ‖a‖ = @Norm.norm K (trivialUltrametricNormedField K).toNorm a := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [finite_normedField_norm_eq_one ha, trivialUltrametricNormedField_norm_of_ne_zero ha]

/-- Every finite normed field automatically carries an ultrametric distance. -/
theorem finite_normedField_isUltrametricDist (K : Type*) [NormedField K] [Finite K] :
    IsUltrametricDist K :=
  isUltrametricDist_of_const_norm fun _ ↦ finite_normedField_norm_eq_one

/-- Every bijection `e : K ≃ K` of a finite normed field is a surjective autoisometry `K ≃ᵢ K`. -/
def equivToIsometryEquivFiniteField {K : Type*} [NormedField K] [Finite K] (e : K ≃ K) :
    K ≃ᵢ K :=
  equivToIsometryEquivOfConstNorm (fun _ ↦ finite_normedField_norm_eq_one) e

@[simp]
theorem equivToIsometryEquivFiniteField_apply {K : Type*} [NormedField K] [Finite K] (e : K ≃ K)
    (x : K) :
    equivToIsometryEquivFiniteField e x = e x := by
  rfl

/-- Any norm on a one-dimensional space `X` over a finite normed field `K` is trivial: there exists
`a > 0` such that `‖x‖ = a` for all nonzero `x : X`. -/
theorem finrank_one_finite_field_trivial_norm {K X : Type*} [NormedField K] [Finite K]
    [NormedAddCommGroup X] [NormedSpace K X] (hdim : Module.finrank K X = 1) :
    ∃ a > 0, ∀ x : X, x ≠ 0 → ‖x‖ = a := by
  obtain ⟨v, hv0, hspan⟩ := finrank_eq_one_iff'.mp hdim
  refine ⟨‖v‖, norm_pos_iff.mpr hv0, fun x hx ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hspan x
  have hc : c ≠ 0 := fun hc0 ↦ hx (by simp [hc0])
  rw [norm_smul, finite_normedField_norm_eq_one hc, one_mul]

/-- Any normed space of dimension `1` over a finite normed field automatically satisfies the
ultrametric triangle inequality. -/
theorem finrank_one_finite_field_isUltrametricDist {K X : Type*} [NormedField K] [Finite K]
    [NormedAddCommGroup X] [NormedSpace K X] (hdim : Module.finrank K X = 1) :
    IsUltrametricDist X := by
  obtain ⟨_, _, hconst⟩ := finrank_one_finite_field_trivial_norm hdim
  exact isUltrametricDist_of_const_norm hconst

/-- Every bijection `e : X ≃ X` of a one-dimensional normed space over a finite normed field is a
surjective autoisometry `X ≃ᵢ X`. -/
def equivToIsometryEquivFinrankOne {K X : Type*} [NormedField K] [Finite K]
    [NormedAddCommGroup X] [NormedSpace K X] (hdim : Module.finrank K X = 1) (e : X ≃ X) :
    X ≃ᵢ X where
  toEquiv := e
  isometry_toFun := by
    obtain ⟨_, _, hconst⟩ := finrank_one_finite_field_trivial_norm hdim
    exact (equivToIsometryEquivOfConstNorm hconst e).isometry

@[simp]
theorem equivToIsometryEquivFinrankOne_apply {K X : Type*} [NormedField K] [Finite K]
    [NormedAddCommGroup X] [NormedSpace K X] (hdim : Module.finrank K X = 1) (e : X ≃ X)
    (x : X) :
    equivToIsometryEquivFinrankOne hdim e x = e x := by
  rfl

/-! ### Weighted two-dimensional space over $\mathbb{Z}/2\mathbb{Z}$ -/

/-- The two-dimensional vector space `(ZMod 2) × (ZMod 2)` equipped with the non-constant
ultrametric norm `‖(a, b)‖ = max ‖a‖ (2 * ‖b‖)` over `ZMod 2` with the trivial valuation. -/
@[ext]
structure F2WeightedSq where
  /-- First coordinate in `ZMod 2`. -/
  fst : ZMod 2
  /-- Second coordinate in `ZMod 2`. -/
  snd : ZMod 2
  deriving DecidableEq

/-- Explicit real norm `max (if x.fst = 0 then 0 else 1) (2 * if x.snd = 0 then 0 else 1)` on
`F2WeightedSq`. -/
def f2WeightedSqNorm (x : F2WeightedSq) : ℝ :=
  max (if x.fst = 0 then (0 : ℝ) else 1) (2 * if x.snd = 0 then (0 : ℝ) else 1)

private theorem f2WeightedSqNorm_nonneg (x : F2WeightedSq) : 0 ≤ f2WeightedSqNorm x := by
  dsimp only [f2WeightedSqNorm]; split_ifs <;> norm_num

private theorem f2WeightedSqNorm_add_le_max (x y : F2WeightedSq) :
    f2WeightedSqNorm ⟨x.fst + y.fst, x.snd + y.snd⟩ ≤
      max (f2WeightedSqNorm x) (f2WeightedSqNorm y) := by
  have hcoord : ∀ a b : ZMod 2,
      (if a + b = 0 then (0 : ℝ) else 1) ≤
        max (if a = 0 then (0 : ℝ) else 1) (if b = 0 then (0 : ℝ) else 1) := fun a b ↦ by
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
    split_ifs <;> norm_num
  have h2 : 2 * (if x.snd + y.snd = 0 then (0 : ℝ) else 1) ≤
      max (2 * if x.snd = 0 then (0 : ℝ) else 1) (2 * if y.snd = 0 then (0 : ℝ) else 1) := by
    rw [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hcoord x.snd y.snd) (by norm_num)
  exact (max_le_max (hcoord x.fst y.fst) h2).trans_eq (max_max_max_comm _ _ _ _)

/-- `NormedAddCommGroup` structure on `F2WeightedSq` with norm `max ‖a‖ (2 * ‖b‖)`. -/
instance instNormedAddCommGroupF2WeightedSq : NormedAddCommGroup F2WeightedSq where
  zero := ⟨0, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext <;> rfl
  nsmul_succ _ _ := by ext <;> exact AddMonoid.nsmul_succ _ _
  zsmul_zero' _ := by ext <;> rfl
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  norm := f2WeightedSqNorm
  dist x y := f2WeightedSqNorm ⟨x.fst - y.fst, x.snd - y.snd⟩
  dist_self x := by simp [f2WeightedSqNorm]
  dist_comm x y := by
    have hneg : ∀ a b : ZMod 2, (a - b = 0) ↔ (b - a = 0) := fun a b ↦ by
      rw [sub_eq_zero, sub_eq_zero, eq_comm]
    simp only [f2WeightedSqNorm, hneg x.fst y.fst, hneg x.snd y.snd]
  dist_triangle x y z := by
    have hfst : x.fst - z.fst = (x.fst - y.fst) + (y.fst - z.fst) := (sub_add_sub_cancel _ _ _).symm
    have hsnd : x.snd - z.snd = (x.snd - y.snd) + (y.snd - z.snd) := (sub_add_sub_cancel _ _ _).symm
    change f2WeightedSqNorm ⟨x.fst - z.fst, x.snd - z.snd⟩ ≤ _
    rw [hfst, hsnd]
    exact (f2WeightedSqNorm_add_le_max ⟨x.fst - y.fst, x.snd - y.snd⟩
      ⟨y.fst - z.fst, y.snd - z.snd⟩).trans
      (max_le_add_of_nonneg (f2WeightedSqNorm_nonneg _) (f2WeightedSqNorm_nonneg _))
  eq_of_dist_eq_zero {x y} h := by
    dsimp only [f2WeightedSqNorm] at h
    have h1 : (if x.fst - y.fst = 0 then (0 : ℝ) else 1) ≤ 0 := (le_max_left _ _).trans_eq h
    have h2 : 2 * (if x.snd - y.snd = 0 then (0 : ℝ) else 1) ≤ 0 := (le_max_right _ _).trans_eq h
    ext <;> by_contra hne
    · rw [ite_eq_right (sub_ne_zero.mpr hne)] at h1; norm_num at h1
    · rw [ite_eq_right (sub_ne_zero.mpr hne)] at h2; norm_num at h2
  dist_eq x y := by
    change f2WeightedSqNorm ⟨x.fst - y.fst, x.snd - y.snd⟩ =
      f2WeightedSqNorm ⟨-x.fst + y.fst, -x.snd + y.snd⟩
    have h0 : ∀ a b : ZMod 2, (a - b = 0) ↔ (-a + b = 0) := fun a b ↦ by
      rw [sub_eq_zero, neg_add_eq_zero]
    simp only [f2WeightedSqNorm, h0]

/-- Ultrametric distance instance on `F2WeightedSq`. -/
instance instIsUltrametricDistF2WeightedSq : IsUltrametricDist F2WeightedSq :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm f2WeightedSqNorm_add_le_max

@[simp]
theorem f2WeightedSq_zero_fst : (0 : F2WeightedSq).fst = 0 := by rfl

@[simp]
theorem f2WeightedSq_zero_snd : (0 : F2WeightedSq).snd = 0 := by rfl

@[simp]
theorem f2WeightedSq_add_fst (x y : F2WeightedSq) : (x + y).fst = x.fst + y.fst := by rfl

@[simp]
theorem f2WeightedSq_add_snd (x y : F2WeightedSq) : (x + y).snd = x.snd + y.snd := by rfl

/-- Explicit formula `‖x‖ = max (if x.fst = 0 then 0 else 1) (2 * if x.snd = 0 then 0 else 1)` on
`F2WeightedSq`. -/
theorem f2WeightedSq_norm_def (x : F2WeightedSq) :
    ‖x‖ = max (if x.fst = 0 then (0 : ℝ) else 1) (2 * if x.snd = 0 then (0 : ℝ) else 1) := by
  rfl

/-- First standard basis vector `(1, 0)` of `F2WeightedSq`, having norm `1 < 2`. -/
def f2WeightedSqE1 : F2WeightedSq := ⟨1, 0⟩

/-- Second standard basis vector `(0, 1)` of `F2WeightedSq`, having norm `2`. -/
def f2WeightedSqE2 : F2WeightedSq := ⟨0, 1⟩

/-- `f2WeightedSqE1` has norm `1`, strictly smaller than `2`. -/
theorem f2WeightedSq_norm_e1_lt_two : ‖f2WeightedSqE1‖ < 2 := by
  rw [f2WeightedSq_norm_def]
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  simp [f2WeightedSqE1, h1]

/-! ### Complete Mazur–Ulam classification of ultrametric normed spaces -/

private theorem exists_mem_notMem_of_card_lt {α : Type*} {s t : Finset α}
    (hlt : s.card < t.card) : ∃ x ∈ t, x ∉ s := by
  classical
  by_contra h; push Not at h
  exact (Finset.card_le_card h).not_gt hlt

private theorem not_five_embedding_of_perm_linear {K X : Type*} [Field K] [AddCommGroup X]
    [Module K X] [Nontrivial X] (hPerm : ∀ e : Equiv.Perm X, e 0 = 0 → IsLinearMap K (⇑e))
    (ι : Fin 5 ↪ X) : False := by
  classical
  obtain ⟨x₁, hx₁⟩ := exists_ne (0 : X)
  let U : Finset X := Finset.univ.map ι
  have hU : U.card = 5 := by simp [U]
  let S₁ : Finset X := {0, x₁, -x₁}
  have hS₁ : S₁.card < U.card := by
    have hle : S₁.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    omega
  obtain ⟨x₂, _, hx₂S⟩ := exists_mem_notMem_of_card_lt hS₁
  simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hx₂S; push Not at hx₂S
  obtain ⟨hx₂0, _, hx₂neg⟩ := hx₂S
  let x₃ : X := x₁ + x₂
  have hx₃0 : x₃ ≠ 0 := fun h0 ↦ hx₂neg (eq_neg_of_add_eq_zero_right h0)
  have hx₃1 : x₃ ≠ x₁ := fun h1 ↦ hx₂0 (add_left_cancel (h1.trans (add_zero x₁).symm))
  have hx₃2 : x₃ ≠ x₂ := fun h2 ↦ hx₁ (add_right_cancel (h2.trans (zero_add x₂).symm))
  let S₂ : Finset X := {0, x₁, x₂, x₃}
  have hS₂ : S₂.card < U.card := by
    have hle : S₂.card ≤ 4 :=
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
          (Finset.card_insert_le _ _).trans (by simp)
    omega
  obtain ⟨x₄, _, hx₄S⟩ := exists_mem_notMem_of_card_lt hS₂
  simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hx₄S; push Not at hx₄S
  obtain ⟨hx₄0, hx₄1, hx₄2, hx₄3⟩ := hx₄S
  let e : Equiv.Perm X := Equiv.swap x₃ x₄
  have he0 : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne hx₃0.symm hx₄0.symm
  have hadd := (hPerm e he0).map_add x₁ x₂
  change e x₃ = e x₁ + e x₂ at hadd
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx₃1.symm hx₄1.symm,
    Equiv.swap_apply_of_ne_of_ne hx₃2.symm hx₄2.symm] at hadd
  exact hx₄3 hadd

private theorem perm_linear_classification {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    [Nontrivial X] (hPerm : ∀ e : Equiv.Perm X, e 0 = 0 → IsLinearMap K (⇑e)) :
    (Nonempty (K ≃+* ZMod 2) ∧ FiniteDimensional K X ∧ Module.finrank K X = 1) ∨
      (Nonempty (K ≃+* ZMod 3) ∧ FiniteDimensional K X ∧ Module.finrank K X = 1) ∨
      (Nonempty (K ≃+* ZMod 2) ∧ FiniteDimensional K X ∧ Module.finrank K X = 2) := by
  classical
  have hfinX : Finite X := by
    by_contra hinf
    have : Infinite X := not_finite_iff_infinite.mp hinf
    exact not_five_embedding_of_perm_linear hPerm
      (Fin.valEmbedding.trans (Infinite.natEmbedding X))
  let _ : Fintype X := Fintype.ofFinite X
  have hcardX_le : Fintype.card X ≤ 4 := by
    by_contra hlt; push Not at hlt
    exact not_five_embedding_of_perm_linear hPerm
      ((Fin.castLEEmb hlt).trans (Fintype.equivFin X).symm.toEmbedding)
  have hcardX_ge : 2 ≤ Fintype.card X := Fintype.one_lt_card
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hfinK : Finite K := Finite.of_injective _ (smul_left_injective K hv)
  let _ : Fintype K := Fintype.ofFinite K
  have hfd : FiniteDimensional K X := ⟨⟨Finset.univ, by simp⟩⟩
  have hpow : Fintype.card X = Fintype.card K ^ Module.finrank K X := Module.card_eq_pow_finrank
  have hcardK_ge : 2 ≤ Fintype.card K := Fintype.one_lt_card
  set q := Fintype.card K with hq_def
  set d := Module.finrank K X
  have hd_ne0 : d ≠ 0 := fun hd0 ↦ by rw [hd0, pow_zero] at hpow; omega
  have hd_le2 : d ≤ 2 := by
    by_contra hd3; push Not at hd3
    have h8 : 8 ≤ q ^ d := (Nat.pow_le_pow_right (by norm_num) hd3).trans
      (Nat.pow_le_pow_left hcardK_ge d)
    omega
  rcases (by omega : d = 1 ∨ d = 2) with hd1 | hd2
  · rw [hd1, pow_one] at hpow
    rcases (by omega : q = 2 ∨ q = 3 ∨ q = 4) with hq2 | hq3 | hq4
    · exact Or.inl ⟨⟨(ZMod.ringEquivOfPrime K Nat.prime_two hq2).symm⟩, hfd, hd1⟩
    · exact Or.inr (Or.inl ⟨⟨(ZMod.ringEquivOfPrime K Nat.prime_three hq3).symm⟩, hfd, hd1⟩)
    · exfalso
      have hT₁ : ({0, 1} : Finset K).card < (Finset.univ : Finset K).card := by
        have hle : ({0, 1} : Finset K).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        simp only [Finset.card_univ, ← hq_def]; omega
      obtain ⟨c, _, hcT⟩ := exists_mem_notMem_of_card_lt hT₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcT; push Not at hcT
      obtain ⟨hc0, hc1⟩ := hcT
      have hT₂ : ({0, 1, c} : Finset K).card < (Finset.univ : Finset K).card := by
        have hle : ({0, 1, c} : Finset K).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
        simp only [Finset.card_univ, ← hq_def]; omega
      obtain ⟨b, _, hbT⟩ := exists_mem_notMem_of_card_lt hT₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbT; push Not at hbT
      obtain ⟨hb0, hb1, hbc⟩ := hbT
      have hinj := smul_left_injective K hv
      let σ : Equiv.Perm X := Equiv.swap (c • v) (b • v)
      have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne
        (by simpa using (hinj.ne hc0).symm) (by simpa using (hinj.ne hb0).symm)
      have hsmul := (hPerm σ hσ0).map_smul c v
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
        (by simpa using (hinj.ne hc1).symm) (by simpa using (hinj.ne hb1).symm)] at hsmul
      exact hinj.ne hbc hsmul
  · rw [hd2] at hpow
    have hq2 : q = 2 := by
      by_contra hq_ne
      have h9 : 9 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega : 3 ≤ q) 2
      omega
    exact Or.inr (Or.inr ⟨⟨(ZMod.ringEquivOfPrime K Nat.prime_two hq2).symm⟩, hfd, hd2⟩)

private noncomputable def extendTwoValSubmodulePerm {K X : Type*} [Field K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [Module K X] {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂)
    (htwo : ∀ x : X, x ≠ 0 → ‖x‖ = r₁ ∨ ‖x‖ = r₂) (X₁ : Submodule K X)
    (hX₁ : ∀ x : X, x ∈ X₁ ↔ ‖x‖ ≤ r₁) (e : Equiv.Perm X₁) (he0 : e 0 = 0) :
    X ≃ᵢ X := by
  classical
  have he_norm : ∀ x : X₁, ‖(e x : X)‖ = ‖(x : X)‖ := fun x ↦ by
    by_cases hx0 : x = 0
    · subst hx0; simp [he0]
    · have hex0 : e x ≠ 0 := fun h ↦ hx0 (e.injective (h.trans he0.symm))
      have hx_r₁ : ‖(x : X)‖ = r₁ :=
        (htwo _ fun h ↦ hx0 (Subtype.ext h)).resolve_right fun h₂ ↦ by linarith [(hX₁ _).mp x.2]
      have hex_r₁ : ‖(e x : X)‖ = r₁ :=
        (htwo _ fun h ↦ hex0 (Subtype.ext h)).resolve_right fun h₂ ↦ by
          linarith [(hX₁ _).mp (e x).2]
      rw [hex_r₁, hx_r₁]
  refine
    { toFun := fun x ↦ if hx : x ∈ X₁ then (e ⟨x, hx⟩ : X) else x
      invFun := fun x ↦ if hx : x ∈ X₁ then (e.symm ⟨x, hx⟩ : X) else x
      left_inv := fun x ↦ by
        by_cases hx : x ∈ X₁
        · simp only [dite_eq_left hx, dite_eq_left (e ⟨x, hx⟩).2, Subtype.coe_eta,
            Equiv.symm_apply_apply]
        · simp only [dite_eq_right hx]
      right_inv := fun x ↦ by
        by_cases hx : x ∈ X₁
        · simp only [dite_eq_left hx, dite_eq_left (e.symm ⟨x, hx⟩).2, Subtype.coe_eta,
            Equiv.apply_symm_apply]
        · simp only [dite_eq_right hx]
      isometry_toFun := isometry_iff_norm_sub.mpr fun x y ↦ ?_ }
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hx : x ∈ X₁ <;> by_cases hy : y ∈ X₁
    · rw [dite_eq_left hx, dite_eq_left hy]
      have hne_pair : (⟨y, hy⟩ : X₁) ≠ ⟨x, hx⟩ := fun h ↦ hxy (congr_arg Subtype.val h).symm
      have hr_sub : ‖y - x‖ = r₁ :=
        (htwo _ (sub_ne_zero.mpr (Ne.symm hxy))).resolve_right fun h₂ ↦ by
          linarith [(hX₁ _).mp (X₁.sub_mem hy hx)]
      have hr_esub : ‖(e ⟨y, hy⟩ : X) - (e ⟨x, hx⟩ : X)‖ = r₁ :=
        (htwo _ (sub_ne_zero.mpr fun h ↦ hne_pair (e.injective (Subtype.ext h)))).resolve_right
          fun h₂ ↦ by linarith [(hX₁ _).mp (X₁.sub_mem (e ⟨y, hy⟩).2 (e ⟨x, hx⟩).2)]
      rw [hr_esub, hr_sub]
    · rw [dite_eq_left hx, dite_eq_right hy]
      have hy_r₂ : ‖y‖ = r₂ := (htwo y fun h0 ↦ hy (h0 ▸ X₁.zero_mem)).resolve_left fun h₁ ↦
        hy ((hX₁ y).mpr h₁.le)
      have hx_le : ‖x‖ ≤ r₁ := (hX₁ x).mp hx
      rw [norm_sub_eq_left_of_norm_lt (((he_norm ⟨x, hx⟩).trans_le hx_le).trans_lt (hy_r₂ ▸ hr₁₂)),
        norm_sub_eq_left_of_norm_lt (hx_le.trans_lt (hy_r₂ ▸ hr₁₂))]
    · rw [dite_eq_right hx, dite_eq_left hy]
      have hx_r₂ : ‖x‖ = r₂ := (htwo x fun h0 ↦ hx (h0 ▸ X₁.zero_mem)).resolve_left fun h₁ ↦
        hx ((hX₁ x).mpr h₁.le)
      have hy_le : ‖y‖ ≤ r₁ := (hX₁ y).mp hy
      rw [norm_sub_eq_right_of_norm_lt (((he_norm ⟨y, hy⟩).trans_le hy_le).trans_lt (hx_r₂ ▸ hr₁₂)),
        norm_sub_eq_right_of_norm_lt (hy_le.trans_lt (hx_r₂ ▸ hr₁₂))]
    · rw [dite_eq_right hx, dite_eq_right hy]

private theorem extendTwoValSubmodulePerm_of_mem {K X : Type*} [Field K] [NormedAddCommGroup X]
    [IsUltrametricDist X] [Module K X] {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂)
    (htwo : ∀ x : X, x ≠ 0 → ‖x‖ = r₁ ∨ ‖x‖ = r₂) (X₁ : Submodule K X)
    (hX₁ : ∀ x : X, x ∈ X₁ ↔ ‖x‖ ≤ r₁) (e : Equiv.Perm X₁) (he0 : e 0 = 0) {x : X}
    (hx : x ∈ X₁) :
    extendTwoValSubmodulePerm hr₁₂ htwo X₁ hX₁ e he0 x = (e ⟨x, hx⟩ : X) := by
  change (extendTwoValSubmodulePerm hr₁₂ htwo X₁ hX₁ e he0).toFun x = (e ⟨x, hx⟩ : X)
  dsimp only [extendTwoValSubmodulePerm]; split_ifs; rfl

private theorem extendTwoValSubmodulePerm_of_notMem {K X : Type*} [Field K] [NormedAddCommGroup X]
    [IsUltrametricDist X] [Module K X] {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂)
    (htwo : ∀ x : X, x ≠ 0 → ‖x‖ = r₁ ∨ ‖x‖ = r₂) (X₁ : Submodule K X)
    (hX₁ : ∀ x : X, x ∈ X₁ ↔ ‖x‖ ≤ r₁) (e : Equiv.Perm X₁) (he0 : e 0 = 0) {x : X}
    (hx : x ∉ X₁) :
    extendTwoValSubmodulePerm hr₁₂ htwo X₁ hX₁ e he0 x = x := by
  change (extendTwoValSubmodulePerm hr₁₂ htwo X₁ hX₁ e he0).toFun x = x
  dsimp only [extendTwoValSubmodulePerm]; split_ifs; rfl

private theorem eq_zero_or_eq_one_of_ringEquiv_zmod_two {K : Type*} [Ring K]
    (φ : K ≃+* ZMod 2) (c : K) : c = 0 ∨ c = 1 := by
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz (φ c) with h0 | h1
  · exact Or.inl (φ.injective (h0.trans (map_zero φ).symm))
  · exact Or.inr (φ.injective (h1.trans (map_one φ).symm))

private theorem eq_zero_or_one_or_neg_one_of_ringEquiv_zmod_three {K : Type*} [Ring K]
    (φ : K ≃+* ZMod 3) (c : K) : c = 0 ∨ c = 1 ∨ c = -1 := by
  have hz : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = -1 := by decide
  rcases hz (φ c) with h0 | h1 | hneg
  · exact Or.inl (φ.injective (h0.trans (map_zero φ).symm))
  · exact Or.inr (Or.inl (φ.injective (h1.trans (map_one φ).symm)))
  · exact Or.inr (Or.inr
      (φ.injective (hneg.trans (map_neg φ 1 ▸ congr_arg Neg.neg (map_one φ)).symm)))

private theorem add_eq_zero_iff_eq_of_add_self_zero {X : Type*} [AddCommGroup X]
    (hadd_self : ∀ x : X, x + x = 0) (u w : X) : u + w = 0 ↔ u = w := by
  have hneg : -w = w := neg_eq_iff_add_eq_zero.mpr (hadd_self w)
  exact ⟨fun h ↦ sub_eq_zero.mp (by rw [sub_eq_add_neg, hneg, h]),
    fun h ↦ by subst h; exact hadd_self u⟩

/-- Complete classification of ultrametric normed spaces possessing the Mazur–Ulam property:
if every centred surjective autoisometry `f : X ≃ᵢ X` (`f 0 = 0`) is `K`-linear, then `X` is
either `0`, `1`-dimensional over `ZMod 2`, `1`-dimensional over `ZMod 3`, or `2`-dimensional over
`ZMod 2`. -/
theorem mazur_ulam_classification {K X : Type*} [NormedField K] [NormedAddCommGroup X]
    [IsUltrametricDist X] [NormedSpace K X]
    (hMU : ∀ f : X ≃ᵢ X, f 0 = 0 → IsLinearMap K (⇑f)) :
    Subsingleton X ∨
      (Nonempty (K ≃+* ZMod 2) ∧ FiniteDimensional K X ∧ Module.finrank K X = 1) ∨
      (Nonempty (K ≃+* ZMod 3) ∧ FiniteDimensional K X ∧ Module.finrank K X = 1) ∨
      (Nonempty (K ≃+* ZMod 2) ∧ FiniteDimensional K X ∧ Module.finrank K X = 2) := by
  classical
  by_cases hsub : Subsingleton X
  · exact Or.inl hsub
  right
  have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : X)
  by_cases hconst : ∀ x : X, x ≠ 0 → ‖x‖ = ‖u₀‖
  · exact perm_linear_classification fun e he0 ↦
      hMU (equivToIsometryEquivOfConstNorm hconst e) he0
  · push Not at hconst
    obtain ⟨v₀, hv₀, hv_ne⟩ := hconst
    have ⟨x₁, x₂, hx₁_pos, hr₁₂⟩ : ∃ x₁ x₂ : X, 0 < ‖x₁‖ ∧ ‖x₁‖ < ‖x₂‖ := by
      rcases lt_or_gt_of_ne hv_ne with hlt | hgt
      · exact ⟨v₀, u₀, norm_pos_iff.mpr hv₀, hlt⟩
      · exact ⟨u₀, v₀, norm_pos_iff.mpr hu₀, hgt⟩
    by_cases hthree : ∃ a b c : X, 0 < ‖a‖ ∧ ‖a‖ < ‖b‖ ∧ ‖b‖ < ‖c‖
    · exfalso
      obtain ⟨a, b, c, ha_pos, hab, hbc⟩ := hthree
      let f := sphereTransIsometry a hab
      have hlin := hMU f (sphereTransIsometry_zero a hab)
      have hb_mem : b ∈ Metric.sphere (0 : X) ‖b‖ := mem_sphere_zero_iff_norm.mpr rfl
      have hc_not : c ∉ Metric.sphere (0 : X) ‖b‖ := by
        rw [mem_sphere_zero_iff_norm]; exact hbc.ne'
      have hcb_not : c + b ∉ Metric.sphere (0 : X) ‖b‖ := by
        rw [mem_sphere_zero_iff_norm, norm_add_eq_left_of_norm_lt hbc]; exact hbc.ne'
      have hadd := hlin.map_add c b
      rw [sphereTransIsometry_of_notMem_sphere a hab hcb_not,
        sphereTransIsometry_of_notMem_sphere a hab hc_not,
        sphereTransIsometry_of_mem_sphere a hab hb_mem] at hadd
      have hsub' := congr_arg (· - (c + b)) hadd
      have hsimp : (c + (b + a)) - (c + b) = a := by abel
      rw [sub_self, hsimp] at hsub'
      exact ha_pos.ne' (by simp [hsub'.symm])
    · set r₁ := ‖x₁‖
      set r₂ := ‖x₂‖
      have hx₁_ne : x₁ ≠ 0 := norm_pos_iff.mp hx₁_pos
      have hx₂_ne : x₂ ≠ 0 := norm_pos_iff.mp (hx₁_pos.trans hr₁₂)
      have htwo : ∀ x : X, x ≠ 0 → ‖x‖ = r₁ ∨ ‖x‖ = r₂ := fun x hx ↦ by
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        rcases lt_trichotomy ‖x‖ r₁ with hlt₁ | heq₁ | hgt₁
        · exact absurd ⟨x, x₁, x₂, hx_pos, hlt₁, hr₁₂⟩ hthree
        · exact Or.inl heq₁
        · rcases lt_trichotomy ‖x‖ r₂ with hlt₂ | heq₂ | hgt₂
          · exact absurd ⟨x₁, x, x₂, hx₁_pos, hgt₁, hlt₂⟩ hthree
          · exact Or.inr heq₂
          · exact absurd ⟨x₁, x₂, x, hx₁_pos, hr₁₂, hgt₂⟩ hthree
      have h2K : (2 : K) = 0 := by
        let f := sphereNegIsometry X r₁
        have hlin := hMU f (sphereNegIsometry_zero X r₁)
        have hx₁_s : x₁ ∈ Metric.sphere (0 : X) r₁ := mem_sphere_zero_iff_norm.mpr rfl
        have hx₂_s : x₂ ∉ Metric.sphere (0 : X) r₁ := by
          rw [mem_sphere_zero_iff_norm]; exact hr₁₂.ne'
        have hx₂₁_s : x₂ + x₁ ∉ Metric.sphere (0 : X) r₁ := by
          rw [mem_sphere_zero_iff_norm, norm_add_eq_left_of_norm_lt hr₁₂]; exact hr₁₂.ne'
        have hadd := hlin.map_add x₂ x₁
        rw [sphereNegIsometry_of_notMem_sphere hx₂₁_s, sphereNegIsometry_of_notMem_sphere hx₂_s,
          sphereNegIsometry_of_mem_sphere hx₁_s] at hadd
        have h2x₁ : (2 : K) • x₁ = 0 := by
          rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (add_left_cancel hadd)
        exact (smul_eq_zero.mp h2x₁).resolve_right hx₁_ne
      have hadd_self : ∀ x : X, x + x = 0 := fun x ↦ by rw [← two_smul K x, h2K, zero_smul]
      have hsub_eq_add : ∀ x y : X, x - y = x + y := fun x y ↦ by
        rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (hadd_self y)]
      have hchar2_eq : ∀ u w : X, u + w = 0 ↔ u = w :=
        add_eq_zero_iff_eq_of_add_self_zero hadd_self
      have hchar2_cancel : ∀ u w : X, u + (u + w) = w := fun u w ↦ by
        rw [← add_assoc, hadd_self, zero_add]
      have htrivK : ∀ a : K, a ≠ 0 → ‖a‖ = 1 := fun a ha ↦ by
        rcases lt_trichotomy ‖a‖ 1 with hlt | heq | hgt
        · have hlt' : ‖a • x₁‖ < r₁ := by
            rw [norm_smul]; exact mul_lt_of_lt_one_left hx₁_pos hlt
          rcases htwo _ (smul_ne_zero ha hx₁_ne) with h₁ | h₂ <;> linarith
        · exact heq
        · have hgt' : r₂ < ‖a • x₂‖ := by
            rw [norm_smul]; exact lt_mul_of_one_lt_left (hx₁_pos.trans hr₁₂) hgt
          rcases htwo _ (smul_ne_zero ha hx₂_ne) with h₁ | h₂ <;> linarith
      let X₁ : Submodule K X :=
        { carrier := {x : X | ‖x‖ ≤ r₁}
          zero_mem' := by simp [hx₁_pos.le]
          add_mem' := fun {a b} ha hb ↦
            (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
          smul_mem' := fun c {a} ha ↦ by
            by_cases hc : c = 0
            · simp [hc, hx₁_pos.le]
            · change ‖c • a‖ ≤ r₁; rw [norm_smul, htrivK c hc, one_mul]; exact ha }
      have hX₁_mem : ∀ x : X, x ∈ X₁ ↔ ‖x‖ ≤ r₁ := fun _ ↦ Iff.rfl
      have hx₁_mem : x₁ ∈ X₁ := (hX₁_mem x₁).mpr le_rfl
      have hx₂_notMem : x₂ ∉ X₁ := fun h ↦ hr₁₂.not_ge ((hX₁_mem x₂).mp h)
      have : Nontrivial X₁ := ⟨⟨⟨x₁, hx₁_mem⟩, 0, fun h ↦ hx₁_ne (congr_arg Subtype.val h)⟩⟩
      have hPermX₁ : ∀ e : Equiv.Perm X₁, e 0 = 0 → IsLinearMap K (⇑e) := fun e he0 ↦ by
        let F := extendTwoValSubmodulePerm hr₁₂ htwo X₁ hX₁_mem e he0
        have hF0 : F 0 = 0 := by
          rw [extendTwoValSubmodulePerm_of_mem hr₁₂ htwo X₁ hX₁_mem e he0 X₁.zero_mem]
          exact congr_arg Subtype.val he0
        have hlinF := hMU F hF0
        refine ⟨fun a b ↦ Subtype.ext ?_, fun c a ↦ Subtype.ext ?_⟩
        · have h := hlinF.map_add (a : X) (b : X)
          rwa [extendTwoValSubmodulePerm_of_mem hr₁₂ htwo X₁ hX₁_mem e he0 (X₁.add_mem a.2 b.2),
            extendTwoValSubmodulePerm_of_mem hr₁₂ htwo X₁ hX₁_mem e he0 a.2,
            extendTwoValSubmodulePerm_of_mem hr₁₂ htwo X₁ hX₁_mem e he0 b.2] at h
        · have h := hlinF.map_smul c (a : X)
          rwa [extendTwoValSubmodulePerm_of_mem hr₁₂ htwo X₁ hX₁_mem e he0 (X₁.smul_mem c a.2),
            extendTwoValSubmodulePerm_of_mem hr₁₂ htwo X₁ hX₁_mem e he0 a.2] at h
      have hnotZ3 : ¬ Nonempty (K ≃+* ZMod 3) := fun ⟨φ⟩ ↦ by
        have hφ2 : φ (2 : K) = 2 := map_ofNat φ 2
        rw [h2K, map_zero] at hφ2
        exact (by decide : (0 : ZMod 3) ≠ 2) hφ2
      rcases perm_linear_classification hPermX₁ with
          ⟨⟨φ⟩, _, hdimX₁⟩ | ⟨hZ3, _, _⟩ | ⟨⟨φ⟩, hfdX₁, hdimX₁⟩
      · have hX₁_two_elems : ∀ w : X, w ∈ X₁ ↔ w = 0 ∨ w = x₁ := by
          obtain ⟨v₁, _, hspan₁⟩ := finrank_eq_one_iff'.mp hdimX₁
          obtain ⟨c₁, hc₁⟩ := hspan₁ ⟨x₁, hx₁_mem⟩
          have hc₁_eq1 : c₁ = 1 := (eq_zero_or_eq_one_of_ringEquiv_zmod_two φ c₁).resolve_left
            fun h0 ↦ hx₁_ne (by simpa [h0] using congr_arg Subtype.val hc₁.symm)
          have hv₁_eq : (v₁ : X) = x₁ := by simpa [hc₁_eq1] using congr_arg Subtype.val hc₁
          intro w
          refine ⟨fun hw ↦ ?_, ?_⟩
          · obtain ⟨c, hc⟩ := hspan₁ ⟨w, hw⟩
            have hcw : c • (v₁ : X) = w := congr_arg Subtype.val hc
            rw [hv₁_eq] at hcw
            rcases eq_zero_or_eq_one_of_ringEquiv_zmod_two φ c with rfl | rfl
            · exact Or.inl (by simpa using hcw.symm)
            · exact Or.inr (by simpa using hcw.symm)
          · rintro (rfl | rfl)
            · exact X₁.zero_mem
            · exact hx₁_mem
        by_cases htarget : FiniteDimensional K X ∧ Module.finrank K X = 2
        · exact Or.inr (Or.inr ⟨⟨φ⟩, htarget.1, htarget.2⟩)
        · exfalso
          have hex_v : ∃ v : X, v ≠ 0 ∧ v ≠ x₁ ∧ v ≠ x₂ ∧ v ≠ x₁ + x₂ := by
            by_contra hall; push Not at hall
            let S : Finset X := {0, x₁, x₂, x₁ + x₂}
            have hfinX : Finite X := Set.finite_univ_iff.mp <| S.finite_toSet.subset fun w _ ↦ by
              rcases eq_or_ne w 0 with rfl | hw0; · simp [S]
              rcases eq_or_ne w x₁ with rfl | hw1; · simp [S]
              rcases eq_or_ne w x₂ with rfl | hw2; · simp [S]
              simp [S, hall w hw0 hw1 hw2]
            let _ : Fintype X := Fintype.ofFinite X
            have hle4 : Fintype.card X ≤ 4 := by
              have hsubS : (Finset.univ : Finset X) ⊆ S := fun w _ ↦ by
                simp only [S, Finset.mem_insert, Finset.mem_singleton]
                by_cases hw0 : w = 0; · exact Or.inl hw0
                by_cases hw1 : w = x₁; · exact Or.inr (Or.inl hw1)
                by_cases hw2 : w = x₂; · exact Or.inr (Or.inr (Or.inl hw2))
                exact Or.inr (Or.inr (Or.inr (hall w hw0 hw1 hw2)))
              exact (Finset.card_le_card hsubS).trans <|
                (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
                  (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
                    (Finset.card_insert_le _ _).trans (by simp)
            have hge3 : 3 ≤ Fintype.card X := by
              have h3 : ({0, x₁, x₂} : Finset X).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_singleton]
                · exact Finset.notMem_singleton.mpr fun h ↦ hr₁₂.ne (congr_arg Norm.norm h)
                · simp [hx₁_ne.symm, hx₂_ne.symm]
              exact h3 ▸ Finset.card_le_card (Finset.subset_univ _)
            have hfinK : Finite K := Finite.of_equiv (ZMod 2) φ.symm.toEquiv
            let _ : Fintype K := Fintype.ofFinite K
            have hcardK : Fintype.card K = 2 := by rw [Fintype.card_congr φ.toEquiv, ZMod.card]
            have hfdX : FiniteDimensional K X := ⟨⟨Finset.univ, by simp⟩⟩
            have hpow : Fintype.card X = 2 ^ Module.finrank K X := by
              simpa [hcardK] using Module.card_eq_pow_finrank (K := K) (V := X)
            have hdim2 : Module.finrank K X = 2 := by
              have hle2 : Module.finrank K X ≤ 2 := by
                by_contra hgt; push Not at hgt
                have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hgt; omega
              rcases (by omega : Module.finrank K X = 0 ∨ Module.finrank K X = 1 ∨
                Module.finrank K X = 2) with h0 | h1 | h2
              · simp [h0] at hpow; omega
              · simp [h1] at hpow; omega
              · exact h2
            exact htarget ⟨hfdX, hdim2⟩
          obtain ⟨v, hv0, hv1, hv2, hv12⟩ := hex_v
          let z : X := x₂ + v
          have hz0 : z ≠ 0 := fun h0 ↦ hv2 ((hchar2_eq x₂ v).mp h0).symm
          have hz1 : z ≠ x₁ := fun h1 ↦ hv12 <| by
            rw [← hchar2_cancel x₂ v]; change x₂ + z = x₁ + x₂; rw [h1, add_comm]
          have hz_ne_zx₁ : z ≠ z + x₁ := fun h ↦
            hx₁_ne (add_left_cancel (h.symm.trans (add_zero z).symm))
          have h0_ne_zx₁ : (0 : X) ≠ z + x₁ := fun h ↦ hz1 ((hchar2_eq z x₁).mp h.symm)
          have hx₂_ne_z : x₂ ≠ z := fun h ↦
            hv0 (add_left_cancel (h.symm.trans (add_zero x₂).symm))
          have hx₂_ne_zx₁ : x₂ ≠ z + x₁ := fun h ↦ hv1 <| by
            have h' : v + x₁ = 0 := by
              have := (hchar2_eq x₂ (z + x₁)).mpr h
              rwa [← add_assoc, hchar2_cancel] at this
            exact (hchar2_eq v x₁).mp h'
          have hv_ne_z : v ≠ z := fun h ↦
            hx₂_ne (add_right_cancel (h.symm.trans (zero_add v).symm))
          have hv_ne_zx₁ : v ≠ z + x₁ := fun h ↦ by
            have h' : x₂ + x₁ = 0 := by
              have := (hchar2_eq (z + x₁) v).mpr h.symm
              rwa [add_right_comm x₂ v x₁, add_assoc, hadd_self, add_zero] at this
            exact hr₁₂.ne' (congr_arg Norm.norm ((hchar2_eq x₂ x₁).mp h'))
          let sw : Equiv.Perm X := Equiv.swap z (z + x₁)
          have hsw_ball : ∀ w : X, w = z ∨ w = z + x₁ ↔ ‖w - z‖ ≤ r₁ := fun w ↦ by
            rw [← hX₁_mem, hX₁_two_elems, hsub_eq_add, hchar2_eq]
            refine ⟨?_, ?_⟩
            · rintro (rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr (by rw [add_right_comm z x₁ z, hadd_self, zero_add])
            · rintro (rfl | h1)
              · exact Or.inl rfl
              · exact Or.inr (by rw [← h1, add_comm w z, hchar2_cancel])
          let f_sw : X ≃ᵢ X :=
            { toEquiv := sw
              isometry_toFun := isometry_iff_norm_sub.mpr fun a b ↦ by
                change ‖sw b - sw a‖ = ‖b - a‖
                by_cases hab : a = b
                · subst hab; simp
                have hpair : ∀ u : X, u = z ∨ u = z + x₁ → sw u = z ∨ sw u = z + x₁ := by
                  rintro u (rfl | rfl)
                  · exact Or.inr (Equiv.swap_apply_left z (z + x₁))
                  · exact Or.inl (Equiv.swap_apply_right z (z + x₁))
                have hfix : ∀ u : X, ¬ (u = z ∨ u = z + x₁) → sw u = u := fun u hu ↦ by
                  push Not at hu; exact Equiv.swap_apply_of_ne_of_ne hu.1 hu.2
                by_cases ha : a = z ∨ a = z + x₁ <;> by_cases hb : b = z ∨ b = z + x₁
                · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                  · exact absurd rfl hab
                  · simp only [sw, Equiv.swap_apply_left, Equiv.swap_apply_right, hsub_eq_add,
                      add_right_comm z x₁ z, hadd_self, zero_add, add_comm z (z + x₁)]
                  · simp only [sw, Equiv.swap_apply_left, Equiv.swap_apply_right, hsub_eq_add,
                      add_comm z (z + x₁), add_right_comm z x₁ z, hadd_self, zero_add]
                  · exact absurd rfl hab
                · have hb_gt : r₁ < ‖b - z‖ := not_le.mp (mt (hsw_ball b).mpr hb)
                  have hb_r₂ : ‖b - z‖ = r₂ :=
                    (htwo _ (sub_ne_zero.mpr fun h ↦ hb (Or.inl h))).resolve_left hb_gt.ne'
                  rw [hfix b hb,
                    norm_sub_eq_of_norm_sub_lt
                      (((hsw_ball (sw a)).mp (hpair a ha)).trans_lt (hb_r₂ ▸ hr₁₂)),
                    norm_sub_eq_of_norm_sub_lt (((hsw_ball a).mp ha).trans_lt (hb_r₂ ▸ hr₁₂))]
                · have ha_gt : r₁ < ‖a - z‖ := not_le.mp (mt (hsw_ball a).mpr ha)
                  have ha_r₂ : ‖a - z‖ = r₂ :=
                    (htwo _ (sub_ne_zero.mpr fun h ↦ ha (Or.inl h))).resolve_left ha_gt.ne'
                  rw [hfix a ha, norm_sub_rev (sw b) a,
                    norm_sub_eq_of_norm_sub_lt
                      (((hsw_ball (sw b)).mp (hpair b hb)).trans_lt (ha_r₂ ▸ hr₁₂)),
                    norm_sub_rev b a,
                    norm_sub_eq_of_norm_sub_lt (((hsw_ball b).mp hb).trans_lt (ha_r₂ ▸ hr₁₂))]
                · rw [hfix a ha, hfix b hb] }
          have hf0 : f_sw 0 = 0 := Equiv.swap_apply_of_ne_of_ne hz0.symm h0_ne_zx₁
          have hadd := (hMU f_sw hf0).map_add x₂ v
          change sw z = sw x₂ + sw v at hadd
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx₂_ne_z hx₂_ne_zx₁,
            Equiv.swap_apply_of_ne_of_ne hv_ne_z hv_ne_zx₁] at hadd
          exact hz_ne_zx₁ hadd.symm
      · exact absurd hZ3 hnotZ3
      · exfalso
        have hfinK : Finite K := Finite.of_equiv (ZMod 2) φ.symm.toEquiv
        let _ : Fintype K := Fintype.ofFinite K
        let b₁ := IsNoetherian.finsetBasis K X₁
        have hfinX₁ : Finite X₁ := Finite.of_equiv _ b₁.equivFun.toEquiv.symm
        let _ : Fintype X₁ := Fintype.ofFinite X₁
        have hcardK : Fintype.card K = 2 := by rw [Fintype.card_congr φ.toEquiv, ZMod.card]
        have hcardX₁ : Fintype.card X₁ = 4 := by
          rw [Module.card_eq_pow_finrank (K := K) (V := X₁), hcardK, hdimX₁]; norm_num
        have hlt : ({0, ⟨x₁, hx₁_mem⟩} : Finset X₁).card < (Finset.univ : Finset X₁).card := by
          have hle : ({0, ⟨x₁, hx₁_mem⟩} : Finset X₁).card ≤ 2 :=
            (Finset.card_insert_le _ _).trans (by simp)
          simp only [Finset.card_univ, hcardX₁]; omega
        obtain ⟨y₁, _, hy₁S⟩ := exists_mem_notMem_of_card_lt hlt
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁S; push Not at hy₁S
        obtain ⟨hy₁0, hy₁x₁⟩ := hy₁S
        let e : Equiv.Perm X₁ := Equiv.swap ⟨x₁, hx₁_mem⟩ y₁
        have hx₁_sub_ne0 : (⟨x₁, hx₁_mem⟩ : X₁) ≠ 0 := fun h ↦ hx₁_ne (congr_arg Subtype.val h)
        have he0 : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne hx₁_sub_ne0.symm hy₁0.symm
        let F := extendTwoValSubmodulePerm hr₁₂ htwo X₁ hX₁_mem e he0
        have hF0 : F 0 = 0 := by
          rw [extendTwoValSubmodulePerm_of_mem hr₁₂ htwo X₁ hX₁_mem e he0 X₁.zero_mem]
          exact congr_arg Subtype.val he0
        have hx₂₁_not : x₂ + x₁ ∉ X₁ := by
          rw [hX₁_mem, norm_add_eq_left_of_norm_lt hr₁₂]; exact not_le.mpr hr₁₂
        have hadd := (hMU F hF0).map_add x₂ x₁
        rw [extendTwoValSubmodulePerm_of_notMem hr₁₂ htwo X₁ hX₁_mem e he0 hx₂₁_not,
          extendTwoValSubmodulePerm_of_notMem hr₁₂ htwo X₁ hX₁_mem e he0 hx₂_notMem,
          extendTwoValSubmodulePerm_of_mem hr₁₂ htwo X₁ hX₁_mem e he0 hx₁_mem,
          Equiv.swap_apply_left] at hadd
        exact hy₁x₁ (Subtype.ext (add_left_cancel hadd).symm)

/-! ### Converse linearity theorems and bidirectional/affine equivalences -/

private theorem bijective_centered_isLinearMap_of_zmod_two_finrank_one {K X : Type*} [Field K]
    [AddCommGroup X] [Module K X] (φ : K ≃+* ZMod 2) (hdim : Module.finrank K X = 1)
    {f : X → X} (hbij : Function.Bijective f) (hf0 : f 0 = 0) :
    IsLinearMap K f := by
  obtain ⟨v, hv0, hspan⟩ := finrank_eq_one_iff'.mp hdim
  have htwo : ∀ x : X, x = 0 ∨ x = v := fun x ↦ by
    obtain ⟨c, rfl⟩ := hspan x
    rcases eq_zero_or_eq_one_of_ringEquiv_zmod_two φ c with rfl | rfl <;> simp
  have hfv : f v = v := (htwo (f v)).resolve_left fun h ↦ hv0 (hbij.1 (h.trans hf0.symm))
  have hfun : f = id := funext fun x ↦ by
    rcases htwo x with rfl | rfl
    · exact hf0
    · exact hfv
  rw [hfun]; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem bijective_centered_isLinearMap_of_zmod_three_finrank_one {K X : Type*} [Field K]
    [AddCommGroup X] [Module K X] (φ : K ≃+* ZMod 3) (hdim : Module.finrank K X = 1)
    {f : X → X} (hbij : Function.Bijective f) (hf0 : f 0 = 0) :
    IsLinearMap K f := by
  obtain ⟨v, hv0, hspan⟩ := finrank_eq_one_iff'.mp hdim
  have hthree : ∀ x : X, x = 0 ∨ x = v ∨ x = -v := fun x ↦ by
    obtain ⟨c, rfl⟩ := hspan x
    rcases eq_zero_or_one_or_neg_one_of_ringEquiv_zmod_three φ c with rfl | rfl | rfl <;> simp
  have hv_ne_neg : v ≠ -v := fun h ↦ by
    have h2v : (2 : K) • v = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
    have h2K : (2 : K) = 0 := (smul_eq_zero.mp h2v).resolve_right hv0
    have hφ2 : φ (2 : K) = 2 := map_ofNat φ 2
    rw [h2K, map_zero] at hφ2
    exact (by decide : (0 : ZMod 3) ≠ 2) hφ2
  have hfv_ne0 : f v ≠ 0 := fun h ↦ hv0 (hbij.1 (h.trans hf0.symm))
  have hfneg_ne0 : f (-v) ≠ 0 := fun h ↦ neg_ne_zero.mpr hv0 (hbij.1 (h.trans hf0.symm))
  have hfneg_ne_fv : f (-v) ≠ f v := hbij.1.ne hv_ne_neg.symm
  rcases (hthree (f v)).resolve_left hfv_ne0 with hfv | hfv
  · have hfneg : f (-v) = -v :=
      ((hthree (f (-v))).resolve_left hfneg_ne0).resolve_left fun h ↦
        hfneg_ne_fv (h.trans hfv.symm)
    have hfun : f = id := funext fun x ↦ by
      rcases hthree x with rfl | rfl | rfl
      · exact hf0
      · exact hfv
      · exact hfneg
    rw [hfun]; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · have hfneg : f (-v) = v :=
      ((hthree (f (-v))).resolve_left hfneg_ne0).resolve_right fun h ↦
        hfneg_ne_fv (h.trans hfv.symm)
    have hfun : f = Neg.neg := funext fun x ↦ by
      rcases hthree x with rfl | rfl | rfl
      · simp [hf0]
      · exact hfv
      · simp [hfneg]
    rw [hfun]; exact IsLinearMap.isLinearMap_neg

private theorem bijective_centered_isLinearMap_of_zmod_two_finrank_two {K X : Type*} [Field K]
    [AddCommGroup X] [Module K X] (φ : K ≃+* ZMod 2) [FiniteDimensional K X]
    (hdim : Module.finrank K X = 2) {f : X → X} (hbij : Function.Bijective f) (hf0 : f 0 = 0) :
    IsLinearMap K f := by
  classical
  have hfinK : Finite K := Finite.of_equiv (ZMod 2) φ.symm.toEquiv
  let _ : Fintype K := Fintype.ofFinite K
  let b := IsNoetherian.finsetBasis K X
  have hfinX : Finite X := Finite.of_equiv _ b.equivFun.toEquiv.symm
  let _ : Fintype X := Fintype.ofFinite X
  have hcardK : Fintype.card K = 2 := by rw [Fintype.card_congr φ.toEquiv, ZMod.card]
  have hcardX : Fintype.card X = 4 := by
    rw [Module.card_eq_pow_finrank (K := K) (V := X), hcardK, hdim]; norm_num
  have hφ2 : φ (2 : K) = 0 := by rw [map_ofNat]; decide
  have h2K : (2 : K) = 0 := φ.injective (hφ2.trans (map_zero φ).symm)
  have hadd_self : ∀ x : X, x + x = 0 := fun x ↦ by rw [← two_smul K x, h2K, zero_smul]
  have hchar2_eq : ∀ u w : X, u + w = 0 ↔ u = w :=
    add_eq_zero_iff_eq_of_add_self_zero hadd_self
  refine ⟨fun x y ↦ ?_, fun c x ↦ ?_⟩
  · by_cases hx0 : x = 0; · subst hx0; simp [hf0]
    by_cases hy0 : y = 0; · subst hy0; simp [hf0]
    by_cases hxy : x = y; · subst hxy; rw [hadd_self, hadd_self, hf0]
    have hfx0 : f x ≠ 0 := fun h ↦ hx0 (hbij.1 (h.trans hf0.symm))
    have hfy0 : f y ≠ 0 := fun h ↦ hy0 (hbij.1 (h.trans hf0.symm))
    have hfxy : f x ≠ f y := hbij.1.ne hxy
    let T : Finset X := {0, f x, f y}
    have hT_card : T.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact Finset.notMem_singleton.mpr hfxy
      · simp [hfx0.symm, hfy0.symm]
    have hcompl_card : (Finset.univ \ T).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardX, hT_card]
    have hsum_ne0 : x + y ≠ 0 := fun h0 ↦ hxy ((hchar2_eq x y).mp h0)
    have hsum_nex : x + y ≠ x := fun h ↦ hy0 (add_left_cancel (h.trans (add_zero x).symm))
    have hsum_ney : x + y ≠ y := fun h ↦ hx0 (add_right_cancel (h.trans (zero_add y).symm))
    have hmem1 : f (x + y) ∈ Finset.univ \ T := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, T, Finset.mem_insert, Finset.mem_singleton,
        true_and]
      push Not
      exact ⟨fun h ↦ hsum_ne0 (hbij.1 (h.trans hf0.symm)), hbij.1.ne hsum_nex,
        hbij.1.ne hsum_ney⟩
    have hmem2 : f x + f y ∈ Finset.univ \ T := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, T, Finset.mem_insert, Finset.mem_singleton,
        true_and]
      push Not
      exact ⟨fun h0 ↦ hfxy ((hchar2_eq (f x) (f y)).mp h0),
        fun h ↦ hfy0 (add_left_cancel (h.trans (add_zero _).symm)),
        fun h ↦ hfx0 (add_right_cancel (h.trans (zero_add _).symm))⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcompl_card
    rw [hw] at hmem1 hmem2
    exact (Finset.mem_singleton.mp hmem1).trans (Finset.mem_singleton.mp hmem2).symm
  · rcases eq_zero_or_eq_one_of_ringEquiv_zmod_two φ c with rfl | rfl
    · simp [hf0]
    · simp

/-- Bidirectional Mazur–Ulam characterization for centred autoisometries: every centred surjective
autoisometry `f : X ≃ᵢ X` (`f 0 = 0`) of an ultrametric normed space `X` over `K` is `K`-linear if
and only if `X` is `0`, `1`-dimensional over `ZMod 2`, `1`-dimensional over `ZMod 3`, or
`2`-dimensional over `ZMod 2`. -/
theorem forall_centered_isometry_isLinearMap_iff {K X : Type*} [NormedField K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] :
    (∀ f : X ≃ᵢ X, f 0 = 0 → IsLinearMap K (⇑f)) ↔
      Subsingleton X ∨
        (Nonempty (K ≃+* ZMod 2) ∧ FiniteDimensional K X ∧ Module.finrank K X = 1) ∨
        (Nonempty (K ≃+* ZMod 3) ∧ FiniteDimensional K X ∧ Module.finrank K X = 1) ∨
        (Nonempty (K ≃+* ZMod 2) ∧ FiniteDimensional K X ∧ Module.finrank K X = 2) := by
  refine ⟨mazur_ulam_classification, ?_⟩
  rintro (hsub | ⟨⟨φ⟩, _, hdim⟩ | ⟨⟨φ⟩, _, hdim⟩ | ⟨⟨φ⟩, hfd, hdim⟩) f hf0
  · exact ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  · exact bijective_centered_isLinearMap_of_zmod_two_finrank_one φ hdim f.bijective hf0
  · exact bijective_centered_isLinearMap_of_zmod_three_finrank_one φ hdim f.bijective hf0
  · exact @bijective_centered_isLinearMap_of_zmod_two_finrank_two K X _ _ _ φ hfd hdim _
      f.bijective hf0

/-- Equivalence between affineness of all surjective autoisometries `f : X ≃ᵢ X` and linearity of
all centred surjective autoisometries (`f 0 = 0`). -/
theorem forall_isometry_isAffine_iff_centered {K X : Type*} [NormedField K]
    [NormedAddCommGroup X] [NormedSpace K X] :
    (∀ f : X ≃ᵢ X, ∃ (L : X →ₗ[K] X) (b : X), ∀ x, f x = L x + b) ↔
      ∀ f : X ≃ᵢ X, f 0 = 0 → IsLinearMap K (⇑f) := by
  constructor
  · intro hAff f hf0
    obtain ⟨L, b, hfb⟩ := hAff f
    have hb0 : b = 0 := by simpa [hf0] using (hfb 0).symm
    have hfun : (⇑f : X → X) = ⇑L := funext fun x ↦ by simp [hfb x, hb0]
    rw [hfun]; exact L.isLinear
  · intro hMU f
    let b := f 0
    let g : X ≃ᵢ X := f.trans (translationIsometry (-b))
    have hg0 : g 0 = 0 := by simp [g, b]
    have hlin : IsLinearMap K (⇑g) := hMU g hg0
    refine ⟨hlin.mk' (⇑g), b, fun x ↦ ?_⟩
    simp [IsLinearMap.mk'_apply, g, b]

/-- Bidirectional affine Mazur–Ulam characterization: every surjective autoisometry `f : X ≃ᵢ X`
of an ultrametric normed space `X` over `K` is `K`-affine (`f x = L x + b`) if and only if `X` is
`0`, `1`-dimensional over `ZMod 2`, `1`-dimensional over `ZMod 3`, or `2`-dimensional over
`ZMod 2`. -/
theorem forall_isometry_isAffine_iff {K X : Type*} [NormedField K] [NormedAddCommGroup X]
    [IsUltrametricDist X] [NormedSpace K X] :
    (∀ f : X ≃ᵢ X, ∃ (L : X →ₗ[K] X) (b : X), ∀ x, f x = L x + b) ↔
      Subsingleton X ∨
        (Nonempty (K ≃+* ZMod 2) ∧ FiniteDimensional K X ∧ Module.finrank K X = 1) ∨
        (Nonempty (K ≃+* ZMod 3) ∧ FiniteDimensional K X ∧ Module.finrank K X = 1) ∨
        (Nonempty (K ≃+* ZMod 2) ∧ FiniteDimensional K X ∧ Module.finrank K X = 2) :=
  forall_isometry_isAffine_iff_centered.trans forall_centered_isometry_isLinearMap_iff

/-! ### Concrete counterexamples and positive/negative non-vacuity benchmarks -/

section Benchmarks

/-- Trivial-valuation `NormedField` structure on `ZMod 2` for finite-field benchmarks. -/
noncomputable local instance instBenchNormedFieldZModTwo : NormedField (ZMod 2) :=
  (AbsoluteValue.trivial : AbsoluteValue (ZMod 2) ℝ).toNormedField

/-- Ultrametric distance instance on trivially valued `ZMod 2`. -/
local instance instBenchIsUltrametricZModTwo : IsUltrametricDist (ZMod 2) :=
  finite_normedField_isUltrametricDist (ZMod 2)

/-- Trivial-valuation `NormedField` structure on `ZMod 3` for finite-field benchmarks. -/
noncomputable local instance instBenchNormedFieldZModThree : NormedField (ZMod 3) :=
  (AbsoluteValue.trivial : AbsoluteValue (ZMod 3) ℝ).toNormedField

/-- Ultrametric distance instance on trivially valued `ZMod 3`. -/
local instance instBenchIsUltrametricZModThree : IsUltrametricDist (ZMod 3) :=
  finite_normedField_isUltrametricDist (ZMod 3)

/-- `NormedSpace (ZMod 2)` structure on `F2WeightedSq` over trivially valued `ZMod 2`. -/
local instance instBenchNormedSpaceF2WeightedSq : NormedSpace (ZMod 2) F2WeightedSq where
  smul c x := ⟨c * x.fst, c * x.snd⟩
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _
  norm_smul_le c x := by
    have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hz c with rfl | rfl
    · change f2WeightedSqNorm ⟨0 * x.fst, 0 * x.snd⟩ ≤ ‖(0 : ZMod 2)‖ * ‖x‖; simp [f2WeightedSqNorm]
    · rw [finite_normedField_norm_eq_one (by decide : (1 : ZMod 2) ≠ 0), one_mul]
      change f2WeightedSqNorm ⟨1 * x.fst, 1 * x.snd⟩ ≤ f2WeightedSqNorm x; simp [f2WeightedSqNorm]

/-- Primality witness for `2` used by `GaloisField 2 2`. -/
local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Trivial-valuation `NormedField` structure on `GaloisField 2 2` (`𝔽₄`). -/
noncomputable local instance instBenchNormedFieldGF4 : NormedField (GaloisField 2 2) :=
  let _ : DecidablePred fun x : GaloisField 2 2 ↦ x = 0 := Classical.decPred _
  (AbsoluteValue.trivial : AbsoluteValue (GaloisField 2 2) ℝ).toNormedField

/-- Ultrametric distance instance on trivially valued `GaloisField 2 2` (`𝔽₄`). -/
local instance instBenchIsUltrametricGF4 : IsUltrametricDist (GaloisField 2 2) :=
  finite_normedField_isUltrametricDist (GaloisField 2 2)

/-- Canonical `(ZMod 2)`-linear isomorphism between `F2WeightedSq` and `(ZMod 2) × (ZMod 2)`. -/
def f2WeightedSqLinearEquivProd : F2WeightedSq ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `F2WeightedSq` has `(ZMod 2)`-dimension `2`. -/
theorem finrank_f2WeightedSq : Module.finrank (ZMod 2) F2WeightedSq = 2 := by
  rw [f2WeightedSqLinearEquivProd.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Agreement of `‖x‖` on `F2WeightedSq` with `max ‖x.fst‖ (2 * ‖x.snd‖)` over `ZMod 2` equipped
with the trivial valuation. -/
theorem f2WeightedSq_norm_eq_max (x : F2WeightedSq) : ‖x‖ = max ‖x.fst‖ (2 * ‖x.snd‖) := by
  rw [f2WeightedSq_norm_def]
  have hnorm : ∀ a : ZMod 2, (if a = 0 then (0 : ℝ) else 1) = ‖a‖ := fun a ↦ by
    split_ifs with ha
    · subst ha; simp
    · exact (finite_normedField_norm_eq_one ha).symm
  rw [hnorm x.fst, hnorm x.snd]

/-- Counterexample on `ZMod 3` with the trivial valuation (`x₀ = 0`, `r = 1`): the sphere
`Metric.sphere (0 : ZMod 3) 1` is nonempty, `sphereNegIsometry (ZMod 3) 1` is distinct from the
identity, yet `sphereNegIsometry (ZMod 3) 1` is `(ZMod 3)`-linear (`x ↦ -x`). -/
theorem zmodThree_sphereNegIsometry_counterexample :
    (0 : ℝ) < 1 ∧ (Metric.sphere (0 : ZMod 3) 1).Nonempty ∧
      sphereNegIsometry (ZMod 3) 1 ≠ IsometryEquiv.refl (ZMod 3) ∧
      IsLinearMap (ZMod 3) (⇑(sphereNegIsometry (ZMod 3) 1)) := by
  have h1_mem : (1 : ZMod 3) ∈ Metric.sphere (0 : ZMod 3) 1 :=
    mem_sphere_zero_iff_norm.mpr (finite_normedField_norm_eq_one (by decide))
  refine ⟨zero_lt_one, ⟨1, h1_mem⟩, ?_, ?_⟩
  · intro heq
    have hval := congr_arg (fun g : ZMod 3 ≃ᵢ ZMod 3 ↦ g 1) heq
    rw [sphereNegIsometry_of_mem_sphere h1_mem] at hval
    exact (by decide : (-1 : ZMod 3) ≠ 1) hval
  · rw [sphereNegIsometry_isLinearMap_iff]
    exact Or.inr fun y hy ↦ mem_sphere_zero_iff_norm.mpr (finite_normedField_norm_eq_one hy)

/-- Counterexample on `F2WeightedSq` (`(ZMod 2)²` with `‖(a, b)‖ = max ‖a‖ (2 * ‖b‖)`,
`x₀ = (1, 0)`, `r = 2`): `‖x₀‖ < 2`, `Metric.sphere (0 : F2WeightedSq) 2` is nonempty, and
`sphereTransIsometry x₀ hr` is distinct from the identity yet `(ZMod 2)`-linear (the shear
`(a, b) ↦ (a + b, b)`). -/
theorem f2WeightedSq_sphereTransIsometry_counterexample :
    ‖f2WeightedSqE1‖ < 2 ∧ (Metric.sphere (0 : F2WeightedSq) 2).Nonempty ∧
      sphereTransIsometry f2WeightedSqE1 f2WeightedSq_norm_e1_lt_two ≠
        IsometryEquiv.refl F2WeightedSq ∧
      IsLinearMap (ZMod 2)
        (⇑(sphereTransIsometry f2WeightedSqE1 f2WeightedSq_norm_e1_lt_two)) := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have he2_mem : f2WeightedSqE2 ∈ Metric.sphere (0 : F2WeightedSq) 2 := by
    rw [mem_sphere_zero_iff_norm, f2WeightedSq_norm_def]; simp [f2WeightedSqE2, h1]
  have hshear : ∀ x : F2WeightedSq,
      sphereTransIsometry f2WeightedSqE1 f2WeightedSq_norm_e1_lt_two x =
        ⟨x.fst + x.snd, x.snd⟩ := fun x ↦ by
    by_cases hsnd : x.snd = 0
    · have hnot : x ∉ Metric.sphere (0 : F2WeightedSq) 2 := fun hmem ↦ by
        rw [mem_sphere_zero_iff_norm, f2WeightedSq_norm_def, ite_eq_left hsnd, mul_zero] at hmem
        split_ifs at hmem <;> norm_num at hmem
      rw [sphereTransIsometry_of_notMem_sphere _ _ hnot]; ext <;> simp [hsnd]
    · have hsnd1 : x.snd = 1 := (hz2 x.snd).resolve_left hsnd
      have hmem : x ∈ Metric.sphere (0 : F2WeightedSq) 2 := by
        rw [mem_sphere_zero_iff_norm, f2WeightedSq_norm_def, ite_eq_right hsnd]
        split_ifs <;> norm_num
      rw [sphereTransIsometry_of_mem_sphere _ _ hmem]; ext <;> simp [f2WeightedSqE1, hsnd1]
  refine ⟨f2WeightedSq_norm_e1_lt_two, ⟨f2WeightedSqE2, he2_mem⟩, ?_, ?_⟩
  · intro heq
    have hval := congr_arg (fun g : F2WeightedSq ≃ᵢ F2WeightedSq ↦ (g f2WeightedSqE2).fst) heq
    rw [hshear] at hval; exact h1 hval
  · refine ⟨fun x y ↦ ?_, fun c x ↦ ?_⟩
    · simp only [hshear]; ext <;> simp [add_add_add_comm]
    · simp only [hshear]; ext
      · exact (mul_add c x.fst x.snd).symm
      · rfl

/-- Positive witness (branch 2): `ZMod 2` as a `1`-dimensional ultrametric normed space over itself
satisfies the Mazur–Ulam property. -/
theorem zmodTwo_centered_isometry_isLinearMap :
    Module.finrank (ZMod 2) (ZMod 2) = 1 ∧
      ∀ f : ZMod 2 ≃ᵢ ZMod 2, f 0 = 0 → IsLinearMap (ZMod 2) (⇑f) :=
  ⟨Module.finrank_self (ZMod 2), forall_centered_isometry_isLinearMap_iff.mpr
    (Or.inr (Or.inl ⟨⟨RingEquiv.refl (ZMod 2)⟩, inferInstance, Module.finrank_self (ZMod 2)⟩))⟩

/-- Positive witness (branch 3): `ZMod 3` as a `1`-dimensional ultrametric normed space over itself
satisfies the Mazur–Ulam property. -/
theorem zmodThree_centered_isometry_isLinearMap :
    Module.finrank (ZMod 3) (ZMod 3) = 1 ∧
      ∀ f : ZMod 3 ≃ᵢ ZMod 3, f 0 = 0 → IsLinearMap (ZMod 3) (⇑f) :=
  ⟨Module.finrank_self (ZMod 3), forall_centered_isometry_isLinearMap_iff.mpr
    (Or.inr (Or.inr (Or.inl
      ⟨⟨RingEquiv.refl (ZMod 3)⟩, inferInstance, Module.finrank_self (ZMod 3)⟩)))⟩

/-- Positive witness (branch 4): `F2WeightedSq` (`(ZMod 2)²` with non-constant ultrametric norm
`max ‖a‖ (2 * ‖b‖)`) has two distinct positive norm values (`1` and `2`), `(ZMod 2)`-dimension `2`,
and satisfies the Mazur–Ulam property. -/
theorem f2WeightedSq_centered_isometry_isLinearMap :
    ‖f2WeightedSqE1‖ = 1 ∧ ‖f2WeightedSqE2‖ = 2 ∧
      Module.finrank (ZMod 2) F2WeightedSq = 2 ∧
      ∀ f : F2WeightedSq ≃ᵢ F2WeightedSq, f 0 = 0 → IsLinearMap (ZMod 2) (⇑f) := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have he1 : ‖f2WeightedSqE1‖ = 1 := by rw [f2WeightedSq_norm_def]; simp [f2WeightedSqE1, h1]
  have he2 : ‖f2WeightedSqE2‖ = 2 := by rw [f2WeightedSq_norm_def]; simp [f2WeightedSqE2, h1]
  have hfin : Finite F2WeightedSq :=
    Finite.of_equiv (ZMod 2 × ZMod 2) f2WeightedSqLinearEquivProd.symm.toEquiv
  let _ : Fintype F2WeightedSq := Fintype.ofFinite F2WeightedSq
  have hfd : FiniteDimensional (ZMod 2) F2WeightedSq := ⟨⟨Finset.univ, by simp⟩⟩
  exact ⟨he1, he2, finrank_f2WeightedSq, forall_centered_isometry_isLinearMap_iff.mpr
    (Or.inr (Or.inr (Or.inr ⟨⟨RingEquiv.refl (ZMod 2)⟩, hfd, finrank_f2WeightedSq⟩)))⟩

private theorem galoisFieldFour_pow_four (x : GaloisField 2 2) : (x ^ 2) ^ 2 = x := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  calc
    (x ^ 2) ^ 2 = x ^ 4 := (pow_mul x 2 2).symm
    _ = x ^ Fintype.card (GaloisField 2 2) := by rw [hcard]
    _ = x := FiniteField.pow_card x

/-- The Frobenius involution `x ↦ x ^ 2` on the four-element field `GaloisField 2 2` equipped with
the trivial valuation, bundled as a centred additive autoisometry. -/
noncomputable def galoisFieldFourFrobeniusIsometry : GaloisField 2 2 ≃ᵢ GaloisField 2 2 :=
  equivToIsometryEquivFiniteField
    { toFun := fun x ↦ x ^ 2, invFun := fun x ↦ x ^ 2,
      left_inv := galoisFieldFour_pow_four, right_inv := galoisFieldFour_pow_four }

/-- Negative witness on `GaloisField 2 2` ($\mathbb{F}_4$): the Frobenius autoisometry `x ↦ x ^ 2`
fixes `0` and is additive, yet is not `(GaloisField 2 2)`-linear. -/
theorem galoisFieldFour_exists_nonlinear_centered_isometry :
    galoisFieldFourFrobeniusIsometry 0 = 0 ∧
      (∀ x y : GaloisField 2 2,
        galoisFieldFourFrobeniusIsometry (x + y) =
          galoisFieldFourFrobeniusIsometry x + galoisFieldFourFrobeniusIsometry y) ∧
      ¬ IsLinearMap (GaloisField 2 2) (⇑galoisFieldFourFrobeniusIsometry) := by
  classical
  refine ⟨by change (0 : GaloisField 2 2) ^ 2 = 0; simp, fun x y ↦ ?_, fun hlin ↦ ?_⟩
  · change (x + y) ^ 2 = x ^ 2 + y ^ 2
    have h2 : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
    calc
      (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
      _ = x ^ 2 + y ^ 2 := by simp [h2]
  · let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    have hcard : Fintype.card (GaloisField 2 2) = 4 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
    have hall : ∀ c : GaloisField 2 2, c ∈ ({0, 1} : Finset (GaloisField 2 2)) := fun c ↦ by
      have hsmul := hlin.map_smul c 1
      change (c * 1) ^ 2 = c * (1 ^ 2) at hsmul
      simp only [mul_one, one_pow] at hsmul
      have hmul : c * (c - 1) = 0 := by rw [mul_sub, mul_one, ← sq, hsmul, sub_self]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp
    have hle : Fintype.card (GaloisField 2 2) ≤ 2 :=
      (Finset.card_le_card fun c _ ↦ hall c).trans
        ((Finset.card_insert_le _ _).trans (by simp))
    omega

/-- Negative witness on `ℚ_[3] × ℚ_[3]`: `sphereNegIsometry (ℚ_[3] × ℚ_[3]) 1` fixes `0` and is a
surjective autoisometry, yet is not `ℚ_[3]`-linear. -/
theorem padicThreeSq_exists_nonlinear_centered_isometry :
    sphereNegIsometry (ℚ_[3] × ℚ_[3]) 1 0 = 0 ∧
      ¬ IsLinearMap ℚ_[3] (⇑(sphereNegIsometry (ℚ_[3] × ℚ_[3]) 1)) := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨sphereNegIsometry_zero _ 1, sphereNegIsometry_not_isLinearMap ?_ ?_⟩
  · intro heq
    have hmem : ((1, 0) : ℚ_[3] × ℚ_[3]) ∈ Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 := by
      rw [mem_sphere_zero_iff_norm, Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one]
    have hval := congr_arg (fun g : (ℚ_[3] × ℚ_[3]) ≃ᵢ (ℚ_[3] × ℚ_[3]) ↦ (g (1, 0)).1) heq
    rw [sphereNegIsometry_of_mem_sphere hmem] at hval
    change (-1 : ℚ_[3]) = 1 at hval
    have h := congr_arg (· + (1 : ℚ_[3])) hval
    rw [neg_add_cancel] at h
    norm_num at h
  · refine ⟨(3, 0), fun h ↦ (by norm_num : (3 : ℚ_[3]) ≠ 0) (congr_arg Prod.fst h), ?_⟩
    rw [mem_sphere_zero_iff_norm, Prod.norm_def, norm_zero]
    have h3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 3)
    rw [h3, max_eq_left (by norm_num)]
    exact (by norm_num : (3 : ℝ)⁻¹ ≠ 1)

end Benchmarks

end Papers.arxiv_2108_00812
