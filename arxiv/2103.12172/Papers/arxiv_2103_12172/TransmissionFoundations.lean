module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan North, Semyon Tsynkov, Eli Turkel,
   "Non-iterative domain decomposition for the Helmholtz equation using the method of difference
   potentials", arXiv:2103.12172 (v1), https://arxiv.org/abs/2103.12172. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.ODE.SecondOrder

/-!
# Planar Domain Geometry, Green's Identity, and Poisson Transmission Formulations

This module formalizes the planar rectangular geometry, differential operators (`normalDeriv`,
`robinTrace`, `helmholtzPdeOp`), coordinate-slice Laplacian and Green's first identity, and the
two-subdomain Poisson Dirichlet and Lions Robin transmission formulations under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2103_12172.point2D`, `e₁` (`e₁_def`), `e₂` (`e₂_def`), `openRect`,
  `closedRect`, `rectBoundary`, `interfaceSeg`, `n₁` (`n₁_def`), `n₂` (`n₂_def`), `baseSquare`,
  `auxRect`, `auxHalfWidth`: planar coordinates, basis vectors, rectangular subdomains,
  interfaces, opposite unit normals, and base/auxiliary squares.
* `Papers.arxiv_2103_12172.normalDeriv`, `robinTrace`, `helmholtzPdeOp`,
  `laplacian_eq_partial_sum`, `laplacian_eq_slice_deriv_sum`, `rect_green_first_identity`,
  `helmholtzPdeOp_comp_affineIsometryEquiv`: directional normal derivatives, Robin traces, the
  Helmholtz operator `Δ u + k² u`, slice formulas, rigid-motion invariance, and rectangular Green's
  first identity.
* `Papers.arxiv_2103_12172.IsPoissonDirichletSol`, `IsTwoDomainPoissonSol`,
  `IsPoissonDirichletSol.unique`, `IsTwoDomainPoissonSol.eq_global_sol`: classical `C²` Poisson
  Dirichlet BVPs, coupled two-subdomain formulations, uniqueness, and global equivalence.
* `Papers.arxiv_2103_12172.lions_interface_iff`,
  `lions_interface_counterexample_of_add_eq_zero`, `IsLionsPoissonSol`, `IsLionsLeftStepSol`,
  `IsLionsRightStepSol`, `IsLionsLeftStepSol.unique`, `IsLionsRightStepSol.unique`: Lions'
  Robin transmission interface equivalence for `p₁ + p₂ ≠ 0`, sharpness counterexamples for
  `p₁ + p₂ = 0`, and uniqueness of the parallel Schwarz half-step BVPs.

## Source correspondence

`EvanNorth-elsevier.tex` (`arXiv:2103.12172v1`):
* ``, `` (lines 195–309): ``,
  ``, ``–`c`,
  ``, ``–`b`,
  ``.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Complex intervalIntegral
open scoped Laplacian Topology ContDiff Interval

namespace Papers.arxiv_2103_12172

/-! ### Section 1: Planar Coordinates, Rectangles, and Two-Subdomain Geometry -/

/-- Coordinate constructor mapping `(x, y) ∈ ℝ²` to a point in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def point2D (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- Definitional unfolding of `point2D`. -/
theorem point2D_def (x y : ℝ) :
    point2D x y = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y] := rfl

/-- First coordinate of `point2D x y`. -/
@[simp, grind =]
theorem point2D_apply_zero (x y : ℝ) : point2D x y 0 = x := rfl

/-- Second coordinate of `point2D x y`. -/
@[simp, grind =]
theorem point2D_apply_one (x y : ℝ) : point2D x y 1 = y := rfl

/-- Every point of `EuclideanSpace ℝ (Fin 2)` is reconstructed from its two coordinates. -/
@[simp, grind =]
theorem point2D_eta (p : EuclideanSpace ℝ (Fin 2)) : point2D (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl

/-- Equality of planar points via their two coordinates. -/
theorem point2D_inj {x₁ y₁ x₂ y₂ : ℝ} :
    point2D x₁ y₁ = point2D x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h,
    by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h⟩,
    fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩

/-- First standard unit basis vector `(1, 0)` of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- Second standard unit basis vector `(0, 1)` of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

/-- Definitional unfolding of `e₁`. -/
theorem e₁_def : e₁ = EuclideanSpace.single 0 1 := rfl

/-- Definitional unfolding of `e₂`. -/
theorem e₂_def : e₂ = EuclideanSpace.single 1 1 := rfl

/-- First coordinate of `e₁`. -/
@[simp, grind =]
theorem e₁_apply_zero : e₁ 0 = 1 := by simp [e₁]

/-- Second coordinate of `e₁`. -/
@[simp, grind =]
theorem e₁_apply_one : e₁ 1 = 0 := by simp [e₁]

/-- First coordinate of `e₂`. -/
@[simp, grind =]
theorem e₂_apply_zero : e₂ 0 = 0 := by simp [e₂]

/-- Second coordinate of `e₂`. -/
@[simp, grind =]
theorem e₂_apply_one : e₂ 1 = 1 := by simp [e₂]

/-- Decomposition of `point2D x y` along the standard basis vectors `e₁` and `e₂`. -/
theorem point2D_eq_smul_add (x y : ℝ) : point2D x y = x • e₁ + y • e₂ := by
  ext i; fin_cases i <;> simp [point2D, e₁, e₂]

/-- Unit Euclidean norm of `e₁`. -/
@[simp, grind =]
theorem norm_e₁ : ‖e₁‖ = 1 := by simp [e₁]

/-- Unit Euclidean norm of `e₂`. -/
@[simp, grind =]
theorem norm_e₂ : ‖e₂‖ = 1 := by simp [e₂]

/-- Open axis-aligned rectangle `(x₀, x₁) × (y₀, y₁)` in `EuclideanSpace ℝ (Fin 2)`. -/
def openRect (x₀ x₁ y₀ y₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | x₀ < p 0 ∧ p 0 < x₁ ∧ y₀ < p 1 ∧ p 1 < y₁}

/-- Definitional unfolding of `openRect`. -/
theorem openRect_def (x₀ x₁ y₀ y₁ : ℝ) :
    openRect x₀ x₁ y₀ y₁ = {p | x₀ < p 0 ∧ p 0 < x₁ ∧ y₀ < p 1 ∧ p 1 < y₁} := rfl

/-- Membership characterization for `openRect`. -/
@[simp, grind =]
theorem mem_openRect {x₀ x₁ y₀ y₁ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ openRect x₀ x₁ y₀ y₁ ↔ x₀ < p 0 ∧ p 0 < x₁ ∧ y₀ < p 1 ∧ p 1 < y₁ := Iff.rfl

/-- Closed axis-aligned rectangle `[x₀, x₁] × [y₀, y₁]` in `EuclideanSpace ℝ (Fin 2)`. -/
def closedRect (x₀ x₁ y₀ y₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | x₀ ≤ p 0 ∧ p 0 ≤ x₁ ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₁}

/-- Definitional unfolding of `closedRect`. -/
theorem closedRect_def (x₀ x₁ y₀ y₁ : ℝ) :
    closedRect x₀ x₁ y₀ y₁ = {p | x₀ ≤ p 0 ∧ p 0 ≤ x₁ ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₁} := rfl

/-- Membership characterization for `closedRect`. -/
@[simp, grind =]
theorem mem_closedRect {x₀ x₁ y₀ y₁ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ closedRect x₀ x₁ y₀ y₁ ↔ x₀ ≤ p 0 ∧ p 0 ≤ x₁ ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₁ := Iff.rfl

/-- Topological boundary `[x₀, x₁] × [y₀, y₁] \ (x₀, x₁) × (y₀, y₁)` of an axis-aligned
rectangle. -/
def rectBoundary (x₀ x₁ y₀ y₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedRect x₀ x₁ y₀ y₁ \ openRect x₀ x₁ y₀ y₁

/-- Definitional unfolding of `rectBoundary`. -/
theorem rectBoundary_def (x₀ x₁ y₀ y₁ : ℝ) :
    rectBoundary x₀ x₁ y₀ y₁ = closedRect x₀ x₁ y₀ y₁ \ openRect x₀ x₁ y₀ y₁ := rfl

/-- Membership characterization for `rectBoundary` in terms of its four boundary walls. -/
theorem mem_rectBoundary_iff {x₀ x₁ y₀ y₁ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rectBoundary x₀ x₁ y₀ y₁ ↔
      p ∈ closedRect x₀ x₁ y₀ y₁ ∧ (p 0 = x₀ ∨ p 0 = x₁ ∨ p 1 = y₀ ∨ p 1 = y₁) := by
  simp only [rectBoundary, Set.mem_sdiff, mem_closedRect, mem_openRect]
  refine ⟨fun ⟨⟨hx₀, hx₁, hy₀, hy₁⟩, hnot⟩ ↦ ⟨⟨hx₀, hx₁, hy₀, hy₁⟩, ?_⟩,
    fun ⟨hmem, hwalls⟩ ↦ ⟨hmem, fun ⟨hx₀, hx₁, hy₀, hy₁⟩ ↦ by
      rcases hwalls with h | h | h | h <;> linarith⟩⟩
  by_contra hwalls
  push Not at hwalls
  exact hnot ⟨lt_of_le_of_ne hx₀ hwalls.1.symm, lt_of_le_of_ne hx₁ hwalls.2.1,
    lt_of_le_of_ne hy₀ hwalls.2.2.1.symm, lt_of_le_of_ne hy₁ hwalls.2.2.2⟩

/-- Vertical artificial interface segment `{x₁} × [y₀, y₁]` separating adjacent subdomains. -/
def interfaceSeg (x₁ y₀ y₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 = x₁ ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₁}

/-- Definitional unfolding of `interfaceSeg`. -/
theorem interfaceSeg_def (x₁ y₀ y₁ : ℝ) :
    interfaceSeg x₁ y₀ y₁ = {p | p 0 = x₁ ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₁} := rfl

/-- Membership characterization for `interfaceSeg`. -/
@[simp, grind =]
theorem mem_interfaceSeg {x₁ y₀ y₁ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ interfaceSeg x₁ y₀ y₁ ↔ p 0 = x₁ ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₁ := Iff.rfl

/-- Outward unit normal `e₁` of the left subdomain `Ω₁` along the vertical interface `Σ`. -/
noncomputable def n₁ : EuclideanSpace ℝ (Fin 2) := e₁

/-- Outward unit normal `-e₁` of the right subdomain `Ω₂` along the vertical interface `Σ`. -/
noncomputable def n₂ : EuclideanSpace ℝ (Fin 2) := -e₁

/-- Definitional unfolding of `n₁`. -/
theorem n₁_def : n₁ = e₁ := rfl

/-- Definitional unfolding of `n₂`. -/
theorem n₂_def : n₂ = -e₁ := rfl

/-- Opposite-normal relation `n₂ = -n₁` across the interface `Σ`. -/
@[simp, grind =]
theorem n₂_eq_neg_n₁ : n₂ = -n₁ := rfl

/-- Cancellation of the opposite interface normals `n₁ + n₂ = 0`. -/
@[grind =]
theorem n₁_add_n₂ : n₁ + n₂ = 0 := add_neg_cancel e₁

/-- Unit norm of `n₁`. -/
@[simp, grind =]
theorem norm_n₁ : ‖n₁‖ = 1 := norm_e₁

/-- Unit norm of `n₂`. -/
@[grind =]
theorem norm_n₂ : ‖n₂‖ = 1 := by simp [n₂]

/-- Reference base square `(-1, 1) × (-1, 1)` of side length `2` centered at the origin. -/
def baseSquare : Set (EuclideanSpace ℝ (Fin 2)) := openRect (-1) 1 (-1) 1

/-- Definitional unfolding of `baseSquare`. -/
theorem baseSquare_def : baseSquare = openRect (-1) 1 (-1) 1 := rfl

/-- Centered open auxiliary square `(-L, L) × (-L, L)`. -/
def auxRect (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := openRect (-L) L (-L) L

/-- Definitional unfolding of `auxRect`. -/
theorem auxRect_def (L : ℝ) : auxRect L = openRect (-L) L (-L) L := rfl

/-- Half-side length `11 / 10 = 1.1` of the auxiliary square surrounding `baseSquare`. -/
noncomputable def auxHalfWidth : ℝ := 11 / 10

/-- Definitional unfolding of `auxHalfWidth`. -/
theorem auxHalfWidth_def : auxHalfWidth = 11 / 10 := rfl

/-- Every open rectangle is included in the corresponding closed rectangle. -/
theorem openRect_subset_closedRect (x₀ x₁ y₀ y₁ : ℝ) :
    openRect x₀ x₁ y₀ y₁ ⊆ closedRect x₀ x₁ y₀ y₁ :=
  fun _ hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩

/-- Openness of `openRect`. -/
theorem isOpen_openRect (x₀ x₁ y₀ y₁ : ℝ) : IsOpen (openRect x₀ x₁ y₀ y₁) := by
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 := (EuclideanSpace.proj 0).continuous
  have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 := (EuclideanSpace.proj 1).continuous
  exact (isOpen_lt continuous_const hc0).inter <|
    (isOpen_lt hc0 continuous_const).inter <|
      (isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const)

/-- Closedness of `closedRect`. -/
theorem isClosed_closedRect (x₀ x₁ y₀ y₁ : ℝ) : IsClosed (closedRect x₀ x₁ y₀ y₁) := by
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 := (EuclideanSpace.proj 0).continuous
  have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 := (EuclideanSpace.proj 1).continuous
  exact (isClosed_le continuous_const hc0).inter <|
    (isClosed_le hc0 continuous_const).inter <|
      (isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const)

/-- Nonemptiness of a non-degenerate open rectangle. -/
theorem openRect_nonempty {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    (openRect x₀ x₁ y₀ y₁).Nonempty :=
  ⟨point2D ((x₀ + x₁) / 2) ((y₀ + y₁) / 2),
    ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩⟩

/-- Topological closure of a non-degenerate open rectangle equals `closedRect`. -/
theorem closure_openRect_eq_closedRect {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    closure (openRect x₀ x₁ y₀ y₁) = closedRect x₀ x₁ y₀ y₁ := by
  apply Subset.antisymm
  · exact closure_minimal (openRect_subset_closedRect x₀ x₁ y₀ y₁)
      (isClosed_closedRect x₀ x₁ y₀ y₁)
  · intro p hp
    rw [Metric.mem_closure_iff]
    intro ε hε
    let m : EuclideanSpace ℝ (Fin 2) := point2D ((x₀ + x₁) / 2) ((y₀ + y₁) / 2)
    have hm : m ∈ openRect x₀ x₁ y₀ y₁ :=
      ⟨by simp [m]; linarith, by simp [m]; linarith,
        by simp [m]; linarith, by simp [m]; linarith⟩
    by_cases hdist : dist p m = 0
    · exact ⟨m, hm, by simpa [dist_eq_zero.mp hdist] using hε⟩
    · have hdpos : 0 < dist p m := lt_of_le_of_ne dist_nonneg (Ne.symm hdist)
      let t : ℝ := min (1 / 2) (ε / (2 * dist p m))
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      refine ⟨(1 - t) • p + t • m, ?_, ?_⟩
      · simp only [mem_openRect, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact ⟨by nlinarith [hp.1, hm.1], by nlinarith [hp.2.1, hm.2.1],
          by nlinarith [hp.2.2.1, hm.2.2.1], by nlinarith [hp.2.2.2, hm.2.2.2]⟩
      · have hdiff : p - ((1 - t) • p + t • m) = t • (p - m) := by
          ext i
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, ← dist_eq_norm]
        calc
          t * dist p m ≤ ε / (2 * dist p m) * dist p m :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hdpos.le
          _ = ε / 2 := by field_simp [hdpos.ne']
          _ < ε := half_lt_self hε

/-- Topological frontier of a non-degenerate open rectangle equals `rectBoundary`. -/
theorem frontier_openRect_eq_rectBoundary {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    frontier (openRect x₀ x₁ y₀ y₁) = rectBoundary x₀ x₁ y₀ y₁ := by
  rw [frontier, closure_openRect_eq_closedRect hx hy,
    (isOpen_openRect x₀ x₁ y₀ y₁).interior_eq, rectBoundary]

/-- Non-overlapping disjointness of the left and right open subdomains `Ω₁` and `Ω₂`. -/
theorem disjoint_openRect_split (x₀ x₁ x₂ y₀ y₁ : ℝ) :
    Disjoint (openRect x₀ x₁ y₀ y₁) (openRect x₁ x₂ y₀ y₁) :=
  Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by linarith [hp₁.2.1, hp₂.1]

/-- Intersection of the closed subdomains `[x₀, x₁] × [y₀, y₁]` and `[x₁, x₂] × [y₀, y₁]` is the
interface segment `interfaceSeg x₁ y₀ y₁`. -/
theorem closedRect_inter_eq_interfaceSeg {x₀ x₁ x₂ y₀ y₁ : ℝ} (hx₀ : x₀ ≤ x₁) (hx₂ : x₁ ≤ x₂) :
    closedRect x₀ x₁ y₀ y₁ ∩ closedRect x₁ x₂ y₀ y₁ = interfaceSeg x₁ y₀ y₁ := by
  ext p
  simp only [mem_inter_iff, mem_closedRect, mem_interfaceSeg]
  exact ⟨fun ⟨⟨_, hp1, hy0, hy1⟩, ⟨hp1', _, _, _⟩⟩ ↦ ⟨le_antisymm hp1 hp1', hy0, hy1⟩,
    fun ⟨hp0, hy0, hy1⟩ ↦ ⟨⟨hx₀.trans hp0.symm.le, hp0.le, hy0, hy1⟩,
      ⟨hp0.symm.le, hp0.le.trans hx₂, hy0, hy1⟩⟩⟩

/-- Strict inclusion of the closed base square `[-1, 1]²` inside `auxRect L` for `1 < L`. -/
theorem closedBaseSquare_subset_auxRect {L : ℝ} (hL : 1 < L) :
    closedRect (-1) 1 (-1) 1 ⊆ auxRect L :=
  fun _ hp ↦ ⟨by linarith [hp.1], by linarith [hp.2.1],
    by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩

/-- Strict inclusion of the closed base square inside the paper's `L = 11 / 10` auxiliary domain. -/
theorem closedBaseSquare_subset_paperAuxRect :
    closedRect (-1) 1 (-1) 1 ⊆ auxRect auxHalfWidth :=
  closedBaseSquare_subset_auxRect (by norm_num [auxHalfWidth])

/-! ### Section 2: Differential Operators, Slice Derivatives, and Green's Identity -/

/-- Directional derivative `∂u/∂n` of `u` along a vector `n` at `p`. -/
noncomputable def normalDeriv (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (n p : EuclideanSpace ℝ (Fin 2)) : ℂ := fderiv ℝ u p n

/-- Definitional unfolding of `normalDeriv`. -/
theorem normalDeriv_def (u : EuclideanSpace ℝ (Fin 2) → ℂ) (n p : EuclideanSpace ℝ (Fin 2)) :
    normalDeriv u n p = fderiv ℝ u p n := rfl

/-- Reversing the normal vector negates the directional derivative. -/
@[simp, grind =]
theorem normalDeriv_neg (u : EuclideanSpace ℝ (Fin 2) → ℂ) (n p : EuclideanSpace ℝ (Fin 2)) :
    normalDeriv u (-n) p = -normalDeriv u n p := by simp [normalDeriv]

/-- Zero direction gives zero directional derivative. -/
@[simp, grind =]
theorem normalDeriv_zero_dir (u : EuclideanSpace ℝ (Fin 2) → ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    normalDeriv u 0 p = 0 := by simp [normalDeriv]

/-- General constant-coefficient Robin trace `α u + β ∂u/∂n`. -/
noncomputable def robinTrace (α β : ℂ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (n p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  α * u p + β * normalDeriv u n p

/-- Definitional unfolding of `robinTrace`. -/
theorem robinTrace_def (α β : ℂ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (n p : EuclideanSpace ℝ (Fin 2)) :
    robinTrace α β u n p = α * u p + β * normalDeriv u n p := rfl

/-- Specialization of `robinTrace` to pure Dirichlet data (`α = 1, β = 0`). -/
@[simp, grind =]
theorem robinTrace_dirichlet (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (n p : EuclideanSpace ℝ (Fin 2)) :
    robinTrace 1 0 u n p = u p := by simp [robinTrace]

/-- Specialization of `robinTrace` to pure Neumann data (`α = 0, β = 1`). -/
@[simp, grind =]
theorem robinTrace_neumann (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (n p : EuclideanSpace ℝ (Fin 2)) :
    robinTrace 0 1 u n p = normalDeriv u n p := by simp [robinTrace]

/-- Continuous planar Helmholtz partial differential operator `(Δ + k²) u`. -/
noncomputable def helmholtzPdeOp (k : ℂ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Δ u p + k ^ 2 * u p

/-- Definitional unfolding of `helmholtzPdeOp`. -/
theorem helmholtzPdeOp_def (k : ℂ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    helmholtzPdeOp k u p = Δ u p + k ^ 2 * u p := rfl

/-- At zero wavenumber `k = 0`, `helmholtzPdeOp` reduces to the Laplacian `Δ`. -/
@[simp, grind =]
theorem helmholtzPdeOp_zero (u : EuclideanSpace ℝ (Fin 2) → ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    helmholtzPdeOp 0 u p = Δ u p := by simp [helmholtzPdeOp]

/-- Translation invariance of `helmholtzPdeOp` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem helmholtzPdeOp_comp_add_right (k : ℂ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (a p : EuclideanSpace ℝ (Fin 2)) :
    helmholtzPdeOp k (fun q ↦ u (q + a)) p = helmholtzPdeOp k u (p + a) := by
  simp [helmholtzPdeOp, congrFun (TauCeti.laplacian_comp_add_right u a) p]

/-- Orthogonal/rotational invariance of `helmholtzPdeOp` under linear isometry equivalences. -/
theorem helmholtzPdeOp_comp_linearIsometryEquiv (k : ℂ)
    (l : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    helmholtzPdeOp k (u ∘ l) p = helmholtzPdeOp k u (l p) := by
  simp [helmholtzPdeOp, congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right l u) p]

/-- Full rigid-motion invariance of `helmholtzPdeOp` under affine isometry equivalences. -/
theorem helmholtzPdeOp_comp_affineIsometryEquiv (k : ℂ)
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    helmholtzPdeOp k (u ∘ e) p = helmholtzPdeOp k u (e p) := by
  simp [helmholtzPdeOp, congrFun (TauCeti.laplacian_comp_affineIsometryEquiv_right e u) p]

/-- Continuous linear map `(x, y) ↦ point2D x y` on `ℝ × ℝ`. -/
noncomputable def pairToPoint2DCLM : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e₁ + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₂

/-- Evaluation of `pairToPoint2DCLM` at `(x, y)`. -/
theorem pairToPoint2DCLM_apply (z : ℝ × ℝ) :
    pairToPoint2DCLM z = point2D z.1 z.2 := by
  simp [pairToPoint2DCLM, point2D_eq_smul_add]

/-- Continuity of `(x, y) ↦ point2D x y`. -/
theorem continuous_pairToPoint2D : Continuous fun z : ℝ × ℝ ↦ point2D z.1 z.2 := by
  have h : (fun z : ℝ × ℝ ↦ point2D z.1 z.2) = pairToPoint2DCLM :=
    funext fun z ↦ (pairToPoint2DCLM_apply z).symm
  exact h ▸ pairToPoint2DCLM.continuous

/-- Derivative of `s ↦ point2D s y` along `e₁`. -/
theorem hasDerivAt_point2D_left (x y : ℝ) :
    HasDerivAt (fun s ↦ point2D s y) e₁ x := by
  have h : (fun s : ℝ ↦ point2D s y) = fun s ↦ s • e₁ + y • e₂ :=
    funext fun s ↦ point2D_eq_smul_add s y
  simpa [h] using ((hasDerivAt_id x).smul_const e₁).add_const (y • e₂)

/-- Derivative of `t ↦ point2D x t` along `e₂`. -/
theorem hasDerivAt_point2D_right (x y : ℝ) :
    HasDerivAt (fun t ↦ point2D x t) e₂ y := by
  have h : (fun t : ℝ ↦ point2D x t) = fun t ↦ x • e₁ + t • e₂ :=
    funext fun t ↦ point2D_eq_smul_add x t
  simpa [h] using ((hasDerivAt_id y).smul_const e₂).const_add (x • e₁)

/-- For a `C²` complex field at `p`, the Laplacian `Δ u p` equals the sum of second directional
derivatives along the standard orthonormal basis vectors `e₁` and `e₂`. -/
theorem laplacian_eq_partial_sum {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u p) :
    Δ u p = normalDeriv (fun q ↦ normalDeriv u e₁ q) e₁ p +
      normalDeriv (fun q ↦ normalDeriv u e₂ q) e₂ p := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hf',
    Fin.sum_univ_two]
  simp [normalDeriv, e₁, e₂, EuclideanSpace.basisFun_apply]

/-- Horizontal directional derivative `normalDeriv u e₁` as a one-dimensional `x`-slice
derivative. -/
theorem normalDeriv_e₁_eq_slice_deriv {u : EuclideanSpace ℝ (Fin 2) → ℂ} {x y : ℝ}
    (hu : DifferentiableAt ℝ u (point2D x y)) :
    normalDeriv u e₁ (point2D x y) = deriv (fun s ↦ u (point2D s y)) x :=
  (hu.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_point2D_left x y)).deriv.symm

/-- Vertical directional derivative `normalDeriv u e₂` as a one-dimensional `y`-slice
derivative. -/
theorem normalDeriv_e₂_eq_slice_deriv {u : EuclideanSpace ℝ (Fin 2) → ℂ} {x y : ℝ}
    (hu : DifferentiableAt ℝ u (point2D x y)) :
    normalDeriv u e₂ (point2D x y) = deriv (fun t ↦ u (point2D x t)) y :=
  (hu.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_point2D_right x y)).deriv.symm

/-- Horizontal slice derivative `HasDerivAt` for `s ↦ u (point2D s y)`. -/
theorem hasDerivAt_slice_x {u : EuclideanSpace ℝ (Fin 2) → ℂ} {x y : ℝ}
    (hu : DifferentiableAt ℝ u (point2D x y)) :
    HasDerivAt (fun s ↦ u (point2D s y)) (normalDeriv u e₁ (point2D x y)) x :=
  hu.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_point2D_left x y)

/-- Vertical slice derivative `HasDerivAt` for `t ↦ u (point2D x t)`. -/
theorem hasDerivAt_slice_y {u : EuclideanSpace ℝ (Fin 2) → ℂ} {x y : ℝ}
    (hu : DifferentiableAt ℝ u (point2D x y)) :
    HasDerivAt (fun t ↦ u (point2D x t)) (normalDeriv u e₂ (point2D x y)) y :=
  hu.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_point2D_right x y)

/-- Horizontal slice second derivative `HasDerivAt` for `s ↦ normalDeriv u e₁ (point2D s y)`. -/
theorem hasDerivAt_normalDeriv_e₁_slice_x {u : EuclideanSpace ℝ (Fin 2) → ℂ} {x y : ℝ}
    (hu : ContDiffAt ℝ 2 u (point2D x y)) :
    HasDerivAt (fun s ↦ normalDeriv u e₁ (point2D s y))
      (normalDeriv (fun q ↦ normalDeriv u e₁ q) e₁ (point2D x y)) x := by
  have hclm : DifferentiableAt ℝ (fun q ↦ normalDeriv u e₁ q) (point2D x y) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const e₁)
  exact hclm.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_point2D_left x y)

/-- Vertical slice second derivative `HasDerivAt` for `t ↦ normalDeriv u e₂ (point2D x t)`. -/
theorem hasDerivAt_normalDeriv_e₂_slice_y {u : EuclideanSpace ℝ (Fin 2) → ℂ} {x y : ℝ}
    (hu : ContDiffAt ℝ 2 u (point2D x y)) :
    HasDerivAt (fun t ↦ normalDeriv u e₂ (point2D x t))
      (normalDeriv (fun q ↦ normalDeriv u e₂ q) e₂ (point2D x y)) y := by
  have hclm : DifferentiableAt ℝ (fun q ↦ normalDeriv u e₂ q) (point2D x y) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const e₂)
  exact hclm.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_point2D_right x y)

/-- Coordinate slice formula for the planar Laplacian: `Δ u (x, y) = ∂²_x u (x, y) + ∂²_y u (x, y)`
for any function `C²` at `(x, y)`. -/
theorem laplacian_eq_slice_deriv_sum {u : EuclideanSpace ℝ (Fin 2) → ℂ} {x y : ℝ}
    (hu : ContDiffAt ℝ 2 u (point2D x y)) :
    Δ u (point2D x y) =
      deriv (deriv (fun s ↦ u (point2D s y))) x +
        deriv (deriv (fun t ↦ u (point2D x t))) y := by
  rw [laplacian_eq_partial_sum hu]
  have hud : ∀ᶠ q in 𝓝 (point2D x y), DifferentiableAt ℝ u q :=
    (hu.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
  have hx_ev : deriv (fun s ↦ u (point2D s y)) =ᶠ[𝓝 x]
      fun s ↦ normalDeriv u e₁ (point2D s y) := by
    filter_upwards [(hasDerivAt_point2D_left x y).continuousAt.eventually hud] with s hs
    exact (normalDeriv_e₁_eq_slice_deriv hs).symm
  have hy_ev : deriv (fun t ↦ u (point2D x t)) =ᶠ[𝓝 y]
      fun t ↦ normalDeriv u e₂ (point2D x t) := by
    filter_upwards [(hasDerivAt_point2D_right x y).continuousAt.eventually hud] with t ht
    exact (normalDeriv_e₂_eq_slice_deriv ht).symm
  rw [hx_ev.deriv_eq, hy_ev.deriv_eq,
    (hasDerivAt_normalDeriv_e₁_slice_x hu).deriv,
    (hasDerivAt_normalDeriv_e₂_slice_y hu).deriv]

/-- Open `ContDiffOn 2` neighborhood containing `closedRect a b c d`. -/
theorem exists_isOpen_contDiffOn_of_closedRect {a b c d : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ∀ p ∈ closedRect a b c d, ContDiffAt ℝ 2 u p) :
    ∃ W : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen W ∧ closedRect a b c d ⊆ W ∧ ContDiffOn ℝ 2 u W :=
  ⟨interior {q | ContDiffAt ℝ 2 u q}, isOpen_interior,
    fun p hp ↦ mem_interior_iff_mem_nhds.mpr ((hu p hp).eventually (by simp)),
    fun _ hq ↦ (interior_subset hq).contDiffWithinAt⟩

/-- Joint continuity on `closedRect` of `u`, its first and second coordinate derivatives, and
`Δ u`. -/
theorem contDiffOn_closedRect_of_contDiffAt {a b c d : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ∀ p ∈ closedRect a b c d, ContDiffAt ℝ 2 u p) :
    ContinuousOn u (closedRect a b c d) ∧
      ContinuousOn (fun q ↦ normalDeriv u e₁ q) (closedRect a b c d) ∧
      ContinuousOn (fun q ↦ normalDeriv u e₂ q) (closedRect a b c d) ∧
      ContinuousOn (fun q ↦ normalDeriv (fun r ↦ normalDeriv u e₁ r) e₁ q) (closedRect a b c d) ∧
      ContinuousOn (fun q ↦ normalDeriv (fun r ↦ normalDeriv u e₂ r) e₂ q) (closedRect a b c d) ∧
      ContinuousOn (Δ u) (closedRect a b c d) := by
  obtain ⟨W, hWo, hsub, huW⟩ := exists_isOpen_contDiffOn_of_closedRect hu
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ u) W := huW.fderiv_of_isOpen hWo (by norm_num)
  have he1 : ContDiffOn ℝ 1 (fun q ↦ normalDeriv u e₁ q) W := hf1.clm_apply contDiffOn_const
  have he2 : ContDiffOn ℝ 1 (fun q ↦ normalDeriv u e₂ q) W := hf1.clm_apply contDiffOn_const
  refine ⟨huW.continuousOn.mono hsub, he1.continuousOn.mono hsub, he2.continuousOn.mono hsub,
    ((he1.continuousOn_fderiv_of_isOpen hWo le_rfl).clm_apply continuousOn_const).mono hsub,
    ((he2.continuousOn_fderiv_of_isOpen hWo le_rfl).clm_apply continuousOn_const).mono hsub,
    (huW.continuousOn_laplacian hWo).mono hsub⟩

/-- Extension of continuous equality from `openRect` to `closedRect`. -/
theorem eqOn_closedRect_of_openRect {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁)
    {E : Type*} [MetricSpace E] {f g : EuclideanSpace ℝ (Fin 2) → E}
    (hf : ContinuousOn f (closedRect x₀ x₁ y₀ y₁))
    (hg : ContinuousOn g (closedRect x₀ x₁ y₀ y₁))
    (heq : ∀ p ∈ openRect x₀ x₁ y₀ y₁, f p = g p) :
    ∀ p ∈ closedRect x₀ x₁ y₀ y₁, f p = g p := by
  intro p hp
  by_contra hne
  have hpos : 0 < dist (f p) (g p) := dist_pos.mpr hne
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousOn_iff.mp hf p hp _ (half_pos hpos)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousOn_iff.mp hg p hp _ (half_pos hpos)
  have hp_cl : p ∈ closure (openRect x₀ x₁ y₀ y₁) := by
    rwa [closure_openRect_eq_closedRect hx hy]
  obtain ⟨q, hq_open, hq_dist⟩ := Metric.mem_closure_iff.mp hp_cl (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  rw [dist_comm] at hq_dist
  have hqc := openRect_subset_closedRect x₀ x₁ y₀ y₁ hq_open
  have hd1 := hb₁ q hqc (lt_of_lt_of_le hq_dist (min_le_left _ _))
  have hd2 := hb₂ q hqc (lt_of_lt_of_le hq_dist (min_le_right _ _))
  have htri := dist_triangle_left (f p) (g p) (f q)
  rw [heq q hq_open] at hd1 htri
  linarith

/-- Continuity of `x ↦ ∫ y in c..d, F x y` for jointly continuous `F` on `[a, b] × [c, d]`. -/
theorem continuousOn_intervalIntegral_of_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {F : ℝ → ℝ → E}
    (hF : ContinuousOn F.uncurry (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun x ↦ ∫ y in c..d, F x y) (Icc a b) := by
  let projPair : ℝ × ℝ → ℝ × ℝ := fun z ↦ (projIcc a b hab z.1, projIcc c d hcd z.2)
  have hproj_cont : Continuous projPair :=
    ((continuous_subtype_val.comp (continuous_projIcc (a := a) (b := b) (h := hab))).comp
      continuous_fst).prodMk
    ((continuous_subtype_val.comp (continuous_projIcc (a := c) (b := d) (h := hcd))).comp
      continuous_snd)
  let Fext : ℝ × ℝ → E := F.uncurry ∘ projPair
  have hFext_cont : Continuous Fext :=
    hF.comp_continuous hproj_cont fun z ↦ ⟨(projIcc a b hab z.1).2, (projIcc c d hcd z.2).2⟩
  have hparam : Continuous fun x ↦ ∫ y in c..d, Fext (x, y) :=
    contDiff_zero.mp ((contDiff_zero.mpr hFext_cont).parametric_intervalIntegral (n := 0))
  refine hparam.continuousOn.congr fun x hx ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hcd] at hy
  simp only [Fext, projPair, Function.comp_apply, Function.uncurry_apply_pair,
    projIcc_of_mem hab hx, projIcc_of_mem hcd hy]

private lemma continuousOn_slice_y {α : Type*} [TopologicalSpace α]
    {a b c d : ℝ} {F : ℝ → ℝ → α}
    (hF : ContinuousOn F.uncurry (Icc a b ×ˢ Icc c d)) {x : ℝ} (hx : x ∈ Icc a b) :
    ContinuousOn (F x) (Icc c d) :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨hx, hy⟩

private lemma continuousOn_uncurry_swap {α : Type*} [TopologicalSpace α]
    {a b c d : ℝ} {F : ℝ → ℝ → α}
    (hF : ContinuousOn F.uncurry (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (Function.uncurry fun y x ↦ F x y) (Icc c d ×ˢ Icc a b) := by
  have heq : (Function.uncurry fun y x ↦ F x y) = F.uncurry ∘ Prod.swap :=
    funext fun ⟨_, _⟩ ↦ rfl
  rw [heq]
  exact hF.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩

private lemma intervalIntegral_swap_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → E} (hF : ContinuousOn F.uncurry (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint_ioc : IntegrableOn F.uncurry (Ioc a b ×ˢ Ioc c d)
      ((volume : Measure ℝ).prod volume) :=
    (hF.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  apply MeasureTheory.integral_integral_swap
  simpa [IntegrableOn, Measure.prod_restrict (Ioc a b) (Ioc c d)] using hint_ioc

/-- A continuous function on `[a, b]` (`a < b`) vanishing a.e. on `(a, b]` vanishes everywhere. -/
theorem eqOn_zero_Icc_of_ae_restrict_Ioc {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a < b) {g : ℝ → E} (hg : ContinuousOn g (Icc a b))
    (hae : g =ᵐ[volume.restrict (Ioc a b)] 0) :
    ∀ x ∈ Icc a b, g x = 0 := by
  intro x₀ hx₀
  by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hg x₀ hx₀
    (‖g x₀‖ / 2) (half_pos (norm_pos_iff.mpr hne))
  let l := max a (x₀ - δ / 2)
  let r := min b (x₀ + δ / 2)
  have hlr : l < r := by
    simp only [l, r, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx₀.2]⟩, ⟨by linarith [hx₀.1], by linarith⟩⟩
  have hsub_ioc : Ioc l r ⊆ Ioc a b := Ioc_subset_Ioc (le_max_left _ _) (min_le_left _ _)
  have hnz_on : ∀ x ∈ Ioc l r, g x ≠ 0 := by
    intro x hx hgx
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [lt_of_le_of_lt (le_max_right a (x₀ - δ / 2)) hx.1],
        by linarith [le_trans hx.2 (min_le_right b (x₀ + δ / 2))]⟩
    have hlt := hball x (Ioc_subset_Icc_self (hsub_ioc hx)) hdist
    simp only [hgx, dist_zero_left] at hlt
    linarith [norm_nonneg (g x₀)]
  have hfalse : ∀ᵐ x ∂volume.restrict (Ioc l r), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_ioc hae,
      ae_restrict_mem measurableSet_Ioc] with x hx₀' hxm
    exact hnz_on x hxm hx₀'
  have hmeas_zero : volume (Ioc l r) = 0 := by
    simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using
      ae_iff.mp hfalse
  rw [Real.volume_Ioc] at hmeas_zero
  linarith [ENNReal.ofReal_eq_zero.mp hmeas_zero]

/-- A nonnegative continuous function on `[a, b]` (`a < b`) with zero interval integral vanishes
everywhere on `[a, b]`. -/
theorem eq_zero_on_Icc_of_intervalIntegral_eq_zero {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) (hnn : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hint : ∫ x in a..b, g x = 0) :
    ∀ x ∈ Icc a b, g x = 0 := by
  rw [intervalIntegral.integral_of_le hab.le] at hint
  exact eqOn_zero_Icc_of_ae_restrict_Ioc hab hg <|
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hnn x (Ioc_subset_Icc_self hx))
      ((hg.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)).mp hint

/-- Interval integral of a function vanishing on `[[a, b]]` is zero. -/
theorem intervalIntegral_eq_zero_of_forall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {g : ℝ → E} (hg : ∀ x ∈ [[a, b]], g x = 0) :
    ∫ x in a..b, g x = 0 :=
  (intervalIntegral.integral_congr fun x hx ↦ hg x hx).trans intervalIntegral.integral_zero

private lemma intervalIntegrable_slice_x {E : Type*} [NormedAddCommGroup E]
    {a b c d : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → E}
    (hF : ContinuousOn F.uncurry (Icc a b ×ˢ Icc c d)) {y : ℝ} (hy : y ∈ Icc c d) :
    IntervalIntegrable (fun x ↦ F x y) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact continuousOn_slice_y (continuousOn_uncurry_swap hF) hy

private lemma intervalIntegrable_slice_y {E : Type*} [NormedAddCommGroup E]
    {a b c d : ℝ} (hcd : c ≤ d) {F : ℝ → ℝ → E}
    (hF : ContinuousOn F.uncurry (Icc a b ×ˢ Icc c d)) {x : ℝ} (hx : x ∈ Icc a b) :
    IntervalIntegrable (F x) volume c d := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hcd]
  exact continuousOn_slice_y hF hx

private lemma rect_ibp_slice_x {a b c d : ℝ} (hab : a ≤ b)
    {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hw : ∀ p ∈ closedRect a b c d, ContDiffAt ℝ 2 w p) {y : ℝ} (hy : y ∈ Icc c d) :
    (∫ x in a..b,
      starRingEnd ℂ (w (point2D x y)) *
        normalDeriv (fun r ↦ normalDeriv w e₁ r) e₁ (point2D x y)) =
    (starRingEnd ℂ (w (point2D b y)) * normalDeriv w e₁ (point2D b y) -
      starRingEnd ℂ (w (point2D a y)) * normalDeriv w e₁ (point2D a y)) -
    ∫ x in a..b, ((‖normalDeriv w e₁ (point2D x y)‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨_, hw1_c, _, hw11_c, _, _⟩ := contDiffOn_closedRect_of_contDiffAt hw
  have hcy : Continuous fun s : ℝ ↦ point2D s y :=
    continuous_pairToPoint2D.comp (continuous_id.prodMk continuous_const)
  have hu_d : ∀ x ∈ [[a, b]], HasDerivAt (fun s ↦ starRingEnd ℂ (w (point2D s y)))
      (starRingEnd ℂ (normalDeriv w e₁ (point2D x y))) x := fun x hx ↦ by
    rw [uIcc_of_le hab] at hx
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_slice_x ((hw _ ⟨hx.1, hx.2, hy.1, hy.2⟩).differentiableAt (by norm_num)))
  have hv_d : ∀ x ∈ [[a, b]], HasDerivAt (fun s ↦ normalDeriv w e₁ (point2D s y))
      (normalDeriv (fun r ↦ normalDeriv w e₁ r) e₁ (point2D x y)) x := fun x hx ↦ by
    rw [uIcc_of_le hab] at hx
    exact hasDerivAt_normalDeriv_e₁_slice_x (hw _ ⟨hx.1, hx.2, hy.1, hy.2⟩)
  have hu'i : IntervalIntegrable (fun s ↦ starRingEnd ℂ (normalDeriv w e₁ (point2D s y)))
      volume a b := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hab]
    exact Complex.continuous_conj.comp_continuousOn <|
      hw1_c.comp hcy.continuousOn fun s hs ↦ ⟨hs.1, hs.2, hy.1, hy.2⟩
  have hv'i : IntervalIntegrable
      (fun s ↦ normalDeriv (fun r ↦ normalDeriv w e₁ r) e₁ (point2D s y)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hab]
    exact hw11_c.comp hcy.continuousOn fun s hs ↦ ⟨hs.1, hs.2, hy.1, hy.2⟩
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_d hv_d hu'i hv'i]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [mul_comm, Complex.mul_conj']; norm_cast

private lemma rect_ibp_slice_y {a b c d : ℝ} (hcd : c ≤ d)
    {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hw : ∀ p ∈ closedRect a b c d, ContDiffAt ℝ 2 w p) {x : ℝ} (hx : x ∈ Icc a b) :
    (∫ y in c..d,
      starRingEnd ℂ (w (point2D x y)) *
        normalDeriv (fun r ↦ normalDeriv w e₂ r) e₂ (point2D x y)) =
    (starRingEnd ℂ (w (point2D x d)) * normalDeriv w e₂ (point2D x d) -
      starRingEnd ℂ (w (point2D x c)) * normalDeriv w e₂ (point2D x c)) -
    ∫ y in c..d, ((‖normalDeriv w e₂ (point2D x y)‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨_, _, hw2_c, _, hw22_c, _⟩ := contDiffOn_closedRect_of_contDiffAt hw
  have hcx : Continuous fun t : ℝ ↦ point2D x t :=
    continuous_pairToPoint2D.comp (continuous_const.prodMk continuous_id)
  have hu_d : ∀ y ∈ [[c, d]], HasDerivAt (fun t ↦ starRingEnd ℂ (w (point2D x t)))
      (starRingEnd ℂ (normalDeriv w e₂ (point2D x y))) y := fun y hy ↦ by
    rw [uIcc_of_le hcd] at hy
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_slice_y ((hw _ ⟨hx.1, hx.2, hy.1, hy.2⟩).differentiableAt (by norm_num)))
  have hv_d : ∀ y ∈ [[c, d]], HasDerivAt (fun t ↦ normalDeriv w e₂ (point2D x t))
      (normalDeriv (fun r ↦ normalDeriv w e₂ r) e₂ (point2D x y)) y := fun y hy ↦ by
    rw [uIcc_of_le hcd] at hy
    exact hasDerivAt_normalDeriv_e₂_slice_y (hw _ ⟨hx.1, hx.2, hy.1, hy.2⟩)
  have hu'i : IntervalIntegrable (fun t ↦ starRingEnd ℂ (normalDeriv w e₂ (point2D x t)))
      volume c d := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hcd]
    exact Complex.continuous_conj.comp_continuousOn <|
      hw2_c.comp hcx.continuousOn fun t ht ↦ ⟨hx.1, hx.2, ht.1, ht.2⟩
  have hv'i : IntervalIntegrable
      (fun t ↦ normalDeriv (fun r ↦ normalDeriv w e₂ r) e₂ (point2D x t)) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hcd]
    exact hw22_c.comp hcx.continuousOn fun t ht ↦ ⟨hx.1, hx.2, ht.1, ht.2⟩
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_d hv_d hu'i hv'i]
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [mul_comm, Complex.mul_conj']; norm_cast

/-- **Rectangular Green's First Identity** on `[a, b] × [c, d]` proved via 1D integration by parts
(`intervalIntegral.integral_mul_deriv_eq_deriv_mul`) along horizontal and vertical slices. -/
theorem rect_green_first_identity {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hw : ∀ p ∈ closedRect a b c d, ContDiffAt ℝ 2 w p) :
    (∫ x in a..b, ∫ y in c..d, starRingEnd ℂ (w (point2D x y)) * Δ w (point2D x y)) =
      (∫ y in c..d,
        (starRingEnd ℂ (w (point2D b y)) * normalDeriv w e₁ (point2D b y) -
          starRingEnd ℂ (w (point2D a y)) * normalDeriv w e₁ (point2D a y))) +
      (∫ x in a..b,
        (starRingEnd ℂ (w (point2D x d)) * normalDeriv w e₂ (point2D x d) -
          starRingEnd ℂ (w (point2D x c)) * normalDeriv w e₂ (point2D x c))) -
      (∫ x in a..b, ∫ y in c..d,
        ((‖normalDeriv w e₁ (point2D x y)‖ ^ 2 +
          ‖normalDeriv w e₂ (point2D x y)‖ ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨hw_c, hw1_c, hw2_c, hw11_c, hw22_c, _⟩ := contDiffOn_closedRect_of_contDiffAt hw
  let S := Icc a b ×ˢ Icc c d
  have hpair : MapsTo (fun z : ℝ × ℝ ↦ point2D z.1 z.2) S (closedRect a b c d) :=
    fun z hz ↦ ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩
  have hcp : ContinuousOn (fun z : ℝ × ℝ ↦ point2D z.1 z.2) S :=
    continuous_pairToPoint2D.continuousOn
  let F₁ : ℝ → ℝ → ℂ := fun x y ↦
    starRingEnd ℂ (w (point2D x y)) *
      normalDeriv (fun r ↦ normalDeriv w e₁ r) e₁ (point2D x y)
  let F₂ : ℝ → ℝ → ℂ := fun x y ↦
    starRingEnd ℂ (w (point2D x y)) *
      normalDeriv (fun r ↦ normalDeriv w e₂ r) e₂ (point2D x y)
  let G₁ : ℝ → ℝ → ℂ := fun x y ↦ ((‖normalDeriv w e₁ (point2D x y)‖ ^ 2 : ℝ) : ℂ)
  let G₂ : ℝ → ℝ → ℂ := fun x y ↦ ((‖normalDeriv w e₂ (point2D x y)‖ ^ 2 : ℝ) : ℂ)
  let B₁ : ℝ → ℝ → ℂ := fun x y ↦ starRingEnd ℂ (w (point2D x y)) * normalDeriv w e₁ (point2D x y)
  let B₂ : ℝ → ℝ → ℂ := fun x y ↦ starRingEnd ℂ (w (point2D x y)) * normalDeriv w e₂ (point2D x y)
  have hF₁_c : ContinuousOn F₁.uncurry S :=
    (Complex.continuous_conj.comp_continuousOn (hw_c.comp hcp hpair)).mul (hw11_c.comp hcp hpair)
  have hF₂_c : ContinuousOn F₂.uncurry S :=
    (Complex.continuous_conj.comp_continuousOn (hw_c.comp hcp hpair)).mul (hw22_c.comp hcp hpair)
  have hG₁_c : ContinuousOn G₁.uncurry S := Complex.continuous_ofReal.comp_continuousOn <|
    (continuous_norm.comp_continuousOn (hw1_c.comp hcp hpair)).pow 2
  have hG₂_c : ContinuousOn G₂.uncurry S := Complex.continuous_ofReal.comp_continuousOn <|
    (continuous_norm.comp_continuousOn (hw2_c.comp hcp hpair)).pow 2
  have hB₁_c : ContinuousOn B₁.uncurry S :=
    (Complex.continuous_conj.comp_continuousOn (hw_c.comp hcp hpair)).mul (hw1_c.comp hcp hpair)
  have hB₂_c : ContinuousOn B₂.uncurry S :=
    (Complex.continuous_conj.comp_continuousOn (hw_c.comp hcp hpair)).mul (hw2_c.comp hcp hpair)
  have hsplit_inner : ∀ x ∈ Icc a b,
      (∫ y in c..d, starRingEnd ℂ (w (point2D x y)) * Δ w (point2D x y)) =
        (∫ y in c..d, F₁ x y) + (∫ y in c..d, F₂ x y) := fun x hx ↦ by
    have hcongr : ∀ y ∈ [[c, d]],
        starRingEnd ℂ (w (point2D x y)) * Δ w (point2D x y) = F₁ x y + F₂ x y := fun y hy ↦ by
      rw [uIcc_of_le hcd] at hy
      rw [laplacian_eq_partial_sum (hw _ ⟨hx.1, hx.2, hy.1, hy.2⟩), mul_add]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add (intervalIntegrable_slice_y hcd hF₁_c hx)
        (intervalIntegrable_slice_y hcd hF₂_c hx)]
  have hI_int {H : ℝ → ℝ → ℂ} (hH : ContinuousOn H.uncurry S) :
      IntervalIntegrable (fun x ↦ ∫ y in c..d, H x y) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hab]
    exact continuousOn_intervalIntegral_of_prod hab hcd hH
  rw [intervalIntegral.integral_congr (fun x hx ↦ hsplit_inner x (by rwa [uIcc_of_le hab] at hx)),
    intervalIntegral.integral_add (hI_int hF₁_c) (hI_int hF₂_c),
    intervalIntegral_swap_of_continuousOn hab hcd hF₁_c]
  have hbd1 : IntervalIntegrable (fun y ↦ B₁ b y - B₁ a y) volume c d :=
    (intervalIntegrable_slice_y hcd hB₁_c ⟨hab, le_rfl⟩).sub
      (intervalIntegrable_slice_y hcd hB₁_c ⟨le_rfl, hab⟩)
  have hg1 : IntervalIntegrable (fun y ↦ ∫ x in a..b, G₁ x y) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hcd]
    exact continuousOn_intervalIntegral_of_prod hcd hab (continuousOn_uncurry_swap hG₁_c)
  have hterm1 : (∫ y in c..d, ∫ x in a..b, F₁ x y) =
      (∫ y in c..d, (B₁ b y - B₁ a y)) - ∫ x in a..b, ∫ y in c..d, G₁ x y := by
    rw [intervalIntegral.integral_congr
      (fun y hy ↦ rect_ibp_slice_x hab hw (by rwa [uIcc_of_le hcd] at hy)),
      intervalIntegral.integral_sub hbd1 hg1,
      ← intervalIntegral_swap_of_continuousOn hab hcd hG₁_c]
  have hbd2 : IntervalIntegrable (fun x ↦ B₂ x d - B₂ x c) volume a b :=
    (intervalIntegrable_slice_x hab hB₂_c ⟨hcd, le_rfl⟩).sub
      (intervalIntegrable_slice_x hab hB₂_c ⟨le_rfl, hcd⟩)
  have hterm2 : (∫ x in a..b, ∫ y in c..d, F₂ x y) =
      (∫ x in a..b, (B₂ x d - B₂ x c)) - ∫ x in a..b, ∫ y in c..d, G₂ x y := by
    rw [intervalIntegral.integral_congr
      (fun x hx ↦ rect_ibp_slice_y hcd hw (by rwa [uIcc_of_le hab] at hx)),
      intervalIntegral.integral_sub hbd2 (hI_int hG₂_c)]
  have hGsum : (∫ x in a..b, ∫ y in c..d, G₁ x y) + (∫ x in a..b, ∫ y in c..d, G₂ x y) =
      ∫ x in a..b, ∫ y in c..d,
        ((‖normalDeriv w e₁ (point2D x y)‖ ^ 2 +
          ‖normalDeriv w e₂ (point2D x y)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_add (hI_int hG₁_c) (hI_int hG₂_c)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab] at hx
    rw [← intervalIntegral.integral_add (intervalIntegrable_slice_y hcd hG₁_c hx)
      (intervalIntegrable_slice_y hcd hG₂_c hx)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp [G₁, G₂]
  rw [hterm1, hterm2]
  linear_combination -hGsum

/-! ### Section 3: Poisson Dirichlet BVP & Two-Subdomain Coupled Formulation -/

/-- Classical `C²` solution of the homogeneous-Dirichlet Poisson boundary value problem
`Δ u = f` in `openRect x₀ x₁ y₀ y₁`, `u = 0` on `rectBoundary x₀ x₁ y₀ y₁`. -/
structure IsPoissonDirichletSol (x₀ x₁ y₀ y₁ : ℝ)
    (f u : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop where
  reg : ∀ p ∈ closedRect x₀ x₁ y₀ y₁, ContDiffAt ℝ 2 u p
  pde : ∀ p ∈ openRect x₀ x₁ y₀ y₁, Δ u p = f p
  bc : ∀ p ∈ rectBoundary x₀ x₁ y₀ y₁, u p = 0

/-- Classical `C²` solution of the coupled two-subdomain non-overlapping Poisson formulation
on `Ω₁ = openRect x₀ x₁ y₀ y₁` and `Ω₂ = openRect x₁ x₂ y₀ y₁` with trace and normal-flux
continuity across `interfaceSeg x₁ y₀ y₁`. -/
structure IsTwoDomainPoissonSol (x₀ x₁ x₂ y₀ y₁ : ℝ)
    (f u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop where
  reg₁ : ∀ p ∈ closedRect x₀ x₁ y₀ y₁, ContDiffAt ℝ 2 u₁ p
  reg₂ : ∀ p ∈ closedRect x₁ x₂ y₀ y₁, ContDiffAt ℝ 2 u₂ p
  pde₁ : ∀ p ∈ openRect x₀ x₁ y₀ y₁, Δ u₁ p = f p
  bc₁ : ∀ p ∈ closedRect x₀ x₁ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁, u₁ p = 0
  pde₂ : ∀ p ∈ openRect x₁ x₂ y₀ y₁, Δ u₂ p = f p
  bc₂ : ∀ p ∈ closedRect x₁ x₂ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁, u₂ p = 0
  trace_eq : ∀ p ∈ interfaceSeg x₁ y₀ y₁, u₁ p = u₂ p
  flux_eq : ∀ p ∈ interfaceSeg x₁ y₀ y₁, normalDeriv u₁ n₁ p = -normalDeriv u₂ n₂ p

/-- Any classical `C²` solution `u` of the global Poisson Dirichlet problem on `[x₀, x₂] × [y₀, y₁]`
restricts to `(u, u)` solving `IsTwoDomainPoissonSol`. -/
theorem IsPoissonDirichletSol.toTwoDomainPoissonSol {x₀ x₁ x₂ y₀ y₁ : ℝ}
    {f u : EuclideanSpace ℝ (Fin 2) → ℂ} (hx₀ : x₀ ≤ x₁) (hx₂ : x₁ ≤ x₂)
    (hu : IsPoissonDirichletSol x₀ x₂ y₀ y₁ f u) :
    IsTwoDomainPoissonSol x₀ x₁ x₂ y₀ y₁ f u u where
  reg₁ p hp := hu.reg p ⟨hp.1, hp.2.1.trans hx₂, hp.2.2.1, hp.2.2.2⟩
  reg₂ p hp := hu.reg p ⟨hx₀.trans hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  pde₁ p hp := hu.pde p ⟨hp.1, hp.2.1.trans_le hx₂, hp.2.2.1, hp.2.2.2⟩
  bc₁ _ hp := hu.bc _ hp.2
  pde₂ p hp := hu.pde p ⟨hx₀.trans_lt hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  bc₂ _ hp := hu.bc _ hp.2
  trace_eq _ _ := rfl
  flux_eq _ _ := by simp [n₂_eq_neg_n₁]

/-- Vanishing Dirichlet energy on `[a, b] × [c, d]` together with vanishing bottom trace
`w(x, c) = 0` forces `w = 0` everywhere on `closedRect a b c d`. -/
theorem eq_zero_closedRect_of_energy_eq_zero {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hw : ∀ p ∈ closedRect a b c d, ContDiffAt ℝ 2 w p)
    (hbot : ∀ x ∈ Icc a b, w (point2D x c) = 0)
    (henergy : (∫ x in a..b, ∫ y in c..d,
      (‖normalDeriv w e₁ (point2D x y)‖ ^ 2 +
        ‖normalDeriv w e₂ (point2D x y)‖ ^ 2 : ℝ)) = 0) :
    ∀ p ∈ closedRect a b c d, w p = 0 := by
  obtain ⟨_, hw1_c, hw2_c, _, _, _⟩ := contDiffOn_closedRect_of_contDiffAt hw
  have hpair : MapsTo (fun z : ℝ × ℝ ↦ point2D z.1 z.2) (Icc a b ×ˢ Icc c d)
      (closedRect a b c d) := fun z hz ↦ ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩
  have hcp : ContinuousOn (fun z : ℝ × ℝ ↦ point2D z.1 z.2) (Icc a b ×ˢ Icc c d) :=
    continuous_pairToPoint2D.continuousOn
  let E : ℝ → ℝ → ℝ := fun x y ↦
    ‖normalDeriv w e₁ (point2D x y)‖ ^ 2 + ‖normalDeriv w e₂ (point2D x y)‖ ^ 2
  have hE_c : ContinuousOn E.uncurry (Icc a b ×ˢ Icc c d) :=
    ((continuous_norm.comp_continuousOn (hw1_c.comp hcp hpair)).pow 2).add
      ((continuous_norm.comp_continuousOn (hw2_c.comp hcp hpair)).pow 2)
  have hE_slice := eq_zero_on_Icc_of_intervalIntegral_eq_zero hab
    (continuousOn_intervalIntegral_of_prod hab.le hcd.le hE_c)
    (fun _ _ ↦ intervalIntegral.integral_nonneg hcd.le fun _ _ ↦ by positivity) henergy
  have hgrad2 : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, normalDeriv w e₂ (point2D x y) = 0 := by
    intro x hx y hy
    have hExy := eq_zero_on_Icc_of_intervalIntegral_eq_zero hcd
      (continuousOn_slice_y hE_c hx) (fun _ _ ↦ by positivity) (hE_slice x hx) y hy
    have h2 : ‖normalDeriv w e₂ (point2D x y)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖normalDeriv w e₁ (point2D x y)‖,
        sq_nonneg ‖normalDeriv w e₂ (point2D x y)‖, hExy]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  intro p hp
  have hd0 : ∀ s ∈ Icc c (p 1),
      HasDerivWithinAt (fun t ↦ w (point2D (p 0) t)) 0 (Icc c (p 1)) s := fun s hs ↦ by
    have hd := hasDerivAt_slice_y
      ((hw (point2D (p 0) s) ⟨hp.1, hp.2.1, hs.1, hs.2.trans hp.2.2.2⟩).differentiableAt
        (by norm_num))
    rw [hgrad2 (p 0) ⟨hp.1, hp.2.1⟩ s ⟨hs.1, hs.2.trans hp.2.2.2⟩] at hd
    exact hd.hasDerivWithinAt
  have hconst := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd0
    (fun _ _ ↦ norm_zero.le) (convex_Icc c (p 1)) ⟨le_rfl, hp.2.2.1⟩ ⟨hp.2.2.1, le_rfl⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  rw [← point2D_eta p, hconst, hbot (p 0) ⟨hp.1, hp.2.1⟩]

/-- Uniqueness of classical `C²` solutions `(u₁, u₂)` of the coupled two-subdomain Poisson
formulation `IsTwoDomainPoissonSol` on `[x₀, x₁] × [y₀, y₁]` and `[x₁, x₂] × [y₀, y₁]`. -/
theorem IsTwoDomainPoissonSol.unique {x₀ x₁ x₂ y₀ y₁ : ℝ}
    (hx₁ : x₀ < x₁) (hx₂ : x₁ < x₂) (hy : y₀ < y₁)
    {f u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : IsTwoDomainPoissonSol x₀ x₁ x₂ y₀ y₁ f u₁ u₂)
    (hv : IsTwoDomainPoissonSol x₀ x₁ x₂ y₀ y₁ f v₁ v₂) :
    (∀ p ∈ closedRect x₀ x₁ y₀ y₁, u₁ p = v₁ p) ∧
      (∀ p ∈ closedRect x₁ x₂ y₀ y₁, u₂ p = v₂ p) := by
  let w₁ : EuclideanSpace ℝ (Fin 2) → ℂ := u₁ - v₁
  let w₂ : EuclideanSpace ℝ (Fin 2) → ℂ := u₂ - v₂
  have hw₁_reg : ∀ p ∈ closedRect x₀ x₁ y₀ y₁, ContDiffAt ℝ 2 w₁ p :=
    fun p hp ↦ (hu.reg₁ p hp).sub (hv.reg₁ p hp)
  have hw₂_reg : ∀ p ∈ closedRect x₁ x₂ y₀ y₁, ContDiffAt ℝ 2 w₂ p :=
    fun p hp ↦ (hu.reg₂ p hp).sub (hv.reg₂ p hp)
  obtain ⟨_, _, _, _, _, hw₁Δ_c⟩ := contDiffOn_closedRect_of_contDiffAt hw₁_reg
  obtain ⟨_, _, _, _, _, hw₂Δ_c⟩ := contDiffOn_closedRect_of_contDiffAt hw₂_reg
  have hw₁_pde : ∀ p ∈ closedRect x₀ x₁ y₀ y₁, Δ w₁ p = 0 :=
    eqOn_closedRect_of_openRect hx₁ hy hw₁Δ_c continuousOn_const fun q hq ↦ by
      have hqc := openRect_subset_closedRect x₀ x₁ y₀ y₁ hq
      rw [(hu.reg₁ q hqc).laplacian_sub (hv.reg₁ q hqc), hu.pde₁ q hq, hv.pde₁ q hq, sub_self]
  have hw₂_pde : ∀ p ∈ closedRect x₁ x₂ y₀ y₁, Δ w₂ p = 0 :=
    eqOn_closedRect_of_openRect hx₂ hy hw₂Δ_c continuousOn_const fun q hq ↦ by
      have hqc := openRect_subset_closedRect x₁ x₂ y₀ y₁ hq
      rw [(hu.reg₂ q hqc).laplacian_sub (hv.reg₂ q hqc), hu.pde₂ q hq, hv.pde₂ q hq, sub_self]
  have hgreen₁ := rect_green_first_identity hx₁.le hy.le hw₁_reg
  have hgreen₂ := rect_green_first_identity hx₂.le hy.le hw₂_reg
  have hlhs₁ : (∫ x in x₀..x₁, ∫ y in y₀..y₁,
      starRingEnd ℂ (w₁ (point2D x y)) * Δ w₁ (point2D x y)) = 0 :=
    intervalIntegral_eq_zero_of_forall fun x hx' ↦ intervalIntegral_eq_zero_of_forall fun y hy' ↦ by
      rw [uIcc_of_le hx₁.le] at hx'; rw [uIcc_of_le hy.le] at hy'
      rw [hw₁_pde _ ⟨hx'.1, hx'.2, hy'.1, hy'.2⟩, mul_zero]
  have hlhs₂ : (∫ x in x₁..x₂, ∫ y in y₀..y₁,
      starRingEnd ℂ (w₂ (point2D x y)) * Δ w₂ (point2D x y)) = 0 :=
    intervalIntegral_eq_zero_of_forall fun x hx' ↦ intervalIntegral_eq_zero_of_forall fun y hy' ↦ by
      rw [uIcc_of_le hx₂.le] at hx'; rw [uIcc_of_le hy.le] at hy'
      rw [hw₂_pde _ ⟨hx'.1, hx'.2, hy'.1, hy'.2⟩, mul_zero]
  have hx₀_zero : ∀ y ∈ Icc y₀ y₁, w₁ (point2D x₀ y) = 0 := fun y hy' ↦ by
    have hp : point2D x₀ y ∈ closedRect x₀ x₁ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁ :=
      ⟨⟨le_rfl, hx₁.le, hy'.1, hy'.2⟩, mem_rectBoundary_iff.mpr
        ⟨⟨le_rfl, (hx₁.trans hx₂).le, hy'.1, hy'.2⟩, Or.inl rfl⟩⟩
    simp [w₁, hu.bc₁ _ hp, hv.bc₁ _ hp]
  have hx₂_zero : ∀ y ∈ Icc y₀ y₁, w₂ (point2D x₂ y) = 0 := fun y hy' ↦ by
    have hp : point2D x₂ y ∈ closedRect x₁ x₂ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁ :=
      ⟨⟨hx₂.le, le_rfl, hy'.1, hy'.2⟩, mem_rectBoundary_iff.mpr
        ⟨⟨(hx₁.trans hx₂).le, le_rfl, hy'.1, hy'.2⟩, Or.inr (Or.inl rfl)⟩⟩
    simp [w₂, hu.bc₂ _ hp, hv.bc₂ _ hp]
  have hy₁_bot : ∀ x ∈ Icc x₀ x₁, w₁ (point2D x y₀) = 0 := fun x hx' ↦ by
    have hp : point2D x y₀ ∈ closedRect x₀ x₁ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁ :=
      ⟨⟨hx'.1, hx'.2, le_rfl, hy.le⟩, mem_rectBoundary_iff.mpr
        ⟨⟨hx'.1, hx'.2.trans hx₂.le, le_rfl, hy.le⟩, Or.inr (Or.inr (Or.inl rfl))⟩⟩
    simp [w₁, hu.bc₁ _ hp, hv.bc₁ _ hp]
  have hy₂_bot : ∀ x ∈ Icc x₁ x₂, w₂ (point2D x y₀) = 0 := fun x hx' ↦ by
    have hp : point2D x y₀ ∈ closedRect x₁ x₂ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁ :=
      ⟨⟨hx'.1, hx'.2, le_rfl, hy.le⟩, mem_rectBoundary_iff.mpr
        ⟨⟨hx₁.le.trans hx'.1, hx'.2, le_rfl, hy.le⟩, Or.inr (Or.inr (Or.inl rfl))⟩⟩
    simp [w₂, hu.bc₂ _ hp, hv.bc₂ _ hp]
  have hy₁_bd : (∫ x in x₀..x₁,
      (starRingEnd ℂ (w₁ (point2D x y₁)) * normalDeriv w₁ e₂ (point2D x y₁) -
        starRingEnd ℂ (w₁ (point2D x y₀)) * normalDeriv w₁ e₂ (point2D x y₀))) = 0 :=
    intervalIntegral_eq_zero_of_forall fun x hx' ↦ by
      rw [uIcc_of_le hx₁.le] at hx'
      have htop : point2D x y₁ ∈ closedRect x₀ x₁ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁ :=
        ⟨⟨hx'.1, hx'.2, hy.le, le_rfl⟩, mem_rectBoundary_iff.mpr
          ⟨⟨hx'.1, hx'.2.trans hx₂.le, hy.le, le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩⟩
      simp [w₁, hu.bc₁ _ htop, hv.bc₁ _ htop, hy₁_bot x hx']
  have hy₂_bd : (∫ x in x₁..x₂,
      (starRingEnd ℂ (w₂ (point2D x y₁)) * normalDeriv w₂ e₂ (point2D x y₁) -
        starRingEnd ℂ (w₂ (point2D x y₀)) * normalDeriv w₂ e₂ (point2D x y₀))) = 0 :=
    intervalIntegral_eq_zero_of_forall fun x hx' ↦ by
      rw [uIcc_of_le hx₂.le] at hx'
      have htop : point2D x y₁ ∈ closedRect x₁ x₂ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁ :=
        ⟨⟨hx'.1, hx'.2, hy.le, le_rfl⟩, mem_rectBoundary_iff.mpr
          ⟨⟨hx₁.le.trans hx'.1, hx'.2, hy.le, le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩⟩
      simp [w₂, hu.bc₂ _ htop, hv.bc₂ _ htop, hy₂_bot x hx']
  have hintf : (∫ y in y₀..y₁,
      (starRingEnd ℂ (w₁ (point2D x₁ y)) * normalDeriv w₁ e₁ (point2D x₁ y) -
        starRingEnd ℂ (w₁ (point2D x₀ y)) * normalDeriv w₁ e₁ (point2D x₀ y))) +
      (∫ y in y₀..y₁,
        (starRingEnd ℂ (w₂ (point2D x₂ y)) * normalDeriv w₂ e₁ (point2D x₂ y) -
          starRingEnd ℂ (w₂ (point2D x₁ y)) * normalDeriv w₂ e₁ (point2D x₁ y))) = 0 := by
    have hc1 : ∀ y ∈ [[y₀, y₁]],
        starRingEnd ℂ (w₁ (point2D x₁ y)) * normalDeriv w₁ e₁ (point2D x₁ y) -
          starRingEnd ℂ (w₁ (point2D x₀ y)) * normalDeriv w₁ e₁ (point2D x₀ y) =
        starRingEnd ℂ (w₂ (point2D x₁ y)) * normalDeriv w₂ e₁ (point2D x₁ y) := fun y hy' ↦ by
      rw [uIcc_of_le hy.le] at hy'
      have hseg : point2D x₁ y ∈ interfaceSeg x₁ y₀ y₁ := ⟨rfl, hy'.1, hy'.2⟩
      have hp1 : point2D x₁ y ∈ closedRect x₀ x₁ y₀ y₁ := ⟨hx₁.le, le_rfl, hy'.1, hy'.2⟩
      have hp2 : point2D x₁ y ∈ closedRect x₁ x₂ y₀ y₁ := ⟨le_rfl, hx₂.le, hy'.1, hy'.2⟩
      have htr : w₁ (point2D x₁ y) = w₂ (point2D x₁ y) := by
        simp [w₁, w₂, hu.trace_eq _ hseg, hv.trace_eq _ hseg]
      have hd1 := fderiv_sub
        ((hu.reg₁ _ hp1).differentiableAt (by norm_num))
        ((hv.reg₁ _ hp1).differentiableAt (by norm_num))
      have hd2 := fderiv_sub
        ((hu.reg₂ _ hp2).differentiableAt (by norm_num))
        ((hv.reg₂ _ hp2).differentiableAt (by norm_num))
      have hu_f : fderiv ℝ u₁ (point2D x₁ y) e₁ = fderiv ℝ u₂ (point2D x₁ y) e₁ := by
        simpa [normalDeriv, n₁, n₂] using hu.flux_eq _ hseg
      have hv_f : fderiv ℝ v₁ (point2D x₁ y) e₁ = fderiv ℝ v₂ (point2D x₁ y) e₁ := by
        simpa [normalDeriv, n₁, n₂] using hv.flux_eq _ hseg
      have hfl : normalDeriv w₁ e₁ (point2D x₁ y) = normalDeriv w₂ e₁ (point2D x₁ y) := by
        simp [w₁, w₂, normalDeriv, hd1, hd2, hu_f, hv_f]
      simp [hx₀_zero y hy', htr, hfl]
    have hc2 : ∀ y ∈ [[y₀, y₁]],
        starRingEnd ℂ (w₂ (point2D x₂ y)) * normalDeriv w₂ e₁ (point2D x₂ y) -
          starRingEnd ℂ (w₂ (point2D x₁ y)) * normalDeriv w₂ e₁ (point2D x₁ y) =
        -(starRingEnd ℂ (w₂ (point2D x₁ y)) * normalDeriv w₂ e₁ (point2D x₁ y)) := fun y hy' ↦ by
      rw [uIcc_of_le hy.le] at hy'; simp [hx₂_zero y hy']
    rw [intervalIntegral.integral_congr hc1, intervalIntegral.integral_congr hc2,
      intervalIntegral.integral_neg, add_neg_cancel]
  rw [hlhs₁, hy₁_bd, add_zero] at hgreen₁
  rw [hlhs₂, hy₂_bd, add_zero] at hgreen₂
  have hsum :
      (∫ x in x₀..x₁, ∫ y in y₀..y₁,
        ((‖normalDeriv w₁ e₁ (point2D x y)‖ ^ 2 +
          ‖normalDeriv w₁ e₂ (point2D x y)‖ ^ 2 : ℝ) : ℂ)) +
      (∫ x in x₁..x₂, ∫ y in y₀..y₁,
        ((‖normalDeriv w₂ e₁ (point2D x y)‖ ^ 2 +
          ‖normalDeriv w₂ e₂ (point2D x y)‖ ^ 2 : ℝ) : ℂ)) = 0 := by
    linear_combination hintf + hgreen₁ + hgreen₂
  simp_rw [intervalIntegral.integral_ofReal] at hsum
  have henergy_sum :
      (∫ x in x₀..x₁, ∫ y in y₀..y₁,
        (‖normalDeriv w₁ e₁ (point2D x y)‖ ^ 2 +
          ‖normalDeriv w₁ e₂ (point2D x y)‖ ^ 2 : ℝ)) +
      (∫ x in x₁..x₂, ∫ y in y₀..y₁,
        (‖normalDeriv w₂ e₁ (point2D x y)‖ ^ 2 +
          ‖normalDeriv w₂ e₂ (point2D x y)‖ ^ 2 : ℝ)) = 0 := by
    simpa only [Complex.add_re, Complex.zero_re, Complex.ofReal_re] using congrArg Complex.re hsum
  have he₁_nn : 0 ≤ ∫ x in x₀..x₁, ∫ y in y₀..y₁,
      (‖normalDeriv w₁ e₁ (point2D x y)‖ ^ 2 + ‖normalDeriv w₁ e₂ (point2D x y)‖ ^ 2 : ℝ) :=
    intervalIntegral.integral_nonneg hx₁.le fun _ _ ↦
      intervalIntegral.integral_nonneg hy.le fun _ _ ↦ by positivity
  have he₂_nn : 0 ≤ ∫ x in x₁..x₂, ∫ y in y₀..y₁,
      (‖normalDeriv w₂ e₁ (point2D x y)‖ ^ 2 + ‖normalDeriv w₂ e₂ (point2D x y)‖ ^ 2 : ℝ) :=
    intervalIntegral.integral_nonneg hx₂.le fun _ _ ↦
      intervalIntegral.integral_nonneg hy.le fun _ _ ↦ by positivity
  exact ⟨fun p hp ↦ sub_eq_zero.mp <|
      eq_zero_closedRect_of_energy_eq_zero hx₁ hy hw₁_reg hy₁_bot
        (by linarith [henergy_sum, he₁_nn, he₂_nn]) p hp,
    fun p hp ↦ sub_eq_zero.mp <|
      eq_zero_closedRect_of_energy_eq_zero hx₂ hy hw₂_reg hy₂_bot
        (by linarith [henergy_sum, he₁_nn, he₂_nn]) p hp⟩

/-- Uniqueness of classical `C²` solutions of `IsPoissonDirichletSol` on `[x₀, x₂] × [y₀, y₁]`
(`x₀ < x₂`, `y₀ < y₁`), proved via 2D rectangular integration by parts. -/
theorem IsPoissonDirichletSol.unique {x₀ x₂ y₀ y₁ : ℝ} (hx : x₀ < x₂) (hy : y₀ < y₁)
    {f u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : IsPoissonDirichletSol x₀ x₂ y₀ y₁ f u)
    (hv : IsPoissonDirichletSol x₀ x₂ y₀ y₁ f v) :
    ∀ p ∈ closedRect x₀ x₂ y₀ y₁, u p = v p := by
  let xm := (x₀ + x₂) / 2
  have h1 : x₀ < xm := by dsimp [xm]; linarith
  have h2 : xm < x₂ := by dsimp [xm]; linarith
  have hpair := (hu.toTwoDomainPoissonSol h1.le h2.le).unique h1 h2 hy
    (hv.toTwoDomainPoissonSol h1.le h2.le)
  intro p hp
  rcases le_total (p 0) xm with hpx | hpx
  · exact hpair.1 p ⟨hp.1, hpx, hp.2.2.1, hp.2.2.2⟩
  · exact hpair.2 p ⟨hpx, hp.2.1, hp.2.2.1, hp.2.2.2⟩

/-- The combined solution `(u₁, u₂)` of the two-subdomain Poisson formulation coincides with the
global Poisson Dirichlet solution `u` on both `Ω₁` and `Ω₂` (and up to their closures). -/
theorem IsTwoDomainPoissonSol.eq_global_sol {x₀ x₁ x₂ y₀ y₁ : ℝ}
    (hx₁ : x₀ < x₁) (hx₂ : x₁ < x₂) (hy : y₀ < y₁)
    {f u u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : IsPoissonDirichletSol x₀ x₂ y₀ y₁ f u)
    (hsub : IsTwoDomainPoissonSol x₀ x₁ x₂ y₀ y₁ f u₁ u₂) :
    (∀ p ∈ openRect x₀ x₁ y₀ y₁, u₁ p = u p) ∧
      (∀ p ∈ openRect x₁ x₂ y₀ y₁, u₂ p = u p) := by
  have hcl := hsub.unique hx₁ hx₂ hy (hu.toTwoDomainPoissonSol hx₁.le hx₂.le)
  exact ⟨fun p hp ↦ hcl.1 p (openRect_subset_closedRect _ _ _ _ hp),
    fun p hp ↦ hcl.2 p (openRect_subset_closedRect _ _ _ _ hp)⟩

/-- Any classical `C²` global extension `w` on `[x₀, x₂] × [y₀, y₁]` matching `(u₁, u₂)` of
`IsTwoDomainPoissonSol` on `Ω₁` and `Ω₂` coincides with any global solution `u` of
`IsPoissonDirichletSol`. -/
theorem IsTwoDomainPoissonSol.global_extension_eq {x₀ x₁ x₂ y₀ y₁ : ℝ}
    (hx₁ : x₀ < x₁) (hx₂ : x₁ < x₂) (hy : y₀ < y₁)
    {f u u₁ u₂ w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : IsPoissonDirichletSol x₀ x₂ y₀ y₁ f u)
    (hsub : IsTwoDomainPoissonSol x₀ x₁ x₂ y₀ y₁ f u₁ u₂)
    (hw_reg : ∀ p ∈ closedRect x₀ x₂ y₀ y₁, ContDiffAt ℝ 2 w p)
    (hw₁ : ∀ p ∈ openRect x₀ x₁ y₀ y₁, w p = u₁ p)
    (hw₂ : ∀ p ∈ openRect x₁ x₂ y₀ y₁, w p = u₂ p) :
    ∀ p ∈ closedRect x₀ x₂ y₀ y₁, w p = u p := by
  have hcl := hsub.unique hx₁ hx₂ hy (hu.toTwoDomainPoissonSol hx₁.le hx₂.le)
  obtain ⟨hw_c, _, _, _, _, _⟩ := contDiffOn_closedRect_of_contDiffAt hw_reg
  obtain ⟨hu_c, _, _, _, _, _⟩ := contDiffOn_closedRect_of_contDiffAt hu.reg
  have hsub₁ : closedRect x₀ x₁ y₀ y₁ ⊆ closedRect x₀ x₂ y₀ y₁ :=
    fun _ hp ↦ ⟨hp.1, hp.2.1.trans hx₂.le, hp.2.2.1, hp.2.2.2⟩
  have hsub₂ : closedRect x₁ x₂ y₀ y₁ ⊆ closedRect x₀ x₂ y₀ y₁ :=
    fun _ hp ↦ ⟨hx₁.le.trans hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  have heq₁ := eqOn_closedRect_of_openRect hx₁ hy (hw_c.mono hsub₁) (hu_c.mono hsub₁)
    fun q hq ↦ (hw₁ q hq).trans (hcl.1 q (openRect_subset_closedRect _ _ _ _ hq))
  have heq₂ := eqOn_closedRect_of_openRect hx₂ hy (hw_c.mono hsub₂) (hu_c.mono hsub₂)
    fun q hq ↦ (hw₂ q hq).trans (hcl.2 q (openRect_subset_closedRect _ _ _ _ hq))
  intro p hp
  rcases le_total (p 0) x₁ with hp1 | hp1
  · exact heq₁ p ⟨hp.1, hp1, hp.2.2.1, hp.2.2.2⟩
  · exact heq₂ p ⟨hp1, hp.2.1, hp.2.2.1, hp.2.2.2⟩

/-! ### Section 4: Lions' Robin Transmission Equivalence & Half-Step Uniqueness -/

/-- Exact pointwise equivalence between Lions' two-parameter Robin transmission conditions and
Cauchy trace/flux continuity across an interface with opposite normals `n₂ = -n₁`, valid whenever
`p₁ + p₂ ≠ 0` (covering both positive real parameters and Després' `p₁ = p₂ = i k`, `k ≠ 0`). -/
theorem lions_interface_iff {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {p₁ p₂ : ℂ} (hp_sum : p₁ + p₂ ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    (normalDeriv u₁ n₁ p + p₁ * u₁ p = normalDeriv u₂ n₁ p + p₁ * u₂ p ∧
      normalDeriv u₂ n₂ p + p₂ * u₂ p = normalDeriv u₁ n₂ p + p₂ * u₁ p) ↔
    (u₁ p = u₂ p ∧ normalDeriv u₁ n₁ p = -normalDeriv u₂ n₂ p) := by
  simp only [n₂_eq_neg_n₁, normalDeriv_neg, neg_neg]
  constructor
  · rintro ⟨h1, h2⟩
    have hmul : (p₁ + p₂) * (u₁ p - u₂ p) = 0 := by linear_combination h1 - h2
    have hu_eq : u₁ p = u₂ p := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hp_sum)
    exact ⟨hu_eq, by linear_combination h1 - p₁ * hu_eq⟩
  · rintro ⟨hu_eq, hfl_eq⟩
    exact ⟨by rw [hu_eq, hfl_eq], by rw [hu_eq, hfl_eq]⟩

/-- Sharpness of `p₁ + p₂ ≠ 0` in `lions_interface_iff`: whenever `p₁ + p₂ = 0` (including
`p₁ = 1, p₂ = -1` and `p₁ = p₂ = 0`), there exist smooth harmonic functions `u₁, u₂` satisfying
both Robin transmission conditions identically along `interfaceSeg x₁ y₀ y₁` whose values
disagree at every point of `interfaceSeg x₁ y₀ y₁`. -/
theorem lions_interface_counterexample_of_add_eq_zero (x₁ y₀ y₁ : ℝ) {p₁ p₂ : ℂ}
    (hp_zero : p₁ + p₂ = 0) :
    ∃ u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℂ,
      ContDiff ℝ ⊤ u₁ ∧ ContDiff ℝ ⊤ u₂ ∧
      (∀ p, Δ u₁ p = 0) ∧ (∀ p, Δ u₂ p = 0) ∧
      (∀ p ∈ interfaceSeg x₁ y₀ y₁,
        normalDeriv u₁ n₁ p + p₁ * u₁ p = normalDeriv u₂ n₁ p + p₁ * u₂ p ∧
        normalDeriv u₂ n₂ p + p₂ * u₂ p = normalDeriv u₁ n₂ p + p₂ * u₁ p ∧
        u₁ p ≠ u₂ p) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj 0)
  let u₁ : EuclideanSpace ℝ (Fin 2) → ℂ := fun q ↦ 1 - p₁ * (L q - (x₁ : ℂ))
  have hfd_eq : ∀ q, fderiv ℝ u₁ q = -p₁ • L := fun q ↦ by
    have hd1 : HasFDerivAt (fun r ↦ L r - (x₁ : ℂ)) L q := L.hasFDerivAt.sub_const (x₁ : ℂ)
    have hd2 : HasFDerivAt u₁ (-p₁ • L) q := by
      simpa only [neg_smul] using (hd1.const_mul p₁).const_sub 1
    exact hd2.fderiv
  refine ⟨u₁, 0, contDiff_const.sub (contDiff_const.mul (L.contDiff.sub contDiff_const)),
    contDiff_const, fun p ↦ ?_, fun p ↦ ?_, fun p hp ↦ ?_⟩
  · have hd : fderiv ℝ u₁ = fun _ ↦ -p₁ • L := funext hfd_eq
    have hf' : DifferentiableAt ℝ (fderiv ℝ u₁) p := by rw [hd]; exact differentiableAt_const _
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hf',
      hd]
    simp
  · rw [Pi.zero_def, InnerProductSpace.laplacian_const]; simp
  · have hnd1 : normalDeriv u₁ n₁ p = -p₁ := by
      simp [normalDeriv, hfd_eq p, L, n₁]
    have hup : u₁ p = 1 := by simp [u₁, L, hp.1]
    have hp2 : p₂ = -p₁ := eq_neg_of_add_eq_zero_right hp_zero
    have hnd0 : ∀ v, normalDeriv 0 v p = 0 := fun _ ↦ by simp [normalDeriv]
    refine ⟨?_, ?_, ?_⟩
    · rw [hnd1, hup, hnd0]; simp
    · simp only [n₂_eq_neg_n₁, normalDeriv_neg]
      rw [hnd1, hup, hnd0, hp2]; simp
    · rw [hup]; simp

/-- Coupled two-subdomain Poisson formulation using Lions' Robin transmission conditions. -/
structure IsLionsPoissonSol (x₀ x₁ x₂ y₀ y₁ : ℝ) (p₁ p₂ : ℂ)
    (f u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop where
  reg₁ : ∀ p ∈ closedRect x₀ x₁ y₀ y₁, ContDiffAt ℝ 2 u₁ p
  reg₂ : ∀ p ∈ closedRect x₁ x₂ y₀ y₁, ContDiffAt ℝ 2 u₂ p
  pde₁ : ∀ p ∈ openRect x₀ x₁ y₀ y₁, Δ u₁ p = f p
  bc₁ : ∀ p ∈ closedRect x₀ x₁ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁, u₁ p = 0
  robin₁ : ∀ p ∈ interfaceSeg x₁ y₀ y₁,
    normalDeriv u₁ n₁ p + p₁ * u₁ p = normalDeriv u₂ n₁ p + p₁ * u₂ p
  pde₂ : ∀ p ∈ openRect x₁ x₂ y₀ y₁, Δ u₂ p = f p
  bc₂ : ∀ p ∈ closedRect x₁ x₂ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁, u₂ p = 0
  robin₂ : ∀ p ∈ interfaceSeg x₁ y₀ y₁,
    normalDeriv u₂ n₂ p + p₂ * u₂ p = normalDeriv u₁ n₂ p + p₂ * u₁ p

/-- Equivalence of `IsLionsPoissonSol` and `IsTwoDomainPoissonSol` whenever `p₁ + p₂ ≠ 0`. -/
theorem isLionsPoissonSol_iff_isTwoDomainPoissonSol {x₀ x₁ x₂ y₀ y₁ : ℝ} {p₁ p₂ : ℂ}
    (hp_sum : p₁ + p₂ ≠ 0) {f u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℂ} :
    IsLionsPoissonSol x₀ x₁ x₂ y₀ y₁ p₁ p₂ f u₁ u₂ ↔
      IsTwoDomainPoissonSol x₀ x₁ x₂ y₀ y₁ f u₁ u₂ := by
  constructor
  · intro h
    refine ⟨h.reg₁, h.reg₂, h.pde₁, h.bc₁, h.pde₂, h.bc₂, ?_, ?_⟩ <;> intro p hp
    · exact ((lions_interface_iff hp_sum p).mp ⟨h.robin₁ p hp, h.robin₂ p hp⟩).1
    · exact ((lions_interface_iff hp_sum p).mp ⟨h.robin₁ p hp, h.robin₂ p hp⟩).2
  · intro h
    refine ⟨h.reg₁, h.reg₂, h.pde₁, h.bc₁, ?_, h.pde₂, h.bc₂, ?_⟩ <;> intro p hp
    · exact ((lions_interface_iff hp_sum p).mpr ⟨h.trace_eq p hp, h.flux_eq p hp⟩).1
    · exact ((lions_interface_iff hp_sum p).mpr ⟨h.trace_eq p hp, h.flux_eq p hp⟩).2

/-- Left half-step boundary value problem on `Ω₁ = (-L, 0) × (y₀, y₁)` in Lions' parallel Schwarz
iteration. -/
structure IsLionsLeftStepSol (L y₀ y₁ p₁ : ℝ)
    (f u₂_prev u₁_next : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop where
  reg : ∀ p ∈ closedRect (-L) 0 y₀ y₁, ContDiffAt ℝ 2 u₁_next p
  pde : ∀ p ∈ openRect (-L) 0 y₀ y₁, Δ u₁_next p = f p
  bc_outer : ∀ p ∈ closedRect (-L) 0 y₀ y₁ ∩ rectBoundary (-L) L y₀ y₁, u₁_next p = 0
  bc_interface : ∀ p ∈ interfaceSeg 0 y₀ y₁,
    normalDeriv u₁_next n₁ p + (p₁ : ℂ) * u₁_next p =
      normalDeriv u₂_prev n₁ p + (p₁ : ℂ) * u₂_prev p

/-- Right half-step boundary value problem on `Ω₂ = (0, L) × (y₀, y₁)` in Lions' parallel Schwarz
iteration. -/
structure IsLionsRightStepSol (L y₀ y₁ p₂ : ℝ)
    (f u₁_prev u₂_next : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop where
  reg : ∀ p ∈ closedRect 0 L y₀ y₁, ContDiffAt ℝ 2 u₂_next p
  pde : ∀ p ∈ openRect 0 L y₀ y₁, Δ u₂_next p = f p
  bc_outer : ∀ p ∈ closedRect 0 L y₀ y₁ ∩ rectBoundary (-L) L y₀ y₁, u₂_next p = 0
  bc_interface : ∀ p ∈ interfaceSeg 0 y₀ y₁,
    normalDeriv u₂_next n₂ p + (p₂ : ℂ) * u₂_next p =
      normalDeriv u₁_prev n₂ p + (p₂ : ℂ) * u₁_prev p

/-- Full 2D classical `C²` uniqueness of the left half-step BVP `IsLionsLeftStepSol` for `p₁ ≥ 0`
(in particular for `p₁ > 0`). -/
theorem IsLionsLeftStepSol.unique {L y₀ y₁ p₁ : ℝ} (hL : 0 < L) (hy : y₀ < y₁) (hp₁ : 0 ≤ p₁)
    {f g u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : IsLionsLeftStepSol L y₀ y₁ p₁ f g u)
    (hv : IsLionsLeftStepSol L y₀ y₁ p₁ f g v) :
    ∀ p ∈ closedRect (-L) 0 y₀ y₁, u p = v p := by
  let w : EuclideanSpace ℝ (Fin 2) → ℂ := u - v
  have hw_reg : ∀ p ∈ closedRect (-L) 0 y₀ y₁, ContDiffAt ℝ 2 w p :=
    fun p hp ↦ (hu.reg p hp).sub (hv.reg p hp)
  obtain ⟨_, _, _, _, _, hwΔ_c⟩ := contDiffOn_closedRect_of_contDiffAt hw_reg
  have hnegL : -L < 0 := by linarith
  have hw_pde : ∀ p ∈ closedRect (-L) 0 y₀ y₁, Δ w p = 0 :=
    eqOn_closedRect_of_openRect hnegL hy hwΔ_c continuousOn_const fun q hq ↦ by
      have hqc := openRect_subset_closedRect (-L) 0 y₀ y₁ hq
      rw [(hu.reg q hqc).laplacian_sub (hv.reg q hqc), hu.pde q hq, hv.pde q hq, sub_self]
  have hgreen := rect_green_first_identity hnegL.le hy.le hw_reg
  have hlhs : (∫ x in (-L)..0, ∫ y in y₀..y₁,
      starRingEnd ℂ (w (point2D x y)) * Δ w (point2D x y)) = 0 :=
    intervalIntegral_eq_zero_of_forall fun x hx' ↦ intervalIntegral_eq_zero_of_forall fun y hy' ↦ by
      rw [uIcc_of_le hnegL.le] at hx'; rw [uIcc_of_le hy.le] at hy'
      rw [hw_pde _ ⟨hx'.1, hx'.2, hy'.1, hy'.2⟩, mul_zero]
  have hbot : ∀ x ∈ Icc (-L) 0, w (point2D x y₀) = 0 := fun x hx' ↦ by
    have hp : point2D x y₀ ∈ closedRect (-L) 0 y₀ y₁ ∩ rectBoundary (-L) L y₀ y₁ :=
      ⟨⟨hx'.1, hx'.2, le_rfl, hy.le⟩, mem_rectBoundary_iff.mpr
        ⟨⟨hx'.1, hx'.2.trans hL.le, le_rfl, hy.le⟩, Or.inr (Or.inr (Or.inl rfl))⟩⟩
    simp [w, hu.bc_outer _ hp, hv.bc_outer _ hp]
  have hy_bd : (∫ x in (-L)..0,
      (starRingEnd ℂ (w (point2D x y₁)) * normalDeriv w e₂ (point2D x y₁) -
        starRingEnd ℂ (w (point2D x y₀)) * normalDeriv w e₂ (point2D x y₀))) = 0 :=
    intervalIntegral_eq_zero_of_forall fun x hx' ↦ by
      rw [uIcc_of_le hnegL.le] at hx'
      have htop : point2D x y₁ ∈ closedRect (-L) 0 y₀ y₁ ∩ rectBoundary (-L) L y₀ y₁ :=
        ⟨⟨hx'.1, hx'.2, hy.le, le_rfl⟩, mem_rectBoundary_iff.mpr
          ⟨⟨hx'.1, hx'.2.trans hL.le, hy.le, le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩⟩
      simp [w, hu.bc_outer _ htop, hv.bc_outer _ htop, hbot x hx']
  have hx_bd : (∫ y in y₀..y₁,
      (starRingEnd ℂ (w (point2D 0 y)) * normalDeriv w e₁ (point2D 0 y) -
        starRingEnd ℂ (w (point2D (-L) y)) * normalDeriv w e₁ (point2D (-L) y))) =
      -((p₁ * ∫ y in y₀..y₁, ‖w (point2D 0 y)‖ ^ 2 : ℝ) : ℂ) := by
    have hcongr : ∀ y ∈ [[y₀, y₁]],
        starRingEnd ℂ (w (point2D 0 y)) * normalDeriv w e₁ (point2D 0 y) -
          starRingEnd ℂ (w (point2D (-L) y)) * normalDeriv w e₁ (point2D (-L) y) =
        -((p₁ * ‖w (point2D 0 y)‖ ^ 2 : ℝ) : ℂ) := fun y hy' ↦ by
      rw [uIcc_of_le hy.le] at hy'
      have hleft : point2D (-L) y ∈ closedRect (-L) 0 y₀ y₁ ∩ rectBoundary (-L) L y₀ y₁ :=
        ⟨⟨le_rfl, hnegL.le, hy'.1, hy'.2⟩, mem_rectBoundary_iff.mpr
          ⟨⟨le_rfl, by simp; linarith, hy'.1, hy'.2⟩, Or.inl rfl⟩⟩
      have hwL : w (point2D (-L) y) = 0 := by simp [w, hu.bc_outer _ hleft, hv.bc_outer _ hleft]
      have hseg : point2D 0 y ∈ interfaceSeg 0 y₀ y₁ := ⟨rfl, hy'.1, hy'.2⟩
      have hp0 : point2D 0 y ∈ closedRect (-L) 0 y₀ y₁ := ⟨hnegL.le, le_rfl, hy'.1, hy'.2⟩
      have hd := fderiv_sub ((hu.reg _ hp0).differentiableAt (by norm_num))
        ((hv.reg _ hp0).differentiableAt (by norm_num))
      have hrob : normalDeriv w e₁ (point2D 0 y) = -(p₁ : ℂ) * w (point2D 0 y) := by
        have hdiff := sub_eq_zero.mpr ((hu.bc_interface _ hseg).trans (hv.bc_interface _ hseg).symm)
        have hnd : normalDeriv w n₁ (point2D 0 y) =
            normalDeriv u n₁ (point2D 0 y) - normalDeriv v n₁ (point2D 0 y) := by
          simp [w, normalDeriv, hd]
        change normalDeriv w n₁ (point2D 0 y) = -(p₁ : ℂ) * w (point2D 0 y)
        change _ = (0 : ℂ) at hdiff
        have hw_sub : w (point2D 0 y) = u (point2D 0 y) - v (point2D 0 y) := rfl
        linear_combination hnd + hdiff + (p₁ : ℂ) * hw_sub
      rw [hwL, map_zero, zero_mul, sub_zero, hrob]
      have hsq : w (point2D 0 y) * starRingEnd ℂ (w (point2D 0 y)) =
          ((‖w (point2D 0 y)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj']; push_cast; ring
      rw [Complex.ofReal_mul]
      linear_combination -(p₁ : ℂ) * hsq
    rw [intervalIntegral.integral_congr hcongr]
    simp_rw [Complex.ofReal_mul, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
  rw [hlhs, hx_bd, hy_bd, add_zero] at hgreen
  simp_rw [intervalIntegral.integral_ofReal] at hgreen
  have hre := congrArg Complex.re hgreen
  simp only [Complex.zero_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at hre
  have hbd_nn : 0 ≤ p₁ * ∫ y in y₀..y₁, ‖w (point2D 0 y)‖ ^ 2 :=
    mul_nonneg hp₁ (intervalIntegral.integral_nonneg hy.le fun _ _ ↦ sq_nonneg _)
  have he_nn : 0 ≤ ∫ x in (-L)..0, ∫ y in y₀..y₁,
      (‖normalDeriv w e₁ (point2D x y)‖ ^ 2 + ‖normalDeriv w e₂ (point2D x y)‖ ^ 2 : ℝ) :=
    intervalIntegral.integral_nonneg hnegL.le fun _ _ ↦
      intervalIntegral.integral_nonneg hy.le fun _ _ ↦ by positivity
  exact fun p hp ↦ sub_eq_zero.mp <|
    eq_zero_closedRect_of_energy_eq_zero hnegL hy hw_reg hbot (by linarith) p hp

/-- Full 2D classical `C²` uniqueness of the right half-step BVP `IsLionsRightStepSol` for
`p₂ ≥ 0` (in particular for `p₂ > 0`). -/
theorem IsLionsRightStepSol.unique {L y₀ y₁ p₂ : ℝ} (hL : 0 < L) (hy : y₀ < y₁) (hp₂ : 0 ≤ p₂)
    {f g u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : IsLionsRightStepSol L y₀ y₁ p₂ f g u)
    (hv : IsLionsRightStepSol L y₀ y₁ p₂ f g v) :
    ∀ p ∈ closedRect 0 L y₀ y₁, u p = v p := by
  let w : EuclideanSpace ℝ (Fin 2) → ℂ := u - v
  have hw_reg : ∀ p ∈ closedRect 0 L y₀ y₁, ContDiffAt ℝ 2 w p :=
    fun p hp ↦ (hu.reg p hp).sub (hv.reg p hp)
  obtain ⟨_, _, _, _, _, hwΔ_c⟩ := contDiffOn_closedRect_of_contDiffAt hw_reg
  have hw_pde : ∀ p ∈ closedRect 0 L y₀ y₁, Δ w p = 0 :=
    eqOn_closedRect_of_openRect hL hy hwΔ_c continuousOn_const fun q hq ↦ by
      have hqc := openRect_subset_closedRect 0 L y₀ y₁ hq
      rw [(hu.reg q hqc).laplacian_sub (hv.reg q hqc), hu.pde q hq, hv.pde q hq, sub_self]
  have hgreen := rect_green_first_identity hL.le hy.le hw_reg
  have hlhs : (∫ x in 0..L, ∫ y in y₀..y₁,
      starRingEnd ℂ (w (point2D x y)) * Δ w (point2D x y)) = 0 :=
    intervalIntegral_eq_zero_of_forall fun x hx' ↦ intervalIntegral_eq_zero_of_forall fun y hy' ↦ by
      rw [uIcc_of_le hL.le] at hx'; rw [uIcc_of_le hy.le] at hy'
      rw [hw_pde _ ⟨hx'.1, hx'.2, hy'.1, hy'.2⟩, mul_zero]
  have hbot : ∀ x ∈ Icc 0 L, w (point2D x y₀) = 0 := fun x hx' ↦ by
    have hp : point2D x y₀ ∈ closedRect 0 L y₀ y₁ ∩ rectBoundary (-L) L y₀ y₁ :=
      ⟨⟨hx'.1, hx'.2, le_rfl, hy.le⟩, mem_rectBoundary_iff.mpr
        ⟨⟨by simp; linarith [hx'.1], hx'.2, le_rfl, hy.le⟩, Or.inr (Or.inr (Or.inl rfl))⟩⟩
    simp [w, hu.bc_outer _ hp, hv.bc_outer _ hp]
  have hy_bd : (∫ x in 0..L,
      (starRingEnd ℂ (w (point2D x y₁)) * normalDeriv w e₂ (point2D x y₁) -
        starRingEnd ℂ (w (point2D x y₀)) * normalDeriv w e₂ (point2D x y₀))) = 0 :=
    intervalIntegral_eq_zero_of_forall fun x hx' ↦ by
      rw [uIcc_of_le hL.le] at hx'
      have htop : point2D x y₁ ∈ closedRect 0 L y₀ y₁ ∩ rectBoundary (-L) L y₀ y₁ :=
        ⟨⟨hx'.1, hx'.2, hy.le, le_rfl⟩, mem_rectBoundary_iff.mpr
          ⟨⟨by simp; linarith [hx'.1], hx'.2, hy.le, le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩⟩
      simp [w, hu.bc_outer _ htop, hv.bc_outer _ htop, hbot x hx']
  have hx_bd : (∫ y in y₀..y₁,
      (starRingEnd ℂ (w (point2D L y)) * normalDeriv w e₁ (point2D L y) -
        starRingEnd ℂ (w (point2D 0 y)) * normalDeriv w e₁ (point2D 0 y))) =
      -((p₂ * ∫ y in y₀..y₁, ‖w (point2D 0 y)‖ ^ 2 : ℝ) : ℂ) := by
    have hcongr : ∀ y ∈ [[y₀, y₁]],
        starRingEnd ℂ (w (point2D L y)) * normalDeriv w e₁ (point2D L y) -
          starRingEnd ℂ (w (point2D 0 y)) * normalDeriv w e₁ (point2D 0 y) =
        -((p₂ * ‖w (point2D 0 y)‖ ^ 2 : ℝ) : ℂ) := fun y hy' ↦ by
      rw [uIcc_of_le hy.le] at hy'
      have hright : point2D L y ∈ closedRect 0 L y₀ y₁ ∩ rectBoundary (-L) L y₀ y₁ :=
        ⟨⟨hL.le, le_rfl, hy'.1, hy'.2⟩, mem_rectBoundary_iff.mpr
          ⟨⟨by simp; linarith, le_rfl, hy'.1, hy'.2⟩, Or.inr (Or.inl rfl)⟩⟩
      have hwL : w (point2D L y) = 0 := by simp [w, hu.bc_outer _ hright, hv.bc_outer _ hright]
      have hseg : point2D 0 y ∈ interfaceSeg 0 y₀ y₁ := ⟨rfl, hy'.1, hy'.2⟩
      have hp0 : point2D 0 y ∈ closedRect 0 L y₀ y₁ := ⟨le_rfl, hL.le, hy'.1, hy'.2⟩
      have hd := fderiv_sub ((hu.reg _ hp0).differentiableAt (by norm_num))
        ((hv.reg _ hp0).differentiableAt (by norm_num))
      have hrob : normalDeriv w e₁ (point2D 0 y) = (p₂ : ℂ) * w (point2D 0 y) := by
        have hdiff := sub_eq_zero.mpr ((hu.bc_interface _ hseg).trans (hv.bc_interface _ hseg).symm)
        have hnd : normalDeriv w n₂ (point2D 0 y) =
            normalDeriv u n₂ (point2D 0 y) - normalDeriv v n₂ (point2D 0 y) := by
          simp [w, normalDeriv, hd]
        simp only [n₂_def, normalDeriv_neg] at hnd hdiff
        have hw_sub : w (point2D 0 y) = u (point2D 0 y) - v (point2D 0 y) := rfl
        linear_combination -hnd - hdiff - (p₂ : ℂ) * hw_sub
      rw [hwL, map_zero, zero_mul, zero_sub, hrob]
      have hsq : w (point2D 0 y) * starRingEnd ℂ (w (point2D 0 y)) =
          ((‖w (point2D 0 y)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj']; push_cast; ring
      rw [Complex.ofReal_mul]
      linear_combination -(p₂ : ℂ) * hsq
    rw [intervalIntegral.integral_congr hcongr]
    simp_rw [Complex.ofReal_mul, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
  rw [hlhs, hx_bd, hy_bd, add_zero] at hgreen
  simp_rw [intervalIntegral.integral_ofReal] at hgreen
  have hre := congrArg Complex.re hgreen
  simp only [Complex.zero_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at hre
  have hbd_nn : 0 ≤ p₂ * ∫ y in y₀..y₁, ‖w (point2D 0 y)‖ ^ 2 :=
    mul_nonneg hp₂ (intervalIntegral.integral_nonneg hy.le fun _ _ ↦ sq_nonneg _)
  have he_nn : 0 ≤ ∫ x in 0..L, ∫ y in y₀..y₁,
      (‖normalDeriv w e₁ (point2D x y)‖ ^ 2 + ‖normalDeriv w e₂ (point2D x y)‖ ^ 2 : ℝ) :=
    intervalIntegral.integral_nonneg hL.le fun _ _ ↦
      intervalIntegral.integral_nonneg hy.le fun _ _ ↦ by positivity
  exact fun p hp ↦ sub_eq_zero.mp <|
    eq_zero_closedRect_of_energy_eq_zero hL hy hw_reg hbot (by linarith) p hp

end Papers.arxiv_2103_12172
