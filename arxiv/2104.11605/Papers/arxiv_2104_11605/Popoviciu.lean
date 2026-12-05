/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "A new look at the
   Hardy-Littlewood-Pólya inequality of majorization", arXiv:2104.11605 (arXiv:2104.11605v1),
   https://arxiv.org/abs/2104.11605, DOI: https://doi.org/10.1016/j.jmaa.2021.125211. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.IntegralInequalities
public import Papers.arxiv_2104_11605.Applications

/-!
# Vector and Scalar Popoviciu Inequalities via Majorization

This module formalizes the Popoviciu subsection and Theorem 10 (`\label{thmPop}`,
`main.tex:1174–1294`) in Section 5 of `main.tex`
(`arXiv:2104.11605v1`) under standard Lean axioms:

1. **Six-point `L↓`-majorization configurations (`main.tex:1232–1286`)**: for an ordered triplet
   `z ≤ y ≤ x` in an ordered real normed space `E`, we construct the uniform-weight midpoint tuple
   `popoviciuMidpoints x y z : Fin 6 → E` and target tuples `popoviciuLeftTargets x y z`
   (when `z ≤ y ≤ (1/3) • (x + y + z) ≤ x`) and `popoviciuRightTargets x y z`
   (when `z ≤ (1/3) • (x + y + z) ≤ y ≤ x`), proving `LDownMajorized` in both regimes
   (`ldownMajorized_popoviciu_left`, `ldownMajorized_popoviciu_right`).
2. **Vector Popoviciu inequalities (`\label{thmPop}`, `main.tex:1192–1229`)**:
   - Because all six matched pairs `(u_k, v_k)` are order-comparable, isotonicity of the Gâteaux
     differential alone yields the unperturbed vector Popoviciu inequality
     (`popoviciu_isotoneDeriv_le_left`, `popoviciu_isotoneDeriv_le_right`).
   - Applying Theorem 4 (`LDownMajorized.omegaConvexOn_le`) and multiplying by `2` yields the
     sharp `ω`-convex refinements (`popoviciu_omegaConvexOn_sharp_le_left` with weights
     `(1/3, 1/3, 2/3, 2/3)` and `popoviciu_omegaConvexOn_sharp_le_right` with weights
     `(2/3, 1/3, 2/3, 1/3)`).
   - Averaging the unperturbed and sharp bounds with weights `(1/2, 1/2)` establishes the exact
     printed inequalities of Theorem 10(a) and Theorem 10(b) (`popoviciu_omegaConvexOn_le_left`
     with weights `(1/6, 1/6, 1/3, 1/3)` and `popoviciu_omegaConvexOn_le_right` with weights
     `(1/3, 1/6, 1/3, 1/6)`) unconditionally for arbitrary moduli `ω : ℝ → F`.
3. **Recovery of scalar Popoviciu's inequality on real intervals (`main.tex:1174–1185`,
   `1289–1294`)**: on any convex subset `I ⊆ ℝ`, `(x + y + z) / 3` automatically belongs to
   `[z, y] ∪ [y, x]`, recovering vector-valued Popoviciu on `I` for differentiable convex maps
   (`popoviciu_real_interval_convexOn_le`, `popoviciu_real_interval_convexOn_unord_le`) as well as
   the classical Jensen-gap contractibility form (`popoviciu_scalar_jensen_gap_le`) via
   `TauCeti.popoviciu_le`, together with a joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `popoviciuMidpoints`, `popoviciuLeftTargets`, `popoviciuRightTargets`
* `ldownMajorized_popoviciu_left`, `ldownMajorized_popoviciu_right`
* `popoviciu_isotoneDeriv_le_left`, `popoviciu_isotoneDeriv_le_right`
* `popoviciu_omegaConvexOn_sharp_le_left`, `popoviciu_omegaConvexOn_sharp_le_right`
* `popoviciu_omegaConvexOn_le_left`, `popoviciu_omegaConvexOn_le_right`
* `popoviciu_real_interval_convexOn_le`, `popoviciu_real_interval_convexOn_unord_le`
* `popoviciu_scalar_jensen_gap_le`, `popoviciu_euclidean2_joint_nonvacuous`

## Source correspondence

Read against `main.tex` (`arXiv:2104.11605v1`, Section 5):

* Classical scalar Popoviciu inequality (`main.tex:1174–1185`): `popoviciu_scalar_jensen_gap_le`.
* `\label{thmPop}`(a) (`main.tex:1192–1211`, `1231–1274`): `ldownMajorized_popoviciu_left`,
  `popoviciu_isotoneDeriv_le_left`, `popoviciu_omegaConvexOn_sharp_le_left`,
  `popoviciu_omegaConvexOn_le_left`.
* `\label{thmPop}`(b) (`main.tex:1214–1229`, `1277–1287`): `ldownMajorized_popoviciu_right`,
  `popoviciu_isotoneDeriv_le_right`, `popoviciu_omegaConvexOn_sharp_le_right`,
  `popoviciu_omegaConvexOn_le_right`.
* Real-interval Popoviciu recovery (`main.tex:1289–1294`):
  `popoviciu_real_interval_convexOn_le`, `popoviciu_real_interval_convexOn_unord_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_11605

open Finset

/-! ### 1. Six-point midpoint and target configurations for Popoviciu's inequality -/

section SixPointMajorization

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Uniform six-point probability weight `w_k = 1 / 6` on `Fin 6` for Popoviciu's inequality. -/
noncomputable def popoviciuWeight : Fin 6 → ℝ := fun _ ↦ (1 / 6 : ℝ)

@[simp]
theorem popoviciuWeight_apply (k : Fin 6) : popoviciuWeight k = (1 / 6 : ℝ) := by
  rw [popoviciuWeight]

/-- The uniform six-point weight `popoviciuWeight` is a positive probability weight. -/
theorem isProbWeight_popoviciuWeight : IsProbWeight popoviciuWeight := by
  refine (isProbWeight_def popoviciuWeight).mpr ⟨fun _ ↦ by norm_num, ?_⟩
  simp

/-- Six-point pairwise-midpoint family
`((1/2)•(x+y), (1/2)•(x+y), (1/2)•(z+x), (1/2)•(z+x), (1/2)•(y+z), (1/2)•(y+z))` in a real
vector space `E`. -/
noncomputable def popoviciuMidpoints (x y z : E) : Fin 6 → E :=
  ![(1 / 2 : ℝ) • (x + y), (1 / 2 : ℝ) • (x + y),
    (1 / 2 : ℝ) • (z + x), (1 / 2 : ℝ) • (z + x),
    (1 / 2 : ℝ) • (y + z), (1 / 2 : ℝ) • (y + z)]

@[simp] theorem popoviciuMidpoints_zero (x y z : E) :
    popoviciuMidpoints x y z 0 = (1 / 2 : ℝ) • (x + y) := by simp [popoviciuMidpoints]
@[simp] theorem popoviciuMidpoints_one (x y z : E) :
    popoviciuMidpoints x y z 1 = (1 / 2 : ℝ) • (x + y) := by simp [popoviciuMidpoints]
@[simp] theorem popoviciuMidpoints_two (x y z : E) :
    popoviciuMidpoints x y z 2 = (1 / 2 : ℝ) • (z + x) := by simp [popoviciuMidpoints]
@[simp] theorem popoviciuMidpoints_three (x y z : E) :
    popoviciuMidpoints x y z 3 = (1 / 2 : ℝ) • (z + x) := by simp [popoviciuMidpoints]
@[simp] theorem popoviciuMidpoints_four (x y z : E) :
    popoviciuMidpoints x y z 4 = (1 / 2 : ℝ) • (y + z) := by simp [popoviciuMidpoints]
@[simp] theorem popoviciuMidpoints_five (x y z : E) :
    popoviciuMidpoints x y z 5 = (1 / 2 : ℝ) • (y + z) := by simp [popoviciuMidpoints]

/-- Six-point target family `(x, m, m, m, y, z)` with barycenter `m = (1 / 3) • (x + y + z)` in a
real vector space `E` (left-barycenter Popoviciu configuration). -/
noncomputable def popoviciuLeftTargets (x y z : E) : Fin 6 → E :=
  let m := (1 / 3 : ℝ) • (x + y + z)
  ![x, m, m, m, y, z]

@[simp] theorem popoviciuLeftTargets_zero (x y z : E) :
    popoviciuLeftTargets x y z 0 = x := by simp [popoviciuLeftTargets]
@[simp] theorem popoviciuLeftTargets_one (x y z : E) :
    popoviciuLeftTargets x y z 1 = (1 / 3 : ℝ) • (x + y + z) := by simp [popoviciuLeftTargets]
@[simp] theorem popoviciuLeftTargets_two (x y z : E) :
    popoviciuLeftTargets x y z 2 = (1 / 3 : ℝ) • (x + y + z) := by simp [popoviciuLeftTargets]
@[simp] theorem popoviciuLeftTargets_three (x y z : E) :
    popoviciuLeftTargets x y z 3 = (1 / 3 : ℝ) • (x + y + z) := by simp [popoviciuLeftTargets]
@[simp] theorem popoviciuLeftTargets_four (x y z : E) :
    popoviciuLeftTargets x y z 4 = y := by simp [popoviciuLeftTargets]
@[simp] theorem popoviciuLeftTargets_five (x y z : E) :
    popoviciuLeftTargets x y z 5 = z := by simp [popoviciuLeftTargets]

/-- Six-point target family `(x, y, m, m, m, z)` with barycenter `m = (1 / 3) • (x + y + z)` in a
real vector space `E` (right-barycenter Popoviciu configuration). -/
noncomputable def popoviciuRightTargets (x y z : E) : Fin 6 → E :=
  let m := (1 / 3 : ℝ) • (x + y + z)
  ![x, y, m, m, m, z]

@[simp] theorem popoviciuRightTargets_zero (x y z : E) :
    popoviciuRightTargets x y z 0 = x := by simp [popoviciuRightTargets]
@[simp] theorem popoviciuRightTargets_one (x y z : E) :
    popoviciuRightTargets x y z 1 = y := by simp [popoviciuRightTargets]
@[simp] theorem popoviciuRightTargets_two (x y z : E) :
    popoviciuRightTargets x y z 2 = (1 / 3 : ℝ) • (x + y + z) := by simp [popoviciuRightTargets]
@[simp] theorem popoviciuRightTargets_three (x y z : E) :
    popoviciuRightTargets x y z 3 = (1 / 3 : ℝ) • (x + y + z) := by simp [popoviciuRightTargets]
@[simp] theorem popoviciuRightTargets_four (x y z : E) :
    popoviciuRightTargets x y z 4 = (1 / 3 : ℝ) • (x + y + z) := by simp [popoviciuRightTargets]
@[simp] theorem popoviciuRightTargets_five (x y z : E) :
    popoviciuRightTargets x y z 5 = z := by simp [popoviciuRightTargets]

private lemma midpoint_mem_of_convex {C : Set E} (hC : Convex ℝ C) {a b : E}
    (ha : a ∈ C) (hb : b ∈ C) :
    (1 / 2 : ℝ) • (a + b) ∈ C := by
  have heq : (1 / 2 : ℝ) • (a + b) = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := smul_add _ _ _
  rw [heq]
  exact hC ha hb (by norm_num) (by norm_num) (by norm_num)

private lemma barycenter3_mem_of_convex {C : Set E} (hC : Convex ℝ C) {x y z : E}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) :
    (1 / 3 : ℝ) • (x + y + z) ∈ C := by
  have hm : (1 / 2 : ℝ) • (y + z) ∈ C := midpoint_mem_of_convex hC hy hz
  have heq : (1 / 3 : ℝ) • (x + y + z) =
      (1 / 3 : ℝ) • x + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • (y + z)) := by module
  rw [heq]
  exact hC hx hm (by norm_num) (by norm_num) (by norm_num)

private lemma popoviciuMidpoints_mem {C : Set E} (hC : Convex ℝ C) {x y z : E}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (k : Fin 6) :
    popoviciuMidpoints x y z k ∈ C := by
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    popoviciuMidpoints_zero, popoviciuMidpoints_one, popoviciuMidpoints_two,
    popoviciuMidpoints_three, popoviciuMidpoints_four, popoviciuMidpoints_five]
  · exact midpoint_mem_of_convex hC hx hy
  · exact midpoint_mem_of_convex hC hx hy
  · exact midpoint_mem_of_convex hC hz hx
  · exact midpoint_mem_of_convex hC hz hx
  · exact midpoint_mem_of_convex hC hy hz
  · exact midpoint_mem_of_convex hC hy hz

private lemma popoviciuLeftTargets_mem {C : Set E} (hC : Convex ℝ C) {x y z : E}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (k : Fin 6) :
    popoviciuLeftTargets x y z k ∈ C := by
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    popoviciuLeftTargets_zero, popoviciuLeftTargets_one, popoviciuLeftTargets_two,
    popoviciuLeftTargets_three, popoviciuLeftTargets_four, popoviciuLeftTargets_five]
  · exact hx
  · exact barycenter3_mem_of_convex hC hx hy hz
  · exact barycenter3_mem_of_convex hC hx hy hz
  · exact barycenter3_mem_of_convex hC hx hy hz
  · exact hy
  · exact hz

private lemma popoviciuRightTargets_mem {C : Set E} (hC : Convex ℝ C) {x y z : E}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (k : Fin 6) :
    popoviciuRightTargets x y z k ∈ C := by
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    popoviciuRightTargets_zero, popoviciuRightTargets_one, popoviciuRightTargets_two,
    popoviciuRightTargets_three, popoviciuRightTargets_four, popoviciuRightTargets_five]
  · exact hx
  · exact hy
  · exact barycenter3_mem_of_convex hC hx hy hz
  · exact barycenter3_mem_of_convex hC hx hy hz
  · exact barycenter3_mem_of_convex hC hx hy hz
  · exact hz

section OrderedSixPoint

variable [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]

private lemma antitone_popoviciuMidpoints {x y z : E} (hzy : z ≤ y) (hyx : y ≤ x) :
    Antitone (popoviciuMidpoints x y z) := by
  have hu02 : popoviciuMidpoints x y z 2 ≤ popoviciuMidpoints x y z 0 := by
    refine sub_nonneg.mp ?_
    have heq : (1 / 2 : ℝ) • (x + y) - (1 / 2 : ℝ) • (z + x) = (1 / 2 : ℝ) • (y - z) := by module
    change 0 ≤ (1 / 2 : ℝ) • (x + y) - (1 / 2 : ℝ) • (z + x)
    rw [heq]
    exact smul_nonneg (by norm_num) (sub_nonneg.mpr hzy)
  have hu24 : popoviciuMidpoints x y z 4 ≤ popoviciuMidpoints x y z 2 := by
    refine sub_nonneg.mp ?_
    have heq : (1 / 2 : ℝ) • (z + x) - (1 / 2 : ℝ) • (y + z) = (1 / 2 : ℝ) • (x - y) := by module
    change 0 ≤ (1 / 2 : ℝ) • (z + x) - (1 / 2 : ℝ) • (y + z)
    rw [heq]
    exact smul_nonneg (by norm_num) (sub_nonneg.mpr hyx)
  have hu04 : popoviciuMidpoints x y z 4 ≤ popoviciuMidpoints x y z 0 := hu24.trans hu02
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact le_rfl
    | exact hu02
    | exact hu24
    | exact hu04

/-- **Six-point `L↓`-majorization (left barycenter regime)**: in any ordered real vector space `E`,
if `z ≤ y ≤ (1 / 3) • (x + y + z) ≤ x`, then `popoviciuMidpoints x y z` is `L↓`-majorized by
`popoviciuLeftTargets x y z` with uniform weights `1 / 6`. -/
theorem ldownMajorized_popoviciu_left {x y z : E}
    (hzy : z ≤ y) (hym : y ≤ (1 / 3 : ℝ) • (x + y + z))
    (hmx : (1 / 3 : ℝ) • (x + y + z) ≤ x) :
    LDownMajorized popoviciuWeight (popoviciuMidpoints x y z) (popoviciuLeftTargets x y z) := by
  have hyx : y ≤ x := hym.trans hmx
  have hsum_eq : ∑ k : Fin 6, popoviciuWeight k • popoviciuMidpoints x y z k =
      ∑ k : Fin 6, popoviciuWeight k • popoviciuLeftTargets x y z k := by
    simp only [Fin.sum_univ_six, popoviciuWeight_apply,
      popoviciuMidpoints_zero, popoviciuMidpoints_one, popoviciuMidpoints_two,
      popoviciuMidpoints_three, popoviciuMidpoints_four, popoviciuMidpoints_five,
      popoviciuLeftTargets_zero, popoviciuLeftTargets_one, popoviciuLeftTargets_two,
      popoviciuLeftTargets_three, popoviciuLeftTargets_four, popoviciuLeftTargets_five]
    module
  refine (ldownMajorized_def _ _ _).mpr
    ⟨(weakLDownMajorized_def _ _ _).mpr
      ⟨isProbWeight_popoviciuWeight, antitone_popoviciuMidpoints hzy hyx, fun n ↦ ?_⟩,
    hsum_eq⟩
  rw [← sub_nonneg, ← sum_sub_distrib]
  fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [show Iic (0 : Fin 6) = {0} by decide, sum_singleton]
    have heq : popoviciuWeight 0 • popoviciuLeftTargets x y z 0 -
        popoviciuWeight 0 • popoviciuMidpoints x y z 0 = (1 / 12 : ℝ) • (x - y) := by
      simp only [popoviciuWeight_apply, popoviciuLeftTargets_zero, popoviciuMidpoints_zero]
      module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hyx)
  · rw [show Iic (1 : Fin 6) = {0, 1} by decide]
    simp only [sum_insert (by decide : (0 : Fin 6) ∉ ({1} : Finset (Fin 6))), sum_singleton]
    have heq : (popoviciuWeight 0 • popoviciuLeftTargets x y z 0 -
          popoviciuWeight 0 • popoviciuMidpoints x y z 0) +
        (popoviciuWeight 1 • popoviciuLeftTargets x y z 1 -
          popoviciuWeight 1 • popoviciuMidpoints x y z 1) =
        (1 / 6 : ℝ) • ((1 / 3 : ℝ) • (x + y + z) - y) := by
      simp only [popoviciuWeight_apply, popoviciuLeftTargets_zero, popoviciuLeftTargets_one,
        popoviciuMidpoints_zero, popoviciuMidpoints_one]
      module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hym)
  · rw [show Iic (2 : Fin 6) = {0, 1, 2} by decide]
    simp only [sum_insert (by decide : (0 : Fin 6) ∉ ({1, 2} : Finset (Fin 6))),
      sum_insert (by decide : (1 : Fin 6) ∉ ({2} : Finset (Fin 6))), sum_singleton]
    have heq : (popoviciuWeight 0 • popoviciuLeftTargets x y z 0 -
          popoviciuWeight 0 • popoviciuMidpoints x y z 0) +
        ((popoviciuWeight 1 • popoviciuLeftTargets x y z 1 -
          popoviciuWeight 1 • popoviciuMidpoints x y z 1) +
        (popoviciuWeight 2 • popoviciuLeftTargets x y z 2 -
          popoviciuWeight 2 • popoviciuMidpoints x y z 2)) =
        (1 / 12 : ℝ) • ((1 / 3 : ℝ) • (x + y + z) - y) := by
      simp only [popoviciuWeight_apply, popoviciuLeftTargets_zero, popoviciuLeftTargets_one,
        popoviciuLeftTargets_two, popoviciuMidpoints_zero, popoviciuMidpoints_one,
        popoviciuMidpoints_two]
      module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hym)
  · rw [show Iic (3 : Fin 6) = {0, 1, 2, 3} by decide]
    simp only [sum_insert (by decide : (0 : Fin 6) ∉ ({1, 2, 3} : Finset (Fin 6))),
      sum_insert (by decide : (1 : Fin 6) ∉ ({2, 3} : Finset (Fin 6))),
      sum_insert (by decide : (2 : Fin 6) ∉ ({3} : Finset (Fin 6))), sum_singleton]
    have heq : (popoviciuWeight 0 • popoviciuLeftTargets x y z 0 -
          popoviciuWeight 0 • popoviciuMidpoints x y z 0) +
        ((popoviciuWeight 1 • popoviciuLeftTargets x y z 1 -
          popoviciuWeight 1 • popoviciuMidpoints x y z 1) +
        ((popoviciuWeight 2 • popoviciuLeftTargets x y z 2 -
          popoviciuWeight 2 • popoviciuMidpoints x y z 2) +
        (popoviciuWeight 3 • popoviciuLeftTargets x y z 3 -
          popoviciuWeight 3 • popoviciuMidpoints x y z 3))) = 0 := by
      simp only [popoviciuWeight_apply, popoviciuLeftTargets_zero, popoviciuLeftTargets_one,
        popoviciuLeftTargets_two, popoviciuLeftTargets_three, popoviciuMidpoints_zero,
        popoviciuMidpoints_one, popoviciuMidpoints_two, popoviciuMidpoints_three]
      module
    rw [heq]
  · rw [show Iic (4 : Fin 6) = {0, 1, 2, 3, 4} by decide]
    simp only [sum_insert (by decide : (0 : Fin 6) ∉ ({1, 2, 3, 4} : Finset (Fin 6))),
      sum_insert (by decide : (1 : Fin 6) ∉ ({2, 3, 4} : Finset (Fin 6))),
      sum_insert (by decide : (2 : Fin 6) ∉ ({3, 4} : Finset (Fin 6))),
      sum_insert (by decide : (3 : Fin 6) ∉ ({4} : Finset (Fin 6))), sum_singleton]
    have heq : (popoviciuWeight 0 • popoviciuLeftTargets x y z 0 -
          popoviciuWeight 0 • popoviciuMidpoints x y z 0) +
        ((popoviciuWeight 1 • popoviciuLeftTargets x y z 1 -
          popoviciuWeight 1 • popoviciuMidpoints x y z 1) +
        ((popoviciuWeight 2 • popoviciuLeftTargets x y z 2 -
          popoviciuWeight 2 • popoviciuMidpoints x y z 2) +
        ((popoviciuWeight 3 • popoviciuLeftTargets x y z 3 -
          popoviciuWeight 3 • popoviciuMidpoints x y z 3) +
        (popoviciuWeight 4 • popoviciuLeftTargets x y z 4 -
          popoviciuWeight 4 • popoviciuMidpoints x y z 4)))) =
        (1 / 12 : ℝ) • (y - z) := by
      simp only [popoviciuWeight_apply, popoviciuLeftTargets_zero, popoviciuLeftTargets_one,
        popoviciuLeftTargets_two, popoviciuLeftTargets_three, popoviciuLeftTargets_four,
        popoviciuMidpoints_zero, popoviciuMidpoints_one, popoviciuMidpoints_two,
        popoviciuMidpoints_three, popoviciuMidpoints_four]
      module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hzy)
  · rw [show Iic (5 : Fin 6) = univ by decide, sum_sub_distrib, hsum_eq, sub_self]

/-- **Six-point `L↓`-majorization (right barycenter regime)**: in any ordered real vector space
`E`, if `z ≤ (1 / 3) • (x + y + z) ≤ y ≤ x`, then `popoviciuMidpoints x y z` is `L↓`-majorized by
`popoviciuRightTargets x y z` with uniform weights `1 / 6`. -/
theorem ldownMajorized_popoviciu_right {x y z : E}
    (hzm : z ≤ (1 / 3 : ℝ) • (x + y + z)) (hmy : (1 / 3 : ℝ) • (x + y + z) ≤ y)
    (hyx : y ≤ x) :
    LDownMajorized popoviciuWeight (popoviciuMidpoints x y z) (popoviciuRightTargets x y z) := by
  have hzy : z ≤ y := hzm.trans hmy
  have hsum_eq : ∑ k : Fin 6, popoviciuWeight k • popoviciuMidpoints x y z k =
      ∑ k : Fin 6, popoviciuWeight k • popoviciuRightTargets x y z k := by
    simp only [Fin.sum_univ_six, popoviciuWeight_apply,
      popoviciuMidpoints_zero, popoviciuMidpoints_one, popoviciuMidpoints_two,
      popoviciuMidpoints_three, popoviciuMidpoints_four, popoviciuMidpoints_five,
      popoviciuRightTargets_zero, popoviciuRightTargets_one, popoviciuRightTargets_two,
      popoviciuRightTargets_three, popoviciuRightTargets_four, popoviciuRightTargets_five]
    module
  refine (ldownMajorized_def _ _ _).mpr
    ⟨(weakLDownMajorized_def _ _ _).mpr
      ⟨isProbWeight_popoviciuWeight, antitone_popoviciuMidpoints hzy hyx, fun n ↦ ?_⟩,
    hsum_eq⟩
  rw [← sub_nonneg, ← sum_sub_distrib]
  fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [show Iic (0 : Fin 6) = {0} by decide, sum_singleton]
    have heq : popoviciuWeight 0 • popoviciuRightTargets x y z 0 -
        popoviciuWeight 0 • popoviciuMidpoints x y z 0 = (1 / 12 : ℝ) • (x - y) := by
      simp only [popoviciuWeight_apply, popoviciuRightTargets_zero, popoviciuMidpoints_zero]
      module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hyx)
  · rw [show Iic (1 : Fin 6) = {0, 1} by decide]
    simp only [sum_insert (by decide : (0 : Fin 6) ∉ ({1} : Finset (Fin 6))), sum_singleton]
    have heq : (popoviciuWeight 0 • popoviciuRightTargets x y z 0 -
          popoviciuWeight 0 • popoviciuMidpoints x y z 0) +
        (popoviciuWeight 1 • popoviciuRightTargets x y z 1 -
          popoviciuWeight 1 • popoviciuMidpoints x y z 1) = 0 := by
      simp only [popoviciuWeight_apply, popoviciuRightTargets_zero, popoviciuRightTargets_one,
        popoviciuMidpoints_zero, popoviciuMidpoints_one]
      module
    rw [heq]
  · rw [show Iic (2 : Fin 6) = {0, 1, 2} by decide]
    simp only [sum_insert (by decide : (0 : Fin 6) ∉ ({1, 2} : Finset (Fin 6))),
      sum_insert (by decide : (1 : Fin 6) ∉ ({2} : Finset (Fin 6))), sum_singleton]
    have heq : (popoviciuWeight 0 • popoviciuRightTargets x y z 0 -
          popoviciuWeight 0 • popoviciuMidpoints x y z 0) +
        ((popoviciuWeight 1 • popoviciuRightTargets x y z 1 -
          popoviciuWeight 1 • popoviciuMidpoints x y z 1) +
        (popoviciuWeight 2 • popoviciuRightTargets x y z 2 -
          popoviciuWeight 2 • popoviciuMidpoints x y z 2)) =
        (1 / 12 : ℝ) • (y - (1 / 3 : ℝ) • (x + y + z)) := by
      simp only [popoviciuWeight_apply, popoviciuRightTargets_zero, popoviciuRightTargets_one,
        popoviciuRightTargets_two, popoviciuMidpoints_zero, popoviciuMidpoints_one,
        popoviciuMidpoints_two]
      module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hmy)
  · rw [show Iic (3 : Fin 6) = {0, 1, 2, 3} by decide]
    simp only [sum_insert (by decide : (0 : Fin 6) ∉ ({1, 2, 3} : Finset (Fin 6))),
      sum_insert (by decide : (1 : Fin 6) ∉ ({2, 3} : Finset (Fin 6))),
      sum_insert (by decide : (2 : Fin 6) ∉ ({3} : Finset (Fin 6))), sum_singleton]
    have heq : (popoviciuWeight 0 • popoviciuRightTargets x y z 0 -
          popoviciuWeight 0 • popoviciuMidpoints x y z 0) +
        ((popoviciuWeight 1 • popoviciuRightTargets x y z 1 -
          popoviciuWeight 1 • popoviciuMidpoints x y z 1) +
        ((popoviciuWeight 2 • popoviciuRightTargets x y z 2 -
          popoviciuWeight 2 • popoviciuMidpoints x y z 2) +
        (popoviciuWeight 3 • popoviciuRightTargets x y z 3 -
          popoviciuWeight 3 • popoviciuMidpoints x y z 3))) =
        (1 / 6 : ℝ) • (y - (1 / 3 : ℝ) • (x + y + z)) := by
      simp only [popoviciuWeight_apply, popoviciuRightTargets_zero, popoviciuRightTargets_one,
        popoviciuRightTargets_two, popoviciuRightTargets_three, popoviciuMidpoints_zero,
        popoviciuMidpoints_one, popoviciuMidpoints_two, popoviciuMidpoints_three]
      module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hmy)
  · rw [show Iic (4 : Fin 6) = {0, 1, 2, 3, 4} by decide]
    simp only [sum_insert (by decide : (0 : Fin 6) ∉ ({1, 2, 3, 4} : Finset (Fin 6))),
      sum_insert (by decide : (1 : Fin 6) ∉ ({2, 3, 4} : Finset (Fin 6))),
      sum_insert (by decide : (2 : Fin 6) ∉ ({3, 4} : Finset (Fin 6))),
      sum_insert (by decide : (3 : Fin 6) ∉ ({4} : Finset (Fin 6))), sum_singleton]
    have heq : (popoviciuWeight 0 • popoviciuRightTargets x y z 0 -
          popoviciuWeight 0 • popoviciuMidpoints x y z 0) +
        ((popoviciuWeight 1 • popoviciuRightTargets x y z 1 -
          popoviciuWeight 1 • popoviciuMidpoints x y z 1) +
        ((popoviciuWeight 2 • popoviciuRightTargets x y z 2 -
          popoviciuWeight 2 • popoviciuMidpoints x y z 2) +
        ((popoviciuWeight 3 • popoviciuRightTargets x y z 3 -
          popoviciuWeight 3 • popoviciuMidpoints x y z 3) +
        (popoviciuWeight 4 • popoviciuRightTargets x y z 4 -
          popoviciuWeight 4 • popoviciuMidpoints x y z 4)))) =
        (1 / 12 : ℝ) • (y - z) := by
      simp only [popoviciuWeight_apply, popoviciuRightTargets_zero, popoviciuRightTargets_one,
        popoviciuRightTargets_two, popoviciuRightTargets_three, popoviciuRightTargets_four,
        popoviciuMidpoints_zero, popoviciuMidpoints_one, popoviciuMidpoints_two,
        popoviciuMidpoints_three, popoviciuMidpoints_four]
      module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hzy)
  · rw [show Iic (5 : Fin 6) = univ by decide, sum_sub_distrib, hsum_eq, sub_self]

end OrderedSixPoint

end SixPointMajorization

/-! ### 2. Vector Popoviciu inequalities -/

section VectorPopoviciu

private lemma norm_midpoint_sub_left {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) :
    ‖(1 / 2 : ℝ) • (x + y) - x‖ = ‖x - y‖ / 2 := by
  have heq : (1 / 2 : ℝ) • (x + y) - x = (- (1 / 2 : ℝ)) • (x - y) := by module
  rw [heq, norm_smul, Real.norm_eq_abs, show |(- (1 / 2 : ℝ))| = 1 / 2 by norm_num]
  ring

private lemma norm_midpoint_sub_right {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) :
    ‖(1 / 2 : ℝ) • (x + y) - y‖ = ‖x - y‖ / 2 := by
  have heq : (1 / 2 : ℝ) • (x + y) - y = (1 / 2 : ℝ) • (x - y) := by module
  rw [heq, norm_smul, Real.norm_eq_abs, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  ring

private lemma norm_midpoint_xy_sub_barycenter {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x y z : E) :
    ‖(1 / 2 : ℝ) • (x + y) - (1 / 3 : ℝ) • (x + y + z)‖ = ‖(2 : ℝ) • z - x - y‖ / 6 := by
  have heq : (1 / 2 : ℝ) • (x + y) - (1 / 3 : ℝ) • (x + y + z) =
      (- (1 / 6 : ℝ)) • ((2 : ℝ) • z - x - y) := by module
  rw [heq, norm_smul, Real.norm_eq_abs, show |(- (1 / 6 : ℝ))| = 1 / 6 by norm_num]
  ring

private lemma norm_midpoint_zx_sub_barycenter {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x y z : E) :
    ‖(1 / 2 : ℝ) • (z + x) - (1 / 3 : ℝ) • (x + y + z)‖ = ‖(2 : ℝ) • y - x - z‖ / 6 := by
  have heq : (1 / 2 : ℝ) • (z + x) - (1 / 3 : ℝ) • (x + y + z) =
      (- (1 / 6 : ℝ)) • ((2 : ℝ) • y - x - z) := by module
  rw [heq, norm_smul, Real.norm_eq_abs, show |(- (1 / 6 : ℝ))| = 1 / 6 by norm_num]
  ring

private lemma norm_midpoint_yz_sub_barycenter {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x y z : E) :
    ‖(1 / 2 : ℝ) • (y + z) - (1 / 3 : ℝ) • (x + y + z)‖ = ‖(2 : ℝ) • x - y - z‖ / 6 := by
  have heq : (1 / 2 : ℝ) • (y + z) - (1 / 3 : ℝ) • (x + y + z) =
      (- (1 / 6 : ℝ)) • ((2 : ℝ) • x - y - z) := by module
  rw [heq, norm_smul, Real.norm_eq_abs, show |(- (1 / 6 : ℝ))| = 1 / 6 by norm_num]
  ring

section BanachOrdered

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]

/-- **Unperturbed vector Popoviciu inequality (left barycenter regime)**: in ordered real normed
spaces `E` and `F` (with closed positive cone on `F`), for any convex set `C ⊆ E` and map
`Φ : E → F` that is Gâteaux differentiable with isotone Gâteaux differential on `C`, every
`x, y, z ∈ C` with `z ≤ y ≤ (1 / 3) • (x + y + z) ≤ x` satisfies the unperturbed vector
Popoviciu inequality. -/
theorem popoviciu_isotoneDeriv_le_left {C : Set E} (hC : Convex ℝ C)
    {Φ : E → F} (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C)
    {x y z : E} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hzy : z ≤ y) (hym : y ≤ (1 / 3 : ℝ) • (x + y + z))
    (hmx : (1 / 3 : ℝ) • (x + y + z) ≤ x) :
    (2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (x + y)) + Φ ((1 / 2 : ℝ) • (y + z)) +
        Φ ((1 / 2 : ℝ) • (z + x))) ≤
      (1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ ((1 / 3 : ℝ) • (x + y + z)) := by
  set m : E := (1 / 3 : ℝ) • (x + y + z)
  have hyx : y ≤ x := hym.trans hmx
  have hzx : z ≤ x := hzy.trans hyx
  have hmC : m ∈ C := barycenter3_mem_of_convex hC hx hy hz
  have hxyC : (1 / 2 : ℝ) • (x + y) ∈ C := midpoint_mem_of_convex hC hx hy
  have hzxC : (1 / 2 : ℝ) • (z + x) ∈ C := midpoint_mem_of_convex hC hz hx
  have hyzC : (1 / 2 : ℝ) • (y + z) ∈ C := midpoint_mem_of_convex hC hy hz
  have hc0 : (1 / 2 : ℝ) • (x + y) ≤ x := sub_nonneg.mp <| by
    have heq : x - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • (x - y) := by module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hyx)
  have hc1 : m ≤ (1 / 2 : ℝ) • (x + y) := sub_nonneg.mp <| by
    have heq : (1 / 2 : ℝ) • (x + y) - m =
        (1 / 6 : ℝ) • (x - z) + (1 / 6 : ℝ) • (y - z) := by dsimp only [m]; module
    rw [heq]; exact add_nonneg (smul_nonneg (by norm_num) (sub_nonneg.mpr hzx))
      (smul_nonneg (by norm_num) (sub_nonneg.mpr hzy))
  have hc2 : m ≤ (1 / 2 : ℝ) • (z + x) := sub_nonneg.mp <| by
    have heq : (1 / 2 : ℝ) • (z + x) - m = (1 / 2 : ℝ) • (m - y) := by dsimp only [m]; module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hym)
  have hc4 : (1 / 2 : ℝ) • (y + z) ≤ y := sub_nonneg.mp <| by
    have heq : y - (1 / 2 : ℝ) • (y + z) = (1 / 2 : ℝ) • (y - z) := by module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hzy)
  have hc5 : z ≤ (1 / 2 : ℝ) • (y + z) := sub_nonneg.mp <| by
    have heq : (1 / 2 : ℝ) • (y + z) - z = (1 / 2 : ℝ) • (y - z) := by module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hzy)
  have hg0 := gateauxDeriv_le_sub_of_comparable hC hdiff hiso hxyC hx (Or.inl hc0)
  have hg1 := gateauxDeriv_le_sub_of_comparable hC hdiff hiso hxyC hmC (Or.inr hc1)
  have hg2 := gateauxDeriv_le_sub_of_comparable hC hdiff hiso hzxC hmC (Or.inr hc2)
  have hg4 := gateauxDeriv_le_sub_of_comparable hC hdiff hiso hyzC hy (Or.inl hc4)
  have hg5 := gateauxDeriv_le_sub_of_comparable hC hdiff hiso hyzC hz (Or.inr hc5)
  have hmid_le : (1 / 2 : ℝ) • (z + x) ≤ (1 / 2 : ℝ) • (x + y) := sub_nonneg.mp <| by
    have heq : (1 / 2 : ℝ) • (x + y) - (1 / 2 : ℝ) • (z + x) = (1 / 2 : ℝ) • (y - z) := by module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hzy)
  have hiso_step : _root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (z + x)) (m - y) ≤
      _root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (x + y)) (m - y) :=
    operatorConeLe_def _ _ |>.mp
      (isIsotoneDerivOn_def Φ C |>.mp hiso hzxC hxyC hmid_le) (sub_nonneg.mpr hym)
  have hsum_lhs :
      (_root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (x + y)) (x - (1 / 2 : ℝ) • (x + y)) +
        _root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (x + y)) (m - (1 / 2 : ℝ) • (x + y))) +
      (_root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (z + x)) (m - (1 / 2 : ℝ) • (z + x)) +
        _root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (z + x)) (m - (1 / 2 : ℝ) • (z + x))) +
      (_root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (y + z)) (y - (1 / 2 : ℝ) • (y + z)) +
        _root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (y + z)) (z - (1 / 2 : ℝ) • (y + z))) =
      _root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (x + y)) (m - y) -
        _root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (z + x)) (m - y) := by
    rw [← map_add, ← map_add, ← map_add]
    have hd1 : (x - (1 / 2 : ℝ) • (x + y)) + (m - (1 / 2 : ℝ) • (x + y)) = m - y := by module
    have hd2 : (m - (1 / 2 : ℝ) • (z + x)) + (m - (1 / 2 : ℝ) • (z + x)) = -(m - y) := by
      dsimp only [m]; module
    have hd3 : (y - (1 / 2 : ℝ) • (y + z)) + (z - (1 / 2 : ℝ) • (y + z)) = 0 := by module
    rw [hd1, hd2, hd3, map_neg, map_zero]; abel
  have h6 : 0 ≤ (Φ x - Φ ((1 / 2 : ℝ) • (x + y)) + (Φ m - Φ ((1 / 2 : ℝ) • (x + y)))) +
      ((Φ m - Φ ((1 / 2 : ℝ) • (z + x))) + (Φ m - Φ ((1 / 2 : ℝ) • (z + x)))) +
      ((Φ y - Φ ((1 / 2 : ℝ) • (y + z))) + (Φ z - Φ ((1 / 2 : ℝ) • (y + z)))) := by
    refine (sub_nonneg.mpr hiso_step).trans ?_
    rw [← hsum_lhs]
    exact add_le_add (add_le_add (add_le_add hg0 hg1) (add_le_add hg2 hg2)) (add_le_add hg4 hg5)
  have hscale := smul_le_smul_of_nonneg_left h6 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  rw [smul_zero] at hscale
  have hrearr : (1 / 3 : ℝ) •
      ((Φ x - Φ ((1 / 2 : ℝ) • (x + y)) + (Φ m - Φ ((1 / 2 : ℝ) • (x + y)))) +
        ((Φ m - Φ ((1 / 2 : ℝ) • (z + x))) + (Φ m - Φ ((1 / 2 : ℝ) • (z + x)))) +
        ((Φ y - Φ ((1 / 2 : ℝ) • (y + z))) + (Φ z - Φ ((1 / 2 : ℝ) • (y + z))))) =
      ((1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ m) -
        (2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (x + y)) + Φ ((1 / 2 : ℝ) • (y + z)) +
          Φ ((1 / 2 : ℝ) • (z + x))) := by module
  rw [hrearr] at hscale
  exact sub_nonneg.mp hscale

/-- **Unperturbed vector Popoviciu inequality (right barycenter regime)**: in ordered real normed
spaces `E` and `F` (with closed positive cone on `F`), for any convex set `C ⊆ E` and map
`Φ : E → F` that is Gâteaux differentiable with isotone Gâteaux differential on `C`, every
`x, y, z ∈ C` with `z ≤ (1 / 3) • (x + y + z) ≤ y ≤ x` satisfies the unperturbed vector
Popoviciu inequality. -/
theorem popoviciu_isotoneDeriv_le_right {C : Set E} (hC : Convex ℝ C)
    {Φ : E → F} (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C)
    {x y z : E} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hzm : z ≤ (1 / 3 : ℝ) • (x + y + z)) (hmy : (1 / 3 : ℝ) • (x + y + z) ≤ y)
    (hyx : y ≤ x) :
    (2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (x + y)) + Φ ((1 / 2 : ℝ) • (y + z)) +
        Φ ((1 / 2 : ℝ) • (z + x))) ≤
      (1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ ((1 / 3 : ℝ) • (x + y + z)) := by
  set m : E := (1 / 3 : ℝ) • (x + y + z)
  have hzy : z ≤ y := hzm.trans hmy
  have hzx : z ≤ x := hzy.trans hyx
  have hmC : m ∈ C := barycenter3_mem_of_convex hC hx hy hz
  have hxyC : (1 / 2 : ℝ) • (x + y) ∈ C := midpoint_mem_of_convex hC hx hy
  have hzxC : (1 / 2 : ℝ) • (z + x) ∈ C := midpoint_mem_of_convex hC hz hx
  have hyzC : (1 / 2 : ℝ) • (y + z) ∈ C := midpoint_mem_of_convex hC hy hz
  have hc0 : (1 / 2 : ℝ) • (x + y) ≤ x := sub_nonneg.mp <| by
    have heq : x - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • (x - y) := by module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hyx)
  have hc1 : y ≤ (1 / 2 : ℝ) • (x + y) := sub_nonneg.mp <| by
    have heq : (1 / 2 : ℝ) • (x + y) - y = (1 / 2 : ℝ) • (x - y) := by module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hyx)
  have hc2 : (1 / 2 : ℝ) • (z + x) ≤ m := sub_nonneg.mp <| by
    have heq : m - (1 / 2 : ℝ) • (z + x) = (1 / 2 : ℝ) • (y - m) := by dsimp only [m]; module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hmy)
  have hc4 : (1 / 2 : ℝ) • (y + z) ≤ m := sub_nonneg.mp <| by
    have heq : m - (1 / 2 : ℝ) • (y + z) =
        (1 / 6 : ℝ) • (x - y) + (1 / 6 : ℝ) • (x - z) := by dsimp only [m]; module
    rw [heq]; exact add_nonneg (smul_nonneg (by norm_num) (sub_nonneg.mpr hyx))
      (smul_nonneg (by norm_num) (sub_nonneg.mpr hzx))
  have hc5 : z ≤ (1 / 2 : ℝ) • (y + z) := sub_nonneg.mp <| by
    have heq : (1 / 2 : ℝ) • (y + z) - z = (1 / 2 : ℝ) • (y - z) := by module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hzy)
  have hg0 := gateauxDeriv_le_sub_of_comparable hC hdiff hiso hxyC hx (Or.inl hc0)
  have hg1 := gateauxDeriv_le_sub_of_comparable hC hdiff hiso hxyC hy (Or.inr hc1)
  have hg2 := gateauxDeriv_le_sub_of_comparable hC hdiff hiso hzxC hmC (Or.inl hc2)
  have hg4 := gateauxDeriv_le_sub_of_comparable hC hdiff hiso hyzC hmC (Or.inl hc4)
  have hg5 := gateauxDeriv_le_sub_of_comparable hC hdiff hiso hyzC hz (Or.inr hc5)
  have hmid_le : (1 / 2 : ℝ) • (y + z) ≤ (1 / 2 : ℝ) • (z + x) := sub_nonneg.mp <| by
    have heq : (1 / 2 : ℝ) • (z + x) - (1 / 2 : ℝ) • (y + z) = (1 / 2 : ℝ) • (x - y) := by module
    rw [heq]; exact smul_nonneg (by norm_num) (sub_nonneg.mpr hyx)
  have hiso_step : _root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (y + z)) (y - m) ≤
      _root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (z + x)) (y - m) :=
    operatorConeLe_def _ _ |>.mp
      (isIsotoneDerivOn_def Φ C |>.mp hiso hyzC hzxC hmid_le) (sub_nonneg.mpr hmy)
  have hsum_lhs :
      (_root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (x + y)) (x - (1 / 2 : ℝ) • (x + y)) +
        _root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (x + y)) (y - (1 / 2 : ℝ) • (x + y))) +
      (_root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (z + x)) (m - (1 / 2 : ℝ) • (z + x)) +
        _root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (z + x)) (m - (1 / 2 : ℝ) • (z + x))) +
      (_root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (y + z)) (m - (1 / 2 : ℝ) • (y + z)) +
        _root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (y + z)) (z - (1 / 2 : ℝ) • (y + z))) =
      _root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (z + x)) (y - m) -
        _root_.gateauxDeriv ℝ Φ ((1 / 2 : ℝ) • (y + z)) (y - m) := by
    rw [← map_add, ← map_add, ← map_add]
    have hd1 : (x - (1 / 2 : ℝ) • (x + y)) + (y - (1 / 2 : ℝ) • (x + y)) = 0 := by module
    have hd2 : (m - (1 / 2 : ℝ) • (z + x)) + (m - (1 / 2 : ℝ) • (z + x)) = y - m := by
      dsimp only [m]; module
    have hd3 : (m - (1 / 2 : ℝ) • (y + z)) + (z - (1 / 2 : ℝ) • (y + z)) = -(y - m) := by
      dsimp only [m]; module
    rw [hd1, hd2, hd3, map_neg, map_zero]; abel
  have h6 : 0 ≤ (Φ x - Φ ((1 / 2 : ℝ) • (x + y)) + (Φ y - Φ ((1 / 2 : ℝ) • (x + y)))) +
      ((Φ m - Φ ((1 / 2 : ℝ) • (z + x))) + (Φ m - Φ ((1 / 2 : ℝ) • (z + x)))) +
      ((Φ m - Φ ((1 / 2 : ℝ) • (y + z))) + (Φ z - Φ ((1 / 2 : ℝ) • (y + z)))) := by
    refine (sub_nonneg.mpr hiso_step).trans ?_
    rw [← hsum_lhs]
    exact add_le_add (add_le_add (add_le_add hg0 hg1) (add_le_add hg2 hg2)) (add_le_add hg4 hg5)
  have hscale := smul_le_smul_of_nonneg_left h6 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  rw [smul_zero] at hscale
  have hrearr : (1 / 3 : ℝ) •
      ((Φ x - Φ ((1 / 2 : ℝ) • (x + y)) + (Φ y - Φ ((1 / 2 : ℝ) • (x + y)))) +
        ((Φ m - Φ ((1 / 2 : ℝ) • (z + x))) + (Φ m - Φ ((1 / 2 : ℝ) • (z + x)))) +
        ((Φ m - Φ ((1 / 2 : ℝ) • (y + z))) + (Φ z - Φ ((1 / 2 : ℝ) • (y + z))))) =
      ((1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ m) -
        (2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (x + y)) + Φ ((1 / 2 : ℝ) • (y + z)) +
          Φ ((1 / 2 : ℝ) • (z + x))) := by module
  rw [hrearr] at hscale
  exact sub_nonneg.mp hscale

/-- **Sharp `ω`-convex vector Popoviciu inequality (left barycenter regime)**: in ordered real
normed spaces `E` and `F` (with closed positive cone on `F`), for any `ω`-convex, Gâteaux
differentiable map `Φ : E → F` with isotone Gâteaux differential on a (not necessarily open)
convex set `C ⊆ E` and any `x, y, z ∈ C` with `z ≤ y ≤ (1 / 3) • (x + y + z) ≤ x`, scaling
`LDownMajorized.omegaConvexOn_le` at `ldownMajorized_popoviciu_left` yields Popoviciu's
inequality with doubled modulus weights `(1/3, 1/3, 2/3, 2/3)`. -/
theorem popoviciu_omegaConvexOn_sharp_le_left {C : Set E} {ω : ℝ → F} {Φ : E → F}
    (hconv : OmegaConvexOn C ω Φ) (hdiff : GateauxDifferentiableOn Φ C)
    (hiso : IsIsotoneDerivOn Φ C) {x y z : E} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hzy : z ≤ y) (hym : y ≤ (1 / 3 : ℝ) • (x + y + z))
    (hmx : (1 / 3 : ℝ) • (x + y + z) ≤ x) :
    (2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (x + y)) + Φ ((1 / 2 : ℝ) • (y + z)) +
        Φ ((1 / 2 : ℝ) • (z + x))) +
      ((1 / 3 : ℝ) • ω (‖x - y‖ / 2) +
        (1 / 3 : ℝ) • ω (‖(2 : ℝ) • z - x - y‖ / 6) +
        (2 / 3 : ℝ) • ω (‖(2 : ℝ) • y - x - z‖ / 6) +
        (2 / 3 : ℝ) • ω (‖z - y‖ / 2)) ≤
      (1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ ((1 / 3 : ℝ) • (x + y + z)) := by
  have hmaj := (ldownMajorized_popoviciu_left hzy hym hmx).omegaConvexOn_le
    (popoviciuMidpoints_mem hconv.convex hx hy hz)
    (popoviciuLeftTargets_mem hconv.convex hx hy hz) hconv hdiff hiso
  have hscale := smul_le_smul_of_nonneg_left hmaj (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [Fin.sum_univ_six, popoviciuWeight_apply,
    popoviciuMidpoints_zero, popoviciuMidpoints_one, popoviciuMidpoints_two,
    popoviciuMidpoints_three, popoviciuMidpoints_four, popoviciuMidpoints_five,
    popoviciuLeftTargets_zero, popoviciuLeftTargets_one, popoviciuLeftTargets_two,
    popoviciuLeftTargets_three, popoviciuLeftTargets_four, popoviciuLeftTargets_five,
    norm_midpoint_sub_left, norm_midpoint_sub_right, norm_midpoint_xy_sub_barycenter,
    norm_midpoint_zx_sub_barycenter, norm_sub_rev y z] at hscale
  have h1 : (2 : ℝ) • ((1 / 6 : ℝ) • Φ ((1 / 2 : ℝ) • (x + y)) +
        (1 / 6 : ℝ) • Φ ((1 / 2 : ℝ) • (x + y)) +
        (1 / 6 : ℝ) • Φ ((1 / 2 : ℝ) • (z + x)) +
        (1 / 6 : ℝ) • Φ ((1 / 2 : ℝ) • (z + x)) +
        (1 / 6 : ℝ) • Φ ((1 / 2 : ℝ) • (y + z)) +
        (1 / 6 : ℝ) • Φ ((1 / 2 : ℝ) • (y + z)) +
      ((1 / 6 : ℝ) • ω (‖x - y‖ / 2) + (1 / 6 : ℝ) • ω (‖(2 : ℝ) • z - x - y‖ / 6) +
        (1 / 6 : ℝ) • ω (‖(2 : ℝ) • y - x - z‖ / 6) +
        (1 / 6 : ℝ) • ω (‖(2 : ℝ) • y - x - z‖ / 6) +
        (1 / 6 : ℝ) • ω (‖z - y‖ / 2) + (1 / 6 : ℝ) • ω (‖z - y‖ / 2))) =
      (2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (x + y)) + Φ ((1 / 2 : ℝ) • (y + z)) +
        Φ ((1 / 2 : ℝ) • (z + x))) +
      ((1 / 3 : ℝ) • ω (‖x - y‖ / 2) + (1 / 3 : ℝ) • ω (‖(2 : ℝ) • z - x - y‖ / 6) +
        (2 / 3 : ℝ) • ω (‖(2 : ℝ) • y - x - z‖ / 6) +
        (2 / 3 : ℝ) • ω (‖z - y‖ / 2)) := by module
  have h2 : (2 : ℝ) • ((1 / 6 : ℝ) • Φ x + (1 / 6 : ℝ) • Φ ((1 / 3 : ℝ) • (x + y + z)) +
      (1 / 6 : ℝ) • Φ ((1 / 3 : ℝ) • (x + y + z)) +
      (1 / 6 : ℝ) • Φ ((1 / 3 : ℝ) • (x + y + z)) +
      (1 / 6 : ℝ) • Φ y + (1 / 6 : ℝ) • Φ z) =
      (1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ ((1 / 3 : ℝ) • (x + y + z)) := by module
  rwa [h1, h2] at hscale

/-- **Sharp `ω`-convex vector Popoviciu inequality (right barycenter regime)**: in ordered real
normed spaces `E` and `F` (with closed positive cone on `F`), for any `ω`-convex, Gâteaux
differentiable map `Φ : E → F` with isotone Gâteaux differential on a (not necessarily open)
convex set `C ⊆ E` and any `x, y, z ∈ C` with `z ≤ (1 / 3) • (x + y + z) ≤ y ≤ x`, scaling
`LDownMajorized.omegaConvexOn_le` at `ldownMajorized_popoviciu_right` yields Popoviciu's
inequality with doubled modulus weights `(2/3, 1/3, 2/3, 1/3)`. -/
theorem popoviciu_omegaConvexOn_sharp_le_right {C : Set E} {ω : ℝ → F} {Φ : E → F}
    (hconv : OmegaConvexOn C ω Φ) (hdiff : GateauxDifferentiableOn Φ C)
    (hiso : IsIsotoneDerivOn Φ C) {x y z : E} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hzm : z ≤ (1 / 3 : ℝ) • (x + y + z)) (hmy : (1 / 3 : ℝ) • (x + y + z) ≤ y)
    (hyx : y ≤ x) :
    (2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (x + y)) + Φ ((1 / 2 : ℝ) • (y + z)) +
        Φ ((1 / 2 : ℝ) • (z + x))) +
      ((2 / 3 : ℝ) • ω (‖x - y‖ / 2) +
        (1 / 3 : ℝ) • ω (‖(2 : ℝ) • x - y - z‖ / 6) +
        (2 / 3 : ℝ) • ω (‖(2 : ℝ) • y - x - z‖ / 6) +
        (1 / 3 : ℝ) • ω (‖z - y‖ / 2)) ≤
      (1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ ((1 / 3 : ℝ) • (x + y + z)) := by
  have hmaj := (ldownMajorized_popoviciu_right hzm hmy hyx).omegaConvexOn_le
    (popoviciuMidpoints_mem hconv.convex hx hy hz)
    (popoviciuRightTargets_mem hconv.convex hx hy hz) hconv hdiff hiso
  have hscale := smul_le_smul_of_nonneg_left hmaj (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [Fin.sum_univ_six, popoviciuWeight_apply,
    popoviciuMidpoints_zero, popoviciuMidpoints_one, popoviciuMidpoints_two,
    popoviciuMidpoints_three, popoviciuMidpoints_four, popoviciuMidpoints_five,
    popoviciuRightTargets_zero, popoviciuRightTargets_one, popoviciuRightTargets_two,
    popoviciuRightTargets_three, popoviciuRightTargets_four, popoviciuRightTargets_five,
    norm_midpoint_sub_left, norm_midpoint_sub_right, norm_midpoint_zx_sub_barycenter,
    norm_midpoint_yz_sub_barycenter, norm_sub_rev y z] at hscale
  have h1 : (2 : ℝ) • ((1 / 6 : ℝ) • Φ ((1 / 2 : ℝ) • (x + y)) +
        (1 / 6 : ℝ) • Φ ((1 / 2 : ℝ) • (x + y)) +
        (1 / 6 : ℝ) • Φ ((1 / 2 : ℝ) • (z + x)) +
        (1 / 6 : ℝ) • Φ ((1 / 2 : ℝ) • (z + x)) +
        (1 / 6 : ℝ) • Φ ((1 / 2 : ℝ) • (y + z)) +
        (1 / 6 : ℝ) • Φ ((1 / 2 : ℝ) • (y + z)) +
      ((1 / 6 : ℝ) • ω (‖x - y‖ / 2) + (1 / 6 : ℝ) • ω (‖x - y‖ / 2) +
        (1 / 6 : ℝ) • ω (‖(2 : ℝ) • y - x - z‖ / 6) +
        (1 / 6 : ℝ) • ω (‖(2 : ℝ) • y - x - z‖ / 6) +
        (1 / 6 : ℝ) • ω (‖(2 : ℝ) • x - y - z‖ / 6) +
        (1 / 6 : ℝ) • ω (‖z - y‖ / 2))) =
      (2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (x + y)) + Φ ((1 / 2 : ℝ) • (y + z)) +
        Φ ((1 / 2 : ℝ) • (z + x))) +
      ((2 / 3 : ℝ) • ω (‖x - y‖ / 2) + (1 / 3 : ℝ) • ω (‖(2 : ℝ) • x - y - z‖ / 6) +
        (2 / 3 : ℝ) • ω (‖(2 : ℝ) • y - x - z‖ / 6) +
        (1 / 3 : ℝ) • ω (‖z - y‖ / 2)) := by module
  have h2 : (2 : ℝ) • ((1 / 6 : ℝ) • Φ x + (1 / 6 : ℝ) • Φ y +
      (1 / 6 : ℝ) • Φ ((1 / 3 : ℝ) • (x + y + z)) +
      (1 / 6 : ℝ) • Φ ((1 / 3 : ℝ) • (x + y + z)) +
      (1 / 6 : ℝ) • Φ ((1 / 3 : ℝ) • (x + y + z)) +
      (1 / 6 : ℝ) • Φ z) =
      (1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ ((1 / 3 : ℝ) • (x + y + z)) := by module
  rwa [h1, h2] at hscale

/-- **`ω`-convex vector Popoviciu inequality (left barycenter regime)**: in ordered real normed
spaces `E` and `F` (with closed positive cone on `F`), for any `ω : ℝ → F` and any `ω`-convex,
Gâteaux differentiable map `Φ : E → F` with isotone Gâteaux differential on `C ⊆ E`, every
`x, y, z ∈ C` with `z ≤ y ≤ (1 / 3) • (x + y + z) ≤ x` satisfies the vector Popoviciu
inequality with modulus weights `(1/6, 1/6, 1/3, 1/3)`. -/
theorem popoviciu_omegaConvexOn_le_left {C : Set E} {ω : ℝ → F} {Φ : E → F}
    (hconv : OmegaConvexOn C ω Φ) (hdiff : GateauxDifferentiableOn Φ C)
    (hiso : IsIsotoneDerivOn Φ C) {x y z : E} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hzy : z ≤ y) (hym : y ≤ (1 / 3 : ℝ) • (x + y + z))
    (hmx : (1 / 3 : ℝ) • (x + y + z) ≤ x) :
    (2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (x + y)) + Φ ((1 / 2 : ℝ) • (y + z)) +
        Φ ((1 / 2 : ℝ) • (z + x))) +
      ((1 / 6 : ℝ) • ω (‖x - y‖ / 2) +
        (1 / 6 : ℝ) • ω (‖(2 : ℝ) • z - x - y‖ / 6) +
        (1 / 3 : ℝ) • ω (‖(2 : ℝ) • y - x - z‖ / 6) +
        (1 / 3 : ℝ) • ω (‖z - y‖ / 2)) ≤
      (1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ ((1 / 3 : ℝ) • (x + y + z)) := by
  have h0 := popoviciu_isotoneDeriv_le_left hconv.convex hdiff hiso hx hy hz hzy hym hmx
  have hsharp := popoviciu_omegaConvexOn_sharp_le_left hconv hdiff hiso hx hy hz hzy hym hmx
  have havg := smul_le_smul_of_nonneg_left (add_le_add h0 hsharp) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have h1 : (1 / 2 : ℝ) •
      ((2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (x + y)) + Φ ((1 / 2 : ℝ) • (y + z)) +
          Φ ((1 / 2 : ℝ) • (z + x))) +
        ((2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (x + y)) + Φ ((1 / 2 : ℝ) • (y + z)) +
            Φ ((1 / 2 : ℝ) • (z + x))) +
          ((1 / 3 : ℝ) • ω (‖x - y‖ / 2) + (1 / 3 : ℝ) • ω (‖(2 : ℝ) • z - x - y‖ / 6) +
            (2 / 3 : ℝ) • ω (‖(2 : ℝ) • y - x - z‖ / 6) + (2 / 3 : ℝ) • ω (‖z - y‖ / 2)))) =
      (2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (x + y)) + Φ ((1 / 2 : ℝ) • (y + z)) +
        Φ ((1 / 2 : ℝ) • (z + x))) +
      ((1 / 6 : ℝ) • ω (‖x - y‖ / 2) + (1 / 6 : ℝ) • ω (‖(2 : ℝ) • z - x - y‖ / 6) +
        (1 / 3 : ℝ) • ω (‖(2 : ℝ) • y - x - z‖ / 6) + (1 / 3 : ℝ) • ω (‖z - y‖ / 2)) := by module
  have h2 : (1 / 2 : ℝ) • (((1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ ((1 / 3 : ℝ) • (x + y + z))) +
      ((1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ ((1 / 3 : ℝ) • (x + y + z)))) =
      (1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ ((1 / 3 : ℝ) • (x + y + z)) := by module
  rwa [h1, h2] at havg

/-- **`ω`-convex vector Popoviciu inequality (right barycenter regime)**: in ordered real normed
spaces `E` and `F` (with closed positive cone on `F`), for any `ω : ℝ → F` and any `ω`-convex,
Gâteaux differentiable map `Φ : E → F` with isotone Gâteaux differential on `C ⊆ E`, every
`x, y, z ∈ C` with `z ≤ (1 / 3) • (x + y + z) ≤ y ≤ x` satisfies the vector Popoviciu
inequality with modulus weights `(1/3, 1/6, 1/3, 1/6)`. -/
theorem popoviciu_omegaConvexOn_le_right {C : Set E} {ω : ℝ → F} {Φ : E → F}
    (hconv : OmegaConvexOn C ω Φ) (hdiff : GateauxDifferentiableOn Φ C)
    (hiso : IsIsotoneDerivOn Φ C) {x y z : E} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hzm : z ≤ (1 / 3 : ℝ) • (x + y + z)) (hmy : (1 / 3 : ℝ) • (x + y + z) ≤ y)
    (hyx : y ≤ x) :
    (2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (x + y)) + Φ ((1 / 2 : ℝ) • (y + z)) +
        Φ ((1 / 2 : ℝ) • (z + x))) +
      ((1 / 3 : ℝ) • ω (‖x - y‖ / 2) +
        (1 / 6 : ℝ) • ω (‖(2 : ℝ) • x - y - z‖ / 6) +
        (1 / 3 : ℝ) • ω (‖(2 : ℝ) • y - x - z‖ / 6) +
        (1 / 6 : ℝ) • ω (‖z - y‖ / 2)) ≤
      (1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ ((1 / 3 : ℝ) • (x + y + z)) := by
  have h0 := popoviciu_isotoneDeriv_le_right hconv.convex hdiff hiso hx hy hz hzm hmy hyx
  have hsharp := popoviciu_omegaConvexOn_sharp_le_right hconv hdiff hiso hx hy hz hzm hmy hyx
  have havg := smul_le_smul_of_nonneg_left (add_le_add h0 hsharp) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have h1 : (1 / 2 : ℝ) •
      ((2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (x + y)) + Φ ((1 / 2 : ℝ) • (y + z)) +
          Φ ((1 / 2 : ℝ) • (z + x))) +
        ((2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (x + y)) + Φ ((1 / 2 : ℝ) • (y + z)) +
            Φ ((1 / 2 : ℝ) • (z + x))) +
          ((2 / 3 : ℝ) • ω (‖x - y‖ / 2) + (1 / 3 : ℝ) • ω (‖(2 : ℝ) • x - y - z‖ / 6) +
            (2 / 3 : ℝ) • ω (‖(2 : ℝ) • y - x - z‖ / 6) + (1 / 3 : ℝ) • ω (‖z - y‖ / 2)))) =
      (2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (x + y)) + Φ ((1 / 2 : ℝ) • (y + z)) +
        Φ ((1 / 2 : ℝ) • (z + x))) +
      ((1 / 3 : ℝ) • ω (‖x - y‖ / 2) + (1 / 6 : ℝ) • ω (‖(2 : ℝ) • x - y - z‖ / 6) +
        (1 / 3 : ℝ) • ω (‖(2 : ℝ) • y - x - z‖ / 6) + (1 / 6 : ℝ) • ω (‖z - y‖ / 2)) := by module
  have h2 : (1 / 2 : ℝ) • (((1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ ((1 / 3 : ℝ) • (x + y + z))) +
      ((1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ ((1 / 3 : ℝ) • (x + y + z)))) =
      (1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ ((1 / 3 : ℝ) • (x + y + z)) := by module
  rwa [h1, h2] at havg

end BanachOrdered

end VectorPopoviciu

/-! ### 3. Real-interval Popoviciu recovery (`main.tex:1174–1185`, `1289–1294`) and non-vacuity -/

section RealIntervalPopoviciu

/-- **Real-interval vector Popoviciu inequality (ordered triplet)**: when `I ⊆ ℝ` is convex, for
any `z ≤ y ≤ x` in `I` the barycenter `(x + y + z) / 3` lies in `[z, y] ∪ [y, x]`, so any
Gâteaux differentiable convex map `Φ : ℝ → F` into an ordered real normed space `F` with closed
positive cone satisfies Popoviciu's inequality. -/
theorem popoviciu_real_interval_convexOn_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]
    {I : Set ℝ} {Φ : ℝ → F} (hconv : ConvexOn ℝ I Φ) (hdiff : GateauxDifferentiableOn Φ I)
    {x y z : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) (hzy : z ≤ y) (hyx : y ≤ x) :
    (2 / 3 : ℝ) • (Φ ((x + y) / 2) + Φ ((y + z) / 2) + Φ ((z + x) / 2)) ≤
      (1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ ((x + y + z) / 3) := by
  have hiso := isIsotoneDerivOn_of_convexOn_real hconv hdiff
  have hm_ge : z ≤ (1 / 3 : ℝ) • (x + y + z) := by simp only [smul_eq_mul]; linarith
  have hm_le : (1 / 3 : ℝ) • (x + y + z) ≤ x := by simp only [smul_eq_mul]; linarith
  have hxy : (x + y) / 2 = (1 / 2 : ℝ) • (x + y) := by simp only [smul_eq_mul]; ring
  have hyz : (y + z) / 2 = (1 / 2 : ℝ) • (y + z) := by simp only [smul_eq_mul]; ring
  have hzx : (z + x) / 2 = (1 / 2 : ℝ) • (z + x) := by simp only [smul_eq_mul]; ring
  have hxyz : (x + y + z) / 3 = (1 / 3 : ℝ) • (x + y + z) := by simp only [smul_eq_mul]; ring
  rw [hxy, hyz, hzx, hxyz]
  rcases le_total y ((1 / 3 : ℝ) • (x + y + z)) with hym | hmy
  · exact popoviciu_isotoneDeriv_le_left hconv.1 hdiff hiso hx hy hz hzy hym hm_le
  · exact popoviciu_isotoneDeriv_le_right hconv.1 hdiff hiso hx hy hz hm_ge hmy hyx

/-- **Permutation-symmetric real-interval vector Popoviciu inequality**: for any Gâteaux
differentiable convex map `Φ : ℝ → F` from a convex set `I ⊆ ℝ` into an ordered real normed
space `F` with closed positive cone, Popoviciu's inequality holds for arbitrary unordered points
`x, y, z ∈ I`. -/
theorem popoviciu_real_interval_convexOn_unord_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]
    {I : Set ℝ} {Φ : ℝ → F} (hconv : ConvexOn ℝ I Φ) (hdiff : GateauxDifferentiableOn Φ I)
    {x y z : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    (2 / 3 : ℝ) • (Φ ((x + y) / 2) + Φ ((y + z) / 2) + Φ ((z + x) / 2)) ≤
      (1 / 3 : ℝ) • (Φ x + Φ y + Φ z) + Φ ((x + y + z) / 3) := by
  have hswap_xy : ∀ a b c : ℝ, a ∈ I → b ∈ I → c ∈ I → c ≤ b → b ≤ a →
      (2 / 3 : ℝ) • (Φ ((a + b) / 2) + Φ ((b + c) / 2) + Φ ((c + a) / 2)) ≤
        (1 / 3 : ℝ) • (Φ a + Φ b + Φ c) + Φ ((a + b + c) / 3) :=
    fun _ _ _ ha hb hc hcb hba ↦
      popoviciu_real_interval_convexOn_le hconv hdiff ha hb hc hcb hba
  rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy <;>
    rcases le_total x z with hxz | hzx
  · have h := hswap_xy z y x hz hy hx hxy hyz
    rwa [show (z + y) / 2 = (y + z) / 2 by ring, show (y + x) / 2 = (x + y) / 2 by ring,
      show (x + z) / 2 = (z + x) / 2 by ring, show (z + y + x) / 3 = (x + y + z) / 3 by ring,
      show Φ ((y + z) / 2) + Φ ((x + y) / 2) + Φ ((z + x) / 2) =
        Φ ((x + y) / 2) + Φ ((y + z) / 2) + Φ ((z + x) / 2) by abel,
      show Φ z + Φ y + Φ x = Φ x + Φ y + Φ z by abel] at h
  · exact hswap_xy x y z hx hy hz (hzx.trans hxy) (hyz.trans hzx)
  · have h := hswap_xy y z x hy hz hx hxz hzy
    rwa [show (y + z + x) / 3 = (x + y + z) / 3 by ring,
      show Φ ((y + z) / 2) + Φ ((z + x) / 2) + Φ ((x + y) / 2) =
        Φ ((x + y) / 2) + Φ ((y + z) / 2) + Φ ((z + x) / 2) by abel,
      show Φ y + Φ z + Φ x = Φ x + Φ y + Φ z by abel] at h
  · have h := hswap_xy y x z hy hx hz hzx hxy
    rwa [show (y + x) / 2 = (x + y) / 2 by ring, show (x + z) / 2 = (z + x) / 2 by ring,
      show (z + y) / 2 = (y + z) / 2 by ring, show (y + x + z) / 3 = (x + y + z) / 3 by ring,
      show Φ ((x + y) / 2) + Φ ((z + x) / 2) + Φ ((y + z) / 2) =
        Φ ((x + y) / 2) + Φ ((y + z) / 2) + Φ ((z + x) / 2) by abel,
      show Φ y + Φ x + Φ z = Φ x + Φ y + Φ z by abel] at h
  · have h := hswap_xy z x y hz hx hy hyx hxz
    rwa [show (z + x + y) / 3 = (x + y + z) / 3 by ring,
      show Φ ((z + x) / 2) + Φ ((x + y) / 2) + Φ ((y + z) / 2) =
        Φ ((x + y) / 2) + Φ ((y + z) / 2) + Φ ((z + x) / 2) by abel,
      show Φ z + Φ x + Φ y = Φ x + Φ y + Φ z by abel] at h
  · have h := hswap_xy x z y hx hz hy hyz hzx
    rwa [show (x + z) / 2 = (z + x) / 2 by ring, show (z + y) / 2 = (y + z) / 2 by ring,
      show (y + x) / 2 = (x + y) / 2 by ring, show (x + z + y) / 3 = (x + y + z) / 3 by ring,
      show Φ ((z + x) / 2) + Φ ((y + z) / 2) + Φ ((x + y) / 2) =
        Φ ((x + y) / 2) + Φ ((y + z) / 2) + Φ ((z + x) / 2) by abel,
      show Φ x + Φ z + Φ y = Φ x + Φ y + Φ z by abel] at h
  · exact hswap_xy x y z hx hy hz hzy hyx
  · exact hswap_xy x y z hx hy hz hzy hyx

/-- **Classical scalar Popoviciu inequality in Jensen-gap contractibility form**: valid for every
convex function `Φ : ℝ → ℝ` on a convex set `I ⊆ ℝ` and all `x, y, z ∈ I` without any
differentiability hypothesis, derived from `TauCeti.popoviciu_le`. -/
theorem popoviciu_scalar_jensen_gap_le {I : Set ℝ} {Φ : ℝ → ℝ} (hf : ConvexOn ℝ I Φ)
    {x y z : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    2 * ((Φ ((x + y) / 2) + Φ ((y + z) / 2) + Φ ((z + x) / 2)) / 3 - Φ ((x + y + z) / 3)) ≤
      (Φ x + Φ y + Φ z) / 3 - Φ ((x + y + z) / 3) := by
  linarith [TauCeti.popoviciu_le hf hx hy hz]

/-- **Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: simultaneously instantiates the
hypotheses and conclusions of `popoviciu_omegaConvexOn_le_left` and
`popoviciu_omegaConvexOn_le_right` on `E = EuclideanSpace ℝ (Fin 2)`, `F = ℝ`, `C = Set.univ`,
`Φ(u) = (1 / 2) * ‖u‖ ^ 2`, and `ω(r) = (1 / 2) * r ^ 2` with strict componentwise orderings in
both regimes and a strictly positive `ω`-remainder in the left regime. -/
theorem popoviciu_euclidean2_joint_nonvacuous :
    let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    let ω : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * r ^ 2
    let xA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 6]
    let yA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let zA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let xB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 6]
    let yB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 5]
    let zB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    IsOpen (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      OmegaConvexOn Set.univ ω Φ ∧ GateauxDifferentiableOn Φ Set.univ ∧
      IsIsotoneDerivOn Φ Set.univ ∧
      (zA < yA ∧ yA < (1 / 3 : ℝ) • (xA + yA + zA) ∧ (1 / 3 : ℝ) • (xA + yA + zA) < xA) ∧
      (zB < (1 / 3 : ℝ) • (xB + yB + zB) ∧ (1 / 3 : ℝ) • (xB + yB + zB) < yB ∧ yB < xB) ∧
      0 < (1 / 6 : ℝ) • ω (‖xA - yA‖ / 2) +
            (1 / 6 : ℝ) • ω (‖(2 : ℝ) • zA - xA - yA‖ / 6) +
            (1 / 3 : ℝ) • ω (‖(2 : ℝ) • yA - xA - zA‖ / 6) +
            (1 / 3 : ℝ) • ω (‖zA - yA‖ / 2) ∧
      (2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (xA + yA)) + Φ ((1 / 2 : ℝ) • (yA + zA)) +
          Φ ((1 / 2 : ℝ) • (zA + xA))) +
        ((1 / 6 : ℝ) • ω (‖xA - yA‖ / 2) +
          (1 / 6 : ℝ) • ω (‖(2 : ℝ) • zA - xA - yA‖ / 6) +
          (1 / 3 : ℝ) • ω (‖(2 : ℝ) • yA - xA - zA‖ / 6) +
          (1 / 3 : ℝ) • ω (‖zA - yA‖ / 2)) ≤
        (1 / 3 : ℝ) • (Φ xA + Φ yA + Φ zA) + Φ ((1 / 3 : ℝ) • (xA + yA + zA)) ∧
      (2 / 3 : ℝ) • (Φ ((1 / 2 : ℝ) • (xB + yB)) + Φ ((1 / 2 : ℝ) • (yB + zB)) +
          Φ ((1 / 2 : ℝ) • (zB + xB))) +
        ((1 / 3 : ℝ) • ω (‖xB - yB‖ / 2) +
          (1 / 6 : ℝ) • ω (‖(2 : ℝ) • xB - yB - zB‖ / 6) +
          (1 / 3 : ℝ) • ω (‖(2 : ℝ) • yB - xB - zB‖ / 6) +
          (1 / 6 : ℝ) • ω (‖zB - yB‖ / 2)) ≤
        (1 / 3 : ℝ) • (Φ xB + Φ yB + Φ zB) + Φ ((1 / 3 : ℝ) • (xB + yB + zB)) := by
  intro Φ ω xA yA zA xB yB zB
  obtain ⟨hunif, hdiff, hiso, -⟩ := szego_bellman_zero_gap_euclidean2
  have hconv : OmegaConvexOn Set.univ ω Φ := hunif.omegaConvexOn
  have hlt_vec : ∀ u v : EuclideanSpace ℝ (Fin 2),
      u.ofLp 0 < v.ofLp 0 → u.ofLp 1 < v.ofLp 1 → u < v := fun u v h0 h1 ↦
    lt_of_le_of_ne (fun i ↦ by fin_cases i; exacts [h0.le, h1.le]) fun heq ↦
      h0.ne (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) heq)
  have hzyA : zA < yA := hlt_vec _ _ (by norm_num [zA, yA]) (by norm_num [zA, yA])
  have hymA : yA < (1 / 3 : ℝ) • (xA + yA + zA) :=
    hlt_vec _ _ (by norm_num [xA, yA, zA]) (by norm_num [xA, yA, zA])
  have hmxA : (1 / 3 : ℝ) • (xA + yA + zA) < xA :=
    hlt_vec _ _ (by norm_num [xA, yA, zA]) (by norm_num [xA, yA, zA])
  have hzmB : zB < (1 / 3 : ℝ) • (xB + yB + zB) :=
    hlt_vec _ _ (by norm_num [xB, yB, zB]) (by norm_num [xB, yB, zB])
  have hmyB : (1 / 3 : ℝ) • (xB + yB + zB) < yB :=
    hlt_vec _ _ (by norm_num [xB, yB, zB]) (by norm_num [xB, yB, zB])
  have hyxB : yB < xB := hlt_vec _ _ (by norm_num [yB, xB]) (by norm_num [yB, xB])
  have hpos_rem : 0 < (1 / 6 : ℝ) • ω (‖xA - yA‖ / 2) +
      (1 / 6 : ℝ) • ω (‖(2 : ℝ) • zA - xA - yA‖ / 6) +
      (1 / 3 : ℝ) • ω (‖(2 : ℝ) • yA - xA - zA‖ / 6) +
      (1 / 3 : ℝ) • ω (‖zA - yA‖ / 2) := by
    have hxy_ne : xA - yA ≠ 0 := sub_ne_zero.mpr (hymA.trans hmxA).ne'
    have hxy_pos : 0 < ‖xA - yA‖ := norm_pos_iff.mpr hxy_ne
    have hω_pos : 0 < ω (‖xA - yA‖ / 2) := by dsimp only [ω]; positivity
    have hω_nn : ∀ r : ℝ, 0 ≤ ω r := fun r ↦ by dsimp only [ω]; positivity
    simp only [smul_eq_mul]
    linarith [hω_nn (‖(2 : ℝ) • zA - xA - yA‖ / 6), hω_nn (‖(2 : ℝ) • yA - xA - zA‖ / 6),
      hω_nn (‖zA - yA‖ / 2)]
  exact ⟨isOpen_univ, hconv, hdiff, hiso, ⟨hzyA, hymA, hmxA⟩, ⟨hzmB, hmyB, hyxB⟩, hpos_rem,
    popoviciu_omegaConvexOn_le_left hconv hdiff hiso (Set.mem_univ _) (Set.mem_univ _)
      (Set.mem_univ _) hzyA.le hymA.le hmxA.le,
    popoviciu_omegaConvexOn_le_right hconv hdiff hiso (Set.mem_univ _) (Set.mem_univ _)
      (Set.mem_univ _) hzmB.le hmyB.le hyxB.le⟩

end RealIntervalPopoviciu

end Papers.arxiv_2104_11605
