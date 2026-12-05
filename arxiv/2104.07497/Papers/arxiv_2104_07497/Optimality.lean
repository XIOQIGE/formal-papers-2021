module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Debnath, Debdas Ghosh, Radko
   Mesiar, Ram Surat Chauhan, "Generalized-Hukuhara Subgradient and its Application in
   Optimization Problem with Interval-valued Functions", arXiv:2104.07497 (v1),
   https://arxiv.org/abs/2104.07497. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_07497.SumRule

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex Interval Optimization Problems and Optimality Conditions

This module formalizes Section 4 (``, lines 1066--1210) of Debnath, Ghosh, Mesiar,
and Chauhan (`arXiv:2104.07497v1`) under standard Lean axioms:

* Efficient solutions `IsEfficientSolution` of `min_{x ∈ X} F(x)`.
* Sufficient optimality conditions `isEfficientSolution_of_zero_mem_ghSubdiffVec` (``)
  and `isEfficientSolution_of_not_compStrictLe_ghSubdiffVec` (``).
* Worked optimization examples and converse counterexamples `isEfficientSolution_piecewise_abs_two`
  (``) and `isEfficientSolution_quad_not_converse` (`` and Remark 7).
* Non-degenerate 2D intended-domain joint witness `nonvacuous_intended_domain_dim_two`.

## Main declarations

* `Papers.arxiv_2104_07497.IsEfficientSolution`,
  `Papers.arxiv_2104_07497.isEfficientSolution_of_zero_mem_ghSubdiffVec`,
  `Papers.arxiv_2104_07497.isEfficientSolution_of_not_compStrictLe_ghSubdiffVec`.
* `Papers.arxiv_2104_07497.isEfficientSolution_piecewise_abs_two`,
  `Papers.arxiv_2104_07497.isEfficientSolution_quad_not_converse`,
  `Papers.arxiv_2104_07497.nonvacuous_intended_domain_dim_two`.

## Source correspondence

* Section 4 (``): `IsEfficientSolution`, ``
  (`isEfficientSolution_of_zero_mem_ghSubdiffVec`), ``
  (`isEfficientSolution_piecewise_abs_two`), `` & Remark 7
  (`isEfficientSolution_quad_not_converse`), and ``
  (`isEfficientSolution_of_not_compStrictLe_ghSubdiffVec`).

## Formalization Notes

* Example 4.2 (``): singleton subdifferential equality
  `ghSubdiffVec F X x = {intervalGrad F x}` holds on the interior `(-1, 2)` and
  `[2, 4] ⊙ x ⊖ [0, 2]` equals `[2x - 2, 4x]` for `x ≥ 0`, which includes `[0, 1]` where all
  efficiency and non-necessity conclusions are proved (`isEfficientSolution_quad_not_converse`).
-/

@[expose] public section

open Set Filter Topology NonemptyInterval
open scoped Pointwise

namespace Papers.arxiv_2104_07497

private lemma convexOn_fin1_sq {X : Set (EuclideanSpace ℝ (Fin 1))} (hX : Convex ℝ X) :
    ConvexOn ℝ X (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2) :=
  ⟨hX, fun x _ y _ a b ha hb hab ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsq : a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2 =
        a * b * (x 0 - y 0) ^ 2 := by
      calc a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2
          = (a + b) * (a * (x 0) ^ 2 + b * (y 0) ^ 2) - (a * x 0 + b * y 0) ^ 2 := by
              rw [hab, one_mul]
        _ = a * b * (x 0 - y 0) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0))]⟩

private lemma convexOn_fin1_lin {X : Set (EuclideanSpace ℝ (Fin 1))} (hX : Convex ℝ X) (c : ℝ) :
    ConvexOn ℝ X (fun x : EuclideanSpace ℝ (Fin 1) ↦ c * x 0) :=
  ⟨hX, fun x _ y _ a b _ _ _ ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩


/-! ### Section 4 (``): Efficient Solutions and Optimality Conditions -/

/-- Efficient solution of the interval optimization problem `min_{x ∈ X} F(x)`:
`x₀ ∈ X` and no `x ∈ X` with `x ≠ x₀` satisfies `F(x) ≺ F(x₀)`. -/
def IsEfficientSolution {E : Type*} (X : Set E) (F : E → NonemptyInterval ℝ) (x₀ : E) : Prop :=
  x₀ ∈ X ∧ ∀ x ∈ X, x ≠ x₀ → ¬ compStrictLe (F x) (F x₀)

theorem isEfficientSolution_def {E : Type*} (X : Set E) (F : E → NonemptyInterval ℝ) (x₀ : E) :
    IsEfficientSolution X F x₀ ↔ x₀ ∈ X ∧ ∀ x ∈ X, x ≠ x₀ → ¬ compStrictLe (F x) (F x₀) :=
  Iff.rfl

/-- Sufficient optimality condition via the zero `gH`-subgradient: if `0 ∈ ghSubdiffVec F X x₀`,
then `x₀` is an efficient solution of `min_{x ∈ X} F(x)`. -/
theorem isEfficientSolution_of_zero_mem_ghSubdiffVec {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hzero : (0 : Fin n → NonemptyInterval ℝ) ∈ ghSubdiffVec F X x₀) :
    IsEfficientSolution X F x₀ := by
  rcases (isGHSubgradientVec_def F X x₀ 0).mp (mem_ghSubdiffVec_iff.mp hzero) with ⟨hx₀, hdom⟩
  refine ⟨hx₀, fun x hx _ ↦ ?_⟩
  have hle : compLe (F x₀) (F x) :=
    (compLe_iff_zero_compLe_markovSub (F x₀) (F x)).mpr
      (by simpa [intervalDot_zero_right] using hdom x hx)
  exact not_compStrictLe_of_compLe hle

/-- Sufficient variational-inequality optimality condition: if `G ∈ ghSubdiffVec F X x₀` satisfies
`¬ compStrictLe (intervalDot (x - x₀) G) 0` for every `x ∈ X`, then `x₀` is an efficient solution
of `min_{x ∈ X} F(x)`. -/
theorem isEfficientSolution_of_not_compStrictLe_ghSubdiffVec {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {G : Fin n → NonemptyInterval ℝ}
    (hG : G ∈ ghSubdiffVec F X x₀)
    (hopt : ∀ x ∈ X, ¬ compStrictLe (intervalDot (x - x₀) G) 0) :
    IsEfficientSolution X F x₀ := by
  rcases (isGHSubgradientVec_def F X x₀ G).mp (mem_ghSubdiffVec_iff.mp hG) with ⟨hx₀, hdom⟩
  refine ⟨hx₀, fun x hx _ hstrict ↦ ?_⟩
  rw [compStrictLe_iff_markovSub_compStrictLe_zero] at hstrict
  have hle := hdom x hx
  have hcomp : compStrictLe (intervalDot (x - x₀) G) 0 := by
    rw [compStrictLe_def] at hstrict ⊢
    rw [compLe_def] at hle
    refine ⟨hle.1.trans hstrict.1, hle.2.trans hstrict.2.1, fun heq ↦ ?_⟩
    rw [heq] at hle
    exact hstrict.2.2 (compLe_antisymm ⟨hstrict.1, hstrict.2.1⟩ hle)
  exact hopt x hx hcomp

/-- Piecewise absolute-value optimization witness on `X = [-2, 6]` in `EuclideanSpace ℝ (Fin 1)`:
`F` is convex on `X`, `0 ∈ ghSubdiffVec F X x₀` at `x₀ = single 0 2`, and `x₀` is an efficient
solution of `min_{x ∈ X} F(x)`. -/
theorem isEfficientSolution_piecewise_abs_two :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (-2 : ℝ) 6}
    let A₁ : NonemptyInterval ℝ := ⟨(-2, 5), by norm_num⟩
    let B₁ : NonemptyInterval ℝ := ⟨(-1, 0), by norm_num⟩
    let A₂ : NonemptyInterval ℝ := ⟨(-2, 3), by norm_num⟩
    let B₂ : NonemptyInterval ℝ := ⟨(1, 2), by norm_num⟩
    let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦
      if 1 ≤ x 0 ∧ x 0 ≤ 3 then markovSub A₁ (|x 0 - 2| • B₁) else A₂ + |x 0 - 2| • B₂
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    IsConvexIVF X F ∧
      (0 : Fin 1 → NonemptyInterval ℝ) ∈ ghSubdiffVec F X x₀ ∧
      IsEfficientSolution X F x₀ := by
  intro X A₁ B₁ A₂ B₂ F x₀
  have hF_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      F x = ⟨(-2 + |x 0 - 2|, max 5 (3 + 2 * |x 0 - 2|)), by
        have ha : 0 ≤ |x 0 - 2| := abs_nonneg _
        exact le_max_of_le_right (by linarith)⟩ := by
    intro x
    have ha : 0 ≤ |x 0 - 2| := abs_nonneg _
    dsimp only [F]
    split_ifs with h
    · have hle1 : |x 0 - 2| ≤ 1 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
      have hmin : -2 + |x 0 - 2| ≤ 5 := by linarith
      rw [smul_of_nonneg ha]
      ext
      · change min (-2 - |x 0 - 2| * -1) (5 - |x 0 - 2| * 0) = -2 + |x 0 - 2|
        rw [mul_zero, sub_zero, show -2 - |x 0 - 2| * -1 = -2 + |x 0 - 2| by ring, min_eq_left hmin]
      · change max (-2 - |x 0 - 2| * -1) (5 - |x 0 - 2| * 0) = max 5 (3 + 2 * |x 0 - 2|)
        rw [mul_zero, sub_zero, show -2 - |x 0 - 2| * -1 = -2 + |x 0 - 2| by ring,
          max_eq_right hmin, max_eq_left (by linarith : 3 + 2 * |x 0 - 2| ≤ 5)]
    · rw [smul_of_nonneg ha]
      have hgt1 : 1 < |x 0 - 2| := by
        by_contra hle
        rw [not_lt, abs_le] at hle
        exact h ⟨by linarith, by linarith⟩
      ext
      · change (-2 : ℝ) + |x 0 - 2| * 1 = -2 + |x 0 - 2|; ring
      · change (3 : ℝ) + |x 0 - 2| * 2 = max 5 (3 + 2 * |x 0 - 2|)
        rw [max_eq_right (by linarith : 5 ≤ 3 + 2 * |x 0 - 2|)]; ring
  have hXconv : Convex ℝ X := by
    intro x hx y hy a b ha hb hab
    simp only [X, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc] at hx hy ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  have hFconv : IsConvexIVF X F := by
    rw [isConvexIVF_iff_endpoints]
    have habs_conv : ∀ x y : EuclideanSpace ℝ (Fin 1), ∀ a b : ℝ,
        0 ≤ a → 0 ≤ b → a + b = 1 →
        |(a • x + b • y) 0 - 2| ≤ a * |x 0 - 2| + b * |y 0 - 2| := by
      intro x y a b ha hb hab
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show a * x 0 + b * y 0 - 2 = a * (x 0 - 2) + b * (y 0 - 2) by
        calc a * x 0 + b * y 0 - 2 = a * x 0 + b * y 0 - (a + b) * 2 := by rw [hab, one_mul]
          _ = a * (x 0 - 2) + b * (y 0 - 2) := by ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    refine ⟨⟨hXconv, fun x _ y _ a b ha hb hab ↦ ?_⟩,
        ⟨hXconv, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
    · dsimp only
      rw [hF_eq (a • x + b • y), hF_eq x, hF_eq y]
      change -2 + |(a • x + b • y) 0 - 2| ≤ a * (-2 + |x 0 - 2|) + b * (-2 + |y 0 - 2|)
      have h1 := habs_conv x y a b ha hb hab
      nlinarith
    · dsimp only
      rw [hF_eq (a • x + b • y), hF_eq x, hF_eq y]
      change max 5 (3 + 2 * |(a • x + b • y) 0 - 2|) ≤
          a * max 5 (3 + 2 * |x 0 - 2|) + b * max 5 (3 + 2 * |y 0 - 2|)
      have hlx : (5 : ℝ) ≤ max 5 (3 + 2 * |x 0 - 2|) := le_max_left _ _
      have hly : (5 : ℝ) ≤ max 5 (3 + 2 * |y 0 - 2|) := le_max_left _ _
      refine max_le (by nlinarith) ?_
      have h1 := habs_conv x y a b ha hb hab
      have hrx : 3 + 2 * |x 0 - 2| ≤ max 5 (3 + 2 * |x 0 - 2|) := le_max_right _ _
      have hry : 3 + 2 * |y 0 - 2| ≤ max 5 (3 + 2 * |y 0 - 2|) := le_max_right _ _
      nlinarith
  have hFx₀ : F x₀ = ⟨(-2, 5), by norm_num⟩ := by
    rw [hF_eq x₀]
    ext
    · change -2 + |(EuclideanSpace.single (0 : Fin 1) 2) 0 - 2| = -2
      simp
    · change max 5 (3 + 2 * |(EuclideanSpace.single (0 : Fin 1) 2) 0 - 2|) = 5
      simp; norm_num
  have hsub0 : ∀ x ∈ X, compLe (intervalDot (x - x₀) 0) (markovSub (F x) (F x₀)) := by
    intro x _
    rw [intervalDot_zero_right, hF_eq x, hFx₀, markovSub_def, compLe_def]
    simp only [toProd_zero, Prod.fst_zero, Prod.snd_zero, fst_unordered, snd_unordered]
    have ha : 0 ≤ |x 0 - 2| := abs_nonneg _
    have h1 : 0 ≤ (-2 + |x 0 - 2|) - (-2 : ℝ) := by linarith
    have h2 : 0 ≤ max 5 (3 + 2 * |x 0 - 2|) - 5 := sub_nonneg.mpr (le_max_left _ _)
    exact ⟨le_min h1 h2, le_max_of_le_left h1⟩
  have hx₀_mem : x₀ ∈ X := by
    change x₀ 0 ∈ Icc (-2 : ℝ) 6
    simp [x₀]; norm_num
  have h0_mem : (0 : Fin 1 → NonemptyInterval ℝ) ∈ ghSubdiffVec F X x₀ :=
    mem_ghSubdiffVec_iff.mpr ((isGHSubgradientVec_def F X x₀ 0).mpr ⟨hx₀_mem, hsub0⟩)
  exact ⟨hFconv, h0_mem, isEfficientSolution_of_zero_mem_ghSubdiffVec h0_mem⟩

/-- Quadratic witness on `X = [-1, 2]` in `EuclideanSpace ℝ (Fin 1)` showing that neither
`0 ∈ ghSubdiffVec F X x₀` nor
`∃ G ∈ ghSubdiffVec F X x₀, ∀ x ∈ X, ¬ compStrictLe ((x - x₀)^T ⊙ G) 0` is necessary for
`IsEfficientSolution X F x₀`: `F(x) = [x₀² - 2x₀ + 2, 2x₀² + 6]` equals
`mooreSub ((x₀²) • [1, 2]) ((x₀ + 1) • [0, 2]) + [4, 6]` on `X`, is convex and `gH`-differentiable
on `X` with singleton subdifferential `{intervalGrad F x}` on `(-1, 2)`, every `x₀ ∈ [0, 1]` is
efficient while `0 ∉ ghSubdiffVec F X x₀`, and at `0` the unique subgradient `[-2, 0]` satisfies
`(x - 0)^T ⊙ [-2, 0] ≺ 0` for every `x ∈ (0, 2]`. -/
theorem isEfficientSolution_quad_not_converse :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (-1 : ℝ) 2}
    let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦
      ⟨((x 0) ^ 2 - 2 * x 0 + 2, 2 * (x 0) ^ 2 + 6), by nlinarith [sq_nonneg (x 0 + 1)]⟩
    let A : NonemptyInterval ℝ := ⟨(1, 2), by norm_num⟩
    let B : NonemptyInterval ℝ := ⟨(0, 2), by norm_num⟩
    let C : NonemptyInterval ℝ := ⟨(4, 6), by norm_num⟩
    (∀ x ∈ X, F x = mooreSub (((x 0) ^ 2) • A) ((x 0 + 1) • B) + C) ∧
    IsConvexIVF X F ∧
    (∀ x ∈ X, HasGHDiffAt F (fun _ ↦ unordered (2 * x 0 - 2) (4 * x 0)) x) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1), x 0 ∈ Ioo (-1 : ℝ) 2 →
      ghSubdiffVec F X x = {intervalGrad F x}) ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin 1), x₀ 0 ∈ Icc (0 : ℝ) 1 →
      IsEfficientSolution X F x₀ ∧
      (0 : Fin 1 → NonemptyInterval ℝ) ∉ ghSubdiffVec F X x₀) ∧
    IsEfficientSolution X F 0 ∧
    ghSubdiffVec F X 0 = {fun _ ↦ ⟨(-2, 0), by norm_num⟩} ∧
    (∀ x : EuclideanSpace ℝ (Fin 1), x 0 ∈ Ioc (0 : ℝ) 2 →
      compStrictLe (intervalDot (x - 0) (fun _ ↦ ⟨(-2, 0), by norm_num⟩)) 0) ∧
    ¬ ∃ G ∈ ghSubdiffVec F X 0, ∀ x ∈ X, ¬ compStrictLe (intervalDot (x - 0) G) 0 := by
  intro X F A B C
  have hF_form : ∀ x ∈ X, F x = mooreSub (((x 0) ^ 2) • A) ((x 0 + 1) • B) + C := by
    intro x hx
    have hx0 : 0 ≤ (x 0) ^ 2 := sq_nonneg _
    have hx1 : 0 ≤ x 0 + 1 := by linarith [hx.1]
    rw [smul_of_nonneg hx0, smul_of_nonneg hx1]
    ext <;> simp [F, A, B, C] <;> ring
  have hXconv : Convex ℝ X := by
    intro x hx y hy a b ha hb hab
    simp only [X, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc] at hx hy ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  have hFconv : IsConvexIVF X F := isConvexIVF_iff_endpoints.mpr
    ⟨((convexOn_fin1_sq hXconv).add (convexOn_fin1_lin hXconv (-2))).add
       (convexOn_const 2 hXconv) |>.congr fun x _ ↦ by simp [F]; ring,
     ((convexOn_fin1_sq hXconv).smul (by norm_num : (0 : ℝ) ≤ 2)).add
       (convexOn_const 6 hXconv) |>.congr fun x _ ↦ by simp [F, smul_eq_mul]⟩
  have hFdiff : ∀ x ∈ X, HasGHDiffAt F (fun _ ↦ unordered (2 * x 0 - 2) (4 * x 0)) x := by
    intro x _
    let f : ℝ → NonemptyInterval ℝ := fun t ↦
      ⟨(t ^ 2 - 2 * t + 2, 2 * t ^ 2 + 6), by nlinarith [sq_nonneg (t + 1)]⟩
    have hEq : F = fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0) := rfl
    rw [hEq, hasGHDiffAt_fin_one_iff_hasMarkovDerivAt]
    have h1 : HasDerivAt (fun t : ℝ ↦ (f t).fst) (2 * x 0 - 2) (x 0) := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (↑2 * x 0 ^ (2 - 1) * 1) (x 0) :=
        (hasDerivAt_id (x 0)).pow 2
      have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 (x 0) := hasDerivAt_const_mul (2 : ℝ)
      have h2c : HasDerivAt (fun _ : ℝ ↦ (2 : ℝ)) 0 (x 0) := hasDerivAt_const (x 0) 2
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 2 * t + 2)
          (↑2 * x 0 ^ (2 - 1) * 1 - 2 + 0) (x 0) :=
        HasDerivAt.add (HasDerivAt.sub hsq h2t) h2c
      simpa [f] using hd.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ (f t).snd) (4 * x 0) (x 0) := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (↑2 * x 0 ^ (2 - 1) * 1) (x 0) :=
        (hasDerivAt_id (x 0)).pow 2
      have h6c : HasDerivAt (fun _ : ℝ ↦ (6 : ℝ)) 0 (x 0) := hasDerivAt_const (x 0) 6
      have hd : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 + 6)
          (2 * (↑2 * x 0 ^ (2 - 1) * 1) + 0) (x 0) :=
        HasDerivAt.add (hsq.const_mul (2 : ℝ)) h6c
      simpa [f] using hd.congr_deriv (by ring)
    exact HasMarkovDerivAt.of_endpoints h1 h2
  have hsub_int : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ∈ Ioo (-1 : ℝ) 2 →
      ghSubdiffVec F X x = {intervalGrad F x} := by
    intro x hx
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {y | -1 < y 0 ∧ y 0 < 2}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)
    have hx_int : x ∈ interior X :=
      mem_interior.mpr ⟨U, fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩, hU_open, hx⟩
    exact ghSubdiffVec_eq_singleton_intervalGrad hFconv hx_int
      ⟨_, hFdiff x (interior_subset hx_int)⟩
  have heff : ∀ x₀ : EuclideanSpace ℝ (Fin 1), x₀ 0 ∈ Icc (0 : ℝ) 1 →
      IsEfficientSolution X F x₀ ∧
      (0 : Fin 1 → NonemptyInterval ℝ) ∉ ghSubdiffVec F X x₀ := by
    intro x₀ hx₀
    have hx₀_X : x₀ ∈ X := ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
    refine ⟨⟨hx₀_X, fun x _ hne hstrict ↦ ?_⟩, fun h0_mem ↦ ?_⟩
    · have h1 : (F x).fst ≤ (F x₀).fst := hstrict.1
      have h2 : (F x).snd ≤ (F x₀).snd := hstrict.2.1
      change (x 0) ^ 2 - 2 * x 0 + 2 ≤ (x₀ 0) ^ 2 - 2 * x₀ 0 + 2 at h1
      change 2 * (x 0) ^ 2 + 6 ≤ 2 * (x₀ 0) ^ 2 + 6 at h2
      have hsq1 : (x 0 - 1) ^ 2 ≤ (x₀ 0 - 1) ^ 2 := by linarith
      have hsq2 : (x 0) ^ 2 ≤ (x₀ 0) ^ 2 := by linarith
      have hle_abs1 : |x 0 - 1| ≤ |x₀ 0 - 1| := sq_le_sq.mp hsq1
      have hle_abs2 : |x 0| ≤ |x₀ 0| := sq_le_sq.mp hsq2
      rw [abs_of_nonpos (sub_nonpos.mpr hx₀.2)] at hle_abs1
      rw [abs_of_nonneg hx₀.1] at hle_abs2
      have hx_ge : x₀ 0 ≤ x 0 := by linarith [(abs_le.mp hle_abs1).1]
      have hx_le : x 0 ≤ x₀ 0 := (abs_le.mp hle_abs2).2
      have heq0 : x 0 = x₀ 0 := le_antisymm hx_le hx_ge
      exact hne (by ext i; fin_cases i; exact heq0)
    · have h0 := ((isGHSubgradientVec_def _ _ _ _).mp (mem_ghSubdiffVec_iff.mp h0_mem)).2
      by_cases hlt1 : x₀ 0 < 1
      · let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
        have hxX : x ∈ X := by simp [X, x]
        have hcomp := h0 x hxX
        rw [intervalDot_zero_right, markovSub_def, compLe_def] at hcomp
        have hfst : 0 ≤ (F x).fst - (F x₀).fst := hcomp.1.trans (min_le_left _ _)
        change 0 ≤ ((1 : ℝ) ^ 2 - 2 * 1 + 2) - ((x₀ 0) ^ 2 - 2 * x₀ 0 + 2) at hfst
        have hneg : ((1 : ℝ) ^ 2 - 2 * 1 + 2) - ((x₀ 0) ^ 2 - 2 * x₀ 0 + 2) =
            -(1 - x₀ 0) ^ 2 := by ring
        rw [hneg] at hfst
        linarith [sq_pos_of_pos (sub_pos.mpr hlt1)]
      · have hx₀1 : x₀ 0 = 1 := le_antisymm hx₀.2 (le_of_not_gt hlt1)
        let x : EuclideanSpace ℝ (Fin 1) := 0
        have hxX : x ∈ X := by simp [X, x]
        have hcomp := h0 x hxX
        rw [intervalDot_zero_right, markovSub_def, compLe_def] at hcomp
        have hsnd : 0 ≤ (F x).snd - (F x₀).snd := hcomp.1.trans (min_le_right _ _)
        change 0 ≤ (2 * (0 : ℝ) ^ 2 + 6) - (2 * (x₀ 0) ^ 2 + 6) at hsnd
        rw [hx₀1] at hsnd
        norm_num at hsnd
  have heff0 : IsEfficientSolution X F 0 :=
    (heff 0 ⟨by simp, by simp⟩).1
  have hsub0 : ghSubdiffVec F X 0 = {fun _ ↦ ⟨(-2, 0), by norm_num⟩} := by
    have h0X : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X := by simp [X]
    rw [hsub_int 0 ⟨by simp, by simp⟩, (hFdiff 0 h0X).intervalGrad_eq]
    congr 1; funext _; ext <;> norm_num
  have hconv_fail : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ∈ Ioc (0 : ℝ) 2 →
      compStrictLe (intervalDot (x - 0) (fun _ ↦ ⟨(-2, 0), by norm_num⟩)) 0 := by
    intro x hx
    rw [sub_zero, intervalDot_def, Fin.sum_univ_one, smul_of_nonneg hx.1.le, compStrictLe_def]
    refine ⟨?_, by simp, fun heq ↦ ?_⟩
    · change x 0 * (-2 : ℝ) ≤ (0 : NonemptyInterval ℝ).fst
      have h0 : (0 : NonemptyInterval ℝ).fst = 0 := rfl
      rw [h0]
      nlinarith [hx.1]
    · have hfst := congrArg (fun q : NonemptyInterval ℝ ↦ q.fst) heq
      change x 0 * (-2 : ℝ) = 0 at hfst
      linarith [hx.1]
  have hnot_var : ¬ ∃ G ∈ ghSubdiffVec F X 0,
      ∀ x ∈ X, ¬ compStrictLe (intervalDot (x - 0) G) 0 := by
    rintro ⟨G, hG, hforall⟩
    rw [hsub0, mem_singleton_iff] at hG
    subst hG
    let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    exact hforall x₁ (by simp [X, x₁]) (hconv_fail x₁ ⟨by simp [x₁], by simp [x₁]⟩)
  exact ⟨hF_form, hFconv, hFdiff, hsub_int, heff, heff0, hsub0, hconv_fail, hnot_var⟩

/-- Non-degenerate two-dimensional intended-domain witness on `X = closedBall 0 2` and
`K = closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` with the non-singleton convex polynomial
interval-valued function `F(x) = [‖x‖ ^ 2, 2 * ‖x‖ ^ 2 + 2]` at `x₀ = 0`, jointly instantiating
convexity, positive interval width, `gH`-differentiability, singleton zero `gH`-subdifferential,
boundedness of the subdifferential union over `K`, `gH`-Lipschitz continuity on `K`, and
efficiency of `0` on `X`. -/
theorem nonvacuous_intended_domain_dim_two :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    let F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ :=
      fun x ↦ ⟨(‖x‖ ^ 2, 2 * ‖x‖ ^ 2 + 2), by linarith [sq_nonneg ‖x‖]⟩
    IsConvexIVF X F ∧
      (F 0).fst < (F 0).snd ∧
      IsGHDiffAt F 0 ∧
      ghSubdiffVec F X 0 = {0} ∧
      Bornology.IsBounded (⋃ x ∈ K, ghSubdiffVec F X x) ∧
      IsGHLipschitzOn K F ∧
      IsEfficientSolution X F 0 := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ :=
    fun x ↦ ⟨(‖x‖ ^ 2, 2 * ‖x‖ ^ 2 + 2), by linarith [sq_nonneg ‖x‖]⟩
  have hXconv : Convex ℝ X := convex_closedBall 0 2
  have hfst_conv : ConvexOn ℝ X (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
    refine ⟨hXconv, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [smul_eq_mul]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
      (norm_add_le _ _).trans (by
        rw [_root_.norm_smul, _root_.norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb])
    have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (_root_.norm_nonneg _) htri 2
    have hsq2 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
          = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
              rw [hab, one_mul]
        _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  have hconv : IsConvexIVF X F := isConvexIVF_iff_endpoints.mpr
    ⟨hfst_conv, ((hfst_conv.smul (by norm_num : (0 : ℝ) ≤ 2)).add
      (convexOn_const 2 hXconv)).congr fun x _ ↦ by simp [F, smul_eq_mul]⟩
  have hadd : HasGHDiffAtAdd F 0 0 := by
    refine ⟨fun d ↦ ⟨(‖d‖, 2 * ‖d‖), by linarith [_root_.norm_nonneg d]⟩, 1, zero_lt_one, ?_,
      fun d _ ↦ ?_⟩
    · have ht1 : Tendsto (fun d : EuclideanSpace ℝ (Fin 2) ↦ ‖d‖) (𝓝 0) (𝓝 0) :=
        continuous_norm.tendsto' 0 0 (by simp)
      have ht2 : Tendsto (fun d : EuclideanSpace ℝ (Fin 2) ↦ 2 * ‖d‖) (𝓝 0) (𝓝 0) :=
        (continuous_const.mul continuous_norm).tendsto' 0 0 (by simp)
      exact tendsto_iff_endpoints.mpr ⟨ht1, ht2⟩
    · rw [zero_add, intervalDot_zero_right, zero_add, smul_of_nonneg (_root_.norm_nonneg d)]
      have hle : ‖d‖ ^ 2 ≤ 2 * ‖d‖ ^ 2 := by nlinarith [sq_nonneg ‖d‖]
      ext
      · simp [F, min_eq_left hle]; ring
      · simp [F, max_eq_right hle]; ring
  have hisgh : IsGHDiffAt F 0 := ⟨0, hadd.hasGHDiffAt⟩
  have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ⊆ interior X :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior X :=
    hball_sub (Metric.mem_ball_self two_pos)
  have hsub0 : ghSubdiffVec F X 0 = {0} := by
    rw [ghSubdiffVec_eq_singleton_intervalGrad hconv h0_int hisgh,
      hadd.hasGHDiffAt.intervalGrad_eq]
  have hK : IsCompact K := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hKX : K ⊆ interior X := fun x hx ↦
    hball_sub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt one_lt_two))
  have h0_mem : (0 : Fin 2 → NonemptyInterval ℝ) ∈ ghSubdiffVec F X 0 := by simp [hsub0]
  exact ⟨hconv, by simp, hisgh, hsub0,
    isBounded_subdifferential_set_of_compact_subset_interior hconv hK hKX,
    isGHLipschitzOn_of_compact_subset_interior hconv hK hKX,
    isEfficientSolution_of_zero_mem_ghSubdiffVec h0_mem⟩


end Papers.arxiv_2104_07497
