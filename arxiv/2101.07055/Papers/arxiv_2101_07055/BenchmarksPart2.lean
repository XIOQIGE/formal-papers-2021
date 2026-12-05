module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Jia-hui Lv, Hang Xiao,
   "Explicit continuation methods with L-BFGS updating formulas for linearly constrained
   optimization problems", arXiv:2101.07055, https://arxiv.org/abs/2101.07055. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07055.Benchmarks

/-!
# Benchmark Test Problems 6--10

This module formalizes benchmark problems 6--10 from Section 4 (Table 1) and Appendix A of
Xin-long Luo, Jia-hui Lv, and Hang Xiao, *"Explicit continuation methods with L-BFGS updating
formulas for linearly constrained optimization problems"* (`arXiv:2101.07055v1`), reusing the
shared constraint matrices, initial points, and helpers from `Benchmarks` and `BenchmarkHelpers`.

## Main declarations

- **Benchmark problem 6** (`n = 3 * d`, `m = 2 * d`): `example6Obj`, `example6Mat`, `example6Rhs`,
  `example6Init`, `example6Mat_rank`, `contDiff_example6Obj`,
  `example6Init_not_mem_linearFeasibleSet`, `feasibleInit_example6Init_mem_linearFeasibleSet`,
  `bddBelow_range_example6Obj`, `isBounded_sublevel_example6`.
- **Benchmark problem 7** (`n = 2 * d`, `m = d`): `example7Obj`, `example7Mat`, `example7Rhs`,
  `example7Init`, `example7Mat_rank`, `contDiff_example7Obj`,
  `example7Init_not_mem_linearFeasibleSet`, `feasibleInit_example7Init_mem_linearFeasibleSet`,
  `bddBelow_range_example7Obj`, `isBounded_sublevel_example7`.
- **Benchmark problem 8** (`n = 3 * d`, `m = d`): `example8Obj`, `example8Mat`, `example8Rhs`,
  `example8Init`, `example8Mat_rank`, `contDiff_example8Obj`,
  `example8Init_not_mem_linearFeasibleSet`, `feasibleInit_example8Init_mem_linearFeasibleSet`,
  `bddBelow_range_example8Obj`, `isBounded_sublevel_example8`, `not_convexOn_example8Obj`.
- **Benchmark problem 9** (`n = 2 * d`, `m = d`): `example9Obj`, `example9Mat`, `example9Rhs`,
  `example9Init`, `example9Mat_rank`, `contDiff_example9Obj`,
  `example9Init_mem_linearFeasibleSet`, `bddBelow_range_example9Obj`,
  `isBounded_sublevel_example9`.
- **Benchmark problem 10** (`n = 3 * d`, `m = d`): `example10Obj`, `example10Mat`, `example10Rhs`,
  `example10Init`, `example10Mat_rank`, `contDiff_example10Obj`,
  `example10Init_mem_linearFeasibleSet`, `bddBelow_range_example10Obj`,
  `isBounded_sublevel_example10`.

## Source correspondence

Anchored to `ptctrlbfgs.tex` (`arXiv:2101.07055v1`):

- Appendix A Example 6 (lines 1253--1262): `example6Obj`, `example6Mat`, `example6Rhs`,
  `example6Init`, `example6Init_not_mem_linearFeasibleSet`, `isBounded_sublevel_example6`.
- Appendix A Example 7 (lines 1266--1273): `example7Obj`, `example7Mat`, `example7Rhs`,
  `example7Init`, `example7Init_not_mem_linearFeasibleSet`, `isBounded_sublevel_example7`.
- Appendix A Example 8 (lines 1277--1285): `example8Obj`, `example8Mat`, `example8Rhs`,
  `example8Init`, `example8Init_not_mem_linearFeasibleSet`, `bddBelow_range_example8Obj`,
  `isBounded_sublevel_example8`, `not_convexOn_example8Obj`.
- Appendix A Example 9 (lines 1288--1296): `example9Obj`, `example9Mat`, `example9Rhs`,
  `example9Init`, `example9Init_mem_linearFeasibleSet`, `isBounded_sublevel_example9`.
- Appendix A Example 10 (lines 1301--1310): `example10Obj`, `example10Mat`, `example10Rhs`,
  `example10Init`, `example10Init_mem_linearFeasibleSet`, `isBounded_sublevel_example10`.
-/

@[expose] public section

open Matrix Set

namespace Papers.arxiv_2101_07055

/-! ### Benchmark Problem 6 (`n = 3 * d`, `m = 2 * d`) -/

section Example6

/-- Separable even-degree objective `∑ k : Fin d, (x_{3k}^2 + x_{3k+1}^4 + x_{3k+2}^6)` on
`ℝ^{3d}`. -/
def example6Obj (d : ℕ) (x : EuclideanSpace ℝ (Fin (3 * d))) : ℝ :=
  ∑ k : Fin d,
    (x ⟨3 * k.1, by omega⟩ ^ 2 + x ⟨3 * k.1 + 1, by omega⟩ ^ 4 + x ⟨3 * k.1 + 2, by omega⟩ ^ 6)

/-- Definitional formula for `example6Obj`. -/
theorem example6Obj_def (d : ℕ) (x : EuclideanSpace ℝ (Fin (3 * d))) :
    example6Obj d x = ∑ k : Fin d,
      (x ⟨3 * k.1, by omega⟩ ^ 2 + x ⟨3 * k.1 + 1, by omega⟩ ^ 4 +
        x ⟨3 * k.1 + 2, by omega⟩ ^ 6) := rfl

/-- Block-diagonal `2 × 3` constraint matrix (shared with `example3Mat d`). -/
def example6Mat (d : ℕ) : Matrix (Fin (2 * d)) (Fin (3 * d)) ℝ := example3Mat d

/-- Definitional formula for `example6Mat`. -/
theorem example6Mat_def (d : ℕ) : example6Mat d = example3Mat d := rfl

/-- Alternating right-hand side vector `(1, 4, ..., 1, 4)` (shared with `example3Rhs d`). -/
def example6Rhs (d : ℕ) : EuclideanSpace ℝ (Fin (2 * d)) := example3Rhs d

/-- Definitional formula for `example6Rhs`. -/
theorem example6Rhs_def (d : ℕ) : example6Rhs d = example3Rhs d := rfl

@[simp, grind =] theorem example6Rhs_apply (d : ℕ) (r : Fin (2 * d)) :
    example6Rhs d r = if r.1 % 2 = 0 then 1 else 4 := rfl

/-- Infeasible initial point `(2, 0, ..., 0)` in `ℝ^{3d}`. -/
def example6Init (d : ℕ) : EuclideanSpace ℝ (Fin (3 * d)) :=
  WithLp.toLp 2 fun j ↦ if j.1 = 0 then 2 else 0

/-- Definitional formula for `example6Init`. -/
theorem example6Init_def (d : ℕ) :
    example6Init d = WithLp.toLp 2 fun j ↦ if j.1 = 0 then 2 else 0 := rfl

@[simp, grind =] theorem example6Init_apply (d : ℕ) (j : Fin (3 * d)) :
    example6Init d j = if j.1 = 0 then 2 else 0 := rfl

/-- Full row rank of `example6Mat d` for every `d : ℕ`. -/
theorem example6Mat_rank (d : ℕ) : (example6Mat d).rank = Fintype.card (Fin (2 * d)) :=
  example3Mat_rank d

/-- Smoothness (`C^∞`) of `example6Obj d` for every `d : ℕ`. -/
theorem contDiff_example6Obj (d : ℕ) : ContDiff ℝ ⊤ (example6Obj d) :=
  contDiff_triple_even_sum d 1 2 3 (example6Obj_def d)

/-- Infeasibility of `example6Init d` whenever `1 ≤ d`. -/
theorem example6Init_not_mem_linearFeasibleSet {d : ℕ} (hd : 1 ≤ d) :
    example6Init d ∉ linearFeasibleSet (example6Mat d) (example6Rhs d) := by
  rw [example6Mat_def, example6Rhs_def, mem_linearFeasibleSet_iff]; intro hfeas
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * d)) ↦
    v ⟨2 * (⟨0, hd⟩ : Fin d).1, by omega⟩) hfeas
  rw [example3Mat_toEuclideanLin_even d (example6Init d) ⟨0, hd⟩, example3Rhs_apply] at h0
  simp only [example6Init_apply] at h0; norm_num at h0

/-- Closest-point projection `feasibleInit` maps `example6Init d` into `linearFeasibleSet`. -/
theorem feasibleInit_example6Init_mem_linearFeasibleSet (d : ℕ) :
    feasibleInit (example6Mat d) (example6Rhs d) (example6Init d) ∈
      linearFeasibleSet (example6Mat d) (example6Rhs d) :=
  feasibleInit_mem_linearFeasibleSet (example6Mat_rank d) (example6Rhs d) (example6Init d)

/-- Global lower boundedness of `example6Obj d` for every `d : ℕ`. -/
theorem bddBelow_range_example6Obj (d : ℕ) : BddBelow (Set.range (example6Obj d)) :=
  bddBelow_triple_even_sum d 1 2 3 (example6Obj_def d)

/-- Boundedness of every constrained sublevel set of `example6Obj d`. -/
theorem isBounded_sublevel_example6 (d : ℕ) (C : ℝ) :
    Bornology.IsBounded
      {x | example6Obj d x ≤ C ∧ x ∈ linearFeasibleSet (example6Mat d) (example6Rhs d)} :=
  isBounded_triple_even_sum d 1 2 3 le_rfl (by omega) (by omega) (example6Obj_def d) _ C

end Example6

/-! ### Benchmark Problem 7 (`n = 2 * d`, `m = d`) -/

section Example7

/-- Quartic-quadratic objective `∑ k : Fin d, (x_{2k}^4 + 3 * x_{2k+1}^2)` on `ℝ^{2d}`. -/
def example7Obj (d : ℕ) (x : EuclideanSpace ℝ (Fin (2 * d))) : ℝ :=
  ∑ k : Fin d, (x ⟨2 * k.1, by omega⟩ ^ 4 + 3 * x ⟨2 * k.1 + 1, by omega⟩ ^ 2)

/-- Definitional formula for `example7Obj`. -/
theorem example7Obj_def (d : ℕ) (x : EuclideanSpace ℝ (Fin (2 * d))) :
    example7Obj d x =
      ∑ k : Fin d, (x ⟨2 * k.1, by omega⟩ ^ 4 + 3 * x ⟨2 * k.1 + 1, by omega⟩ ^ 2) := rfl

/-- Block-diagonal constraint matrix for `x_{2i} + x_{2i+1} = 4` (shared with `example1Mat d`). -/
def example7Mat (d : ℕ) : Matrix (Fin d) (Fin (2 * d)) ℝ := example1Mat d

/-- Definitional formula for `example7Mat`. -/
theorem example7Mat_def (d : ℕ) : example7Mat d = example1Mat d := rfl

/-- Constant right-hand side vector `(4, ..., 4)` (shared with `example1Rhs d`). -/
def example7Rhs (d : ℕ) : EuclideanSpace ℝ (Fin d) := example1Rhs d

/-- Definitional formula for `example7Rhs`. -/
theorem example7Rhs_def (d : ℕ) : example7Rhs d = example1Rhs d := rfl

@[simp, grind =] theorem example7Rhs_apply (d : ℕ) (i : Fin d) : example7Rhs d i = 4 := rfl

/-- Initial point `(2, 2, 0, ..., 0)` in `ℝ^{2d}`, infeasible whenever `2 ≤ d`. -/
def example7Init (d : ℕ) : EuclideanSpace ℝ (Fin (2 * d)) :=
  WithLp.toLp 2 fun j ↦ if j.1 < 2 then 2 else 0

/-- Definitional formula for `example7Init`. -/
theorem example7Init_def (d : ℕ) :
    example7Init d = WithLp.toLp 2 fun j ↦ if j.1 < 2 then 2 else 0 := rfl

@[simp, grind =] theorem example7Init_apply (d : ℕ) (j : Fin (2 * d)) :
    example7Init d j = if j.1 < 2 then 2 else 0 := rfl

/-- Full row rank of `example7Mat d` for every `d : ℕ`. -/
theorem example7Mat_rank (d : ℕ) : (example7Mat d).rank = Fintype.card (Fin d) :=
  example1Mat_rank d

/-- Smoothness (`C^∞`) of `example7Obj d` for every `d : ℕ`. -/
theorem contDiff_example7Obj (d : ℕ) : ContDiff ℝ ⊤ (example7Obj d) :=
  contDiff_pair_even_sum d (2 * d) rfl 1 3 0 0 0 2 1 fun x ↦ by simp [example7Obj_def]

/-- Infeasibility of `example7Init d` whenever `2 ≤ d`. -/
theorem example7Init_not_mem_linearFeasibleSet {d : ℕ} (hd : 2 ≤ d) :
    example7Init d ∉ linearFeasibleSet (example7Mat d) (example7Rhs d) := by
  rw [example7Mat_def, example7Rhs_def, mem_linearFeasibleSet_iff]; intro hfeas
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨1, by omega⟩) hfeas
  simp only [example1Mat_toEuclideanLin_apply, example1Rhs_apply, example7Init_apply] at h1
  norm_num at h1

/-- Closest-point projection `feasibleInit` maps `example7Init d` into `linearFeasibleSet`. -/
theorem feasibleInit_example7Init_mem_linearFeasibleSet (d : ℕ) :
    feasibleInit (example7Mat d) (example7Rhs d) (example7Init d) ∈
      linearFeasibleSet (example7Mat d) (example7Rhs d) :=
  feasibleInit_mem_linearFeasibleSet (example7Mat_rank d) (example7Rhs d) (example7Init d)

/-- Global lower boundedness of `example7Obj d` for every `d : ℕ`. -/
theorem bddBelow_range_example7Obj (d : ℕ) : BddBelow (Set.range (example7Obj d)) :=
  bddBelow_pair_even_sum d (2 * d) rfl 1 3 0 0 0 2 1 zero_le_one (by norm_num)
    fun x ↦ by simp [example7Obj_def]

/-- Boundedness of every constrained sublevel set of `example7Obj d`. -/
theorem isBounded_sublevel_example7 (d : ℕ) (C : ℝ) :
    Bornology.IsBounded
      {x | example7Obj d x ≤ C ∧ x ∈ linearFeasibleSet (example7Mat d) (example7Rhs d)} :=
  isBounded_pair_even_sum d (2 * d) rfl 1 3 0 0 0 2 1 zero_lt_one (by norm_num)
    (by omega) le_rfl (fun x ↦ by simp [example7Obj_def]) _ C

end Example7

/-! ### Benchmark Problem 8 (`n = 3 * d`, `m = d`) -/

section Example8

/-- Coupled nonconvex quartic objective on `ℝ^{3d}` summing
`x_{3k}^2 + x_{3k}^2 * x_{3k+2}^2 + 2 * x_{3k} * x_{3k+1} + x_{3k+1}^4 + 8 * x_{3k+1}`. -/
def example8Obj (d : ℕ) (x : EuclideanSpace ℝ (Fin (3 * d))) : ℝ :=
  ∑ k : Fin d,
    (x ⟨3 * k.1, by omega⟩ ^ 2 + x ⟨3 * k.1, by omega⟩ ^ 2 * x ⟨3 * k.1 + 2, by omega⟩ ^ 2 +
      2 * x ⟨3 * k.1, by omega⟩ * x ⟨3 * k.1 + 1, by omega⟩ +
      x ⟨3 * k.1 + 1, by omega⟩ ^ 4 + 8 * x ⟨3 * k.1 + 1, by omega⟩)

/-- Definitional formula for `example8Obj`. -/
theorem example8Obj_def (d : ℕ) (x : EuclideanSpace ℝ (Fin (3 * d))) :
    example8Obj d x = ∑ k : Fin d,
      (x ⟨3 * k.1, by omega⟩ ^ 2 + x ⟨3 * k.1, by omega⟩ ^ 2 * x ⟨3 * k.1 + 2, by omega⟩ ^ 2 +
        2 * x ⟨3 * k.1, by omega⟩ * x ⟨3 * k.1 + 1, by omega⟩ +
        x ⟨3 * k.1 + 1, by omega⟩ ^ 4 + 8 * x ⟨3 * k.1 + 1, by omega⟩) := rfl

private lemma example8_block_sos (u v w : ℝ) :
    u ^ 2 + u ^ 2 * w ^ 2 + 2 * u * v + v ^ 4 + 8 * v =
      (u + v) ^ 2 + (v ^ 2 - 2) ^ 2 + 3 * (v + 4 / 3) ^ 2 + u ^ 2 * w ^ 2 - 28 / 3 := by
  ring

/-- Block-diagonal constraint matrix for `2 * x_{3i} + 5 * x_{3i+1} + x_{3i+2} = 3`
(`i : Fin d`). -/
def example8Mat (d : ℕ) : Matrix (Fin d) (Fin (3 * d)) ℝ :=
  Matrix.of fun i j ↦
    if j.1 = 3 * i.1 then 2 else if j.1 = 3 * i.1 + 1 then 5
    else if j.1 = 3 * i.1 + 2 then 1 else 0

/-- Definitional formula for `example8Mat`. -/
theorem example8Mat_def (d : ℕ) :
    example8Mat d = Matrix.of fun i j ↦
      if j.1 = 3 * i.1 then 2 else if j.1 = 3 * i.1 + 1 then 5
      else if j.1 = 3 * i.1 + 2 then 1 else 0 := rfl

@[simp, grind =] theorem example8Mat_toEuclideanLin_apply (d : ℕ)
    (x : EuclideanSpace ℝ (Fin (3 * d))) (i : Fin d) :
    ((example8Mat d).toEuclideanLin x) i =
      2 * x ⟨3 * i.1, by omega⟩ + 5 * x ⟨3 * i.1 + 1, by omega⟩ +
        x ⟨3 * i.1 + 2, by omega⟩ := by
  simpa using
    tripleBlock_toEuclideanLin_apply d (3 * d) rfl (example8Mat d) 2 5 1 (fun _ _ ↦ rfl) x i

/-- Constant right-hand side vector `(3, ..., 3)` in `ℝ^d`. -/
def example8Rhs (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ 3

/-- Definitional formula for `example8Rhs`. -/
theorem example8Rhs_def (d : ℕ) : example8Rhs d = WithLp.toLp 2 fun _ ↦ 3 := rfl

@[simp, grind =] theorem example8Rhs_apply (d : ℕ) (i : Fin d) : example8Rhs d i = 3 := rfl

/-- Initial point `(3/2, 0, ..., 0)` in `ℝ^{3d}`, infeasible whenever `2 ≤ d`. -/
noncomputable def example8Init (d : ℕ) : EuclideanSpace ℝ (Fin (3 * d)) :=
  WithLp.toLp 2 fun j ↦ if j.1 = 0 then 3 / 2 else 0

/-- Definitional formula for `example8Init`. -/
theorem example8Init_def (d : ℕ) :
    example8Init d = WithLp.toLp 2 fun j ↦ if j.1 = 0 then 3 / 2 else 0 := rfl

@[simp, grind =] theorem example8Init_apply (d : ℕ) (j : Fin (3 * d)) :
    example8Init d j = if j.1 = 0 then 3 / 2 else 0 := rfl

/-- Full row rank of `example8Mat d` for every `d : ℕ`. -/
theorem example8Mat_rank (d : ℕ) : (example8Mat d).rank = Fintype.card (Fin d) :=
  tripleBlock_rank d (3 * d) rfl 2 5 1 (fun _ _ ↦ rfl) (by norm_num)

/-- Smoothness (`C^∞`) of `example8Obj d` for every `d : ℕ`. -/
theorem contDiff_example8Obj (d : ℕ) : ContDiff ℝ ⊤ (example8Obj d) := by
  rw [funext (example8Obj_def d)]
  refine ContDiff.sum fun k _ ↦ ?_
  have hu := contDiff_coord (3 * d) ⟨3 * k.1, by omega⟩
  have hv := contDiff_coord (3 * d) ⟨3 * k.1 + 1, by omega⟩
  have hw := contDiff_coord (3 * d) ⟨3 * k.1 + 2, by omega⟩
  exact ((((hu.pow 2).add ((hu.pow 2).mul (hw.pow 2))).add
    ((contDiff_const.mul hu).mul hv)).add (hv.pow 4)).add (contDiff_const.mul hv)

/-- Infeasibility of `example8Init d` whenever `2 ≤ d`. -/
theorem example8Init_not_mem_linearFeasibleSet {d : ℕ} (hd : 2 ≤ d) :
    example8Init d ∉ linearFeasibleSet (example8Mat d) (example8Rhs d) := by
  rw [mem_linearFeasibleSet_iff]; intro hfeas
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨1, by omega⟩) hfeas
  simp only [example8Mat_toEuclideanLin_apply, example8Rhs_apply, example8Init_apply] at h1
  norm_num at h1

/-- Closest-point projection `feasibleInit` maps `example8Init d` into `linearFeasibleSet`. -/
theorem feasibleInit_example8Init_mem_linearFeasibleSet (d : ℕ) :
    feasibleInit (example8Mat d) (example8Rhs d) (example8Init d) ∈
      linearFeasibleSet (example8Mat d) (example8Rhs d) :=
  feasibleInit_mem_linearFeasibleSet (example8Mat_rank d) (example8Rhs d) (example8Init d)

/-- Global lower boundedness of `example8Obj d` for every `d : ℕ` (`≥ -(28 / 3) * d`). -/
theorem bddBelow_range_example8Obj (d : ℕ) : BddBelow (Set.range (example8Obj d)) := by
  refine ⟨-(28 / 3 : ℝ) * d, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [example8Obj_def]
  have hle : ∀ k : Fin d,
      -(28 / 3 : ℝ) ≤ x ⟨3 * k.1, by omega⟩ ^ 2 +
        x ⟨3 * k.1, by omega⟩ ^ 2 * x ⟨3 * k.1 + 2, by omega⟩ ^ 2 +
        2 * x ⟨3 * k.1, by omega⟩ * x ⟨3 * k.1 + 1, by omega⟩ +
        x ⟨3 * k.1 + 1, by omega⟩ ^ 4 + 8 * x ⟨3 * k.1 + 1, by omega⟩ := fun k ↦ by
    rw [example8_block_sos]
    have h1 := sq_nonneg (x ⟨3 * k.1, by omega⟩ + x ⟨3 * k.1 + 1, by omega⟩)
    have h2 := sq_nonneg (x ⟨3 * k.1 + 1, by omega⟩ ^ 2 - 2)
    have h3 := sq_nonneg (x ⟨3 * k.1 + 1, by omega⟩ + 4 / 3)
    have h4 : 0 ≤ x ⟨3 * k.1, by omega⟩ ^ 2 * x ⟨3 * k.1 + 2, by omega⟩ ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  calc -(28 / 3 : ℝ) * d
      = ∑ _k : Fin d, -(28 / 3 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun k _ ↦ hle k

/-- Boundedness of every constrained sublevel set of `example8Obj d`. -/
theorem isBounded_sublevel_example8 (d : ℕ) (C : ℝ) :
    Bornology.IsBounded
      {x | example8Obj d x ≤ C ∧ x ∈ linearFeasibleSet (example8Mat d) (example8Rhs d)} := by
  set M : ℝ := C + (28 / 3 : ℝ) * d
  let B : ℝ := max M 1
  refine isBounded_of_forall_abs_le (9 * B + 13) fun x ⟨hfC, hxfeas⟩ j ↦ ?_
  rw [mem_linearFeasibleSet_iff] at hxfeas
  let sos (r : Fin d) : ℝ :=
    (x ⟨3 * r.1, by omega⟩ + x ⟨3 * r.1 + 1, by omega⟩) ^ 2 +
      (x ⟨3 * r.1 + 1, by omega⟩ ^ 2 - 2) ^ 2 +
      3 * (x ⟨3 * r.1 + 1, by omega⟩ + 4 / 3) ^ 2 +
      x ⟨3 * r.1, by omega⟩ ^ 2 * x ⟨3 * r.1 + 2, by omega⟩ ^ 2
  have hsos_nonneg : ∀ r : Fin d, 0 ≤ sos r := fun r ↦ by dsimp [sos]; positivity
  have hsum_sos : ∑ r : Fin d, sos r ≤ M := by
    have heq : ∑ r : Fin d, sos r = example8Obj d x + (28 / 3 : ℝ) * d := by
      rw [example8Obj_def]
      have hterm : ∀ r : Fin d,
          x ⟨3 * r.1, by omega⟩ ^ 2 +
            x ⟨3 * r.1, by omega⟩ ^ 2 * x ⟨3 * r.1 + 2, by omega⟩ ^ 2 +
            2 * x ⟨3 * r.1, by omega⟩ * x ⟨3 * r.1 + 1, by omega⟩ +
            x ⟨3 * r.1 + 1, by omega⟩ ^ 4 + 8 * x ⟨3 * r.1 + 1, by omega⟩ =
            sos r - 28 / 3 := fun r ↦ example8_block_sos _ _ _
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    dsimp only [M]; linarith
  let k : Fin d := ⟨j.1 / 3, by omega⟩
  have hk_sos : sos k ≤ M :=
    (Finset.single_le_sum (fun r _ ↦ hsos_nonneg r) (Finset.mem_univ k)).trans hsum_sos
  let u : ℝ := x ⟨3 * k.1, by omega⟩
  let v : ℝ := x ⟨3 * k.1 + 1, by omega⟩
  let w : ℝ := x ⟨3 * k.1 + 2, by omega⟩
  have hB1 : 1 ≤ B := le_max_right M 1
  have huv_sq : (u + v) ^ 2 ≤ M := by
    dsimp [sos] at hk_sos
    have h2 := sq_nonneg (v ^ 2 - 2)
    have h3 := sq_nonneg (v + 4 / 3)
    have h4 : 0 ≤ u ^ 2 * w ^ 2 := mul_nonneg (sq_nonneg u) (sq_nonneg w)
    linarith
  have hv_sq : 3 * (v + 4 / 3) ^ 2 ≤ M := by
    dsimp [sos] at hk_sos
    have h1 := sq_nonneg (u + v)
    have h2 := sq_nonneg (v ^ 2 - 2)
    have h4 : 0 ≤ u ^ 2 * w ^ 2 := mul_nonneg (sq_nonneg u) (sq_nonneg w)
    linarith
  have huv_abs : |u + v| ≤ B := abs_le_of_pow_even_le (q := 1) le_rfl (by simpa using huv_sq)
  have hv_abs : |v| ≤ B + 4 / 3 := by
    have h := abs_le_of_even_pow_le (q := 1) (c := 3) (a := -(4 / 3)) (by norm_num) le_rfl
      (by simpa [sub_neg_eq_add] using hv_sq)
    have hdiv : max (M / 3) 1 ≤ B := max_le (by linarith [le_max_left M 1]) hB1
    have habs_a : |-(4 / 3 : ℝ)| = 4 / 3 := by norm_num
    linarith
  have hu_abs : |u| ≤ 2 * B + 4 / 3 := by
    have htri : |u| ≤ |u + v| + |v| := by
      calc |u| = |(u + v) - v| := by ring_nf
        _ ≤ |u + v| + |-v| := abs_add_le _ _
        _ = |u + v| + |v| := by rw [abs_neg]
    linarith
  have hcon : 2 * u + 5 * v + w = 3 := by
    have hk := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) hxfeas
    simpa [u, v, w] using hk
  have hw_abs : |w| ≤ 9 * B + 13 := by
    have hw_eq : w = 3 - 2 * u - 5 * v := by linarith
    rw [hw_eq]
    have h1 : |3 - 2 * u - 5 * v| ≤ |3 - 2 * u| + |-(5 * v)| := abs_add_le _ _
    have h2 : |3 - 2 * u| ≤ |(3 : ℝ)| + |-(2 * u)| := abs_add_le _ _
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at h1
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    linarith
  by_cases hj0 : j.1 % 3 = 0
  · have hjk : j = ⟨3 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    rw [hjk]; change |u| ≤ _; linarith
  · by_cases hj1 : j.1 % 3 = 1
    · have hjk : j = ⟨3 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hjk]; change |v| ≤ _; linarith
    · have hjk : j = ⟨3 * k.1 + 2, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hjk]; exact hw_abs

/-- Nonconvexity of `example8Obj d` on `linearFeasibleSet (example8Mat d) (example8Rhs d)`
whenever `1 ≤ d`. -/
theorem not_convexOn_example8Obj {d : ℕ} (hd : 1 ≤ d) :
    ¬ ConvexOn ℝ (linearFeasibleSet (example8Mat d) (example8Rhs d)) (example8Obj d) := by
  intro hconv
  let pt (u : ℝ) : EuclideanSpace ℝ (Fin (3 * d)) :=
    WithLp.toLp 2 fun j ↦
      if j.1 = 0 then u else if j.1 = 2 then 3 - 2 * u else if j.1 % 3 = 2 then 3 else 0
  have hpt_mem : ∀ u : ℝ, pt u ∈ linearFeasibleSet (example8Mat d) (example8Rhs d) := fun u ↦ by
    rw [mem_linearFeasibleSet_iff]; ext i
    rw [example8Mat_toEuclideanLin_apply, example8Rhs_apply]
    by_cases hi : i.1 = 0
    · simp [pt, hi]
    · have h0 : 3 * i.1 ≠ 0 := by omega
      have h02 : 3 * i.1 ≠ 2 := by omega
      have h12 : 3 * i.1 + 1 ≠ 2 := by omega
      have h2m : (3 * i.1 + 2) % 3 = 2 := by omega
      simp [pt, h0, h02, h12, h2m]
  have hpt_val : ∀ u : ℝ, example8Obj d (pt u) = u ^ 2 + u ^ 2 * (3 - 2 * u) ^ 2 := fun u ↦ by
    rw [example8Obj_def, Fintype.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp [pt]
    · intro k hk
      have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
      have h0 : 3 * k.1 ≠ 0 := by omega
      have h02 : 3 * k.1 ≠ 2 := by omega
      have h12 : 3 * k.1 + 1 ≠ 2 := by omega
      simp [pt, h0, h02, h12]
  have hmid : (1 / 2 : ℝ) • pt (1 / 2) + (1 / 2 : ℝ) • pt (3 / 2) = pt 1 := by
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt]
    split_ifs <;> norm_num
  have hineq := hconv.2 (hpt_mem (1 / 2)) (hpt_mem (3 / 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, hmid, hpt_val 1, hpt_val (1 / 2), hpt_val (3 / 2)] at hineq
  norm_num at hineq

end Example8

/-! ### Benchmark Problem 9 (`n = 2 * d`, `m = d`) -/

section Example9

/-- Sextic-quartic objective `∑ k : Fin d, (x_{2k}^4 + 10 * x_{2k+1}^6)` on `ℝ^{2d}`. -/
def example9Obj (d : ℕ) (x : EuclideanSpace ℝ (Fin (2 * d))) : ℝ :=
  ∑ k : Fin d, (x ⟨2 * k.1, by omega⟩ ^ 4 + 10 * x ⟨2 * k.1 + 1, by omega⟩ ^ 6)

/-- Definitional formula for `example9Obj`. -/
theorem example9Obj_def (d : ℕ) (x : EuclideanSpace ℝ (Fin (2 * d))) :
    example9Obj d x =
      ∑ k : Fin d, (x ⟨2 * k.1, by omega⟩ ^ 4 + 10 * x ⟨2 * k.1 + 1, by omega⟩ ^ 6) := rfl

/-- Block-diagonal constraint matrix for `x_{2i} + x_{2i+1} = 4` (shared with `example1Mat d`). -/
def example9Mat (d : ℕ) : Matrix (Fin d) (Fin (2 * d)) ℝ := example1Mat d

/-- Definitional formula for `example9Mat`. -/
theorem example9Mat_def (d : ℕ) : example9Mat d = example1Mat d := rfl

/-- Constant right-hand side vector `(4, ..., 4)` (shared with `example1Rhs d`). -/
def example9Rhs (d : ℕ) : EuclideanSpace ℝ (Fin d) := example1Rhs d

/-- Definitional formula for `example9Rhs`. -/
theorem example9Rhs_def (d : ℕ) : example9Rhs d = example1Rhs d := rfl

@[simp, grind =] theorem example9Rhs_apply (d : ℕ) (i : Fin d) : example9Rhs d i = 4 := rfl

/-- Feasible initial point `(2, 2, ..., 2)` (shared with `example1Init d`). -/
def example9Init (d : ℕ) : EuclideanSpace ℝ (Fin (2 * d)) := example1Init d

/-- Definitional formula for `example9Init`. -/
theorem example9Init_def (d : ℕ) : example9Init d = example1Init d := rfl

@[simp, grind =] theorem example9Init_apply (d : ℕ) (j : Fin (2 * d)) : example9Init d j = 2 := rfl

/-- Full row rank of `example9Mat d` for every `d : ℕ`. -/
theorem example9Mat_rank (d : ℕ) : (example9Mat d).rank = Fintype.card (Fin d) :=
  example1Mat_rank d

/-- Smoothness (`C^∞`) of `example9Obj d` for every `d : ℕ`. -/
theorem contDiff_example9Obj (d : ℕ) : ContDiff ℝ ⊤ (example9Obj d) :=
  contDiff_pair_even_sum d (2 * d) rfl 1 10 0 0 0 2 3 fun x ↦ by simp [example9Obj_def]

/-- Feasibility of `example9Init d` for every `d : ℕ`. -/
theorem example9Init_mem_linearFeasibleSet (d : ℕ) :
    example9Init d ∈ linearFeasibleSet (example9Mat d) (example9Rhs d) :=
  example1Init_mem_linearFeasibleSet d

/-- Global lower boundedness of `example9Obj d` for every `d : ℕ`. -/
theorem bddBelow_range_example9Obj (d : ℕ) : BddBelow (Set.range (example9Obj d)) :=
  bddBelow_pair_even_sum d (2 * d) rfl 1 10 0 0 0 2 3 zero_le_one (by norm_num)
    fun x ↦ by simp [example9Obj_def]

/-- Boundedness of every constrained sublevel set of `example9Obj d`. -/
theorem isBounded_sublevel_example9 (d : ℕ) (C : ℝ) :
    Bornology.IsBounded
      {x | example9Obj d x ≤ C ∧ x ∈ linearFeasibleSet (example9Mat d) (example9Rhs d)} :=
  isBounded_pair_even_sum d (2 * d) rfl 1 10 0 0 0 2 3 zero_lt_one (by norm_num)
    (by omega) (by omega) (fun x ↦ by simp [example9Obj_def]) _ C

end Example9

/-! ### Benchmark Problem 10 (`n = 3 * d`, `m = d`) -/

section Example10

/-- Octic-sextic-quadratic objective
`∑ k : Fin d, (x_{3k}^8 + x_{3k+1}^6 + x_{3k+2}^2)` on `ℝ^{3d}`. -/
def example10Obj (d : ℕ) (x : EuclideanSpace ℝ (Fin (3 * d))) : ℝ :=
  ∑ k : Fin d,
    (x ⟨3 * k.1, by omega⟩ ^ 8 + x ⟨3 * k.1 + 1, by omega⟩ ^ 6 + x ⟨3 * k.1 + 2, by omega⟩ ^ 2)

/-- Definitional formula for `example10Obj`. -/
theorem example10Obj_def (d : ℕ) (x : EuclideanSpace ℝ (Fin (3 * d))) :
    example10Obj d x = ∑ k : Fin d,
      (x ⟨3 * k.1, by omega⟩ ^ 8 + x ⟨3 * k.1 + 1, by omega⟩ ^ 6 +
        x ⟨3 * k.1 + 2, by omega⟩ ^ 2) := rfl

/-- Block-diagonal constraint matrix for `x_{3i} + 2 * x_{3i+1} + 2 * x_{3i+2} = 1`
(`i : Fin d`). -/
def example10Mat (d : ℕ) : Matrix (Fin d) (Fin (3 * d)) ℝ :=
  Matrix.of fun i j ↦
    if j.1 = 3 * i.1 then 1 else if j.1 = 3 * i.1 + 1 then 2
    else if j.1 = 3 * i.1 + 2 then 2 else 0

/-- Definitional formula for `example10Mat`. -/
theorem example10Mat_def (d : ℕ) :
    example10Mat d = Matrix.of fun i j ↦
      if j.1 = 3 * i.1 then 1 else if j.1 = 3 * i.1 + 1 then 2
      else if j.1 = 3 * i.1 + 2 then 2 else 0 := rfl

@[simp, grind =] theorem example10Mat_toEuclideanLin_apply (d : ℕ)
    (x : EuclideanSpace ℝ (Fin (3 * d))) (i : Fin d) :
    ((example10Mat d).toEuclideanLin x) i =
      x ⟨3 * i.1, by omega⟩ + 2 * x ⟨3 * i.1 + 1, by omega⟩ +
        2 * x ⟨3 * i.1 + 2, by omega⟩ := by
  simpa using
    tripleBlock_toEuclideanLin_apply d (3 * d) rfl (example10Mat d) 1 2 2 (fun _ _ ↦ rfl) x i

/-- Constant right-hand side vector `(1, ..., 1)` in `ℝ^d`. -/
def example10Rhs (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ 1

/-- Definitional formula for `example10Rhs`. -/
theorem example10Rhs_def (d : ℕ) : example10Rhs d = WithLp.toLp 2 fun _ ↦ 1 := rfl

@[simp, grind =] theorem example10Rhs_apply (d : ℕ) (i : Fin d) : example10Rhs d i = 1 := rfl

/-- Periodic feasible initial point `(1, 0, 0, ..., 1, 0, 0)` in `ℝ^{3d}`. -/
def example10Init (d : ℕ) : EuclideanSpace ℝ (Fin (3 * d)) :=
  WithLp.toLp 2 fun j ↦ if j.1 % 3 = 0 then 1 else 0

/-- Definitional formula for `example10Init`. -/
theorem example10Init_def (d : ℕ) :
    example10Init d = WithLp.toLp 2 fun j ↦ if j.1 % 3 = 0 then 1 else 0 := rfl

@[simp, grind =] theorem example10Init_apply (d : ℕ) (j : Fin (3 * d)) :
    example10Init d j = if j.1 % 3 = 0 then 1 else 0 := rfl

/-- Full row rank of `example10Mat d` for every `d : ℕ`. -/
theorem example10Mat_rank (d : ℕ) : (example10Mat d).rank = Fintype.card (Fin d) :=
  tripleBlock_rank d (3 * d) rfl 1 2 2 (fun _ _ ↦ rfl) one_ne_zero

/-- Smoothness (`C^∞`) of `example10Obj d` for every `d : ℕ`. -/
theorem contDiff_example10Obj (d : ℕ) : ContDiff ℝ ⊤ (example10Obj d) :=
  contDiff_triple_even_sum d 4 3 1 (example10Obj_def d)

/-- Feasibility of `example10Init d` for every `d : ℕ`. -/
theorem example10Init_mem_linearFeasibleSet (d : ℕ) :
    example10Init d ∈ linearFeasibleSet (example10Mat d) (example10Rhs d) := by
  rw [mem_linearFeasibleSet_iff]; ext i
  rw [example10Mat_toEuclideanLin_apply, example10Rhs_apply,
    example10Init_apply, example10Init_apply, example10Init_apply]
  have h0 : (3 * i.1) % 3 = 0 := by omega
  have h1 : (3 * i.1 + 1) % 3 ≠ 0 := by omega
  have h2 : (3 * i.1 + 2) % 3 ≠ 0 := by omega
  simp only [h0, h1, h2, ↓reduceIte]; norm_num

/-- Global lower boundedness of `example10Obj d` for every `d : ℕ`. -/
theorem bddBelow_range_example10Obj (d : ℕ) : BddBelow (Set.range (example10Obj d)) :=
  bddBelow_triple_even_sum d 4 3 1 (example10Obj_def d)

/-- Boundedness of every constrained sublevel set of `example10Obj d`. -/
theorem isBounded_sublevel_example10 (d : ℕ) (C : ℝ) :
    Bornology.IsBounded
      {x | example10Obj d x ≤ C ∧ x ∈ linearFeasibleSet (example10Mat d) (example10Rhs d)} :=
  isBounded_triple_even_sum d 4 3 1 (by omega) (by omega) le_rfl (example10Obj_def d) _ C

end Example10

end Papers.arxiv_2101_07055
