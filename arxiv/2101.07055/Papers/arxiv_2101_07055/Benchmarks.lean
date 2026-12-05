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

public import Papers.arxiv_2101_07055.BenchmarkHelpers

/-!
# Benchmark Test Problems 1--5

This module formalizes the first five parameterized large-scale linearly equality-constrained test
problems from Section 4 (Table 1) and Appendix A of Xin-long Luo, Jia-hui Lv, and Hang Xiao,
*"Explicit continuation methods with L-BFGS updating formulas for linearly constrained
optimization problems"* (`arXiv:2101.07055v1`), reusing the smoothness and block-matrix helpers
from `BenchmarkHelpers`.

## Main declarations

- **Benchmark problem 1** (`n = 2 * d`, `m = d`): `example1Obj`, `example1Mat`, `example1Rhs`,
  `example1Init`, `example1Opt`, `example1Mat_rank`, `contDiff_example1Obj`,
  `example1Init_mem_linearFeasibleSet`, `bddBelow_range_example1Obj`,
  `isBounded_sublevel_example1`, `example1_isLeast_feasible`, `example1_isLeast_feasible_table1`.
- **Benchmark problem 2** (`n = 6 * d`, `m = 2 * d`): `example2Obj`, `example2Mat`, `example2Rhs`,
  `example2Init`, `example2Mat_rank`, `contDiff_example2Obj`,
  `example2Init_not_mem_linearFeasibleSet`, `feasibleInit_example2Init_mem_linearFeasibleSet`,
  `bddBelow_range_example2Obj`, `isBounded_sublevel_example2`.
- **Benchmark problem 3** (`n = 3 * d`, `m = 2 * d`): `example3Obj`, `example3Mat`, `example3Rhs`,
  `example3Init`, `example3Mat_rank`, `contDiff_example3Obj`,
  `example3Init_not_mem_linearFeasibleSet`, `feasibleInit_example3Init_mem_linearFeasibleSet`,
  `bddBelow_range_example3Obj`, `isBounded_sublevel_example3`.
- **Benchmark problem 4** (`n = 2 * d`, `m = d`): `example4Obj`, `example4Mat`, `example4Rhs`,
  `example4Init`, `example4Mat_rank`, `contDiff_example4Obj`,
  `example4Init_not_mem_linearFeasibleSet`, `feasibleInit_example4Init_mem_linearFeasibleSet`,
  `bddBelow_range_example4Obj`, `isBounded_sublevel_example4`.
- **Benchmark problem 5** (`n = 2 * d`, `m = d`): `example5Obj`, `example5Mat`, `example5Rhs`,
  `example5Init`, `example5Mat_rank`, `contDiff_example5Obj`,
  `example5Init_mem_linearFeasibleSet`, `bddBelow_range_example5Obj`,
  `isBounded_sublevel_example5`.

## Source correspondence

Anchored to `ptctrlbfgs.tex` (`arXiv:2101.07055v1`):

- Section 4 Table 1 (`\label{TABCOM}`, lines 1088--1120) and Appendix A Example 1
  (lines 1195--1202): `example1Obj`, `example1Mat`, `example1Rhs`, `example1Init`, `example1Opt`,
  `example1_isLeast_feasible`, `example1_isLeast_feasible_table1`.
- Appendix A Example 2 (lines 1206--1214, with `n = 6 * d` matching `n = 4800` at `d = 800` in
  Table 1): `example2Obj`, `example2Mat`, `example2Rhs`, `example2Init`,
  `example2Init_not_mem_linearFeasibleSet`, `feasibleInit_example2Init_mem_linearFeasibleSet`,
  `isBounded_sublevel_example2`.
- Appendix A Example 3 (lines 1218--1226): `example3Obj`, `example3Mat`, `example3Rhs`,
  `example3Init`, `example3Mat_rank`, `example3Init_not_mem_linearFeasibleSet`,
  `isBounded_sublevel_example3`.
- Appendix A Example 4 (lines 1231--1238): `example4Obj`, `example4Mat`, `example4Rhs`,
  `example4Init`, `example4Init_not_mem_linearFeasibleSet`, `isBounded_sublevel_example4`.
- Appendix A Example 5 (lines 1242--1250): `example5Obj`, `example5Mat`, `example5Rhs`,
  `example5Init`, `example5Init_mem_linearFeasibleSet`, `isBounded_sublevel_example5`.
-/

@[expose] public section

open Matrix Set

namespace Papers.arxiv_2101_07055

/-! ### Benchmark Problem 1 (`n = 2 * d`, `m = d`) -/

section Example1

/-- Separable quadratic objective `∑ k : Fin d, (x_{2k}^2 + 10 * x_{2k+1}^2)` on `ℝ^{2d}`. -/
def example1Obj (d : ℕ) (x : EuclideanSpace ℝ (Fin (2 * d))) : ℝ :=
  ∑ k : Fin d, (x ⟨2 * k.1, by omega⟩ ^ 2 + 10 * x ⟨2 * k.1 + 1, by omega⟩ ^ 2)

/-- Definitional formula for `example1Obj`. -/
theorem example1Obj_def (d : ℕ) (x : EuclideanSpace ℝ (Fin (2 * d))) :
    example1Obj d x =
      ∑ k : Fin d, (x ⟨2 * k.1, by omega⟩ ^ 2 + 10 * x ⟨2 * k.1 + 1, by omega⟩ ^ 2) := rfl

/-- Block-diagonal constraint matrix for `x_{2i} + x_{2i+1} = 4` (`i : Fin d`). -/
def example1Mat (d : ℕ) : Matrix (Fin d) (Fin (2 * d)) ℝ :=
  Matrix.of fun i j ↦ if j.1 = 2 * i.1 then 1 else if j.1 = 2 * i.1 + 1 then 1 else 0

/-- Definitional formula for `example1Mat`. -/
theorem example1Mat_def (d : ℕ) :
    example1Mat d =
      Matrix.of fun i j ↦ if j.1 = 2 * i.1 then 1 else if j.1 = 2 * i.1 + 1 then 1 else 0 := rfl

@[simp, grind =] theorem example1Mat_toEuclideanLin_apply (d : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 * d))) (i : Fin d) :
    ((example1Mat d).toEuclideanLin x) i =
      x ⟨2 * i.1, by omega⟩ + x ⟨2 * i.1 + 1, by omega⟩ := by
  simpa using pairBlock_toEuclideanLin_apply (example1Mat d) 1 1 (fun _ _ ↦ rfl) x i

/-- Constant right-hand side vector `(4, ..., 4)` in `ℝ^d`. -/
def example1Rhs (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ 4

/-- Definitional formula for `example1Rhs`. -/
theorem example1Rhs_def (d : ℕ) : example1Rhs d = WithLp.toLp 2 fun _ ↦ 4 := rfl

@[simp, grind =] theorem example1Rhs_apply (d : ℕ) (i : Fin d) : example1Rhs d i = 4 := rfl

/-- Feasible initial point `(2, 2, ..., 2)` in `ℝ^{2d}`. -/
def example1Init (d : ℕ) : EuclideanSpace ℝ (Fin (2 * d)) := WithLp.toLp 2 fun _ ↦ 2

/-- Definitional formula for `example1Init`. -/
theorem example1Init_def (d : ℕ) : example1Init d = WithLp.toLp 2 fun _ ↦ 2 := rfl

@[simp, grind =] theorem example1Init_apply (d : ℕ) (j : Fin (2 * d)) : example1Init d j = 2 := rfl

/-- Exact global minimizer `(40/11, 4/11, ..., 40/11, 4/11)` of `example1Obj d` on
`linearFeasibleSet (example1Mat d) (example1Rhs d)`. -/
noncomputable def example1Opt (d : ℕ) : EuclideanSpace ℝ (Fin (2 * d)) :=
  WithLp.toLp 2 fun j ↦ if j.1 % 2 = 0 then 40 / 11 else 4 / 11

/-- Definitional formula for `example1Opt`. -/
theorem example1Opt_def (d : ℕ) :
    example1Opt d = WithLp.toLp 2 fun j ↦ if j.1 % 2 = 0 then 40 / 11 else 4 / 11 := rfl

@[simp, grind =] theorem example1Opt_apply (d : ℕ) (j : Fin (2 * d)) :
    example1Opt d j = if j.1 % 2 = 0 then 40 / 11 else 4 / 11 := rfl

/-- Full row rank of `example1Mat d` for every `d : ℕ`. -/
theorem example1Mat_rank (d : ℕ) : (example1Mat d).rank = Fintype.card (Fin d) :=
  pairBlock_rank 1 1 (fun _ _ ↦ rfl) one_ne_zero

/-- Smoothness (`C^∞`) of `example1Obj d` for every `d : ℕ`. -/
theorem contDiff_example1Obj (d : ℕ) : ContDiff ℝ ⊤ (example1Obj d) :=
  contDiff_pair_even_sum d (2 * d) rfl 1 10 0 0 0 1 1 fun x ↦ by simp [example1Obj_def]

/-- Feasibility of `example1Init d` for every `d : ℕ`. -/
theorem example1Init_mem_linearFeasibleSet (d : ℕ) :
    example1Init d ∈ linearFeasibleSet (example1Mat d) (example1Rhs d) := by
  rw [mem_linearFeasibleSet_iff]; ext i; simp; norm_num

/-- Global lower boundedness of `example1Obj d` for every `d : ℕ`. -/
theorem bddBelow_range_example1Obj (d : ℕ) : BddBelow (Set.range (example1Obj d)) :=
  bddBelow_pair_even_sum d (2 * d) rfl 1 10 0 0 0 1 1 zero_le_one (by norm_num)
    fun x ↦ by simp [example1Obj_def]

/-- Boundedness of every constrained sublevel set of `example1Obj d`. -/
theorem isBounded_sublevel_example1 (d : ℕ) (C : ℝ) :
    Bornology.IsBounded
      {x | example1Obj d x ≤ C ∧ x ∈ linearFeasibleSet (example1Mat d) (example1Rhs d)} :=
  isBounded_pair_even_sum d (2 * d) rfl 1 10 0 0 0 1 1 zero_lt_one (by norm_num) le_rfl le_rfl
    (fun x ↦ by simp [example1Obj_def]) _ C

/-- Feasibility of the closed-form minimizer `example1Opt d` for every `d : ℕ`. -/
theorem example1Opt_mem_linearFeasibleSet (d : ℕ) :
    example1Opt d ∈ linearFeasibleSet (example1Mat d) (example1Rhs d) := by
  rw [mem_linearFeasibleSet_iff]; ext i
  rw [example1Mat_toEuclideanLin_apply, example1Rhs_apply, example1Opt_apply, example1Opt_apply]
  have h0 : (2 * i.1) % 2 = 0 := by omega
  have h1 : (2 * i.1 + 1) % 2 ≠ 0 := by omega
  simp only [h0, h1, ↓reduceIte]; norm_num

/-- Exact objective value `example1Obj d (example1Opt d) = (160 / 11 : ℝ) * d`. -/
theorem example1Obj_example1Opt (d : ℕ) :
    example1Obj d (example1Opt d) = (160 / 11 : ℝ) * d := by
  rw [example1Obj_def]
  have hterm : ∀ k : Fin d,
      example1Opt d ⟨2 * k.1, by omega⟩ ^ 2 +
        10 * example1Opt d ⟨2 * k.1 + 1, by omega⟩ ^ 2 = 160 / 11 := fun k ↦ by
    rw [example1Opt_apply, example1Opt_apply]
    have h0 : (2 * k.1) % 2 = 0 := by omega
    have h1 : (2 * k.1 + 1) % 2 ≠ 0 := by omega
    simp only [h0, h1, ↓reduceIte]; norm_num
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Exact constrained global minimum `(160 / 11 : ℝ) * d` of `example1Obj d` over
`linearFeasibleSet (example1Mat d) (example1Rhs d)`. -/
theorem example1_isLeast_feasible (d : ℕ) :
    IsLeast (example1Obj d '' linearFeasibleSet (example1Mat d) (example1Rhs d))
      ((160 / 11 : ℝ) * d) := by
  refine ⟨⟨example1Opt d, example1Opt_mem_linearFeasibleSet d, example1Obj_example1Opt d⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_linearFeasibleSet_iff] at hx
  rw [example1Obj_def]
  have hle : ∀ k : Fin d,
      (160 / 11 : ℝ) ≤ x ⟨2 * k.1, by omega⟩ ^ 2 + 10 * x ⟨2 * k.1 + 1, by omega⟩ ^ 2 := fun k ↦ by
    have hxk : x ⟨2 * k.1, by omega⟩ + x ⟨2 * k.1 + 1, by omega⟩ = 4 := by
      have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hx
      simpa using hk
    have hid : x ⟨2 * k.1, by omega⟩ ^ 2 + 10 * x ⟨2 * k.1 + 1, by omega⟩ ^ 2 =
        (10 / 11 : ℝ) * (x ⟨2 * k.1, by omega⟩ + x ⟨2 * k.1 + 1, by omega⟩) ^ 2 +
          (1 / 11 : ℝ) * (x ⟨2 * k.1, by omega⟩ - 10 * x ⟨2 * k.1 + 1, by omega⟩) ^ 2 := by ring
    rw [hid, hxk]
    nlinarith [sq_nonneg (x ⟨2 * k.1, by omega⟩ - 10 * x ⟨2 * k.1 + 1, by omega⟩)]
  calc (160 / 11 : ℝ) * d
      = ∑ _k : Fin d, (160 / 11 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ ∑ k : Fin d, (x ⟨2 * k.1, by omega⟩ ^ 2 + 10 * x ⟨2 * k.1 + 1, by omega⟩ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hle k

/-- Specialization at `d = 2500` (`n = 5000`, `m = 2500`), giving exact constrained minimum
`400000 / 11` (`≈ 3.636364 × 10^4`). -/
theorem example1_isLeast_feasible_table1 :
    IsLeast (example1Obj 2500 '' linearFeasibleSet (example1Mat 2500) (example1Rhs 2500))
      (400000 / 11) := by
  convert example1_isLeast_feasible 2500 using 1
  norm_num

end Example1

/-! ### Benchmark Problem 2 (`n = 6 * d`, `m = 2 * d`) -/

section Example2

/-- Quartic-quadratic objective
`(∑ k : Fin (3 * d), ((x_{2k} - 2)^2 + 2 * (x_{2k+1} - 1)^4)) - 5` on `ℝ^{6d}`. -/
def example2Obj (d : ℕ) (x : EuclideanSpace ℝ (Fin (6 * d))) : ℝ :=
  (∑ k : Fin (3 * d),
    ((x ⟨2 * k.1, by omega⟩ - 2) ^ 2 + 2 * (x ⟨2 * k.1 + 1, by omega⟩ - 1) ^ 4)) - 5

/-- Definitional formula for `example2Obj`. -/
theorem example2Obj_def (d : ℕ) (x : EuclideanSpace ℝ (Fin (6 * d))) :
    example2Obj d x =
      (∑ k : Fin (3 * d),
        ((x ⟨2 * k.1, by omega⟩ - 2) ^ 2 + 2 * (x ⟨2 * k.1 + 1, by omega⟩ - 1) ^ 4)) - 5 := rfl

/-- Block-diagonal constraint matrix for `x_{3i} + 4 * x_{3i+1} + 2 * x_{3i+2} = 3`
(`i : Fin (2 * d)`). -/
def example2Mat (d : ℕ) : Matrix (Fin (2 * d)) (Fin (6 * d)) ℝ :=
  Matrix.of fun i j ↦
    if j.1 = 3 * i.1 then 1 else if j.1 = 3 * i.1 + 1 then 4
    else if j.1 = 3 * i.1 + 2 then 2 else 0

/-- Definitional formula for `example2Mat`. -/
theorem example2Mat_def (d : ℕ) :
    example2Mat d = Matrix.of fun i j ↦
      if j.1 = 3 * i.1 then 1 else if j.1 = 3 * i.1 + 1 then 4
      else if j.1 = 3 * i.1 + 2 then 2 else 0 := rfl

@[simp, grind =] theorem example2Mat_toEuclideanLin_apply (d : ℕ)
    (x : EuclideanSpace ℝ (Fin (6 * d))) (i : Fin (2 * d)) :
    ((example2Mat d).toEuclideanLin x) i =
      x ⟨3 * i.1, by omega⟩ + 4 * x ⟨3 * i.1 + 1, by omega⟩ +
        2 * x ⟨3 * i.1 + 2, by omega⟩ := by
  simpa using
    tripleBlock_toEuclideanLin_apply (2 * d) (6 * d) (by omega) (example2Mat d) 1 4 2
      (fun _ _ ↦ rfl) x i

/-- Constant right-hand side vector `(3, ..., 3)` in `ℝ^{2d}`. -/
def example2Rhs (d : ℕ) : EuclideanSpace ℝ (Fin (2 * d)) := WithLp.toLp 2 fun _ ↦ 3

/-- Definitional formula for `example2Rhs`. -/
theorem example2Rhs_def (d : ℕ) : example2Rhs d = WithLp.toLp 2 fun _ ↦ 3 := rfl

@[simp, grind =] theorem example2Rhs_apply (d : ℕ) (i : Fin (2 * d)) : example2Rhs d i = 3 := rfl

/-- Infeasible initial point `(-1/2, 3/2, 1, 0, ..., 0)` in `ℝ^{6d}`. -/
noncomputable def example2Init (d : ℕ) : EuclideanSpace ℝ (Fin (6 * d)) :=
  WithLp.toLp 2 fun j ↦
    if j.1 = 0 then -1 / 2 else if j.1 = 1 then 3 / 2 else if j.1 = 2 then 1 else 0

/-- Definitional formula for `example2Init`. -/
theorem example2Init_def (d : ℕ) :
    example2Init d = WithLp.toLp 2 fun j ↦
      if j.1 = 0 then -1 / 2 else if j.1 = 1 then 3 / 2 else if j.1 = 2 then 1 else 0 := rfl

@[simp, grind =] theorem example2Init_apply (d : ℕ) (j : Fin (6 * d)) :
    example2Init d j =
      if j.1 = 0 then -1 / 2 else if j.1 = 1 then 3 / 2 else if j.1 = 2 then 1 else 0 := rfl

/-- Full row rank of `example2Mat d` for every `d : ℕ`. -/
theorem example2Mat_rank (d : ℕ) : (example2Mat d).rank = Fintype.card (Fin (2 * d)) :=
  tripleBlock_rank (2 * d) (6 * d) (by omega) 1 4 2 (fun _ _ ↦ rfl) one_ne_zero

/-- Smoothness (`C^∞`) of `example2Obj d` for every `d : ℕ`. -/
theorem contDiff_example2Obj (d : ℕ) : ContDiff ℝ ⊤ (example2Obj d) :=
  contDiff_pair_even_sum (3 * d) (6 * d) (by omega) 1 2 2 1 5 1 2 fun x ↦ by simp [example2Obj_def]

/-- Infeasibility of `example2Init d` whenever `1 ≤ d`. -/
theorem example2Init_not_mem_linearFeasibleSet {d : ℕ} (hd : 1 ≤ d) :
    example2Init d ∉ linearFeasibleSet (example2Mat d) (example2Rhs d) := by
  rw [mem_linearFeasibleSet_iff]; intro hfeas
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * d)) ↦ v ⟨0, by omega⟩) hfeas
  simp only [example2Mat_toEuclideanLin_apply, example2Rhs_apply, example2Init_apply] at h0
  norm_num at h0

/-- Closest-point projection `feasibleInit` maps `example2Init d` into `linearFeasibleSet`. -/
theorem feasibleInit_example2Init_mem_linearFeasibleSet (d : ℕ) :
    feasibleInit (example2Mat d) (example2Rhs d) (example2Init d) ∈
      linearFeasibleSet (example2Mat d) (example2Rhs d) :=
  feasibleInit_mem_linearFeasibleSet (example2Mat_rank d) (example2Rhs d) (example2Init d)

/-- Global lower boundedness of `example2Obj d` for every `d : ℕ`. -/
theorem bddBelow_range_example2Obj (d : ℕ) : BddBelow (Set.range (example2Obj d)) :=
  bddBelow_pair_even_sum (3 * d) (6 * d) (by omega) 1 2 2 1 5 1 2 zero_le_one (by norm_num)
    fun x ↦ by simp [example2Obj_def]

/-- Boundedness of every constrained sublevel set of `example2Obj d`. -/
theorem isBounded_sublevel_example2 (d : ℕ) (C : ℝ) :
    Bornology.IsBounded
      {x | example2Obj d x ≤ C ∧ x ∈ linearFeasibleSet (example2Mat d) (example2Rhs d)} :=
  isBounded_pair_even_sum (3 * d) (6 * d) (by omega) 1 2 2 1 5 1 2 zero_lt_one (by norm_num)
    le_rfl (by omega) (fun x ↦ by simp [example2Obj_def]) _ C

end Example2

/-! ### Benchmark Problem 3 (`n = 3 * d`, `m = 2 * d`) -/

section Example3

/-- Squared Euclidean norm objective `∑ k : Fin (3 * d), x k ^ 2` on `ℝ^{3d}`. -/
def example3Obj (d : ℕ) (x : EuclideanSpace ℝ (Fin (3 * d))) : ℝ := ∑ k : Fin (3 * d), x k ^ 2

/-- Definitional formula for `example3Obj`. -/
theorem example3Obj_def (d : ℕ) (x : EuclideanSpace ℝ (Fin (3 * d))) :
    example3Obj d x = ∑ k : Fin (3 * d), x k ^ 2 := rfl

/-- Block-diagonal `2 × 3` constraint matrix for `x_{3i} + 2 x_{3i+1} + x_{3i+2} = 1` and
`2 x_{3i} - x_{3i+1} - 3 x_{3i+2} = 4` (`i : Fin d`). -/
def example3Mat (d : ℕ) : Matrix (Fin (2 * d)) (Fin (3 * d)) ℝ :=
  Matrix.of fun r j ↦
    if r.1 % 2 = 0 then
      if j.1 = 3 * (r.1 / 2) then 1 else if j.1 = 3 * (r.1 / 2) + 1 then 2
      else if j.1 = 3 * (r.1 / 2) + 2 then 1 else 0
    else
      if j.1 = 3 * (r.1 / 2) then 2 else if j.1 = 3 * (r.1 / 2) + 1 then -1
      else if j.1 = 3 * (r.1 / 2) + 2 then -3 else 0

/-- Definitional formula for `example3Mat`. -/
theorem example3Mat_def (d : ℕ) :
    example3Mat d = Matrix.of fun r j ↦
      if r.1 % 2 = 0 then
        if j.1 = 3 * (r.1 / 2) then 1 else if j.1 = 3 * (r.1 / 2) + 1 then 2
        else if j.1 = 3 * (r.1 / 2) + 2 then 1 else 0
      else
        if j.1 = 3 * (r.1 / 2) then 2 else if j.1 = 3 * (r.1 / 2) + 1 then -1
        else if j.1 = 3 * (r.1 / 2) + 2 then -3 else 0 := rfl

private lemma example3Mat_row_sum (d : ℕ) (x : EuclideanSpace ℝ (Fin (3 * d)))
    (r : Fin (2 * d)) :
    ((example3Mat d).toEuclideanLin x) r =
      if r.1 % 2 = 0 then
        x ⟨3 * (r.1 / 2), by omega⟩ + 2 * x ⟨3 * (r.1 / 2) + 1, by omega⟩ +
          x ⟨3 * (r.1 / 2) + 2, by omega⟩
      else
        2 * x ⟨3 * (r.1 / 2), by omega⟩ - x ⟨3 * (r.1 / 2) + 1, by omega⟩ -
          3 * x ⟨3 * (r.1 / 2) + 2, by omega⟩ := by
  rw [toEuclideanLin_apply_coord]
  let j₀ : Fin (3 * d) := ⟨3 * (r.1 / 2), by omega⟩
  let j₁ : Fin (3 * d) := ⟨3 * (r.1 / 2) + 1, by omega⟩
  let j₂ : Fin (3 * d) := ⟨3 * (r.1 / 2) + 2, by omega⟩
  have hj0 : j₀ ∉ ({j₁, j₂} : Finset (Fin (3 * d))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₀, j₁] at hv; omega,
      fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₀, j₂] at hv; omega⟩
  have hj12 : j₁ ≠ j₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₁, j₂] at hv; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({j₀, j₁, j₂} : Finset (Fin (3 * d)))),
    Finset.sum_insert hj0, Finset.sum_pair hj12]
  · have h01 : ¬ (3 * (r.1 / 2) + 1 = 3 * (r.1 / 2)) := by omega
    have h02 : ¬ (3 * (r.1 / 2) + 2 = 3 * (r.1 / 2)) := by omega
    have h12 : ¬ (3 * (r.1 / 2) + 2 = 3 * (r.1 / 2) + 1) := by omega
    by_cases hr : r.1 % 2 = 0
    · simp only [example3Mat_def, Matrix.of_apply, hr, ↓reduceIte, j₀, j₁, j₂, h01, h02, h12]; ring
    · simp only [example3Mat_def, Matrix.of_apply, hr, ↓reduceIte, j₀, j₁, j₂, h01, h02, h12]; ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h0 : j.1 ≠ 3 * (r.1 / 2) := fun h ↦ hj.1 (Fin.ext h)
    have h1 : j.1 ≠ 3 * (r.1 / 2) + 1 := fun h ↦ hj.2.1 (Fin.ext h)
    have h2 : j.1 ≠ 3 * (r.1 / 2) + 2 := fun h ↦ hj.2.2 (Fin.ext h)
    by_cases hr : r.1 % 2 = 0 <;> simp [example3Mat_def, hr, h0, h1, h2]

/-- Even-row evaluation of `(example3Mat d).toEuclideanLin`. -/
theorem example3Mat_toEuclideanLin_even (d : ℕ) (x : EuclideanSpace ℝ (Fin (3 * d)))
    (i : Fin d) :
    ((example3Mat d).toEuclideanLin x) ⟨2 * i.1, by omega⟩ =
      x ⟨3 * i.1, by omega⟩ + 2 * x ⟨3 * i.1 + 1, by omega⟩ + x ⟨3 * i.1 + 2, by omega⟩ := by
  rw [example3Mat_row_sum]
  have hev : (2 * i.1) % 2 = 0 := by omega
  have hdiv : (2 * i.1) / 2 = i.1 := by omega
  simp only [hev, hdiv, ↓reduceIte]

/-- Odd-row evaluation of `(example3Mat d).toEuclideanLin`. -/
theorem example3Mat_toEuclideanLin_odd (d : ℕ) (x : EuclideanSpace ℝ (Fin (3 * d)))
    (i : Fin d) :
    ((example3Mat d).toEuclideanLin x) ⟨2 * i.1 + 1, by omega⟩ =
      2 * x ⟨3 * i.1, by omega⟩ - x ⟨3 * i.1 + 1, by omega⟩ - 3 * x ⟨3 * i.1 + 2, by omega⟩ := by
  rw [example3Mat_row_sum]
  have hodd : (2 * i.1 + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * i.1 + 1) / 2 = i.1 := by omega
  simp only [hodd, hdiv, ↓reduceIte]

/-- Alternating right-hand side vector `(1, 4, ..., 1, 4)` in `ℝ^{2d}`. -/
def example3Rhs (d : ℕ) : EuclideanSpace ℝ (Fin (2 * d)) :=
  WithLp.toLp 2 fun r ↦ if r.1 % 2 = 0 then 1 else 4

/-- Definitional formula for `example3Rhs`. -/
theorem example3Rhs_def (d : ℕ) :
    example3Rhs d = WithLp.toLp 2 fun r ↦ if r.1 % 2 = 0 then 1 else 4 := rfl

@[simp, grind =] theorem example3Rhs_apply (d : ℕ) (r : Fin (2 * d)) :
    example3Rhs d r = if r.1 % 2 = 0 then 1 else 4 := rfl

/-- Periodic infeasible initial point `(1, 1/2, -1, ..., 1, 1/2, -1)` in `ℝ^{3d}`. -/
noncomputable def example3Init (d : ℕ) : EuclideanSpace ℝ (Fin (3 * d)) :=
  WithLp.toLp 2 fun j ↦ if j.1 % 3 = 0 then 1 else if j.1 % 3 = 1 then 1 / 2 else -1

/-- Definitional formula for `example3Init`. -/
theorem example3Init_def (d : ℕ) :
    example3Init d =
      WithLp.toLp 2 fun j ↦ if j.1 % 3 = 0 then 1 else if j.1 % 3 = 1 then 1 / 2 else -1 := rfl

@[simp, grind =] theorem example3Init_apply (d : ℕ) (j : Fin (3 * d)) :
    example3Init d j = if j.1 % 3 = 0 then 1 else if j.1 % 3 = 1 then 1 / 2 else -1 := rfl

/-- Full row rank of `example3Mat d` for every `d : ℕ`. -/
theorem example3Mat_rank (d : ℕ) : (example3Mat d).rank = Fintype.card (Fin (2 * d)) := by
  rw [rank_eq_card_iff_injective_transpose_mulVec]
  intro u v huv
  ext r
  let k : ℕ := r.1 / 2
  have hk : k < d := by omega
  let r₀ : Fin (2 * d) := ⟨2 * k, by omega⟩
  let r₁ : Fin (2 * d) := ⟨2 * k + 1, by omega⟩
  have hr01 : r₀ ≠ r₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [r₀, r₁] at hv; omega
  have hsupp : ∀ (j : Fin (3 * d)) (_hj : j.1 / 3 = k) (s : Fin (2 * d)),
      s ∉ ({r₀, r₁} : Finset (Fin (2 * d))) → (example3Mat d)ᵀ j s = 0 := fun j hj s hs ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    have hsk : s.1 / 2 ≠ k := fun h ↦ by
      by_cases hpar : s.1 % 2 = 0
      · exact hs.1 (Fin.ext (by dsimp [r₀]; omega))
      · exact hs.2 (Fin.ext (by dsimp [r₁]; omega))
    have hn0 : j.1 ≠ 3 * (s.1 / 2) := by omega
    have hn1 : j.1 ≠ 3 * (s.1 / 2) + 1 := by omega
    have hn2 : j.1 ≠ 3 * (s.1 / 2) + 2 := by omega
    by_cases hpar : s.1 % 2 = 0 <;>
      simp [Matrix.transpose_apply, example3Mat_def, hpar, hn0, hn1, hn2]
  let j₀ : Fin (3 * d) := ⟨3 * k, by omega⟩
  let j₁ : Fin (3 * d) := ⟨3 * k + 1, by omega⟩
  have hev0 : (2 * k) % 2 = 0 := by omega
  have hodd1 : (2 * k + 1) % 2 ≠ 0 := by omega
  have hd0 : (2 * k) / 2 = k := by omega
  have hd1 : (2 * k + 1) / 2 = k := by omega
  have hcol0 : ∀ w : Fin (2 * d) → ℝ, ((example3Mat d)ᵀ *ᵥ w) j₀ = w r₀ + 2 * w r₁ := fun w ↦ by
    rw [Matrix.mulVec, dotProduct,
      ← Finset.sum_subset (Finset.subset_univ ({r₀, r₁} : Finset (Fin (2 * d)))),
      Finset.sum_pair hr01]
    · simp only [Matrix.transpose_apply, example3Mat_def, Matrix.of_apply, r₀, r₁, j₀,
        hev0, hodd1, hd0, hd1, ↓reduceIte]; ring
    · intro s _ hs; rw [hsupp j₀ (by dsimp [j₀]; omega) s hs, zero_mul]
  have hcol1 : ∀ w : Fin (2 * d) → ℝ, ((example3Mat d)ᵀ *ᵥ w) j₁ = 2 * w r₀ - w r₁ := fun w ↦ by
    rw [Matrix.mulVec, dotProduct,
      ← Finset.sum_subset (Finset.subset_univ ({r₀, r₁} : Finset (Fin (2 * d)))),
      Finset.sum_pair hr01]
    · have hne : ¬ (3 * k + 1 = 3 * k) := by omega
      simp only [Matrix.transpose_apply, example3Mat_def, Matrix.of_apply, r₀, r₁, j₁,
        hev0, hodd1, hd0, hd1, hne, ↓reduceIte]; ring
    · intro s _ hs; rw [hsupp j₁ (by dsimp [j₁]; omega) s hs, zero_mul]
  have heq0 := congrFun huv j₀
  have heq1 := congrFun huv j₁
  rw [hcol0 u, hcol0 v] at heq0
  rw [hcol1 u, hcol1 v] at heq1
  have hr0 : u r₀ = v r₀ := by linarith
  have hr1 : u r₁ = v r₁ := by linarith
  by_cases hpar : r.1 % 2 = 0
  · have hrr : r = r₀ := Fin.ext (by dsimp [r₀, k]; omega)
    rwa [hrr]
  · have hrr : r = r₁ := Fin.ext (by dsimp [r₁, k]; omega)
    rwa [hrr]

/-- Smoothness (`C^∞`) of `example3Obj d` for every `d : ℕ`. -/
theorem contDiff_example3Obj (d : ℕ) : ContDiff ℝ ⊤ (example3Obj d) := by
  rw [funext (example3Obj_def d)]
  exact ContDiff.sum fun k _ ↦ (contDiff_coord (3 * d) k).pow 2

/-- Infeasibility of `example3Init d` whenever `1 ≤ d`. -/
theorem example3Init_not_mem_linearFeasibleSet {d : ℕ} (hd : 1 ≤ d) :
    example3Init d ∉ linearFeasibleSet (example3Mat d) (example3Rhs d) := by
  rw [mem_linearFeasibleSet_iff]; intro hfeas
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * d)) ↦
    v ⟨2 * (⟨0, hd⟩ : Fin d).1 + 1, by omega⟩) hfeas
  rw [example3Mat_toEuclideanLin_odd d (example3Init d) ⟨0, hd⟩, example3Rhs_apply] at h1
  simp only [example3Init_apply] at h1; norm_num at h1

/-- Closest-point projection `feasibleInit` maps `example3Init d` into `linearFeasibleSet`. -/
theorem feasibleInit_example3Init_mem_linearFeasibleSet (d : ℕ) :
    feasibleInit (example3Mat d) (example3Rhs d) (example3Init d) ∈
      linearFeasibleSet (example3Mat d) (example3Rhs d) :=
  feasibleInit_mem_linearFeasibleSet (example3Mat_rank d) (example3Rhs d) (example3Init d)

/-- Global lower boundedness of `example3Obj d` for every `d : ℕ`. -/
theorem bddBelow_range_example3Obj (d : ℕ) : BddBelow (Set.range (example3Obj d)) := by
  refine ⟨0, ?_⟩; rintro _ ⟨x, rfl⟩; rw [example3Obj_def]
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg (x k)

/-- Boundedness of every constrained sublevel set of `example3Obj d`. -/
theorem isBounded_sublevel_example3 (d : ℕ) (C : ℝ) :
    Bornology.IsBounded
      {x | example3Obj d x ≤ C ∧ x ∈ linearFeasibleSet (example3Mat d) (example3Rhs d)} := by
  refine isBounded_of_forall_abs_le (max C 1) fun x hx j ↦ ?_
  have hle : x j ^ 2 ≤ C :=
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ j)).trans hx.1
  exact abs_le_of_pow_even_le (q := 1) le_rfl (by simpa using hle)

end Example3

/-! ### Benchmark Problem 4 (`n = 2 * d`, `m = d`) -/

section Example4

/-- Sextic-quadratic objective `(∑ k : Fin d, (x_{2k}^2 + x_{2k+1}^6)) - 1` on `ℝ^{2d}`. -/
def example4Obj (d : ℕ) (x : EuclideanSpace ℝ (Fin (2 * d))) : ℝ :=
  (∑ k : Fin d, (x ⟨2 * k.1, by omega⟩ ^ 2 + x ⟨2 * k.1 + 1, by omega⟩ ^ 6)) - 1

/-- Definitional formula for `example4Obj`. -/
theorem example4Obj_def (d : ℕ) (x : EuclideanSpace ℝ (Fin (2 * d))) :
    example4Obj d x =
      (∑ k : Fin d, (x ⟨2 * k.1, by omega⟩ ^ 2 + x ⟨2 * k.1 + 1, by omega⟩ ^ 6)) - 1 := rfl

/-- Block-diagonal constraint matrix for `x_{2i} + x_{2i+1} = 1` (`i : Fin d`). -/
def example4Mat (d : ℕ) : Matrix (Fin d) (Fin (2 * d)) ℝ :=
  Matrix.of fun i j ↦ if j.1 = 2 * i.1 then 1 else if j.1 = 2 * i.1 + 1 then 1 else 0

/-- Definitional formula for `example4Mat`. -/
theorem example4Mat_def (d : ℕ) :
    example4Mat d =
      Matrix.of fun i j ↦ if j.1 = 2 * i.1 then 1 else if j.1 = 2 * i.1 + 1 then 1 else 0 := rfl

@[simp, grind =] theorem example4Mat_toEuclideanLin_apply (d : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 * d))) (i : Fin d) :
    ((example4Mat d).toEuclideanLin x) i =
      x ⟨2 * i.1, by omega⟩ + x ⟨2 * i.1 + 1, by omega⟩ := by
  simpa using pairBlock_toEuclideanLin_apply (example4Mat d) 1 1 (fun _ _ ↦ rfl) x i

/-- Constant right-hand side vector `(1, ..., 1)` in `ℝ^d`. -/
def example4Rhs (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ 1

/-- Definitional formula for `example4Rhs`. -/
theorem example4Rhs_def (d : ℕ) : example4Rhs d = WithLp.toLp 2 fun _ ↦ 1 := rfl

@[simp, grind =] theorem example4Rhs_apply (d : ℕ) (i : Fin d) : example4Rhs d i = 1 := rfl

/-- Infeasible initial point `(1, 1, ..., 1)` in `ℝ^{2d}`. -/
def example4Init (d : ℕ) : EuclideanSpace ℝ (Fin (2 * d)) := WithLp.toLp 2 fun _ ↦ 1

/-- Definitional formula for `example4Init`. -/
theorem example4Init_def (d : ℕ) : example4Init d = WithLp.toLp 2 fun _ ↦ 1 := rfl

@[simp, grind =] theorem example4Init_apply (d : ℕ) (j : Fin (2 * d)) : example4Init d j = 1 := rfl

/-- Full row rank of `example4Mat d` for every `d : ℕ`. -/
theorem example4Mat_rank (d : ℕ) : (example4Mat d).rank = Fintype.card (Fin d) :=
  pairBlock_rank 1 1 (fun _ _ ↦ rfl) one_ne_zero

/-- Smoothness (`C^∞`) of `example4Obj d` for every `d : ℕ`. -/
theorem contDiff_example4Obj (d : ℕ) : ContDiff ℝ ⊤ (example4Obj d) :=
  contDiff_pair_even_sum d (2 * d) rfl 1 1 0 0 1 1 3 fun x ↦ by simp [example4Obj_def]

/-- Infeasibility of `example4Init d` whenever `1 ≤ d`. -/
theorem example4Init_not_mem_linearFeasibleSet {d : ℕ} (hd : 1 ≤ d) :
    example4Init d ∉ linearFeasibleSet (example4Mat d) (example4Rhs d) := by
  rw [mem_linearFeasibleSet_iff]; intro hfeas
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) hfeas
  simp only [example4Mat_toEuclideanLin_apply, example4Rhs_apply, example4Init_apply] at h0
  norm_num at h0

/-- Closest-point projection `feasibleInit` maps `example4Init d` into `linearFeasibleSet`. -/
theorem feasibleInit_example4Init_mem_linearFeasibleSet (d : ℕ) :
    feasibleInit (example4Mat d) (example4Rhs d) (example4Init d) ∈
      linearFeasibleSet (example4Mat d) (example4Rhs d) :=
  feasibleInit_mem_linearFeasibleSet (example4Mat_rank d) (example4Rhs d) (example4Init d)

/-- Global lower boundedness of `example4Obj d` for every `d : ℕ`. -/
theorem bddBelow_range_example4Obj (d : ℕ) : BddBelow (Set.range (example4Obj d)) :=
  bddBelow_pair_even_sum d (2 * d) rfl 1 1 0 0 1 1 3 zero_le_one zero_le_one
    fun x ↦ by simp [example4Obj_def]

/-- Boundedness of every constrained sublevel set of `example4Obj d`. -/
theorem isBounded_sublevel_example4 (d : ℕ) (C : ℝ) :
    Bornology.IsBounded
      {x | example4Obj d x ≤ C ∧ x ∈ linearFeasibleSet (example4Mat d) (example4Rhs d)} :=
  isBounded_pair_even_sum d (2 * d) rfl 1 1 0 0 1 1 3 zero_lt_one zero_lt_one le_rfl (by omega)
    (fun x ↦ by simp [example4Obj_def]) _ C

end Example4

/-! ### Benchmark Problem 5 (`n = 2 * d`, `m = d`) -/

section Example5

/-- Sextic-quartic objective
`(∑ k : Fin d, ((x_{2k} - 2)^4 + 2 * (x_{2k+1} - 1)^6)) - 5` on `ℝ^{2d}`. -/
def example5Obj (d : ℕ) (x : EuclideanSpace ℝ (Fin (2 * d))) : ℝ :=
  (∑ k : Fin d, ((x ⟨2 * k.1, by omega⟩ - 2) ^ 4 + 2 * (x ⟨2 * k.1 + 1, by omega⟩ - 1) ^ 6)) - 5

/-- Definitional formula for `example5Obj`. -/
theorem example5Obj_def (d : ℕ) (x : EuclideanSpace ℝ (Fin (2 * d))) :
    example5Obj d x =
      (∑ k : Fin d,
        ((x ⟨2 * k.1, by omega⟩ - 2) ^ 4 + 2 * (x ⟨2 * k.1 + 1, by omega⟩ - 1) ^ 6)) - 5 := rfl

/-- Block-diagonal constraint matrix for `x_{2i} + 4 * x_{2i+1} = 3` (`i : Fin d`). -/
def example5Mat (d : ℕ) : Matrix (Fin d) (Fin (2 * d)) ℝ :=
  Matrix.of fun i j ↦ if j.1 = 2 * i.1 then 1 else if j.1 = 2 * i.1 + 1 then 4 else 0

/-- Definitional formula for `example5Mat`. -/
theorem example5Mat_def (d : ℕ) :
    example5Mat d =
      Matrix.of fun i j ↦ if j.1 = 2 * i.1 then 1 else if j.1 = 2 * i.1 + 1 then 4 else 0 := rfl

@[simp, grind =] theorem example5Mat_toEuclideanLin_apply (d : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 * d))) (i : Fin d) :
    ((example5Mat d).toEuclideanLin x) i =
      x ⟨2 * i.1, by omega⟩ + 4 * x ⟨2 * i.1 + 1, by omega⟩ := by
  simpa using pairBlock_toEuclideanLin_apply (example5Mat d) 1 4 (fun _ _ ↦ rfl) x i

/-- Constant right-hand side vector `(3, ..., 3)` in `ℝ^d`. -/
def example5Rhs (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ 3

/-- Definitional formula for `example5Rhs`. -/
theorem example5Rhs_def (d : ℕ) : example5Rhs d = WithLp.toLp 2 fun _ ↦ 3 := rfl

@[simp, grind =] theorem example5Rhs_apply (d : ℕ) (i : Fin d) : example5Rhs d i = 3 := rfl

/-- Alternating feasible initial point `(-1, 1, -1, 1, ..., -1, 1)` in `ℝ^{2d}`. -/
def example5Init (d : ℕ) : EuclideanSpace ℝ (Fin (2 * d)) :=
  WithLp.toLp 2 fun j ↦ if j.1 % 2 = 0 then -1 else 1

/-- Definitional formula for `example5Init`. -/
theorem example5Init_def (d : ℕ) :
    example5Init d = WithLp.toLp 2 fun j ↦ if j.1 % 2 = 0 then -1 else 1 := rfl

@[simp, grind =] theorem example5Init_apply (d : ℕ) (j : Fin (2 * d)) :
    example5Init d j = if j.1 % 2 = 0 then -1 else 1 := rfl

/-- Full row rank of `example5Mat d` for every `d : ℕ`. -/
theorem example5Mat_rank (d : ℕ) : (example5Mat d).rank = Fintype.card (Fin d) :=
  pairBlock_rank 1 4 (fun _ _ ↦ rfl) one_ne_zero

/-- Smoothness (`C^∞`) of `example5Obj d` for every `d : ℕ`. -/
theorem contDiff_example5Obj (d : ℕ) : ContDiff ℝ ⊤ (example5Obj d) :=
  contDiff_pair_even_sum d (2 * d) rfl 1 2 2 1 5 2 3 fun x ↦ by simp [example5Obj_def]

/-- Feasibility of `example5Init d` for every `d : ℕ`. -/
theorem example5Init_mem_linearFeasibleSet (d : ℕ) :
    example5Init d ∈ linearFeasibleSet (example5Mat d) (example5Rhs d) := by
  rw [mem_linearFeasibleSet_iff]; ext i
  rw [example5Mat_toEuclideanLin_apply, example5Rhs_apply, example5Init_apply, example5Init_apply]
  have h0 : (2 * i.1) % 2 = 0 := by omega
  have h1 : (2 * i.1 + 1) % 2 ≠ 0 := by omega
  simp only [h0, h1, ↓reduceIte]; norm_num

/-- Global lower boundedness of `example5Obj d` for every `d : ℕ`. -/
theorem bddBelow_range_example5Obj (d : ℕ) : BddBelow (Set.range (example5Obj d)) :=
  bddBelow_pair_even_sum d (2 * d) rfl 1 2 2 1 5 2 3 zero_le_one (by norm_num)
    fun x ↦ by simp [example5Obj_def]

/-- Boundedness of every constrained sublevel set of `example5Obj d`. -/
theorem isBounded_sublevel_example5 (d : ℕ) (C : ℝ) :
    Bornology.IsBounded
      {x | example5Obj d x ≤ C ∧ x ∈ linearFeasibleSet (example5Mat d) (example5Rhs d)} :=
  isBounded_pair_even_sum d (2 * d) rfl 1 2 2 1 5 2 3 zero_lt_one (by norm_num)
    (by omega) (by omega) (fun x ↦ by simp [example5Obj_def]) _ C

end Example5

end Papers.arxiv_2101_07055
