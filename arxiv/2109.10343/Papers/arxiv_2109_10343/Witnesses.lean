module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Kumar Mukherjee and Sanjay Mukherjee,
   "Generalized Larcombe-Fenessey invariants of matrix powers", arXiv:2109.10343,
   https://arxiv.org/abs/2109.10343 (DOI 10.1080/03081087.2022.2036087). Original paper copyright
   (c) 2021 Sajal Kumar Mukherjee and Sanjay Mukherjee, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2109_10343.Examples

/-!
# Non-Degenerate Intended-Domain Witnesses and Sharpness Counterexample

This module provides concrete non-symmetric integer matrices witnessing joint satisfiability of
every main theorem's hypotheses (`larcombeFennessey_of_isTridiagonal`,
`larcombeFennessey_of_isAcyclic`, `larcombeFennessey_of_triangleCondition`, and
`larcombeFennessey_of_cycleBasis`), together with a `3 × 3` matrix with all entries nonzero
showing that the balanced cycle-weight hypothesis is essential.

## Main declarations

* `Papers.arxiv_2109_10343.witnessAcyclicMatrix`: non-symmetric `3 × 3` tridiagonal (and
  acyclic) integer witness.
* `Papers.arxiv_2109_10343.witnessTriangleMatrix`: non-symmetric `4 × 4` nowhere-zero integer
  matrix satisfying the elementary triangle balance condition.
* `Papers.arxiv_2109_10343.witnessCycleBasisMatrix`: non-symmetric `4 × 4` two-hub integer
  matrix with off-diagonal zeros `(1, 2)`, `(2, 1)` and directed `3`-cycles.
* `Papers.arxiv_2109_10343.counterexampleTriangleMatrix`: `3 × 3` integer matrix with all
  entries nonzero whose unbalanced `3`-cycle violates the Larcombe–Fennessey identity at exponent
  `2`.

## Source correspondence

* Intended-domain witnesses and sharpness check accompanying
  `main.tex` (`arXiv:2109.10343`).
-/

namespace Papers.arxiv_2109_10343

open scoped Matrix

public section

section Witnesses

/-- Concrete non-symmetric `3 × 3` tridiagonal (hence acyclic) integer matrix witnessing
`larcombeFennessey_of_isAcyclic` and `larcombeFennessey_of_isTridiagonal`. -/
def witnessAcyclicMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    if i = j then (i.1 + 1 : ℤ)
    else if i.1 + 1 = j.1 then 2
    else if j.1 + 1 = i.1 then 3
    else 0

/-- `witnessAcyclicMatrix` is tridiagonal in the canonical sense of `Matrix.IsTridiagonal`. -/
theorem witnessAcyclicMatrix_isTridiagonal : witnessAcyclicMatrix.IsTridiagonal := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [witnessAcyclicMatrix] at hij ⊢

/-- `witnessAcyclicMatrix` is acyclic. -/
theorem witnessAcyclicMatrix_isAcyclic : IsAcyclicMatrix witnessAcyclicMatrix :=
  isAcyclicMatrix_of_isTridiagonal witnessAcyclicMatrix_isTridiagonal

/-- `witnessAcyclicMatrix` is non-symmetric. -/
theorem witnessAcyclicMatrix_ne_transpose : witnessAcyclicMatrix ≠ witnessAcyclicMatrixᵀ := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [witnessAcyclicMatrix] at h01

/-- `witnessAcyclicMatrix` satisfies the generalized Larcombe–Fennessey identity. -/
theorem witnessAcyclicMatrix_larcombeFennessey (k : ℕ) (m : Fin k → ℕ) (idx : Fin k → Fin 3) :
    ∏ r : Fin k, (witnessAcyclicMatrix ^ (m r)) (idx r) (idx (finRotate k r)) =
      ∏ r : Fin k, (witnessAcyclicMatrix ^ (m r)) (idx (finRotate k r)) (idx r) :=
  larcombeFennessey_of_isAcyclic witnessAcyclicMatrix witnessAcyclicMatrix_isAcyclic k m idx

/-- Concrete non-symmetric `4 × 4` integer matrix with all entries nonzero satisfying all
hypotheses of `larcombeFennessey_of_triangleCondition`. -/
def witnessTriangleMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  borderedSymmetricMatrix (2 : ℤ) 3 fun i j ↦ (i.1 + j.1 + 1 : ℤ)

/-- Every entry of `witnessTriangleMatrix` is nonzero. -/
theorem witnessTriangleMatrix_ne_zero (i j : Fin 4) : witnessTriangleMatrix i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> simp [witnessTriangleMatrix, borderedSymmetricMatrix_def]

/-- `witnessTriangleMatrix` satisfies the elementary triangle balance condition. -/
theorem witnessTriangleMatrix_triangleCondition (i j : Fin 4) (hij : i < j) (hjn : j.1 + 1 < 4) :
    witnessTriangleMatrix i j * witnessTriangleMatrix j ⟨j.1 + 1, hjn⟩ *
        witnessTriangleMatrix ⟨j.1 + 1, hjn⟩ i =
      witnessTriangleMatrix j i * witnessTriangleMatrix ⟨j.1 + 1, hjn⟩ j *
        witnessTriangleMatrix i ⟨j.1 + 1, hjn⟩ :=
  borderedSymmetricMatrix_triangleCondition 2 3 (fun i j : Fin 4 ↦ (i.1 + j.1 + 1 : ℤ)) i j hij hjn

/-- `witnessTriangleMatrix` is non-symmetric. -/
theorem witnessTriangleMatrix_ne_transpose : witnessTriangleMatrix ≠ witnessTriangleMatrixᵀ := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [witnessTriangleMatrix, borderedSymmetricMatrix_def] at h01

/-- `witnessTriangleMatrix` satisfies the generalized Larcombe–Fennessey identity via
`larcombeFennessey_of_triangleCondition`. -/
theorem witnessTriangleMatrix_larcombeFennessey (k : ℕ) (m : Fin k → ℕ) (idx : Fin k → Fin 4) :
    ∏ r : Fin k, (witnessTriangleMatrix ^ (m r)) (idx r) (idx (finRotate k r)) =
      ∏ r : Fin k, (witnessTriangleMatrix ^ (m r)) (idx (finRotate k r)) (idx r) :=
  larcombeFennessey_of_triangleCondition witnessTriangleMatrix
    (fun i j _ ↦ witnessTriangleMatrix_ne_zero i j) witnessTriangleMatrix_triangleCondition k m idx

/-- Concrete non-symmetric `4 × 4` two-hub integer matrix with off-diagonal zeros `(1, 2)` and
`(2, 1)` and directed `3`-cycles, witnessing `larcombeFennessey_of_cycleBasis` outside both
the acyclic and nowhere-zero triangle theorems. -/
def witnessCycleBasisMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  twoHubMatrix (fun i : Fin 4 ↦ (i.1 + 1 : ℤ)) (fun j : Fin 4 ↦ (j.1 + 1 : ℤ))
    (fun i : Fin 4 ↦ (i.1 + 4 : ℤ)) 7

/-- `witnessCycleBasisMatrix` is non-symmetric. -/
theorem witnessCycleBasisMatrix_ne_transpose :
    witnessCycleBasisMatrix ≠ witnessCycleBasisMatrixᵀ := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [witnessCycleBasisMatrix, twoHubMatrix_def] at h01

/-- `witnessCycleBasisMatrix` has off-diagonal zero entries at `(1, 2)` and `(2, 1)`. -/
theorem witnessCycleBasisMatrix_zero_entries :
    witnessCycleBasisMatrix 1 2 = 0 ∧ witnessCycleBasisMatrix 2 1 = 0 := by
  constructor <;> simp [witnessCycleBasisMatrix, twoHubMatrix_def]

/-- `witnessCycleBasisMatrix` is not acyclic (its support digraph contains the `3`-cycle
`[0, 1, 3]`). -/
theorem witnessCycleBasisMatrix_not_isAcyclic : ¬ IsAcyclicMatrix witnessCycleBasisMatrix := by
  intro h
  have hcyc : (supportDigraph witnessCycleBasisMatrix).IsDirectedCycle [(0 : Fin 4), 1, 3] :=
    ⟨by decide, by decide,
      by simp [supportDigraph_adj, witnessCycleBasisMatrix, twoHubMatrix_def],
      by simp [supportDigraph_adj, witnessCycleBasisMatrix, twoHubMatrix_def]⟩
  have hlt := (hasNoLongDirectedCycle_iff.mp (isAcyclicMatrix_iff.mp h)) [(0 : Fin 4), 1, 3] hcyc
  simp at hlt

/-- `witnessCycleBasisMatrix` satisfies the generalized Larcombe–Fennessey identity via the
cycle-basis theorem `twoHubMatrix_larcombeFennessey_via_cycleBasis`. -/
theorem witnessCycleBasisMatrix_larcombeFennessey (k : ℕ) (m : Fin k → ℕ) (idx : Fin k → Fin 4) :
    ∏ r : Fin k, (witnessCycleBasisMatrix ^ (m r)) (idx r) (idx (finRotate k r)) =
      ∏ r : Fin k, (witnessCycleBasisMatrix ^ (m r)) (idx (finRotate k r)) (idx r) :=
  twoHubMatrix_larcombeFennessey_via_cycleBasis
    (fun i : Fin 4 ↦ (i.1 + 1 : ℤ)) (fun j : Fin 4 ↦ (j.1 + 1 : ℤ))
    (fun i : Fin 4 ↦ (i.1 + 4 : ℤ)) 7 (by decide) (by decide)
    (fun j _ _ ↦ by omega) (fun j _ _ ↦ by omega) k m idx

/-- Concrete `3 × 3` integer matrix with all entries nonzero whose single `3`-cycle is
weight-unbalanced (`2 ≠ 1`), showing sharpness of acyclicity / balanced cycle weights. -/
def counterexampleTriangleMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 1

/-- Every entry of `counterexampleTriangleMatrix` is nonzero. -/
theorem counterexampleTriangleMatrix_ne_zero (i j : Fin 3) :
    counterexampleTriangleMatrix i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> simp [counterexampleTriangleMatrix]

/-- `counterexampleTriangleMatrix` violates the Larcombe–Fennessey identity at exponent `2`:
`A 0 1 * (A ^ 2) 1 0 = 6 ≠ 5 = A 1 0 * (A ^ 2) 0 1`. -/
theorem counterexampleTriangleMatrix_not_larcombe :
    counterexampleTriangleMatrix 0 1 * (counterexampleTriangleMatrix ^ 2) 1 0 ≠
      counterexampleTriangleMatrix 1 0 * (counterexampleTriangleMatrix ^ 2) 0 1 := by
  simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three, counterexampleTriangleMatrix]

end Witnesses

end

end Papers.arxiv_2109_10343
