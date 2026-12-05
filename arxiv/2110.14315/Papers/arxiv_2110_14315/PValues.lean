module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Araujo-Voces, Víctor Quesada, "An
   exact, unconditional, nuisance-agnostic test for contingency tables", arXiv:2110.14315 (v1),
   https://arxiv.org/abs/2110.14315. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2110_14315.GeneralTable
public import Papers.arxiv_2110_14315.OneSided
public import Papers.arxiv_2110_14315.TwoByM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact m-test p-values and Monte Carlo simplex spacings

This module formalizes the exact p-value definitions, probability bounds, symmetry and reduction
identities, one-sided tail monotonicity, and Monte Carlo sorted uniform simplex spacings of
Araujo-Voces and Quesada (`arXiv:2110.14315v1`, Sections "Two-sided 2 x m test", "One-sided 2 x 2
test", "Implementation", and "Methods").

## Main definitions and results

* `Papers.arxiv_2110_14315.twoByMSuccessFinset` and
  `Papers.arxiv_2110_14315.twoSidedTwoByMPValue`: the exact two-sided $2 \times m$ p-value
  summing all table probabilities with fixed column marginals `s₀ j + f₀ j` bounded above by the
  observed table probability, together with positivity, unit upper bound, and row-swap invariance.
* `Papers.arxiv_2110_14315.colMarginals` and
  `Papers.arxiv_2110_14315.twoSidedDByMPValue`: the exact two-sided $(d + 1) \times m$ p-value,
  positivity, unit upper bound, row/column permutation invariance, and specialization to
  `twoSidedTwoByMPValue` at $d = 1$.
* `Papers.arxiv_2110_14315.oneSidedTwoByTwoPValue`,
  `Papers.arxiv_2110_14315.oneSidedTwoByTwoProb_lt_of_ne`, and
  `Papers.arxiv_2110_14315.oneSidedTwoByTwoPValue_zero_right`: the exact normalized one-sided
  $2 \times 2$ p-value, bounds in $(0, 1]$, strict dominance over the minimal corner
  `(0, n₁, n₂, 0)`, and exact corner evaluation.
* `Papers.arxiv_2110_14315.sortedUniformGrid`,
  `Papers.arxiv_2110_14315.sortedUniformSpacings`, and
  `Papers.arxiv_2110_14315.sortedUniformSpacings_mem_stdSimplex`: sorted uniform order-statistic
  spacings on `[0, 1]` lying in the standard simplex `Convexity.StdSimplex ℝ (Fin (d + 1))`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2110_14315

open scoped BigOperators
open Finset

/-! ### Two-sided $2 \times m$ exact p-value -/

/-- The finite set of all $m$-tuples of success counts `s : Fin m → ℕ` compatible with fixed
column marginals `n : Fin m → ℕ` (`arXiv:2110.14315v1`, Section "Two-sided 2 x m test"). -/
@[expose]
def twoByMSuccessFinset {m : ℕ} (n : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun j : Fin m ↦ Finset.range (n j + 1)

/-- Definitional expansion of `twoByMSuccessFinset`. -/
theorem twoByMSuccessFinset_def {m : ℕ} (n : Fin m → ℕ) :
    twoByMSuccessFinset n = Fintype.piFinset fun j : Fin m ↦ Finset.range (n j + 1) :=
  rfl

/-- Membership in `twoByMSuccessFinset n` is entrywise boundedness `s j ≤ n j`. -/
@[simp]
theorem mem_twoByMSuccessFinset {m : ℕ} {n s : Fin m → ℕ} :
    s ∈ twoByMSuccessFinset n ↔ ∀ j : Fin m, s j ≤ n j := by
  simp [twoByMSuccessFinset]

/-- The exact two-sided $2 \times m$ m-test p-value for observed success counts `s₀` and failure
counts `f₀`, obtained by summing `twoSidedTwoByMProb` over all tables with the same column
marginals `s₀ j + f₀ j` whose probability is at most that of `(s₀, f₀)` (`arXiv:2110.14315v1`,
Section "Methods: Calculation of p-values"). -/
@[expose]
noncomputable def twoSidedTwoByMPValue {m : ℕ} (s₀ f₀ : Fin m → ℕ) : ℝ :=
  let n : Fin m → ℕ := fun j ↦ s₀ j + f₀ j
  ∑ s ∈ (twoByMSuccessFinset n).filter
      (fun s ↦ twoSidedTwoByMProb s (fun j ↦ n j - s j) ≤ twoSidedTwoByMProb s₀ f₀),
    twoSidedTwoByMProb s (fun j ↦ n j - s j)

/-- Definitional expansion of `twoSidedTwoByMPValue`. -/
theorem twoSidedTwoByMPValue_def {m : ℕ} (s₀ f₀ : Fin m → ℕ) :
    twoSidedTwoByMPValue s₀ f₀ =
      let n : Fin m → ℕ := fun j ↦ s₀ j + f₀ j
      ∑ s ∈ (twoByMSuccessFinset n).filter
          (fun s ↦ twoSidedTwoByMProb s (fun j ↦ n j - s j) ≤ twoSidedTwoByMProb s₀ f₀),
        twoSidedTwoByMProb s (fun j ↦ n j - s j) :=
  rfl

/-- The observed table probability is bounded above by the two-sided $2 \times m$ p-value. -/
theorem twoSidedTwoByMProb_le_twoSidedTwoByMPValue {m : ℕ} (s₀ f₀ : Fin m → ℕ) :
    twoSidedTwoByMProb s₀ f₀ ≤ twoSidedTwoByMPValue s₀ f₀ := by
  rw [twoSidedTwoByMPValue_def]
  dsimp only
  set n : Fin m → ℕ := fun j ↦ s₀ j + f₀ j
  have hsub : (fun j : Fin m ↦ n j - s₀ j) = f₀ := by
    ext j
    simp [n]
  have hmem :
      s₀ ∈ (twoByMSuccessFinset n).filter
        (fun s ↦ twoSidedTwoByMProb s (fun j ↦ n j - s j) ≤ twoSidedTwoByMProb s₀ f₀) := by
    rw [Finset.mem_filter, mem_twoByMSuccessFinset, hsub]
    exact ⟨fun j ↦ Nat.le_add_right (s₀ j) (f₀ j), le_rfl⟩
  calc
    twoSidedTwoByMProb s₀ f₀ = twoSidedTwoByMProb s₀ (fun j ↦ n j - s₀ j) := by rw [hsub]
    _ ≤ ∑ s ∈ (twoByMSuccessFinset n).filter
            (fun s ↦ twoSidedTwoByMProb s (fun j ↦ n j - s j) ≤ twoSidedTwoByMProb s₀ f₀),
          twoSidedTwoByMProb s (fun j ↦ n j - s j) :=
        Finset.single_le_sum (f := fun s ↦ twoSidedTwoByMProb s (fun j ↦ n j - s j))
          (fun s _ ↦ twoSidedTwoByMProb_nonneg s _) hmem

/-- Every two-sided $2 \times m$ exact p-value is strictly positive. -/
theorem twoSidedTwoByMPValue_pos {m : ℕ} (s₀ f₀ : Fin m → ℕ) :
    0 < twoSidedTwoByMPValue s₀ f₀ :=
  (twoSidedTwoByMProb_pos s₀ f₀).trans_le (twoSidedTwoByMProb_le_twoSidedTwoByMPValue s₀ f₀)

/-- Every two-sided $2 \times m$ exact p-value is nonnegative. -/
theorem twoSidedTwoByMPValue_nonneg {m : ℕ} (s₀ f₀ : Fin m → ℕ) :
    0 ≤ twoSidedTwoByMPValue s₀ f₀ :=
  (twoSidedTwoByMPValue_pos s₀ f₀).le

/-- Every two-sided $2 \times m$ exact p-value is at most `1`. -/
theorem twoSidedTwoByMPValue_le_one {m : ℕ} (s₀ f₀ : Fin m → ℕ) :
    twoSidedTwoByMPValue s₀ f₀ ≤ 1 := by
  rw [twoSidedTwoByMPValue_def]
  dsimp only
  set n : Fin m → ℕ := fun j ↦ s₀ j + f₀ j
  calc
    ∑ s ∈ (twoByMSuccessFinset n).filter
          (fun s ↦ twoSidedTwoByMProb s (fun j ↦ n j - s j) ≤ twoSidedTwoByMProb s₀ f₀),
        twoSidedTwoByMProb s (fun j ↦ n j - s j) ≤
      ∑ s ∈ twoByMSuccessFinset n, twoSidedTwoByMProb s (fun j ↦ n j - s j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun s _ _ ↦ twoSidedTwoByMProb_nonneg s _
    _ = 1 := sum_twoSidedTwoByMProb_eq_one n

/-- Swapping the success and failure rows leaves the two-sided $2 \times m$ p-value unchanged. -/
theorem twoSidedTwoByMPValue_swap {m : ℕ} (s₀ f₀ : Fin m → ℕ) :
    twoSidedTwoByMPValue f₀ s₀ = twoSidedTwoByMPValue s₀ f₀ := by
  rw [twoSidedTwoByMPValue_def, twoSidedTwoByMPValue_def]
  dsimp only
  set n : Fin m → ℕ := fun j ↦ s₀ j + f₀ j
  have hn_pt : ∀ j : Fin m, f₀ j + s₀ j = n j := fun j ↦ Nat.add_comm (f₀ j) (s₀ j)
  simp only [hn_pt]
  refine Finset.sum_bij (fun s _ j ↦ n j - s j) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter, mem_twoByMSuccessFinset] at hs ⊢
    refine ⟨fun j ↦ Nat.sub_le (n j) (s j), ?_⟩
    have hcomp : (fun j : Fin m ↦ n j - (n j - s j)) = s := by
      ext j
      exact Nat.sub_sub_self (hs.1 j)
    rw [hcomp, twoSidedTwoByMProb_swap, ← twoSidedTwoByMProb_swap s₀ f₀]
    exact hs.2
  · intro s₁ hs₁ s₂ hs₂ h
    rw [Finset.mem_filter, mem_twoByMSuccessFinset] at hs₁ hs₂
    ext j
    have hj := congrFun h j
    have h1 := hs₁.1 j
    have h2 := hs₂.1 j
    omega
  · intro t ht
    rw [Finset.mem_filter, mem_twoByMSuccessFinset] at ht
    refine ⟨fun j ↦ n j - t j, ?_, ?_⟩
    · rw [Finset.mem_filter, mem_twoByMSuccessFinset]
      refine ⟨fun j ↦ Nat.sub_le (n j) (t j), ?_⟩
      have hcomp : (fun j : Fin m ↦ n j - (n j - t j)) = t := by
        ext j
        exact Nat.sub_sub_self (ht.1 j)
      rw [hcomp, twoSidedTwoByMProb_swap, twoSidedTwoByMProb_swap s₀ f₀]
      exact ht.2
    · ext j
      exact Nat.sub_sub_self (ht.1 j)
  · intro s hs
    rw [Finset.mem_filter, mem_twoByMSuccessFinset] at hs
    have hcomp : (fun j : Fin m ↦ n j - (n j - s j)) = s := by
      ext j
      exact Nat.sub_sub_self (hs.1 j)
    rw [hcomp, twoSidedTwoByMProb_swap]

/-! ### General $(d + 1) \times m$ two-sided exact p-value -/

/-- The column marginal totals `n_j = ∑_i o_{i, j}` of a $(d + 1) \times m$ contingency table. -/
@[expose]
def colMarginals {d m : ℕ} (o : Matrix (Fin (d + 1)) (Fin m) ℕ) : Fin m → ℕ :=
  fun j ↦ ∑ i : Fin (d + 1), o i j

/-- Definitional expansion of `colMarginals`. -/
theorem colMarginals_def {d m : ℕ} (o : Matrix (Fin (d + 1)) (Fin m) ℕ) :
    colMarginals o = fun j ↦ ∑ i : Fin (d + 1), o i j :=
  rfl

/-- Simplification rule expanding `colMarginals o j`. -/
@[simp]
theorem colMarginals_apply {d m : ℕ} (o : Matrix (Fin (d + 1)) (Fin m) ℕ) (j : Fin m) :
    colMarginals o j = ∑ i : Fin (d + 1), o i j :=
  rfl

/-- The exact two-sided $(d + 1) \times m$ m-test p-value for an observed contingency table `o₀`,
summing `twoSidedDByMProb o` over all tables `o` with the same column marginals whose probability
is at most `twoSidedDByMProb o₀` (`arXiv:2110.14315v1`, Sections "Implementation" and "Methods:
Calculation of p-values"). -/
@[expose]
noncomputable def twoSidedDByMPValue {d m : ℕ} (o₀ : Matrix (Fin (d + 1)) (Fin m) ℕ) : ℝ :=
  ∑ o ∈ (dByMTableFinset d (colMarginals o₀)).filter
      (fun o ↦ twoSidedDByMProb o ≤ twoSidedDByMProb o₀),
    twoSidedDByMProb o

/-- Definitional expansion of `twoSidedDByMPValue`. -/
theorem twoSidedDByMPValue_def {d m : ℕ} (o₀ : Matrix (Fin (d + 1)) (Fin m) ℕ) :
    twoSidedDByMPValue o₀ =
      ∑ o ∈ (dByMTableFinset d (colMarginals o₀)).filter
          (fun o ↦ twoSidedDByMProb o ≤ twoSidedDByMProb o₀),
        twoSidedDByMProb o :=
  rfl

/-- The observed table probability is bounded above by the two-sided $(d + 1) \times m$ p-value. -/
theorem twoSidedDByMProb_le_twoSidedDByMPValue {d m : ℕ}
    (o₀ : Matrix (Fin (d + 1)) (Fin m) ℕ) :
    twoSidedDByMProb o₀ ≤ twoSidedDByMPValue o₀ := by
  rw [twoSidedDByMPValue_def]
  have hmem :
      o₀ ∈ (dByMTableFinset d (colMarginals o₀)).filter
        (fun o ↦ twoSidedDByMProb o ≤ twoSidedDByMProb o₀) := by
    rw [Finset.mem_filter, mem_dByMTableFinset]
    exact ⟨fun _ ↦ rfl, le_rfl⟩
  exact Finset.single_le_sum (f := twoSidedDByMProb)
    (fun o _ ↦ (twoSidedDByMProb_pos o).le) hmem

/-- Every two-sided $(d + 1) \times m$ exact p-value is strictly positive. -/
theorem twoSidedDByMPValue_pos {d m : ℕ} (o₀ : Matrix (Fin (d + 1)) (Fin m) ℕ) :
    0 < twoSidedDByMPValue o₀ :=
  (twoSidedDByMProb_pos o₀).trans_le (twoSidedDByMProb_le_twoSidedDByMPValue o₀)

/-- Every two-sided $(d + 1) \times m$ exact p-value is nonnegative. -/
theorem twoSidedDByMPValue_nonneg {d m : ℕ} (o₀ : Matrix (Fin (d + 1)) (Fin m) ℕ) :
    0 ≤ twoSidedDByMPValue o₀ :=
  (twoSidedDByMPValue_pos o₀).le

/-- Every two-sided $(d + 1) \times m$ exact p-value is at most `1`. -/
theorem twoSidedDByMPValue_le_one {d m : ℕ} (o₀ : Matrix (Fin (d + 1)) (Fin m) ℕ) :
    twoSidedDByMPValue o₀ ≤ 1 := by
  rw [twoSidedDByMPValue_def]
  calc
    ∑ o ∈ (dByMTableFinset d (colMarginals o₀)).filter
          (fun o ↦ twoSidedDByMProb o ≤ twoSidedDByMProb o₀),
        twoSidedDByMProb o ≤
      ∑ o ∈ dByMTableFinset d (colMarginals o₀), twoSidedDByMProb o :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun o _ _ ↦ (twoSidedDByMProb_pos o).le
    _ = 1 := sum_twoSidedDByMProb_eq_one d (colMarginals o₀)

private lemma colMarginals_submatrix_rows {d m : ℕ} (σ : Equiv.Perm (Fin (d + 1)))
    (o : Matrix (Fin (d + 1)) (Fin m) ℕ) :
    colMarginals (o.submatrix σ id) = colMarginals o := by
  ext j
  simp only [colMarginals_apply, Matrix.submatrix_apply, id_eq]
  exact Equiv.sum_comp σ (fun i ↦ o i j)

/-- Permuting the outcome rows leaves the two-sided $(d + 1) \times m$ p-value unchanged. -/
theorem twoSidedDByMPValue_perm_rows {d m : ℕ} (σ : Equiv.Perm (Fin (d + 1)))
    (o₀ : Matrix (Fin (d + 1)) (Fin m) ℕ) :
    twoSidedDByMPValue (o₀.submatrix σ id) = twoSidedDByMPValue o₀ := by
  rw [twoSidedDByMPValue_def, twoSidedDByMPValue_def, colMarginals_submatrix_rows,
    twoSidedDByMProb_perm_rows]

/-- Permuting the experiment columns leaves the two-sided $(d + 1) \times m$ p-value unchanged. -/
theorem twoSidedDByMPValue_perm_cols {d m : ℕ} (τ : Equiv.Perm (Fin m))
    (o₀ : Matrix (Fin (d + 1)) (Fin m) ℕ) :
    twoSidedDByMPValue (o₀.submatrix id τ) = twoSidedDByMPValue o₀ := by
  rw [twoSidedDByMPValue_def, twoSidedDByMPValue_def, twoSidedDByMProb_perm_cols]
  refine Finset.sum_bij (fun o _ ↦ o.submatrix id τ.symm) ?_ ?_ ?_ ?_
  · intro o ho
    rw [Finset.mem_filter, mem_dByMTableFinset] at ho ⊢
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hj := ho.1 (τ.symm j)
      simp only [colMarginals_apply, Matrix.submatrix_apply, id_eq,
        Equiv.apply_symm_apply] at hj ⊢
      exact hj
    · rw [twoSidedDByMProb_perm_cols]
      exact ho.2
  · intro o₁ _ o₂ _ h
    ext i j
    have hij := congrFun (congrFun h i) (τ j)
    simpa [Matrix.submatrix_apply] using hij
  · intro o ho
    rw [Finset.mem_filter, mem_dByMTableFinset] at ho
    refine ⟨o.submatrix id τ, ?_, ?_⟩
    · rw [Finset.mem_filter, mem_dByMTableFinset]
      refine ⟨fun j ↦ ?_, ?_⟩
      · simpa [colMarginals_apply, Matrix.submatrix_apply] using ho.1 (τ j)
      · rw [twoSidedDByMProb_perm_cols]
        exact ho.2
    · ext i j
      simp [Matrix.submatrix_apply]
  · intro o _
    exact (twoSidedDByMProb_perm_cols τ.symm o).symm

/-- At $d = 1$ ($2 \times m$ contingency table), `twoSidedDByMPValue` coincides with
`twoSidedTwoByMPValue` (`arXiv:2110.14315v1`, Section "Two-sided 2 x m test"). -/
theorem twoSidedDByMPValue_two_rows {m : ℕ} (s₀ f₀ : Fin m → ℕ) :
    twoSidedDByMPValue (Matrix.of ![s₀, f₀]) = twoSidedTwoByMPValue s₀ f₀ := by
  rw [twoSidedDByMPValue_def, twoSidedTwoByMPValue_def]
  dsimp only
  set n : Fin m → ℕ := fun j ↦ s₀ j + f₀ j
  have hmarg : colMarginals (Matrix.of ![s₀, f₀]) = n := by
    ext j
    simp [colMarginals_apply, Fin.sum_univ_two, n]
  have hprob₀ : twoSidedDByMProb (Matrix.of ![s₀, f₀]) = twoSidedTwoByMProb s₀ f₀ := by
    rw [twoSidedDByMProb_two_rows, twoSidedTwoByMProb_def]
  have hprob : ∀ s : Fin m → ℕ,
      twoSidedDByMProb (Matrix.of ![s, fun j ↦ n j - s j]) =
        twoSidedTwoByMProb s (fun j ↦ n j - s j) := fun s ↦ by
    rw [twoSidedDByMProb_two_rows, twoSidedTwoByMProb_def]
  rw [hmarg, hprob₀]
  symm
  refine Finset.sum_bij (fun s _ ↦ Matrix.of ![s, fun j ↦ n j - s j]) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter, mem_twoByMSuccessFinset] at hs
    rw [Finset.mem_filter, mem_dByMTableFinset]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [Fin.sum_univ_two]
      exact Nat.add_sub_of_le (hs.1 j)
    · rw [hprob]
      exact hs.2
  · intro s₁ _ s₂ _ h
    ext j
    have hj := congrFun (congrFun h 0) j
    simpa [Matrix.of_apply] using hj
  · intro o ho
    rw [Finset.mem_filter, mem_dByMTableFinset] at ho
    refine ⟨fun j ↦ o 0 j, ?_, ?_⟩
    · rw [Finset.mem_filter, mem_twoByMSuccessFinset]
      have hle : ∀ j : Fin m, o 0 j ≤ n j := fun j ↦ by
        have hj := ho.1 j
        rw [Fin.sum_univ_two] at hj
        omega
      have ho_eq : Matrix.of ![fun j ↦ o 0 j, fun j ↦ n j - o 0 j] = o := by
        ext i j
        have hj := ho.1 j
        rw [Fin.sum_univ_two] at hj
        fin_cases i
        · rfl
        · change n j - o 0 j = o 1 j
          omega
      refine ⟨hle, ?_⟩
      rw [← hprob, ho_eq]
      exact ho.2
    · ext i j
      have hj := ho.1 j
      rw [Fin.sum_univ_two] at hj
      fin_cases i
      · rfl
      · change n j - o 0 j = o 1 j
        omega
  · intro s _
    exact (hprob s).symm

/-! ### One-sided $2 \times 2$ exact p-value -/

/-- The exact normalized one-sided $2 \times 2$ m-test p-value for observed table
`(s₁₀, f₁₀; s₂₀, f₂₀)`, summing `oneSidedTwoByTwoNormProb` over all tables with the same column
marginals `n₁ = s₁₀ + f₁₀` and `n₂ = s₂₀ + f₂₀` whose unnormalized probability is at most
`oneSidedTwoByTwoProb s₁₀ f₁₀ s₂₀ f₂₀` (`arXiv:2110.14315v1`, Sections "One-sided 2 x 2 test"
and "Methods: Calculation of p-values"). -/
@[expose]
noncomputable def oneSidedTwoByTwoPValue (s₁₀ f₁₀ s₂₀ f₂₀ : ℕ) : ℝ :=
  let n₁ : ℕ := s₁₀ + f₁₀
  let n₂ : ℕ := s₂₀ + f₂₀
  ∑ s₁ ∈ Finset.range (n₁ + 1),
    ∑ s₂ ∈ (Finset.range (n₂ + 1)).filter
        (fun s₂ ↦
          oneSidedTwoByTwoProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) ≤
            oneSidedTwoByTwoProb s₁₀ f₁₀ s₂₀ f₂₀),
      oneSidedTwoByTwoNormProb s₁ (n₁ - s₁) s₂ (n₂ - s₂)

/-- Definitional expansion of `oneSidedTwoByTwoPValue`. -/
theorem oneSidedTwoByTwoPValue_def (s₁₀ f₁₀ s₂₀ f₂₀ : ℕ) :
    oneSidedTwoByTwoPValue s₁₀ f₁₀ s₂₀ f₂₀ =
      let n₁ : ℕ := s₁₀ + f₁₀
      let n₂ : ℕ := s₂₀ + f₂₀
      ∑ s₁ ∈ Finset.range (n₁ + 1),
        ∑ s₂ ∈ (Finset.range (n₂ + 1)).filter
            (fun s₂ ↦
              oneSidedTwoByTwoProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) ≤
                oneSidedTwoByTwoProb s₁₀ f₁₀ s₂₀ f₂₀),
          oneSidedTwoByTwoNormProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) :=
  rfl

/-- The normalized observed table probability is bounded above by the one-sided $2 \times 2$
p-value. -/
theorem oneSidedTwoByTwoNormProb_le_oneSidedTwoByTwoPValue (s₁₀ f₁₀ s₂₀ f₂₀ : ℕ) :
    oneSidedTwoByTwoNormProb s₁₀ f₁₀ s₂₀ f₂₀ ≤ oneSidedTwoByTwoPValue s₁₀ f₁₀ s₂₀ f₂₀ := by
  rw [oneSidedTwoByTwoPValue_def]
  dsimp only
  set n₁ : ℕ := s₁₀ + f₁₀
  set n₂ : ℕ := s₂₀ + f₂₀
  have hsub₁ : n₁ - s₁₀ = f₁₀ := Nat.add_sub_cancel_left s₁₀ f₁₀
  have hsub₂ : n₂ - s₂₀ = f₂₀ := Nat.add_sub_cancel_left s₂₀ f₂₀
  have hmem₁ : s₁₀ ∈ Finset.range (n₁ + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right s₁₀ f₁₀))
  have hmem₂ :
      s₂₀ ∈ (Finset.range (n₂ + 1)).filter
        (fun s₂ ↦
          oneSidedTwoByTwoProb s₁₀ (n₁ - s₁₀) s₂ (n₂ - s₂) ≤
            oneSidedTwoByTwoProb s₁₀ f₁₀ s₂₀ f₂₀) := by
    rw [Finset.mem_filter, Finset.mem_range, hsub₁, hsub₂]
    exact ⟨Nat.lt_succ_of_le (Nat.le_add_right s₂₀ f₂₀), le_rfl⟩
  calc
    oneSidedTwoByTwoNormProb s₁₀ f₁₀ s₂₀ f₂₀ =
        oneSidedTwoByTwoNormProb s₁₀ (n₁ - s₁₀) s₂₀ (n₂ - s₂₀) := by rw [hsub₁, hsub₂]
    _ ≤ ∑ s₂ ∈ (Finset.range (n₂ + 1)).filter
            (fun s₂ ↦
              oneSidedTwoByTwoProb s₁₀ (n₁ - s₁₀) s₂ (n₂ - s₂) ≤
                oneSidedTwoByTwoProb s₁₀ f₁₀ s₂₀ f₂₀),
          oneSidedTwoByTwoNormProb s₁₀ (n₁ - s₁₀) s₂ (n₂ - s₂) :=
        Finset.single_le_sum
          (f := fun s₂ ↦ oneSidedTwoByTwoNormProb s₁₀ (n₁ - s₁₀) s₂ (n₂ - s₂))
          (fun s₂ _ ↦ oneSidedTwoByTwoNormProb_nonneg _ _ _ _) hmem₂
    _ ≤ ∑ s₁ ∈ Finset.range (n₁ + 1),
          ∑ s₂ ∈ (Finset.range (n₂ + 1)).filter
              (fun s₂ ↦
                oneSidedTwoByTwoProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) ≤
                  oneSidedTwoByTwoProb s₁₀ f₁₀ s₂₀ f₂₀),
            oneSidedTwoByTwoNormProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) :=
        Finset.single_le_sum
          (f := fun s₁ ↦
            ∑ s₂ ∈ (Finset.range (n₂ + 1)).filter
                (fun s₂ ↦
                  oneSidedTwoByTwoProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) ≤
                    oneSidedTwoByTwoProb s₁₀ f₁₀ s₂₀ f₂₀),
              oneSidedTwoByTwoNormProb s₁ (n₁ - s₁) s₂ (n₂ - s₂))
          (fun s₁ _ ↦ Finset.sum_nonneg fun s₂ _ ↦ oneSidedTwoByTwoNormProb_nonneg _ _ _ _) hmem₁

/-- Every one-sided $2 \times 2$ exact p-value is strictly positive. -/
theorem oneSidedTwoByTwoPValue_pos (s₁₀ f₁₀ s₂₀ f₂₀ : ℕ) :
    0 < oneSidedTwoByTwoPValue s₁₀ f₁₀ s₂₀ f₂₀ :=
  (oneSidedTwoByTwoNormProb_pos s₁₀ f₁₀ s₂₀ f₂₀).trans_le
    (oneSidedTwoByTwoNormProb_le_oneSidedTwoByTwoPValue s₁₀ f₁₀ s₂₀ f₂₀)

/-- Every one-sided $2 \times 2$ exact p-value is nonnegative. -/
theorem oneSidedTwoByTwoPValue_nonneg (s₁₀ f₁₀ s₂₀ f₂₀ : ℕ) :
    0 ≤ oneSidedTwoByTwoPValue s₁₀ f₁₀ s₂₀ f₂₀ :=
  (oneSidedTwoByTwoPValue_pos s₁₀ f₁₀ s₂₀ f₂₀).le

/-- Every one-sided $2 \times 2$ exact p-value is at most `1`. -/
theorem oneSidedTwoByTwoPValue_le_one (s₁₀ f₁₀ s₂₀ f₂₀ : ℕ) :
    oneSidedTwoByTwoPValue s₁₀ f₁₀ s₂₀ f₂₀ ≤ 1 := by
  rw [oneSidedTwoByTwoPValue_def]
  dsimp only
  set n₁ : ℕ := s₁₀ + f₁₀
  set n₂ : ℕ := s₂₀ + f₂₀
  calc
    ∑ s₁ ∈ Finset.range (n₁ + 1),
        ∑ s₂ ∈ (Finset.range (n₂ + 1)).filter
            (fun s₂ ↦
              oneSidedTwoByTwoProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) ≤
                oneSidedTwoByTwoProb s₁₀ f₁₀ s₂₀ f₂₀),
          oneSidedTwoByTwoNormProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) ≤
      ∑ s₁ ∈ Finset.range (n₁ + 1),
        ∑ s₂ ∈ Finset.range (n₂ + 1),
          oneSidedTwoByTwoNormProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) := by
        refine Finset.sum_le_sum fun s₁ _ ↦ ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun s₂ _ _ ↦ oneSidedTwoByTwoNormProb_nonneg _ _ _ _
    _ = 1 := sum_oneSidedTwoByTwoNormProb_eq_one n₁ n₂

/-- Any $2 \times 2$ table `(s₁, n₁ - s₁; s₂, n₂ - s₂)` distinct from the minimal-probability
corner `(0, n₁; n₂, 0)` has strictly larger one-sided probability than `(0, n₁; n₂, 0)`
(`arXiv:2110.14315v1`, Section "Methods: Calculation of p-values"). -/
theorem oneSidedTwoByTwoProb_lt_of_ne {n₁ n₂ s₁ s₂ : ℕ}
    (hs₁ : s₁ ≤ n₁) (hs₂ : s₂ ≤ n₂) (hne : (s₁, s₂) ≠ (0, n₂)) :
    oneSidedTwoByTwoProb 0 n₁ n₂ 0 < oneSidedTwoByTwoProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) := by
  by_cases hs₁0 : s₁ = 0
  · subst hs₁0
    have hs₂_lt : s₂ < n₂ := by
      rcases lt_or_eq_of_le hs₂ with h | rfl
      · exact h
      · exact (hne rfl).elim
    have hn₂_pos : 1 ≤ n₂ := by omega
    have hstep :
        oneSidedTwoByTwoProb 0 n₁ n₂ 0 < oneSidedTwoByTwoProb 0 n₁ (n₂ - 1) 1 := by
      rw [oneSidedTwoByTwoProb_step_right 0 n₁ n₂ 0 hn₂_pos, zero_add]
      have hpos :
          0 < twoSidedTwoByMProb ![0, n₂] ![n₁, 1] / ((n₂ + 0 + 1 : ℕ) : ℝ) :=
        div_pos (twoSidedTwoByMProb_pos _ _) (by positivity)
      linarith
    have hs₂_le_sub : s₂ ≤ n₂ - 1 := by omega
    have hmono :
        oneSidedTwoByTwoProb 0 n₁ (n₂ - 1) 1 ≤
          oneSidedTwoByTwoProb 0 n₁ s₂ (n₂ - s₂) := by
      have h := oneSidedTwoByTwoProb_mono_grid (n₁ := n₁) (n₂ := n₂)
        (hs₁ := le_rfl) (hs₁' := Nat.zero_le n₁)
        (hs₂' := hs₂_le_sub) (hs₂ := Nat.sub_le n₂ 1)
      have hsub₁ : n₁ - 0 = n₁ := Nat.sub_zero n₁
      have hsub₂ : n₂ - (n₂ - 1) = 1 := by omega
      rwa [hsub₁, hsub₂] at h
    exact hstep.trans_le hmono
  · have hs₁_pos : 1 ≤ s₁ := Nat.one_le_iff_ne_zero.mpr hs₁0
    have hn₁_pos : 1 ≤ n₁ := hs₁_pos.trans hs₁
    have hstep :
        oneSidedTwoByTwoProb 0 n₁ n₂ 0 < oneSidedTwoByTwoProb 1 (n₁ - 1) n₂ 0 := by
      rw [oneSidedTwoByTwoProb_step_left 0 n₁ n₂ 0 hn₁_pos, zero_add]
      have hpos :
          0 < twoSidedTwoByMProb ![1, n₂] ![n₁, 0] / ((0 + n₁ + 1 : ℕ) : ℝ) :=
        div_pos (twoSidedTwoByMProb_pos _ _) (by positivity)
      linarith
    have hmono :
        oneSidedTwoByTwoProb 1 (n₁ - 1) n₂ 0 ≤
          oneSidedTwoByTwoProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) := by
      have h := oneSidedTwoByTwoProb_mono_grid (n₁ := n₁) (n₂ := n₂)
        (hs₁ := hs₁_pos) (hs₁' := hs₁) (hs₂' := hs₂) (hs₂ := le_rfl)
      have hsub₂ : n₂ - n₂ = 0 := Nat.sub_self n₂
      rwa [hsub₂] at h
    exact hstep.trans_le hmono

/-- At the extreme corner `(0, n₁; n₂, 0)`, the one-sided $2 \times 2$ exact p-value equals the
normalized probability of that single corner table (`arXiv:2110.14315v1`, Section "Methods:
Calculation of p-values"). -/
theorem oneSidedTwoByTwoPValue_zero_right (n₁ n₂ : ℕ) :
    oneSidedTwoByTwoPValue 0 n₁ n₂ 0 = oneSidedTwoByTwoNormProb 0 n₁ n₂ 0 := by
  rw [oneSidedTwoByTwoPValue_def]
  dsimp only
  have hn₁ : 0 + n₁ = n₁ := Nat.zero_add n₁
  have hn₂ : n₂ + 0 = n₂ := Nat.add_zero n₂
  rw [hn₁, hn₂]
  have hinner :
      ∀ s₁ ∈ Finset.range (n₁ + 1),
        (∑ s₂ ∈ (Finset.range (n₂ + 1)).filter
            (fun s₂ ↦
              oneSidedTwoByTwoProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) ≤
                oneSidedTwoByTwoProb 0 n₁ n₂ 0),
          oneSidedTwoByTwoNormProb s₁ (n₁ - s₁) s₂ (n₂ - s₂)) =
        if s₁ = 0 then oneSidedTwoByTwoNormProb 0 n₁ n₂ 0 else 0 := by
    intro s₁ hs₁
    have hs₁_le : s₁ ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
    split_ifs with hs₁0
    · subst hs₁0
      have hfilt :
          (Finset.range (n₂ + 1)).filter
            (fun s₂ ↦
              oneSidedTwoByTwoProb 0 (n₁ - 0) s₂ (n₂ - s₂) ≤
                oneSidedTwoByTwoProb 0 n₁ n₂ 0) = {n₂} := by
        ext s₂
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Nat.lt_succ_iff,
          Nat.sub_zero]
        constructor
        · rintro ⟨hs₂_le, hprob⟩
          by_contra hne
          have hlt := oneSidedTwoByTwoProb_lt_of_ne (n₁ := n₁) (n₂ := n₂)
            (Nat.zero_le n₁) hs₂_le (fun h ↦ hne (Prod.mk.inj h).2)
          rw [Nat.sub_zero] at hlt
          linarith
        · rintro rfl
          rw [Nat.sub_self]
          exact ⟨le_rfl, le_rfl⟩
      rw [hfilt, Finset.sum_singleton, Nat.sub_zero, Nat.sub_self]
    · have hfilt :
          (Finset.range (n₂ + 1)).filter
            (fun s₂ ↦
              oneSidedTwoByTwoProb s₁ (n₁ - s₁) s₂ (n₂ - s₂) ≤
                oneSidedTwoByTwoProb 0 n₁ n₂ 0) = ∅ := by
        ext s₂
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and,
          Nat.lt_succ_iff]
        intro hs₂_le hprob
        have hne : (s₁, s₂) ≠ (0, n₂) := fun h ↦ hs₁0 (Prod.mk.inj h).1
        have hlt := oneSidedTwoByTwoProb_lt_of_ne hs₁_le hs₂_le hne
        linarith
      rw [hfilt, Finset.sum_empty]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  exact ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mpr (Nat.succ_pos n₁))).elim

/-! ### Monte Carlo simplex-spacing probability assignment -/

/-- The augmented sorted grid `0 = g_0 ≤ g_1 ≤ ⋯ ≤ g_d ≤ g_{d+1} = 1` formed by sorting
`r : Fin d → ℝ` via `Tuple.sort r` and adjoining endpoints `0` and `1`
(`arXiv:2110.14315v1`, Section "Methods: Monte Carlo simulations"). -/
@[expose]
noncomputable def sortedUniformGrid {d : ℕ} (r : Fin d → ℝ) : Fin (d + 2) → ℝ :=
  Fin.cons (α := fun _ ↦ ℝ) 0 (Fin.snoc (α := fun _ ↦ ℝ) (r ∘ Tuple.sort r) 1)

/-- Definitional expansion of `sortedUniformGrid`. -/
theorem sortedUniformGrid_def {d : ℕ} (r : Fin d → ℝ) :
    sortedUniformGrid r =
      Fin.cons (α := fun _ ↦ ℝ) 0 (Fin.snoc (α := fun _ ↦ ℝ) (r ∘ Tuple.sort r) 1) :=
  rfl

/-- The initial breakpoint of `sortedUniformGrid r` is `0`. -/
@[simp]
theorem sortedUniformGrid_zero {d : ℕ} (r : Fin d → ℝ) :
    sortedUniformGrid r 0 = 0 :=
  rfl

/-- The terminal breakpoint of `sortedUniformGrid r` is `1`. -/
@[simp]
theorem sortedUniformGrid_last {d : ℕ} (r : Fin d → ℝ) :
    sortedUniformGrid r (Fin.last (d + 1)) = 1 := by
  change Fin.cons (α := fun _ ↦ ℝ) 0
    (Fin.snoc (α := fun _ ↦ ℝ) (r ∘ Tuple.sort r) 1) (Fin.last d).succ = 1
  simp

/-- Interior breakpoints of `sortedUniformGrid r` equal the sorted order statistics of `r`. -/
@[simp]
theorem sortedUniformGrid_succ_castSucc {d : ℕ} (r : Fin d → ℝ) (i : Fin d) :
    sortedUniformGrid r i.castSucc.succ = r (Tuple.sort r i) := by
  simp [sortedUniformGrid]

/-- For draws `r : Fin d → ℝ` in `[0, 1]`, the augmented grid `sortedUniformGrid r` is
monotone. -/
theorem monotone_sortedUniformGrid {d : ℕ} {r : Fin d → ℝ}
    (hr : ∀ i : Fin d, r i ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (sortedUniformGrid r) := by
  intro a b hab
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨ja, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨jb, rfl⟩
    · exact le_rfl
    · rcases Fin.eq_castSucc_or_eq_last jb with ⟨ib, rfl⟩ | rfl
      · simpa using (hr (Tuple.sort r ib)).1
      · simp
  · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨jb, rfl⟩
    · exact (Fin.succ_ne_zero ja (Fin.le_zero_iff.mp hab)).elim
    · have hjab : ja ≤ jb := Fin.succ_le_succ_iff.mp hab
      rcases Fin.eq_castSucc_or_eq_last jb with ⟨ib, rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last ja with ⟨ia, rfl⟩ | rfl
        · have hiab : ia ≤ ib := Fin.castSucc_le_castSucc_iff.mp hjab
          simpa using Tuple.monotone_sort r hiab
        · exact (Fin.not_le.mpr (Fin.castSucc_lt_last ib) hjab).elim
      · rcases Fin.eq_castSucc_or_eq_last ja with ⟨ia, rfl⟩ | rfl
        · simpa using (hr (Tuple.sort r ia)).2
        · exact le_rfl

/-- The $(d + 1)$-tuple of spacings `θ_i = g_{i+1} - g_i` between consecutive points of
`sortedUniformGrid r`, used as Monte Carlo simplex probabilities for $d + 1$ outcomes
(`arXiv:2110.14315v1`, Section "Methods: Monte Carlo simulations"). -/
@[expose]
noncomputable def sortedUniformSpacings {d : ℕ} (r : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  fun i : Fin (d + 1) ↦ sortedUniformGrid r i.succ - sortedUniformGrid r i.castSucc

/-- Definitional expansion of `sortedUniformSpacings`. -/
theorem sortedUniformSpacings_def {d : ℕ} (r : Fin d → ℝ) :
    sortedUniformSpacings r =
      fun i : Fin (d + 1) ↦ sortedUniformGrid r i.succ - sortedUniformGrid r i.castSucc :=
  rfl

/-- Simplification rule expanding `sortedUniformSpacings r i`. -/
@[simp]
theorem sortedUniformSpacings_apply {d : ℕ} (r : Fin d → ℝ) (i : Fin (d + 1)) :
    sortedUniformSpacings r i = sortedUniformGrid r i.succ - sortedUniformGrid r i.castSucc :=
  rfl

/-- For draws `r : Fin d → ℝ` in `[0, 1]`, every spacing `sortedUniformSpacings r i` is
nonnegative. -/
theorem sortedUniformSpacings_nonneg {d : ℕ} {r : Fin d → ℝ}
    (hr : ∀ i : Fin d, r i ∈ Set.Icc (0 : ℝ) 1) (i : Fin (d + 1)) :
    0 ≤ sortedUniformSpacings r i :=
  sub_nonneg.mpr (monotone_sortedUniformGrid hr (Fin.castSucc_le_succ i))

private lemma sum_fin_succ_sub_castSucc :
    ∀ (d : ℕ) (g : Fin (d + 2) → ℝ),
      ∑ i : Fin (d + 1), (g i.succ - g i.castSucc) = g (Fin.last (d + 1)) - g 0
  | 0, g => by
      rw [Fin.sum_univ_one]
      rfl
  | d + 1, g => by
      rw [Fin.sum_univ_succ]
      simp only [Fin.castSucc_succ]
      rw [sum_fin_succ_sub_castSucc d (fun k ↦ g k.succ)]
      change (g (1 : Fin (d + 3)) - g 0) + (g (Fin.last (d + 2)) - g 1) =
        g (Fin.last (d + 2)) - g 0
      ring

/-- The sorted uniform spacings sum to `1` (`arXiv:2110.14315v1`, Section "Methods: Monte Carlo
simulations"). -/
theorem sum_sortedUniformSpacings_eq_one {d : ℕ} (r : Fin d → ℝ) :
    ∑ i : Fin (d + 1), sortedUniformSpacings r i = 1 := by
  simp only [sortedUniformSpacings_apply]
  rw [sum_fin_succ_sub_castSucc, sortedUniformGrid_last, sortedUniformGrid_zero, sub_zero]

/-- The point of `Convexity.StdSimplex ℝ (Fin (d + 1))` determined by `sortedUniformSpacings r`
when `∀ i, r i ∈ Set.Icc (0 : ℝ) 1` (`arXiv:2110.14315v1`, Section "Methods: Monte Carlo
simulations"). -/
noncomputable def sortedUniformSimplex {d : ℕ} (r : Fin d → ℝ)
    (hr : ∀ i : Fin d, r i ∈ Set.Icc (0 : ℝ) 1) :
    Convexity.StdSimplex ℝ (Fin (d + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (sortedUniformSpacings r)
  nonneg i := by
    simpa using sortedUniformSpacings_nonneg hr i
  total := by
    simpa [Finsupp.sum_fintype] using sum_sortedUniformSpacings_eq_one r

/-- Simplification rule for the coordinates of `sortedUniformSimplex`. -/
@[simp]
theorem sortedUniformSimplex_weights_apply {d : ℕ} (r : Fin d → ℝ)
    (hr : ∀ i : Fin d, r i ∈ Set.Icc (0 : ℝ) 1) (i : Fin (d + 1)) :
    (sortedUniformSimplex r hr).weights i = sortedUniformSpacings r i := by
  simp [sortedUniformSimplex]

/-- For draws `r : Fin d → ℝ` in `[0, 1]`, `sortedUniformSpacings r` lies in the standard
$d$-simplex (`arXiv:2110.14315v1`, Section "Methods: Monte Carlo simulations"). -/
theorem sortedUniformSpacings_mem_stdSimplex {d : ℕ} {r : Fin d → ℝ}
    (hr : ∀ i : Fin d, r i ∈ Set.Icc (0 : ℝ) 1) :
    sortedUniformSpacings r ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin (d + 1)) ↦
        (t.weights : Fin (d + 1) → ℝ)) := by
  refine ⟨sortedUniformSimplex r hr, ?_⟩
  ext i
  simp

end Papers.arxiv_2110_14315
