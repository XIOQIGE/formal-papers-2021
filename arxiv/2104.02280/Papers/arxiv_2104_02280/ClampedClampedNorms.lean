module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakytzhan Kurmanbek, Yogi Erlangga, Yerlan
   Amanbek, "Inverse properties of a class of pentadiagonal matrices related to higher order
   difference operators", arXiv:2104.02280 (v1), https://arxiv.org/abs/2104.02280. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02280.FixedPointEngine
public import Papers.arxiv_2104_02280.ClampedClampedInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clamped-Clamped Inverse Matrix Norm Bounds, Sharp Repairs, and Fixed-Point Convergence

Formalizes the second half of Section `` of
`preprint_fixed_point_iteration_pentadiagonal_matrices.tex`
(`arXiv:2104.02280v1`) under standard Lean axioms: exact row sums and induced operator $p$-norms
($p \in \{1, 2, \infty\}$) of $T^{-1} = (\mathrm{poissonTridiag}\, n)^{-1}$; exact row sums of
$A^{-1}$ via the cubic power-sum decomposition, derivative identity and root classification of the
continuous row-sum polynomial, and Theorem `\ref{theo33}` (odd/even exact norms and even-$n$
relative error); Theorem 3.2 (`(n + 1)^4 / 32`), Case-1 counterexamples at $n = 5, 18$ and sharp
repairs $\sum_j |\widetilde{m}_{ij}| < 5 / 3$, $\|M\|_p < 8 / 3$ ($\lim \|M_n\|_1 = 8 / 3$), and
Woodbury bound `(n + 1)^4 / 24`; and the post-`` rate factor, Case-1 counterexamples
at $n = 5$ and $(n, K) = (5, 100)$, sharp repairs, fixed-point convergence (``), and
non-degenerate witnesses at $n = 5, 6$.
-/

public section

namespace Papers.arxiv_2104_02280

open scoped ENNReal NNReal Matrix

/-! ### 1. Exact row sums and induced operator $p$-norms of `(Matrix.poissonTridiag n)⁻¹` -/

private lemma nodeProd_eq_sub {n : ℕ} (i : Fin n) :
    ((i.1 + 1 : ℕ) : ℝ) * ((n - i.1 : ℕ) : ℝ) =
      ((i.1 + 1 : ℕ) : ℝ) * ((n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ)) := by
  rw [Nat.cast_sub i.isLt.le]; push_cast; ring

private lemma four_mul_nodeProd_eq_sq_sub {n : ℕ} (i : Fin n) :
    4 * (((i.1 + 1 : ℕ) : ℝ) * ((n - i.1 : ℕ) : ℝ)) =
      ((n : ℝ) + 1) ^ 2 - (2 * ((i.1 + 1 : ℕ) : ℝ) - ((n : ℝ) + 1)) ^ 2 := by
  rw [nodeProd_eq_sub]; ring

private lemma nodeProd_le_quarter_sq {n : ℕ} (i : Fin n) :
    ((i.1 + 1 : ℕ) : ℝ) * ((n - i.1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 / 4 := by
  linarith [four_mul_nodeProd_eq_sq_sub i, sq_nonneg (2 * ((i.1 + 1 : ℕ) : ℝ) - ((n : ℝ) + 1))]

private lemma nodeProd_le_even {n : ℕ} (hn : Even n) (i : Fin n) :
    ((i.1 + 1 : ℕ) : ℝ) * ((n - i.1 : ℕ) : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 2) / 4 := by
  obtain ⟨k, rfl⟩ := hn
  let z : ℤ := (i.1 : ℤ) - (k : ℤ)
  have hz : (1 : ℝ) ≤ ((2 * z + 1 : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast (show (1 : ℤ) ≤ (2 * z + 1) ^ 2 by rcases le_or_gt 0 z with h | h <;> nlinarith)
  rw [show ((2 * z + 1 : ℤ) : ℝ) = 2 * ((i.1 + 1 : ℕ) : ℝ) - (((k + k : ℕ) : ℝ) + 1) by
    dsimp [z]; push_cast; ring] at hz
  linarith [four_mul_nodeProd_eq_sq_sub i]

/-- Exact row sum $\sum_{j} (T^{-1})_{ij} = (i + 1)(n - i) / 2$ of `(Matrix.poissonTridiag n)⁻¹`. -/
theorem sum_poissonTridiag_inv_row (n : ℕ) (i : Fin n) :
    (∑ j : Fin n, (Matrix.poissonTridiag n)⁻¹ i j) =
      (((i.1 + 1 : ℕ) : ℝ) * ((n - i.1 : ℕ) : ℝ)) / 2 := by
  rw [Matrix.inv_poissonTridiag_eq_green, Matrix.sum_poissonTridiagGreen_row]; push_cast; rfl
/-- Exact absolute row sum $\sum_{j} |(T^{-1})_{ij}| = (i + 1)(n - i) / 2$. -/
theorem sum_abs_poissonTridiag_inv_row (n : ℕ) (i : Fin n) :
    (∑ j : Fin n, |(Matrix.poissonTridiag n)⁻¹ i j|) =
      (((i.1 + 1 : ℕ) : ℝ) * ((n - i.1 : ℕ) : ℝ)) / 2 := by
  simp_rw [fun j ↦ abs_of_pos (Matrix.inv_poissonTridiag_pos n i j)]
  exact sum_poissonTridiag_inv_row n i

/-- Induced $\ell^\infty$ bound $\|T^{-1}\|_\infty \le (n + 1)^2 / 8$. -/
theorem lpOpNorm_top_poissonTridiag_inv_le (n : ℕ) :
    Matrix.lpOpNorm ⊤ (Matrix.poissonTridiag n)⁻¹ ≤ ((n : ℝ) + 1) ^ 2 / 8 :=
  (lpOpNorm_top_le_iff (Matrix.poissonTridiag n)⁻¹ (by positivity)).mpr fun i ↦ by
    rw [sum_abs_poissonTridiag_inv_row]; linarith [nodeProd_le_quarter_sq i]
/-- Induced $\ell^1$ bound $\|T^{-1}\|_1 \le (n + 1)^2 / 8$. -/
theorem lpOpNorm_one_poissonTridiag_inv_le (n : ℕ) :
    Matrix.lpOpNorm 1 (Matrix.poissonTridiag n)⁻¹ ≤ ((n : ℝ) + 1) ^ 2 / 8 :=
  (lpOpNorm_one_eq_top_of_isSymm (isSymm_poissonTridiag_inv n)).trans_le
    (lpOpNorm_top_poissonTridiag_inv_le n)
/-- Induced $\ell^2$ bound $\|T^{-1}\|_2 \le (n + 1)^2 / 8$. -/
theorem lpOpNorm_two_poissonTridiag_inv_le (n : ℕ) :
    Matrix.lpOpNorm 2 (Matrix.poissonTridiag n)⁻¹ ≤ ((n : ℝ) + 1) ^ 2 / 8 :=
  lpOpNorm_le_of_one_le_of_top_le (by simp) _
    (lpOpNorm_one_poissonTridiag_inv_le n) (lpOpNorm_top_poissonTridiag_inv_le n)
/-- Unified operator-norm bound $\|T^{-1}\|_p \le (n + 1)^2 / 8$ for $p \in \{1, 2, \infty\}$. -/
theorem lpOpNorm_poissonTridiag_inv_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) (n : ℕ) :
    Matrix.lpOpNorm p (Matrix.poissonTridiag n)⁻¹ ≤ ((n : ℝ) + 1) ^ 2 / 8 :=
  lpOpNorm_le_of_one_le_of_top_le hp _
    (lpOpNorm_one_poissonTridiag_inv_le n) (lpOpNorm_top_poissonTridiag_inv_le n)
/-- For odd $n$, $\|T^{-1}\|_\infty = (n + 1)^2 / 8$ is attained at row $\lfloor n / 2 \rfloor$. -/
theorem lpOpNorm_top_poissonTridiag_inv_eq_of_odd {n : ℕ} (hn : Odd n) :
    Matrix.lpOpNorm ⊤ (Matrix.poissonTridiag n)⁻¹ = ((n : ℝ) + 1) ^ 2 / 8 := by
  obtain ⟨k, rfl⟩ := hn
  refine lpOpNorm_top_eq_of_rowSum_le (Matrix.poissonTridiag (2 * k + 1))⁻¹ ⟨k, by omega⟩ ?_
    fun i ↦ by rw [sum_abs_poissonTridiag_inv_row]; linarith [nodeProd_le_quarter_sq i]
  rw [sum_abs_poissonTridiag_inv_row, show 2 * k + 1 - k = k + 1 by omega]; push_cast; ring
/-- For odd $n$, $\|T^{-1}\|_1 = (n + 1)^2 / 8$. -/
theorem lpOpNorm_one_poissonTridiag_inv_eq_of_odd {n : ℕ} (hn : Odd n) :
    Matrix.lpOpNorm 1 (Matrix.poissonTridiag n)⁻¹ = ((n : ℝ) + 1) ^ 2 / 8 :=
  (lpOpNorm_one_eq_top_of_isSymm (isSymm_poissonTridiag_inv n)).trans
    (lpOpNorm_top_poissonTridiag_inv_eq_of_odd hn)
/-- Unified odd-$n$ identity $\|T^{-1}\|_p = (n + 1)^2 / 8$ for $p \in \{1, \infty\}$. -/
theorem lpOpNorm_poissonTridiag_inv_eq_of_odd {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, ⊤} : Set ℝ≥0∞)) {n : ℕ} (hn : Odd n) :
    Matrix.lpOpNorm p (Matrix.poissonTridiag n)⁻¹ = ((n : ℝ) + 1) ^ 2 / 8 := by
  rcases hp with rfl | rfl
  · exact lpOpNorm_one_poissonTridiag_inv_eq_of_odd hn
  · exact lpOpNorm_top_poissonTridiag_inv_eq_of_odd hn
/-- For positive even $n$, $\|T^{-1}\|_\infty = n(n + 2) / 8$. -/
theorem lpOpNorm_top_poissonTridiag_inv_eq_of_even {n : ℕ} (hn_pos : 1 ≤ n) (hn : Even n) :
    Matrix.lpOpNorm ⊤ (Matrix.poissonTridiag n)⁻¹ = (n : ℝ) * ((n : ℝ) + 2) / 8 := by
  obtain ⟨k, hk⟩ := hn
  refine lpOpNorm_top_eq_of_rowSum_le (Matrix.poissonTridiag n)⁻¹ ⟨k - 1, by omega⟩ ?_
    fun i ↦ by rw [sum_abs_poissonTridiag_inv_row]; linarith [nodeProd_le_even ⟨k, hk⟩ i]
  rw [sum_abs_poissonTridiag_inv_row, show k - 1 + 1 = k by omega,
    show n - (k - 1) = k + 1 by omega, hk]; push_cast; ring
/-- For positive even $n$, $\|T^{-1}\|_1 = n(n + 2) / 8$. -/
theorem lpOpNorm_one_poissonTridiag_inv_eq_of_even {n : ℕ} (hn_pos : 1 ≤ n) (hn : Even n) :
    Matrix.lpOpNorm 1 (Matrix.poissonTridiag n)⁻¹ = (n : ℝ) * ((n : ℝ) + 2) / 8 :=
  (lpOpNorm_one_eq_top_of_isSymm (isSymm_poissonTridiag_inv n)).trans
    (lpOpNorm_top_poissonTridiag_inv_eq_of_even hn_pos hn)
/-- Unified positive even-$n$ formula $\|T^{-1}\|_p = n(n + 2) / 8$ for $p \in \{1, \infty\}$. -/
theorem lpOpNorm_poissonTridiag_inv_eq_of_even {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, ⊤} : Set ℝ≥0∞)) {n : ℕ} (hn_pos : 1 ≤ n) (hn : Even n) :
    Matrix.lpOpNorm p (Matrix.poissonTridiag n)⁻¹ = (n : ℝ) * ((n : ℝ) + 2) / 8 := by
  rcases hp with rfl | rfl
  · exact lpOpNorm_one_poissonTridiag_inv_eq_of_even hn_pos hn
  · exact lpOpNorm_top_poissonTridiag_inv_eq_of_even hn_pos hn

/-! ### 2. Cubic power-sum decomposition, derivative identity, and sharp norms of $A^{-1}$ -/

private lemma sum_cubic_range (r : ℕ) (d c1 c2 c3 : ℝ) :
    (∑ k ∈ Finset.range r,
        d * (c1 * ((k : ℝ) + 1) + c2 * ((k : ℝ) + 1) ^ 2 + c3 * ((k : ℝ) + 1) ^ 3)) =
      d * (c1 * (((r : ℝ) ^ 2 + (r : ℝ)) / 2) +
        c2 * ((2 * (r : ℝ) ^ 3 + 3 * (r : ℝ) ^ 2 + (r : ℝ)) / 6) +
        c3 * (((r : ℝ) ^ 4 + 2 * (r : ℝ) ^ 3 + (r : ℝ) ^ 2) / 4)) := by
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_range_one_based_pow_one, sum_range_one_based_pow_two,
    sum_range_one_based_pow_three]; ring

/-- Exact lower partial row sum $\sum_{j \le i} (A^{-1})_{i, j}$ via the cubic power-sum
decomposition in $1$-based row index $I = i + 1$. -/
theorem sum_clampedClampedMat_inv_lower (n : ℕ) (i : Fin n) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), (clampedClampedMat n)⁻¹ i j) =
      let N : ℝ := (n : ℝ); let I : ℝ := ((i.1 + 1 : ℕ) : ℝ)
      let δHat : ℝ := 6 * (N + 1) * (N ^ 2 + 2 * N + 3)
      let C1 : ℝ := N ^ 3 + 3 * N ^ 2 - 3 * I ^ 2 * N + 5 * N + 2 * I ^ 3 - 3 * I ^ 2 - 2 * I + 3
      let C2 : ℝ := 3 * I * N ^ 3 - 6 * I ^ 2 * N ^ 2 + 9 * I * N ^ 2 + 3 * I ^ 3 * N -
        12 * I ^ 2 * N + 12 * I * N + 3 * I ^ 3 - 9 * I ^ 2 + 6 * I
      let C3 : ℝ := -N ^ 3 - 3 * N ^ 2 + 3 * I ^ 2 * N - 5 * N - 2 * I ^ 3 + 3 * I ^ 2 + 2 * I - 3
      δHat⁻¹ * (C1 * ((I ^ 2 + I) / 2) + C2 * ((2 * I ^ 3 + 3 * I ^ 2 + I) / 6) +
        C3 * ((I ^ 4 + 2 * I ^ 3 + I ^ 2) / 4)) := by
  dsimp only; rw [← sum_cubic_range (i.1 + 1)]
  have hδ : 6 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) ≠ 0 := by positivity
  refine Finset.sum_bij (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_filter.mp hj).2)))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr
        (by dsimp; have := Finset.mem_range.mp hk; omega)⟩, rfl⟩) fun j hj ↦ ?_
  rw [clampedClampedMat_inv_eq, clampedClampedInvMat_apply_ge n (Finset.mem_filter.mp hj).2,
    clampedClampedBeta_def, clampedClampedEps_def, clampedClampedAlpha_def]
  push_cast; field_simp; ring

/-- Exact upper partial row sum $\sum_{j > i} (A^{-1})_{i, j}$ via centrosymmetry and the cubic
power-sum decomposition in $1$-based row index $I = i + 1$ with $m = n - I$. -/
theorem sum_clampedClampedMat_inv_upper (n : ℕ) (i : Fin n) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (clampedClampedMat n)⁻¹ i j) =
      let N : ℝ := (n : ℝ); let I : ℝ := ((i.1 + 1 : ℕ) : ℝ); let m : ℝ := N - I
      let δHat : ℝ := 6 * (N + 1) * (N ^ 2 + 2 * N + 3)
      let C1 : ℝ := 3 * I ^ 2 * N - 2 * I ^ 3 + 3 * I ^ 2 + 2 * I
      let C2 : ℝ := 3 * I ^ 2 * N ^ 2 - 3 * I ^ 3 * N + 6 * I ^ 2 * N + 3 * I * N -
        3 * I ^ 3 + 3 * I
      let C3 : ℝ := -3 * I ^ 2 * N + 2 * I ^ 3 - 3 * I ^ 2 - 2 * I
      δHat⁻¹ * (C1 * ((m ^ 2 + m) / 2) + C2 * ((2 * m ^ 3 + 3 * m ^ 2 + m) / 6) +
        C3 * ((m ^ 4 + 2 * m ^ 3 + m ^ 2) / 4)) := by
  dsimp only; have hi := i.isLt
  rw [← Nat.cast_sub (Nat.succ_le_of_lt hi), ← sum_cubic_range (n - (i.1 + 1))]
  have hδ : 6 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) ≠ 0 := by positivity
  refine Finset.sum_bij (fun j _ ↦ j.rev.1)
    (fun j hj ↦ Finset.mem_range.mpr (by
      have := Fin.lt_def.mp (Finset.mem_filter.mp hj).2; have := j.isLt; rw [Fin.val_rev]; omega))
    (fun _ _ _ _ h ↦ Fin.rev_inj.mp (Fin.ext h))
    (fun k hk ↦ ⟨(⟨k, by have := Finset.mem_range.mp hk; omega⟩ : Fin n).rev,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by
        have := Finset.mem_range.mp hk; simp only [Fin.val_rev]; omega)⟩,
      by simp [Fin.rev_rev]⟩) fun j hj ↦ ?_
  have hij : i.1 < j.1 := Fin.lt_def.mp (Finset.mem_filter.mp hj).2; have hjlt := j.isLt
  have hrev_le : j.rev ≤ i.rev := Fin.le_def.mpr (by simp only [Fin.val_rev]; omega)
  have hirev : ((i.rev.1 + 1 : ℕ) : ℝ) = (n : ℝ) + 1 - ((i.1 + 1 : ℕ) : ℝ) := by
    rw [show i.rev.1 + 1 = n - i.1 by rw [Fin.val_rev]; omega, Nat.cast_sub hi.le]; push_cast; ring
  rw [← clampedClampedMat_inv_rev n i j, clampedClampedMat_inv_eq,
    clampedClampedInvMat_apply_ge n hrev_le, clampedClampedBeta_def, clampedClampedEps_def,
    clampedClampedAlpha_def, hirev]; push_cast; field_simp; ring

/-- Exact row sum $\sum_j (A^{-1})_{ij} = t(t + 2) / 24$ with $t = (i + 1)(n - i)$, obtained by
summing the lower and upper cubic power-sum decompositions. -/
theorem sum_clampedClampedMat_inv_row (n : ℕ) (i : Fin n) :
    (∑ j : Fin n, (clampedClampedMat n)⁻¹ i j) =
      let t : ℝ := ((i.1 + 1 : ℕ) : ℝ) * ((n - i.1 : ℕ) : ℝ)
      t * (t + 2) / 24 := by
  have hsplit : (∑ j : Fin n, (clampedClampedMat n)⁻¹ i j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), (clampedClampedMat n)⁻¹ i j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (clampedClampedMat n)⁻¹ i j) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j ≤ i)]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  rw [hsplit, sum_clampedClampedMat_inv_lower, sum_clampedClampedMat_inv_upper]; dsimp only
  rw [nodeProd_eq_sub]
  have hden : 6 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) ≠ 0 := by positivity
  field_simp; ring
/-- Exact absolute row sum $\sum_j |(A^{-1})_{ij}| = t(t + 2) / 24$ with $t = (i + 1)(n - i)$. -/
theorem sum_abs_clampedClampedMat_inv_row (n : ℕ) (i : Fin n) :
    (∑ j : Fin n, |(clampedClampedMat n)⁻¹ i j|) =
      let t : ℝ := ((i.1 + 1 : ℕ) : ℝ) * ((n - i.1 : ℕ) : ℝ)
      t * (t + 2) / 24 := by
  simp_rw [fun j ↦ abs_of_pos (clampedClampedMat_inv_pos n i j)]
  exact sum_clampedClampedMat_inv_row n i

/-- Continuous row-sum polynomial $R_n(x) = t(t + 2) / 24$ with $t = x(n + 1 - x)$. -/
noncomputable def clampedClampedRowSumPoly (n : ℕ) (x : ℝ) : ℝ :=
  let t : ℝ := x * ((n : ℝ) + 1 - x); t * (t + 2) / 24
/-- Definitional unfolding of `clampedClampedRowSumPoly`. -/
theorem clampedClampedRowSumPoly_def (n : ℕ) (x : ℝ) :
    clampedClampedRowSumPoly n x =
      (x * ((n : ℝ) + 1 - x)) * (x * ((n : ℝ) + 1 - x) + 2) / 24 := by rfl

/-- Exact cubic derivative identity for `clampedClampedRowSumPoly n`, matching the scaled cubic
polynomial $\widehat{\delta}^{-1}(C'_0 + C'_1 x + C'_2 x^2 + C'_3 x^3)$. -/
theorem hasDerivAt_clampedClampedRowSumPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (clampedClampedRowSumPoly n)
      (let N : ℝ := (n : ℝ); let δHat : ℝ := 6 * (N + 1) * (N ^ 2 + 2 * N + 3)
       let C'0 : ℝ := 1 / 2 * N ^ 4 + 2 * N ^ 3 + 4 * N ^ 2 + 4 * N + 3 / 2
       let C'1 : ℝ := 1 / 2 * N ^ 5 + 5 / 2 * N ^ 4 + 5 * N ^ 3 + 5 * N ^ 2 + 1 / 2 * N - 3 / 2
       let C'2 : ℝ := -3 / 2 * N ^ 4 - 6 * N ^ 3 - 12 * N ^ 2 - 12 * N - 9 / 2
       let C'3 : ℝ := N ^ 3 + 3 * N ^ 2 + 5 * N + 3
       δHat⁻¹ * (C'0 + C'1 * x + C'2 * x ^ 2 + C'3 * x ^ 3)) x := by
  let t : ℝ → ℝ := fun y ↦ y * ((n : ℝ) + 1 - y)
  have ht : HasDerivAt t (((n : ℝ) + 1) - 2 * x) x :=
    ((hasDerivAt_id x).mul ((hasDerivAt_const x ((n : ℝ) + 1)).sub (hasDerivAt_id x))).congr_deriv
      (by simp; ring)
  refine ((ht.mul (ht.add_const 2)).div_const 24).congr_deriv ?_; dsimp only [t]
  have hden : 6 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) ≠ 0 := by positivity
  field_simp; ring

/-- Complete root classification for `deriv (clampedClampedRowSumPoly n)`: the three critical points
are $x = (n + 1) / 2$ and two out-of-domain roots $r_- < 0$ and $r_+ > n + 1$, so $x = (n + 1) / 2$
is the unique critical point in $[0, n + 1]$ and maximizes `clampedClampedRowSumPoly n` there. -/
theorem clampedClampedRowSumPoly_criticalPoints (n : ℕ) :
    let N : ℝ := (n : ℝ)
    let rNeg : ℝ := -(Real.sqrt (N ^ 2 + 2 * N + 5) - (N + 1)) / 2
    let rPos : ℝ := (Real.sqrt (N ^ 2 + 2 * N + 5) + (N + 1)) / 2
    rNeg < 0 ∧ N + 1 < rPos ∧
    (∀ x : ℝ, deriv (clampedClampedRowSumPoly n) x = 0 ↔
      x = (N + 1) / 2 ∨ x = rNeg ∨ x = rPos) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) (N + 1),
      deriv (clampedClampedRowSumPoly n) x = 0 ↔ x = (N + 1) / 2) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) (N + 1),
      clampedClampedRowSumPoly n x ≤ clampedClampedRowSumPoly n ((N + 1) / 2)) := by
  dsimp only
  set N : ℝ := (n : ℝ); set s : ℝ := Real.sqrt (N ^ 2 + 2 * N + 5)
  set rNeg : ℝ := -(s - (N + 1)) / 2; set rPos : ℝ := (s + (N + 1)) / 2
  have hs_sq : s ^ 2 = N ^ 2 + 2 * N + 5 := Real.sq_sqrt (by dsimp [N]; positivity)
  have hs_gt : N + 1 < s := by
    have : (N + 1) ^ 2 < s ^ 2 := by rw [hs_sq]; linarith
    nlinarith [Real.sqrt_nonneg (N ^ 2 + 2 * N + 5)]
  have hrNeg : rNeg < 0 := by dsimp [rNeg]; linarith
  have hrPos : N + 1 < rPos := by dsimp [rPos]; linarith
  have hroots : ∀ x : ℝ, deriv (clampedClampedRowSumPoly n) x = 0 ↔
      x = (N + 1) / 2 ∨ x = rNeg ∨ x = rPos := fun x ↦ by
    have hfac : deriv (clampedClampedRowSumPoly n) x =
        (2 * x - (N + 1)) * (x - rNeg) * (x - rPos) / 12 := by
      rw [(hasDerivAt_clampedClampedRowSumPoly n x).deriv]
      have hden : 6 * (N + 1) * (N ^ 2 + 2 * N + 3) ≠ 0 := by dsimp [N]; positivity
      have hq : (x - rNeg) * (x - rPos) = x ^ 2 - (N + 1) * x - 1 := by
        rw [show (x - rNeg) * (x - rPos) = (x - (N + 1) / 2) ^ 2 - s ^ 2 / 4 by
          dsimp [rNeg, rPos]; ring, hs_sq]; ring
      rw [mul_assoc, hq]; field_simp; ring
    rw [hfac, div_eq_zero_iff]; simp only [OfNat.ofNat_ne_zero, or_false, mul_eq_zero, sub_eq_zero]
    constructor
    · rintro ((h | h) | h) <;>
        [exact Or.inl (by linarith); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
    · rintro (h | h | h) <;>
        [exact Or.inl (Or.inl (by linarith)); exact Or.inl (Or.inr h); exact Or.inr h]
  refine ⟨hrNeg, hrPos, hroots, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hroots]
    exact ⟨fun h ↦ h.elim id fun h' ↦ h'.elim (fun _ ↦ by linarith [hx.1, hrNeg])
      (fun _ ↦ by linarith [hx.2, hrPos]), Or.inl⟩
  · rw [clampedClampedRowSumPoly_def, clampedClampedRowSumPoly_def]
    have ht_nn : 0 ≤ x * (N + 1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have ht_le : x * (N + 1 - x) ≤ (N + 1) / 2 * (N + 1 - (N + 1) / 2) := by
      nlinarith [sq_nonneg (2 * x - (N + 1))]
    nlinarith

private lemma sum_abs_clampedClampedMat_inv_row_le_384 (n : ℕ) (i : Fin n) :
    (∑ j : Fin n, |(clampedClampedMat n)⁻¹ i j|) ≤
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 384 := by
  rw [sum_abs_clampedClampedMat_inv_row]; dsimp only
  nlinarith [show (0 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) * ((n - i.1 : ℕ) : ℝ) by positivity,
    nodeProd_le_quarter_sq i]

/-- Induced $\ell^\infty$ bound $\|A^{-1}\|_\infty \le (n + 1)^2 ((n + 1)^2 + 8) / 384$. -/
theorem lpOpNorm_top_clampedClampedMat_inv_le_384 (n : ℕ) :
    Matrix.lpOpNorm ⊤ (clampedClampedMat n)⁻¹ ≤
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 384 :=
  (lpOpNorm_top_le_iff (clampedClampedMat n)⁻¹ (by positivity)).mpr
    (sum_abs_clampedClampedMat_inv_row_le_384 n)
/-- Induced $\ell^1$ bound $\|A^{-1}\|_1 \le (n + 1)^2 ((n + 1)^2 + 8) / 384$. -/
theorem lpOpNorm_one_clampedClampedMat_inv_le_384 (n : ℕ) :
    Matrix.lpOpNorm 1 (clampedClampedMat n)⁻¹ ≤
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 384 :=
  (lpOpNorm_one_eq_top_of_isSymm (isSymm_clampedClampedMat_inv n)).trans_le
    (lpOpNorm_top_clampedClampedMat_inv_le_384 n)
/-- Induced $\ell^2$ bound $\|A^{-1}\|_2 \le (n + 1)^2 ((n + 1)^2 + 8) / 384$. -/
theorem lpOpNorm_two_clampedClampedMat_inv_le_384 (n : ℕ) :
    Matrix.lpOpNorm 2 (clampedClampedMat n)⁻¹ ≤
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 384 :=
  lpOpNorm_le_of_one_le_of_top_le (by simp) _
    (lpOpNorm_one_clampedClampedMat_inv_le_384 n) (lpOpNorm_top_clampedClampedMat_inv_le_384 n)
/-- Sharp bound $\|A^{-1}\|_p \le (n + 1)^2 ((n + 1)^2 + 8) / 384$ for $p \in \{1, 2, \infty\}$. -/
theorem lpOpNorm_clampedClampedMat_inv_le_384 {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) (n : ℕ) :
    Matrix.lpOpNorm p (clampedClampedMat n)⁻¹ ≤
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 384 :=
  lpOpNorm_le_of_one_le_of_top_le hp _
    (lpOpNorm_one_clampedClampedMat_inv_le_384 n) (lpOpNorm_top_clampedClampedMat_inv_le_384 n)
/-- For odd $n$, $\|A^{-1}\|_\infty = (n + 1)^2 ((n + 1)^2 + 8) / 384$ (attained centrally). -/
theorem lpOpNorm_top_clampedClampedMat_inv_eq_of_odd {n : ℕ} (hn : Odd n) :
    Matrix.lpOpNorm ⊤ (clampedClampedMat n)⁻¹ =
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 384 := by
  obtain ⟨k, rfl⟩ := hn
  refine lpOpNorm_top_eq_of_rowSum_le (clampedClampedMat (2 * k + 1))⁻¹ ⟨k, by omega⟩ ?_
    (sum_abs_clampedClampedMat_inv_row_le_384 (2 * k + 1))
  rw [sum_abs_clampedClampedMat_inv_row]; dsimp only
  rw [show 2 * k + 1 - k = k + 1 by omega]; push_cast; ring
/-- For odd $n$, $\|A^{-1}\|_1 = (n + 1)^2 ((n + 1)^2 + 8) / 384$. -/
theorem lpOpNorm_one_clampedClampedMat_inv_eq_of_odd {n : ℕ} (hn : Odd n) :
    Matrix.lpOpNorm 1 (clampedClampedMat n)⁻¹ =
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 384 :=
  (lpOpNorm_one_eq_top_of_isSymm (isSymm_clampedClampedMat_inv n)).trans
    (lpOpNorm_top_clampedClampedMat_inv_eq_of_odd hn)
/-- Odd-$n$ equality $\|A^{-1}\|_p = (n + 1)^2 ((n + 1)^2 + 8) / 384$ for $p \in \{1, \infty\}$. -/
theorem lpOpNorm_clampedClampedMat_inv_eq_of_odd {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, ⊤} : Set ℝ≥0∞)) {n : ℕ} (hn : Odd n) :
    Matrix.lpOpNorm p (clampedClampedMat n)⁻¹ =
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 384 := by
  rcases hp with rfl | rfl <;>
    [exact lpOpNorm_one_clampedClampedMat_inv_eq_of_odd hn;
     exact lpOpNorm_top_clampedClampedMat_inv_eq_of_odd hn]
/-- For positive even $n$, both central rows $n / 2 - 1$ and $n / 2$ achieve the maximum row sum
$n(n + 2)(n^2 + 2n + 8) / 384$ of $A^{-1}$. -/
theorem sum_abs_clampedClampedMat_inv_central_rows_of_even {n : ℕ} (hn_pos : 1 ≤ n) (hn : Even n) :
    (∑ j : Fin n, |(clampedClampedMat n)⁻¹ ⟨n / 2 - 1, by obtain ⟨k, hk⟩ := hn; omega⟩ j|) =
        (n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 8) / 384 ∧
      (∑ j : Fin n, |(clampedClampedMat n)⁻¹ ⟨n / 2, by obtain ⟨k, hk⟩ := hn; omega⟩ j|) =
        (n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 8) / 384 := by
  obtain ⟨k, rfl⟩ := hn
  constructor <;> (rw [sum_abs_clampedClampedMat_inv_row]; dsimp only)
  · rw [show (k + k) / 2 - 1 + 1 = k by omega, show (k + k) - ((k + k) / 2 - 1) = k + 1 by omega]
    push_cast; ring
  · rw [show (k + k) / 2 + 1 = k + 1 by omega, show (k + k) - (k + k) / 2 = k by omega]
    push_cast; ring
/-- For positive even $n$, $\|A^{-1}\|_\infty = n(n + 2)(n^2 + 2n + 8) / 384$. -/
theorem lpOpNorm_top_clampedClampedMat_inv_eq_of_even {n : ℕ} (hn_pos : 1 ≤ n) (hn : Even n) :
    Matrix.lpOpNorm ⊤ (clampedClampedMat n)⁻¹ =
      (n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 8) / 384 := by
  refine lpOpNorm_top_eq_of_rowSum_le (clampedClampedMat n)⁻¹
    ⟨n / 2 - 1, by obtain ⟨k, hk⟩ := hn; omega⟩
    (sum_abs_clampedClampedMat_inv_central_rows_of_even hn_pos hn).1 fun i ↦ ?_
  rw [sum_abs_clampedClampedMat_inv_row]; dsimp only
  have ht1 := nodeProd_le_even hn i
  have := mul_le_mul ht1 (show ((i.1 + 1 : ℕ) : ℝ) * ((n - i.1 : ℕ) : ℝ) + 2 ≤
    (n : ℝ) * ((n : ℝ) + 2) / 4 + 2 by linarith) (by positivity)
    (show 0 ≤ (n : ℝ) * ((n : ℝ) + 2) / 4 by positivity)
  linarith
/-- For positive even $n$, $\|A^{-1}\|_1 = n(n + 2)(n^2 + 2n + 8) / 384$. -/
theorem lpOpNorm_one_clampedClampedMat_inv_eq_of_even {n : ℕ} (hn_pos : 1 ≤ n) (hn : Even n) :
    Matrix.lpOpNorm 1 (clampedClampedMat n)⁻¹ =
      (n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 8) / 384 :=
  (lpOpNorm_one_eq_top_of_isSymm (isSymm_clampedClampedMat_inv n)).trans
    (lpOpNorm_top_clampedClampedMat_inv_eq_of_even hn_pos hn)
/-- Unified positive even-$n$ formula $\|A^{-1}\|_p = n(n + 2)(n^2 + 2n + 8) / 384$. -/
theorem lpOpNorm_clampedClampedMat_inv_eq_of_even {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, ⊤} : Set ℝ≥0∞)) {n : ℕ} (hn_pos : 1 ≤ n) (hn : Even n) :
    Matrix.lpOpNorm p (clampedClampedMat n)⁻¹ =
      (n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 8) / 384 := by
  rcases hp with rfl | rfl <;>
    [exact lpOpNorm_one_clampedClampedMat_inv_eq_of_even hn_pos hn;
     exact lpOpNorm_top_clampedClampedMat_inv_eq_of_even hn_pos hn]

/-- Exact relative error $|\|A^{-1}\|_p - \mathrm{UBound}| / \|A^{-1}\|_p$ for positive even $n$
and $p \in \{1, \infty\}$. -/
theorem clampedClampedMat_inv_even_relError_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, ⊤} : Set ℝ≥0∞)) {n : ℕ} (hn_pos : 1 ≤ n) (hn : Even n) :
    let ubound : ℝ := ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 384
    |Matrix.lpOpNorm p (clampedClampedMat n)⁻¹ - ubound| /
        Matrix.lpOpNorm p (clampedClampedMat n)⁻¹ =
      (2 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 9) /
        ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 8)) := by
  dsimp only; rw [lpOpNorm_clampedClampedMat_inv_eq_of_even hp hn_pos hn]
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hden_pos : 0 < (n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 8) := by positivity
  rw [show (n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 8) / 384 -
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 384 =
      -((2 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 9) / 384) by ring, abs_neg, abs_of_pos (by positivity)]
  field_simp [hden_pos.ne']

/-- For $p \in \{1, \infty\}$, the even-$n$ relative error tends to $0$ as $k \to \infty$. -/
theorem tendsto_clampedClampedMat_inv_even_relError {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, ⊤} : Set ℝ≥0∞)) :
    Filter.Tendsto (fun k : ℕ ↦
        let n : ℕ := 2 * (k + 1)
        let ubound : ℝ := ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 384
        |Matrix.lpOpNorm p (clampedClampedMat n)⁻¹ - ubound| /
          Matrix.lpOpNorm p (clampedClampedMat n)⁻¹)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (3 / ε)
  refine ⟨N, fun k hk ↦ ?_⟩; dsimp only
  rw [Real.dist_eq, sub_zero, clampedClampedMat_inv_even_relError_eq hp (by omega) ⟨k +
    1, by omega⟩]
  set n : ℝ := ((2 * (k + 1) : ℕ) : ℝ)
  have hn_ge : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast (show 2 ≤ 2 * (k + 1) by omega)
  have hden : 0 < n * (n + 2) * (n ^ 2 + 2 * n + 8) := by positivity
  rw [abs_of_pos (by positivity)]
  have hle : (2 * n ^ 2 + 4 * n + 9) / (n * (n + 2) * (n ^ 2 + 2 * n + 8)) ≤ 3 / n := by
    rw [div_le_div_iff₀ hden (by positivity)]
    have : 3 * (n * (n + 2) * (n ^ 2 + 2 * n + 8)) - (2 * n ^ 2 + 4 * n + 9) * n =
        n * (3 * n * n ^ 2 + 10 * n ^ 2 + 32 * n + 39) := by ring
    linarith [show 0 ≤ n * (3 * n * n ^ 2 + 10 * n ^ 2 + 32 * n + 39) by positivity]
  have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_eq : n = 2 * ((k : ℝ) + 1) := by dsimp [n]; push_cast; ring
  have hlt : 3 / n < ε := by rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at hN; nlinarith
  exact hle.trans_lt hlt

/-! ### 3. `(n + 1)^4 / 32` bound, counterexamples, and sharp bounds on `M̃` and `M` -/

/-- Unconditional bound $\|A^{-1}\|_p \le (n + 1)^4 / 32$ for $p \in \{1, 2, \infty\}$. -/
theorem lpOpNorm_clampedClampedMat_inv_le_32 {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) (n : ℕ) :
    Matrix.lpOpNorm p (clampedClampedMat n)⁻¹ ≤ ((n : ℝ) + 1) ^ 4 / 32 := by
  refine (lpOpNorm_clampedClampedMat_inv_le_384 hp n).trans ?_
  have : 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith
/-- Induced $\ell^1$ bound $\|A^{-1}\|_1 \le (n + 1)^4 / 32$. -/
theorem lpOpNorm_one_clampedClampedMat_inv_le_32 (n : ℕ) :
    Matrix.lpOpNorm 1 (clampedClampedMat n)⁻¹ ≤ ((n : ℝ) + 1) ^ 4 / 32 :=
  lpOpNorm_clampedClampedMat_inv_le_32 (by simp) n
/-- Induced $\ell^2$ bound $\|A^{-1}\|_2 \le (n + 1)^4 / 32$. -/
theorem lpOpNorm_two_clampedClampedMat_inv_le_32 (n : ℕ) :
    Matrix.lpOpNorm 2 (clampedClampedMat n)⁻¹ ≤ ((n : ℝ) + 1) ^ 4 / 32 :=
  lpOpNorm_clampedClampedMat_inv_le_32 (by simp) n
/-- Induced $\ell^\infty$ bound $\|A^{-1}\|_\infty \le (n + 1)^4 / 32$. -/
theorem lpOpNorm_top_clampedClampedMat_inv_le_32 (n : ℕ) :
    Matrix.lpOpNorm ⊤ (clampedClampedMat n)⁻¹ ≤ ((n : ℝ) + 1) ^ 4 / 32 :=
  lpOpNorm_clampedClampedMat_inv_le_32 (by simp) n

private lemma clampedClampedTildeM_row_zero_eq {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    clampedClampedTildeM n ⟨0, hn⟩ j =
      (-2 * (n : ℝ) * (2 * (n : ℝ) + 1) + 6 * ((n : ℝ) - 1) * ((j.1 : ℝ) + 1)) /
        (((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) := by
  rw [clampedClampedTildeM_apply, clampedClampedQ0_def, clampedClampedQ1_def, clampedClampedQ2_def]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) ≠ 0 := by positivity
  simp only [zero_add, Nat.cast_one, Nat.cast_add]; field_simp; ring

/-- Counterexample at $n = 5$: row $0$ of `clampedClampedTildeM 5` has absolute sum $35 / 38$,
strictly exceeding $(5^2 + 5) / (5^2 + 2 \cdot 5 + 3) = 30 / 38$. -/
theorem clampedClampedTildeM_rowSum_n5_counterexample :
    5 ≤ 5 ∧ (∑ j : Fin 5, |clampedClampedTildeM 5 0 j|) = 35 / 38 ∧
      ((5 : ℝ) ^ 2 + 5) / ((5 : ℝ) ^ 2 + 2 * 5 + 3) <
        ∑ j : Fin 5, |clampedClampedTildeM 5 0 j| := by
  have hsum : (∑ j : Fin 5, |clampedClampedTildeM 5 0 j|) = 35 / 38 := by
    change (∑ j : Fin 5, |clampedClampedTildeM 5 ⟨0, by decide⟩ j|) = 35 / 38
    simp_rw [clampedClampedTildeM_row_zero_eq (by decide : 1 ≤ 5)]; rw [Fin.sum_univ_five]; norm_num
  exact ⟨le_rfl, hsum, by rw [hsum]; norm_num⟩

/-- Negated-universal refutation of the Section 3 intermediate bound
$\sum_j |\widetilde{m}_{ij}| \le (n^2 + 5) / (n^2 + 2n + 3)$ for all $n \ge 5$ and $i$. -/
theorem not_forall_sum_abs_clampedClampedTildeM_le :
    ¬ ∀ (n : ℕ), 5 ≤ n → ∀ i : Fin n,
      (∑ j : Fin n, |clampedClampedTildeM n i j|) ≤
        ((n : ℝ) ^ 2 + 5) / ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) := by
  intro h
  have h5 := h 5 (by decide) 0
  linarith [clampedClampedTildeM_rowSum_n5_counterexample.2.2]

/-- Counterexample at $n = 18$: column $0$ of `clampedClampedM 18` has absolute sum
$4657 / 2299 > 2$, so $\|M\|_1 > 2$. -/
theorem clampedClampedM_opNorm_one_n18_counterexample :
    5 ≤ 18 ∧ (∑ i : Fin 18, |clampedClampedM 18 i 0|) = 4657 / 2299 ∧
      2 < Matrix.lpOpNorm 1 (clampedClampedM 18) := by
  have hcol : (∑ i : Fin 18, |clampedClampedM 18 i 0|) = 4657 / 2299 := by
    have hpt : ∀ i : Fin 18, clampedClampedM 18 i 0 =
        (if i.1 = 0 then (1 : ℝ) else 0) + (-1332 + 102 * ((i.1 : ℝ) + 1)) / 6897 := fun i ↦ by
      rw [← (isSymm_clampedClampedM 18).apply, clampedClampedM_apply_eq_ite_tildeM]
      have hite : (if (0 : Fin 18) = i then (1 : ℝ) else 0) = if i.1 = 0 then 1 else 0 := by
        by_cases hi : i.1 = 0
        · simp [hi, show (0 : Fin 18) = i from Fin.ext hi.symm]
        · simp [hi, show (0 : Fin 18) ≠ i from fun h ↦ hi (by simp [← h])]
      have ht : clampedClampedTildeM 18 0 i = (-1332 + 102 * ((i.1 : ℝ) + 1)) / 6897 := by
        change clampedClampedTildeM 18 ⟨0, by decide⟩ i = _
        rw [clampedClampedTildeM_row_zero_eq (by decide : 1 ≤ 18)]; norm_num
      rw [hite, ht]
    simp_rw [hpt]
    rw [Fin.sum_univ_eq_sum_range
      (fun m : ℕ ↦ |(if m = 0 then (1 : ℝ) else 0) + (-1332 + 102 * ((m : ℝ) + 1)) / 6897|) 18]
    norm_num [Finset.sum_range_succ]
  exact ⟨by decide, hcol, by linarith [colSum_le_lpOpNorm_one (clampedClampedM 18) 0]⟩

/-- Negated-universal refutation of the Section 3 intermediate bound $\|M_n\|_1 \le 2$ for
all $n \ge 5$. -/
theorem not_forall_lpOpNorm_one_clampedClampedM_le_two :
    ¬ ∀ n : ℕ, 5 ≤ n → Matrix.lpOpNorm 1 (clampedClampedM n) ≤ 2 := by
  intro h
  linarith [h 18 (by decide), clampedClampedM_opNorm_one_n18_counterexample.2.2]
/-- At $n = 18$, the induced $\ell^\infty$ norm of `clampedClampedM 18` also exceeds $2$. -/
theorem clampedClampedM_opNorm_top_n18_gt_two : 2 < Matrix.lpOpNorm ⊤ (clampedClampedM 18) := by
  rw [← lpOpNorm_one_eq_top_of_isSymm (isSymm_clampedClampedM 18)]
  exact clampedClampedM_opNorm_one_n18_counterexample.2.2

private lemma sum_tildeM_row_zero_num_eq (n r : ℕ) :
    (∑ m ∈ Finset.range r,
        (-2 * (n : ℝ) * (2 * (n : ℝ) + 1) + 6 * ((n : ℝ) - 1) * ((m : ℝ) + 1))) =
      -2 * (n : ℝ) * (2 * (n : ℝ) + 1) * (r : ℝ) +
        3 * ((n : ℝ) - 1) * (r : ℝ) * ((r : ℝ) + 1) := by
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, sum_range_one_based_pow_one]; ring

private lemma sum_abs_tildeM_row_zero_eq_div {n : ℕ} (hn : 1 ≤ n) :
    (∑ j : Fin n, |clampedClampedTildeM n ⟨0, hn⟩ j|) =
      (∑ m ∈ Finset.range n,
          |-2 * (n : ℝ) * (2 * (n : ℝ) + 1) + 6 * ((n : ℝ) - 1) * ((m : ℝ) + 1)|) /
        (((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)) := by
  have hD : 0 < ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) := by positivity
  simp_rw [clampedClampedTildeM_row_zero_eq hn, abs_div, abs_of_pos hD]
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range
    (fun m : ℕ ↦ |-2 * (n : ℝ) * (2 * (n : ℝ) + 1) + 6 * ((n : ℝ) - 1) * ((m : ℝ) + 1)|) n]

private lemma tildeM_rem_bounds (n : ℕ) :
    let r : ℝ := 2 * (n : ℝ) + 3 - 3 * (((2 * n + 3) / 3 : ℕ) : ℝ)
    0 ≤ r ∧ r ≤ 2 := by
  dsimp only
  have h1 : 3 * (((2 * n + 3) / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) + 3 := by
    exact_mod_cast (show 3 * ((2 * n + 3) / 3) ≤ 2 * n + 3 by omega)
  have h2 : 2 * (n : ℝ) + 1 ≤ 3 * (((2 * n + 3) / 3 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * n + 1 ≤ 3 * ((2 * n + 3) / 3) by omega)
  exact ⟨by linarith, by linarith⟩

private lemma sum_abs_clampedClampedTildeM_row_le_row_zero {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (∑ j : Fin n, |clampedClampedTildeM n i j|) ≤
      ∑ j : Fin n, |clampedClampedTildeM n ⟨0, hn⟩ j| := by
  by_cases hn2 : 2 ≤ n
  · let i₀ : Fin n := ⟨0, hn⟩; let i₁ : Fin n := ⟨n - 1, by omega⟩
    have hrev : (∑ j : Fin n, |clampedClampedTildeM n i₁ j|) =
        ∑ j : Fin n, |clampedClampedTildeM n i₀ j| := by
      rw [show i₁ = i₀.rev from Fin.ext (by simp [i₀, i₁, Fin.val_rev]),
        ← Equiv.sum_comp Fin.revPerm (fun j : Fin n ↦ |clampedClampedTildeM n i₀.rev j|)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change |clampedClampedTildeM n i₀.rev j.rev| = |clampedClampedTildeM n i₀ j|
        rw [clampedClampedTildeM_rev]
    let θ : ℝ := ((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) / ((n : ℝ) - 1)
    have hI_lo : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i.1
    have hI_hi : ((i.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hn_pos : 0 < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hθ : 0 ≤ θ := div_nonneg (by linarith) hn_pos.le
    have h1θ : 0 ≤ 1 - θ := by
      rw [show 1 - θ = (((i.1 + 1 : ℕ) : ℝ) - 1) / ((n : ℝ) - 1) by
        dsimp [θ]; field_simp [hn_pos.ne']; ring]
      exact div_nonneg (by linarith) hn_pos.le
    calc (∑ j : Fin n, |clampedClampedTildeM n i j|)
        ≤ ∑ j : Fin n, (θ * |clampedClampedTildeM n i₀ j| +
            (1 - θ) * |clampedClampedTildeM n i₁ j|) := Finset.sum_le_sum fun j _ ↦ by
          have hconv : clampedClampedTildeM n i j =
              θ * clampedClampedTildeM n i₀ j + (1 - θ) * clampedClampedTildeM n i₁ j := by
            simp only [clampedClampedTildeM_apply, i₀, i₁, zero_add, Nat.cast_one]
            rw [show ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) by congr 1; omega,
              show ((i.1 + 1 : ℕ) : ℝ) = θ * 1 + (1 - θ) * (n : ℝ) by
                dsimp [θ]; field_simp [hn_pos.ne']; ring]; ring
          rw [hconv]; exact (abs_add_le _ _).trans_eq (by
            rw [abs_mul, abs_mul, abs_of_nonneg hθ, abs_of_nonneg h1θ])
      _ = θ * (∑ j : Fin n, |clampedClampedTildeM n i₀ j|) +
            (1 - θ) * (∑ j : Fin n, |clampedClampedTildeM n i₁ j|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = ∑ j : Fin n, |clampedClampedTildeM n i₀ j| := by rw [hrev]; ring
  · have hn1 : n = 1 := by omega
    subst hn1; rw [show i = ⟨0, hn⟩ from Fin.ext (by omega)]

private lemma sum_abs_clampedClampedTildeM_row_zero_eq_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    (∑ j : Fin n, |clampedClampedTildeM n ⟨0, by omega⟩ j|) =
      (let k : ℕ := (2 * n + 3) / 3
       (-(n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 - 3 * (n : ℝ) +
          4 * (n : ℝ) * (2 * (n : ℝ) + 1) * (k : ℝ) -
          6 * ((n : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1)) /
        (((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3))) := by
  rw [sum_abs_tildeM_row_zero_eq_div (by omega : 1 ≤ n)]; dsimp only
  let f : ℕ → ℝ := fun m ↦ -2 * (n : ℝ) * (2 * (n : ℝ) + 1) + 6 * ((n : ℝ) - 1) * ((m : ℝ) + 1)
  let k : ℕ := (2 * n + 3) / 3
  have hn_split : n = k + (n - k) := (Nat.add_sub_of_le (by dsimp [k]; omega)).symm
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have habs_split : (∑ m ∈ Finset.range n, |f m|) =
      (∑ m ∈ Finset.range n, f m) - 2 * (∑ m ∈ Finset.range k, f m) := by
    have hplain : (∑ m ∈ Finset.range n, f m) =
        (∑ m ∈ Finset.range k, f m) + ∑ j ∈ Finset.range (n - k), f (k + j) := by
      conv_lhs => rw [hn_split, Finset.sum_range_add]
    conv_lhs => rw [hn_split, Finset.sum_range_add]
    have hneg : ∀ m ∈ Finset.range k, |f m| = -f m := fun m hm ↦ abs_of_neg (by
      have : 3 * ((m : ℝ) + 1) ≤ 2 * (n : ℝ) + 3 := by
        exact_mod_cast (show 3 * (m + 1) ≤ 2 * n + 3 by
          have := Finset.mem_range.mp hm; dsimp [k] at this; omega)
      dsimp [f]; nlinarith)
    have hpos : ∀ j ∈ Finset.range (n - k), |f (k + j)| = f (k + j) := fun j _ ↦ abs_of_nonneg (by
      have : 2 * (n : ℝ) + 4 ≤ 3 * (((k + j : ℕ) : ℝ) + 1) := by
        exact_mod_cast (show 2 * n + 4 ≤ 3 * (k + j + 1) by dsimp [k]; omega)
      dsimp [f]; nlinarith)
    rw [Finset.sum_congr rfl hneg, Finset.sum_congr rfl hpos, Finset.sum_neg_distrib]; linarith
  change (∑ m ∈ Finset.range n, |f m|) / _ = _
  rw [habs_split, sum_tildeM_row_zero_num_eq n n, sum_tildeM_row_zero_num_eq n k]; dsimp [k]; ring

/-- Sharp uniform row-sum bound $\sum_{j} |\widetilde{m}_{ij}| < 5 / 3$ for all $n, i$. -/
theorem sum_abs_clampedClampedTildeM_row_lt (n : ℕ) (i : Fin n) :
    (∑ j : Fin n, |clampedClampedTildeM n i j|) < 5 / 3 := by
  have hn1 : 1 ≤ n := by have := i.isLt; omega
  refine (sum_abs_clampedClampedTildeM_row_le_row_zero hn1 i).trans_lt ?_
  let D : ℝ := ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)
  have hD : 0 < D := by dsimp [D]; positivity
  by_cases hn5 : 5 ≤ n
  · rw [sum_abs_clampedClampedTildeM_row_zero_eq_of_five_le hn5]; dsimp only
    let k : ℕ := (2 * n + 3) / 3; let r : ℝ := 2 * (n : ℝ) + 3 - 3 * (k : ℝ)
    obtain ⟨hr0, hr2⟩ := tildeM_rem_bounds n
    have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
    rw [div_lt_iff₀ hD]
    have hid : 5 / 3 * D -
        (-(n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 - 3 * (n : ℝ) +
          4 * (n : ℝ) * (2 * (n : ℝ) + 1) * (k : ℝ) -
          6 * ((n : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1)) =
        (17 * (n : ℝ) ^ 2 + 10 * (n : ℝ) + 15 + 6 * ((n : ℝ) - 3) * (2 - r) +
          2 * ((n : ℝ) - 1) * r ^ 2) / 3 := by dsimp [D, r]; ring
    change _ < 5 / 3 * D; nlinarith [sq_nonneg r]
  · rw [sum_abs_tildeM_row_zero_eq_div hn1, div_lt_iff₀ hD]
    have hn4 : (n : ℝ) ≤ 4 := by exact_mod_cast (show n ≤ 4 by omega)
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hnonpos : ∀ m ∈ Finset.range n,
        |-2 * (n : ℝ) * (2 * (n : ℝ) + 1) + 6 * ((n : ℝ) - 1) * ((m : ℝ) + 1)| =
          -(-2 * (n : ℝ) * (2 * (n : ℝ) + 1) + 6 * ((n : ℝ) - 1) * ((m : ℝ) + 1)) := fun m hm ↦ by
      have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Finset.mem_range.mp hm
      exact abs_of_nonpos (by nlinarith)
    rw [Finset.sum_congr rfl hnonpos, Finset.sum_neg_distrib, sum_tildeM_row_zero_num_eq n n]
    dsimp [D]; nlinarith

/-- Sharp uniform $\ell^\infty$ bound $\|\widetilde{M}\|_\infty < 5 / 3$ for all $n$. -/
theorem lpOpNorm_top_clampedClampedTildeM_lt (n : ℕ) :
    Matrix.lpOpNorm ⊤ (clampedClampedTildeM n) < 5 / 3 := by
  by_cases hn : 0 < n
  · obtain ⟨i₀, hi₀⟩ := exists_rowSum_eq_lpOpNorm_top hn (clampedClampedTildeM n)
    rw [hi₀]; exact sum_abs_clampedClampedTildeM_row_lt n i₀
  · have h0 := (lpOpNorm_top_le_iff (clampedClampedTildeM n) le_rfl).mpr
      fun i ↦ (hn (Nat.zero_lt_of_lt i.isLt)).elim
    linarith [Matrix.lpOpNorm_nonneg ⊤ (clampedClampedTildeM n)]
/-- Sharp uniform $\ell^\infty$ bound $\|M\|_\infty < 8 / 3$ on the Woodbury factor $M$. -/
theorem lpOpNorm_top_clampedClampedM_lt (n : ℕ) :
    Matrix.lpOpNorm ⊤ (clampedClampedM n) < 8 / 3 := by
  rw [clampedClampedM_eq_one_add_tildeM]
  linarith [Matrix.lpOpNorm_add_le ⊤ (1 : Matrix (Fin n) (Fin n) ℝ) (clampedClampedTildeM n),
    Matrix.lpOpNorm_one_le (n := Fin n) (𝕜 := ℝ) ⊤, lpOpNorm_top_clampedClampedTildeM_lt n]
/-- Sharp uniform $\ell^1$ bound $\|M\|_1 < 8 / 3$ on the Woodbury factor $M$. -/
theorem lpOpNorm_one_clampedClampedM_lt (n : ℕ) :
    Matrix.lpOpNorm 1 (clampedClampedM n) < 8 / 3 := by
  rw [lpOpNorm_one_eq_top_of_isSymm (isSymm_clampedClampedM n)]
  exact lpOpNorm_top_clampedClampedM_lt n
/-- Unified sharp bound $\|M\|_p < 8 / 3$ for $p \in \{1, 2, \infty\}$ and all $n$. -/
theorem lpOpNorm_clampedClampedM_lt {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) (n : ℕ) :
    Matrix.lpOpNorm p (clampedClampedM n) < 8 / 3 := by
  rcases hp with rfl | rfl | rfl
  · exact lpOpNorm_one_clampedClampedM_lt n
  · refine (lpOpNorm_two_le_sqrt_one_mul_top _).trans_lt ?_
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [lpOpNorm_one_clampedClampedM_lt n, lpOpNorm_top_clampedClampedM_lt n,
      Matrix.lpOpNorm_nonneg 1 (clampedClampedM n), Matrix.lpOpNorm_nonneg ⊤ (clampedClampedM n)]
  · exact lpOpNorm_top_clampedClampedM_lt n

/-- Quantitative lower bound $8 / 3 - 41 / (3 (n + 1)) \le \|M_n\|_1$ for all $n \ge 5$. -/
theorem lpOpNorm_one_clampedClampedM_ge_sub {n : ℕ} (hn : 5 ≤ n) :
    8 / 3 - 41 / (3 * ((n : ℝ) + 1)) ≤ Matrix.lpOpNorm 1 (clampedClampedM n) := by
  rw [lpOpNorm_one_eq_top_of_isSymm (isSymm_clampedClampedM n)]
  let i₀ : Fin n := ⟨0, by omega⟩
  refine le_trans ?_ (rowSum_le_lpOpNorm_top (clampedClampedM n) i₀)
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrow_diff : (∑ j : Fin n, |clampedClampedM n i₀ j|) =
      1 + (∑ j : Fin n, |clampedClampedTildeM n i₀ j|) - 2 * |clampedClampedTildeM n i₀ i₀| := by
    have hM := Finset.add_sum_erase Finset.univ (fun j ↦ |clampedClampedM n i₀ j|)
      (Finset.mem_univ i₀)
    have hT := Finset.add_sum_erase Finset.univ (fun j ↦ |clampedClampedTildeM n i₀ j|)
      (Finset.mem_univ i₀)
    have he : (∑ j ∈ Finset.univ.erase i₀, |clampedClampedM n i₀ j|) =
        ∑ j ∈ Finset.univ.erase i₀, |clampedClampedTildeM n i₀ j| :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [clampedClampedM_apply_of_ne n (Finset.ne_of_mem_erase hj).symm]
    have haM : |clampedClampedM n i₀ i₀| = 1 + clampedClampedTildeM n i₀ i₀ := by
      rw [abs_of_pos (clampedClampedM_diag_pos n i₀), clampedClampedM_apply_eq_ite_tildeM]; simp
    have haT : |clampedClampedTildeM n i₀ i₀| = -clampedClampedTildeM n i₀ i₀ := abs_of_neg (by
      dsimp [i₀]; rw [clampedClampedTildeM_row_zero_eq (by omega : 1 ≤ n)]
      exact div_neg_of_neg_of_pos (by simp; nlinarith) (by positivity))
    linarith
  rw [hrow_diff]; dsimp only [i₀]
  rw [sum_abs_clampedClampedTildeM_row_zero_eq_of_five_le hn,
    clampedClampedTildeM_row_zero_eq (by omega : 1 ≤ n)]; dsimp only
  let D : ℝ := ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3)
  have hD : 0 < D := by dsimp [D]; positivity
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have habs0 : |(-2 * (n : ℝ) * (2 * (n : ℝ) + 1) + 6 * ((n : ℝ) - 1) * ((0 : ℝ) + 1)) / D| =
      (4 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 6) / D := by
    rw [abs_div, abs_of_pos hD, abs_of_neg (by nlinarith)]; congr 1; ring
  simp only [Nat.cast_zero] at habs0 ⊢; rw [habs0]
  let k : ℕ := (2 * n + 3) / 3; let r : ℝ := 2 * (n : ℝ) + 3 - 3 * (k : ℝ)
  obtain ⟨hr0, hr2⟩ := tildeM_rem_bounds n
  refine le_of_mul_le_mul_right (a := 3 * D) ?_ (by positivity)
  rw [show (8 / 3 - 41 / (3 * ((n : ℝ) + 1))) * (3 * D) =
      8 * D - 41 * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) by dsimp [D]; field_simp [hn1.ne'],
    show (1 + (-(n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 - 3 * (n : ℝ) +
        4 * (n : ℝ) * (2 * (n : ℝ) + 1) * (k : ℝ) -
        6 * ((n : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1)) / D -
      2 * ((4 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 6) / D)) * (3 * D) =
      8 * D - (41 * (n : ℝ) ^ 2 - 14 * (n : ℝ) + 51 + 6 * ((n : ℝ) - 3) * (2 - r) +
        2 * ((n : ℝ) - 1) * r ^ 2) by have := hD.ne'; dsimp [D, r]; field_simp; ring]
  nlinarith [mul_le_mul_of_nonneg_left (show 2 - r ≤ 2 by linarith) (show 0 ≤ (n : ℝ) - 3 by
    linarith), mul_le_mul_of_nonneg_left (show r ^ 2 ≤ 4 by nlinarith) (show 0 ≤ (n : ℝ) - 1 by
    linarith)]

/-- Exact asymptotic limit $\lim_{n \to \infty} \|M_n\|_1 = 8 / 3$. -/
theorem tendsto_lpOpNorm_one_clampedClampedM :
    Filter.Tendsto (fun n : ℕ ↦ Matrix.lpOpNorm 1 (clampedClampedM n))
      Filter.atTop (nhds (8 / 3 : ℝ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (41 / (3 * ε))
  refine ⟨max N 5, fun n hn ↦ ?_⟩
  have hlo := lpOpNorm_one_clampedClampedM_ge_sub (le_of_max_le_right hn)
  have hhi := lpOpNorm_one_clampedClampedM_lt n
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_left hn
  have hgt : 41 / (3 * ε) < (n : ℝ) + 1 := by linarith
  have hfrac : 41 / (3 * ((n : ℝ) + 1)) < ε := by
    rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ (by positivity)] at hgt; linarith
  rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith

/-- Sharp Woodbury-factorization bound $\|A^{-1}\|_p \le (n + 1)^4 / 24$ ($p \in \{1, 2, \infty\}$)
via $A^{-1} = T^{-1} M T^{-1}$, $\|T^{-1}\|_p \le (n + 1)^2 / 8$, and $\|M\|_p < 8 / 3$. -/
theorem lpOpNorm_clampedClampedMat_inv_le_24_via_woodbury {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) (n : ℕ) :
    Matrix.lpOpNorm p (clampedClampedMat n)⁻¹ ≤ ((n : ℝ) + 1) ^ 4 / 24 := by
  rw [clampedClampedMat_inv_eq_woodbury_fac]
  have hT := lpOpNorm_poissonTridiag_inv_le hp n
  have hM := (lpOpNorm_clampedClampedM_lt hp n).le
  have hT_nn := Matrix.lpOpNorm_nonneg p (Matrix.poissonTridiag n)⁻¹
  have hM_nn := Matrix.lpOpNorm_nonneg p (clampedClampedM n)
  calc Matrix.lpOpNorm p ((Matrix.poissonTridiag n)⁻¹ * clampedClampedM n *
          (Matrix.poissonTridiag n)⁻¹)
      ≤ Matrix.lpOpNorm p (Matrix.poissonTridiag n)⁻¹ * Matrix.lpOpNorm p (clampedClampedM n) *
          Matrix.lpOpNorm p (Matrix.poissonTridiag n)⁻¹ :=
        (Matrix.lpOpNorm_mul_le p _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.lpOpNorm_mul_le p _ _) hT_nn)
    _ ≤ ((n : ℝ) + 1) ^ 2 / 8 * (8 / 3) * (((n : ℝ) + 1) ^ 2 / 8) :=
        mul_le_mul (mul_le_mul hT hM hM_nn (by positivity)) hT hT_nn (by positivity)
    _ = ((n : ℝ) + 1) ^ 4 / 24 := by ring

/-! ### 4. Clamped-clamped contraction-rate factor, asymptotics, and fixed-point convergence -/

/-- Identity relating `clampedClampedRateFactor n` to $h^4$ times the inverse-norm bound. -/
theorem clampedClampedRateFactor_eq_mesh_pow_four_mul (n : ℕ) :
    clampedClampedRateFactor n =
      (1 / ((n : ℝ) + 1)) ^ 4 * (((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 + 8) / 384) := by
  rw [clampedClampedRateFactor_def]; have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
/-- Discrepancy witness at $n = 5$: `clampedClampedRateFactor 5 = 11 / 3456 > 11 / 3474`. -/
theorem clampedClampedRateFactor_n5_counterexample :
    5 ≤ 5 ∧ clampedClampedRateFactor 5 = 11 / 3456 ∧
      (11 : ℝ) / 3474 < clampedClampedRateFactor 5 := by
  rw [clampedClampedRateFactor_def]; norm_num

/-- Negated-universal refutation of the post-Theorem 3.3 claim that the clamped-clamped rate
factor satisfies $(1 + 8 / (n + 1)^2) / 384 \le 11 / 3474$ for all $n \ge 5$. -/
theorem not_forall_clampedClampedRateFactor_le :
    ¬ ∀ n : ℕ, 5 ≤ n → clampedClampedRateFactor n ≤ 11 / 3474 := by
  intro h
  linarith [h 5 (by decide), clampedClampedRateFactor_n5_counterexample.2.2]
/-- `clampedClampedRateFactor n` strictly exceeds $1 / 384$ for every $n \in \mathbb{N}$. -/
theorem one_div_384_lt_clampedClampedRateFactor (n : ℕ) :
    (1 : ℝ) / 384 < clampedClampedRateFactor n := by
  rw [clampedClampedRateFactor_def]; linarith [show (0 : ℝ) < 8 / ((n : ℝ) + 1) ^ 2 by positivity]
/-- `clampedClampedRateFactor` is strictly decreasing with grid dimension $n$. -/
theorem strictAnti_clampedClampedRateFactor : StrictAnti clampedClampedRateFactor := by
  intro a b hab; rw [clampedClampedRateFactor_def, clampedClampedRateFactor_def]
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  linarith [div_lt_div_of_pos_left (a := (8 : ℝ)) (by norm_num) (by positivity)
    (show ((a : ℝ) + 1) ^ 2 < ((b : ℝ) + 1) ^ 2 by nlinarith)]
/-- Sharp uniform upper bound for $n \ge 5$: `clampedClampedRateFactor n ≤ 11 / 3456`. -/
theorem clampedClampedRateFactor_le_sharp {n : ℕ} (hn : 5 ≤ n) :
    clampedClampedRateFactor n ≤ 11 / 3456 :=
  (strictAnti_clampedClampedRateFactor.antitone hn).trans_eq
    clampedClampedRateFactor_n5_counterexample.2.1
/-- For $n \ge 6$, `clampedClampedRateFactor n ≤ 11 / 3474`. -/
theorem clampedClampedRateFactor_le_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    clampedClampedRateFactor n ≤ 11 / 3474 := by
  refine (strictAnti_clampedClampedRateFactor.antitone hn).trans ?_
  rw [clampedClampedRateFactor_def]; norm_num
/-- `clampedClampedRateFactor n` converges to $1 / 384$ as $n \to \infty$. -/
theorem tendsto_clampedClampedRateFactor :
    Filter.Tendsto clampedClampedRateFactor Filter.atTop (nhds ((1 : ℝ) / 384)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / (48 * ε))
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq, clampedClampedRateFactor_def]
  have hn_ne : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  rw [show (1 + 8 / ((n : ℝ) + 1) ^ 2) / 384 - 1 / 384 = 1 / (48 * ((n : ℝ) + 1) ^ 2) by
    field_simp [hn_ne]; ring, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hN
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Contraction-factor bound $L_p \le K \cdot \mathrm{clampedClampedRateFactor}(n)$ for
$h = 1 / (n + 1)$, $K \ge 0$, and $p \in \{1, 2, \infty\}$. -/
theorem contractionFactor_clampedClampedMat_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    contractionFactor p (clampedClampedMat n) (1 / ((n : ℝ) + 1)) K ≤
      K * clampedClampedRateFactor n := by
  rw [contractionFactor_def, clampedClampedRateFactor_eq_mesh_pow_four_mul]
  exact (mul_le_mul_of_nonneg_left (lpOpNorm_clampedClampedMat_inv_le_384 hp n)
    (by positivity)).trans_eq (by ring)
/-- Exact odd-$n$ contraction-factor formula for $p \in \{1, \infty\}$ and $h = 1 / (n + 1)$. -/
theorem contractionFactor_clampedClampedMat_eq_of_odd {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, ⊤} : Set ℝ≥0∞)) {n : ℕ} (hn : Odd n) (K : ℝ) :
    contractionFactor p (clampedClampedMat n) (1 / ((n : ℝ) + 1)) K =
      K * clampedClampedRateFactor n := by
  rw [contractionFactor_def, lpOpNorm_clampedClampedMat_inv_eq_of_odd hp hn,
    clampedClampedRateFactor_eq_mesh_pow_four_mul]; ring
/-- When $0 \le K < 384 (n + 1)^2 / ((n + 1)^2 + 8)$ and $p \in \{1, 2, \infty\}$, $L_p < 1$. -/
theorem contractionFactor_clampedClampedMat_lt_one {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) (n : ℕ) {K : ℝ} (hK_nn : 0 ≤ K)
    (hK : K < 384 * ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) ^ 2 + 8)) :
    contractionFactor p (clampedClampedMat n) (1 / ((n : ℝ) + 1)) K < 1 := by
  refine (contractionFactor_clampedClampedMat_le hp n hK_nn).trans_lt ?_
  rw [clampedClampedRateFactor_def]; have hn1 : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  rw [show (1 + 8 / ((n : ℝ) + 1) ^ 2) / 384 =
      (((n : ℝ) + 1) ^ 2 + 8) / (384 * ((n : ℝ) + 1) ^ 2) by field_simp [hn1],
    mul_div_assoc', div_lt_one (by positivity)]
  rw [lt_div_iff₀ (by positivity)] at hK; linarith
/-- Uniform $n \ge 5$ contraction-factor bound: $L_p < 1$ for $0 \le K < 3456 / 11$. -/
theorem contractionFactor_clampedClampedMat_lt_one_of_five_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) {n : ℕ} (hn : 5 ≤ n) {K : ℝ} (hK_nn : 0 ≤ K)
    (hK : K < 3456 / 11) :
    contractionFactor p (clampedClampedMat n) (1 / ((n : ℝ) + 1)) K < 1 :=
  (contractionFactor_clampedClampedMat_le hp n hK_nn).trans_lt
    ((mul_le_mul_of_nonneg_left (clampedClampedRateFactor_le_sharp hn) hK_nn).trans_lt
      (by linarith))
/-- Sharp uniform $n \ge 5$ contraction-factor bound $L_p \le (11 / 3456) K$ for $K \ge 0$. -/
theorem contractionFactor_clampedClampedMat_le_of_five_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) {n : ℕ} (hn : 5 ≤ n) {K : ℝ} (hK : 0 ≤ K) :
    contractionFactor p (clampedClampedMat n) (1 / ((n : ℝ) + 1)) K ≤ (11 / 3456) * K :=
  (contractionFactor_clampedClampedMat_le hp n hK).trans
    ((mul_le_mul_of_nonneg_left (clampedClampedRateFactor_le_sharp hn) hK).trans_eq (by ring))
/-- Counterexample at $n = 5$ and $K = 100$ refuting the $K$-omitting bound $L_p < 11 / 3474$:
$0 < 100 < 3456 / 11$, yet $L_\infty = 275 / 864$ satisfies $11 / 3474 < L_\infty < 1$. -/
theorem contractionFactor_clampedClampedMat_n5_K100_counterexample :
    5 ≤ 5 ∧ (0 : ℝ) < 100 ∧
      (100 : ℝ) < 384 * ((5 : ℝ) + 1) ^ 2 / (((5 : ℝ) + 1) ^ 2 + 8) ∧
      contractionFactor ⊤ (clampedClampedMat 5) (1 / 6) 100 = 275 / 864 ∧
      (11 : ℝ) / 3474 < contractionFactor ⊤ (clampedClampedMat 5) (1 / 6) 100 ∧
      contractionFactor ⊤ (clampedClampedMat 5) (1 / 6) 100 < 1 := by
  have htop : Matrix.lpOpNorm ⊤ (clampedClampedMat 5)⁻¹ = 33 / 8 := by
    rw [lpOpNorm_top_clampedClampedMat_inv_eq_of_odd ⟨2, by decide⟩]; norm_num
  have hcf : contractionFactor ⊤ (clampedClampedMat 5) (1 / 6) 100 = 275 / 864 := by
    rw [contractionFactor_def, htop]; norm_num
  refine ⟨le_rfl, by norm_num, by norm_num, hcf, ?_, ?_⟩ <;> (rw [hcf]; norm_num)

/-- Negated-universal refutation of the post-Theorem 3.3 claim that $L_\infty < 11 / 3474$
for all $n \ge 5$ and $0 < K < 384 (n + 1)^2 / ((n + 1)^2 + 8)$. -/
theorem not_forall_contractionFactor_clampedClampedMat_lt :
    ¬ ∀ (n : ℕ) (K : ℝ), 5 ≤ n → 0 < K →
      K < 384 * ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) ^ 2 + 8) →
      contractionFactor ⊤ (clampedClampedMat n) (1 / ((n : ℝ) + 1)) K < 11 / 3474 := by
  intro h
  have h5 := h 5 100 (by decide) (by norm_num)
    contractionFactor_clampedClampedMat_n5_K100_counterexample.2.2.1
  rw [show (1 / (((5 : ℕ) : ℝ) + 1) : ℝ) = 1 / 6 by norm_num] at h5
  linarith [h5, contractionFactor_clampedClampedMat_n5_K100_counterexample.2.2.2.2.1]

/-- Every discrete solution of $A u = h^4 K \exp(-u)$ remains a solution under index reversal. -/
theorem IsDiscreteBeamSolution.comp_rev {n : ℕ} {h K : ℝ} {u : Fin n → ℝ}
    (hu : IsDiscreteBeamSolution (clampedClampedMat n) h K u) :
    IsDiscreteBeamSolution (clampedClampedMat n) h K (fun i ↦ u i.rev) := by
  rw [isDiscreteBeamSolution_iff] at hu ⊢; ext i
  have hrev_mul : (clampedClampedMat n *ᵥ fun j : Fin n ↦ u j.rev) i =
      (clampedClampedMat n *ᵥ u) i.rev := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin n ↦ clampedClampedMat n i j * u j.rev)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change clampedClampedMat n i j.rev * u j.rev.rev = clampedClampedMat n i.rev j * u j
    rw [Fin.rev_rev]; congr 1
    have hc := clampedClampedMat_rev n i.rev j; rwa [Fin.rev_rev] at hc
  rw [hrev_mul, congrFun hu i.rev]; simp

/-- Clamped-clamped fixed-point convergence: for $p \in \{1, 2, \infty\}$, $h = 1 / (n + 1)$, and
$0 < K < 384 (n + 1)^2 / ((n + 1)^2 + 8)$, $A u = h^4 K \exp(-u)$ has a unique positive
centrosymmetric solution $u^*$, and iterates from any $u_0 \ge 0$ converge geometrically at rate
$(K \cdot \mathrm{clampedClampedRateFactor}(n))^\ell$. -/
theorem clampedClamped_fixedPointIter_converges {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) (n : ℕ) {K : ℝ} (hK_pos : 0 < K)
    (hK : K < 384 * ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) ^ 2 + 8)) :
    let h : ℝ := 1 / ((n : ℝ) + 1)
    ∃ uStar : Fin n → ℝ, IsDiscreteBeamSolution (clampedClampedMat n) h K uStar ∧
      (∀ v : Fin n → ℝ, IsDiscreteBeamSolution (clampedClampedMat n) h K v → v = uStar) ∧
      (∀ i : Fin n, 0 < uStar i) ∧ (∀ i : Fin n, uStar i.rev = uStar i) ∧
      ∀ u₀ : Fin n → ℝ, (∀ i, 0 ≤ u₀ i) →
        Filter.Tendsto (fixedPointIter (clampedClampedMat n) h K u₀) Filter.atTop (nhds uStar) ∧
        ∀ ℓ : ℕ, ‖WithLp.toLp p (fixedPointIter (clampedClampedMat n) h K u₀ ℓ - uStar)‖ ≤
          (K * clampedClampedRateFactor n) ^ ℓ * ‖WithLp.toLp p (u₀ - uStar)‖ := by
  dsimp only; let h : ℝ := 1 / ((n : ℝ) + 1)
  obtain ⟨uStar, hsol, hunique, hpos, hconv⟩ :=
    fixedPointIter_converges_of_contractionFactor_lt_one p (isUnit_clampedClampedMat n)
      (clampedClampedMat_inv_pos n) (by positivity) hK_pos
      (contractionFactor_clampedClampedMat_lt_one hp n hK_pos.le hK)
  refine ⟨uStar, hsol, hunique, hpos, congrFun (hunique _ hsol.comp_rev), fun u₀ hu₀ ↦ ?_⟩
  obtain ⟨htendsto, hgeom⟩ := hconv u₀ hu₀
  exact ⟨htendsto, fun ℓ ↦ (hgeom ℓ).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (contractionFactor_nonneg p (clampedClampedMat n) h hK_pos.le)
      (contractionFactor_clampedClampedMat_le hp n hK_pos.le) ℓ) (norm_nonneg _))⟩

/-- Intended-domain witness at odd dimension $n = 5$ ($h = 1 / 6$, $K = 1$, $u_0 = 1$). -/
theorem clampedClamped_intended_domain_witness_n5 :
    5 ≤ 5 ∧ Odd 5 ∧ Matrix.lpOpNorm 1 (clampedClampedMat 5)⁻¹ = 33 / 8 ∧
      Matrix.lpOpNorm ⊤ (clampedClampedMat 5)⁻¹ = 33 / 8 ∧
      contractionFactor ⊤ (clampedClampedMat 5) (1 / 6) 1 = 11 / 3456 ∧
      ∃ uStar : Fin 5 → ℝ, IsDiscreteBeamSolution (clampedClampedMat 5) (1 / 6) 1 uStar ∧
        (∀ v : Fin 5 → ℝ, IsDiscreteBeamSolution (clampedClampedMat 5) (1 / 6) 1 v → v = uStar) ∧
        (∀ i : Fin 5, 0 < uStar i) ∧ (∀ i : Fin 5, uStar i.rev = uStar i) ∧
        Filter.Tendsto (fixedPointIter (clampedClampedMat 5) (1 / 6) 1 (fun _ ↦ 1))
          Filter.atTop (nhds uStar) := by
  have hodd : Odd 5 := ⟨2, by decide⟩
  have htop : Matrix.lpOpNorm ⊤ (clampedClampedMat 5)⁻¹ = 33 / 8 := by
    rw [lpOpNorm_top_clampedClampedMat_inv_eq_of_odd hodd]; norm_num
  obtain ⟨uStar, hsol, hunique, hpos, hrev, hconv⟩ :=
    clampedClamped_fixedPointIter_converges (p := ⊤) (by simp) 5 (K := 1)
      (by norm_num) (by norm_num)
  rw [show (1 / (((5 : ℕ) : ℝ) + 1) : ℝ) = 1 / 6 by norm_num] at hsol hunique hconv
  exact ⟨le_rfl, hodd, by rw [lpOpNorm_one_clampedClampedMat_inv_eq_of_odd hodd]; norm_num,
    htop, by rw [contractionFactor_def, htop]; norm_num, uStar, hsol, hunique, hpos, hrev,
    (hconv (fun _ ↦ 1) (fun _ ↦ by norm_num)).1⟩
/-- Intended-domain witness at even dimension $n = 6$ ($h = 1 / 7$, $K = 1$, $u_0 = 1$). -/
theorem clampedClamped_intended_domain_witness_n6 :
    5 ≤ 6 ∧ Even 6 ∧ Matrix.lpOpNorm 1 (clampedClampedMat 6)⁻¹ = 7 ∧
      Matrix.lpOpNorm ⊤ (clampedClampedMat 6)⁻¹ = 7 ∧
      contractionFactor ⊤ (clampedClampedMat 6) (1 / 7) 1 = 1 / 343 ∧
      ∃ uStar : Fin 6 → ℝ, IsDiscreteBeamSolution (clampedClampedMat 6) (1 / 7) 1 uStar ∧
        (∀ v : Fin 6 → ℝ, IsDiscreteBeamSolution (clampedClampedMat 6) (1 / 7) 1 v → v = uStar) ∧
        (∀ i : Fin 6, 0 < uStar i) ∧ (∀ i : Fin 6, uStar i.rev = uStar i) ∧
        Filter.Tendsto (fixedPointIter (clampedClampedMat 6) (1 / 7) 1 (fun _ ↦ 1))
          Filter.atTop (nhds uStar) := by
  have heven : Even 6 := ⟨3, by decide⟩
  have htop : Matrix.lpOpNorm ⊤ (clampedClampedMat 6)⁻¹ = 7 := by
    rw [lpOpNorm_top_clampedClampedMat_inv_eq_of_even (by decide) heven]; norm_num
  obtain ⟨uStar, hsol, hunique, hpos, hrev, hconv⟩ :=
    clampedClamped_fixedPointIter_converges (p := ⊤) (by simp) 6 (K := 1)
      (by norm_num) (by norm_num)
  rw [show (1 / (((6 : ℕ) : ℝ) + 1) : ℝ) = 1 / 7 by norm_num] at hsol hunique hconv
  exact ⟨by decide, heven,
    by rw [lpOpNorm_one_clampedClampedMat_inv_eq_of_even (by decide) heven]; norm_num, htop,
    by rw [contractionFactor_def, htop]; norm_num, uStar, hsol, hunique, hpos, hrev,
    (hconv (fun _ ↦ 1) (fun _ ↦ by norm_num)).1⟩

/-- Exact rational norms of $A^{-1}$ ($p \in \{1, \infty\}$) and Theorem `\ref{theo33}` upper bounds
for the Section 4 Table `\ref{table5}` dimensions $n \in \{49, 50, 99, 100, 150\}$. -/
theorem clampedClamped_table5_exact_norms :
    (∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], p ∈ ({1, ⊤} : Set ℝ≥0∞) →
      Matrix.lpOpNorm p (clampedClampedMat 49)⁻¹ = 130625 / 8 ∧
      Matrix.lpOpNorm p (clampedClampedMat 50)⁻¹ = 52975 / 3 ∧
      Matrix.lpOpNorm p (clampedClampedMat 99)⁻¹ = 260625 ∧
      Matrix.lpOpNorm p (clampedClampedMat 100)⁻¹ = 271150 ∧
      Matrix.lpOpNorm p (clampedClampedMat 150)⁻¹ = 1354225) ∧
    ((50 : ℝ) + 1) ^ 2 * (((50 : ℝ) + 1) ^ 2 + 8) / 384 = 2262003 / 128 ∧
    ((100 : ℝ) + 1) ^ 2 * (((100 : ℝ) + 1) ^ 2 + 8) / 384 = 34714003 / 128 ∧
    ((150 : ℝ) + 1) ^ 2 * (((150 : ℝ) + 1) ^ 2 + 8) / 384 = 173356003 / 128 := by
  refine ⟨fun {p} _ hp ↦ ⟨?_, ?_, ?_, ?_, ?_⟩, by norm_num, by norm_num, by norm_num⟩
  · rw [lpOpNorm_clampedClampedMat_inv_eq_of_odd hp ⟨24, by decide⟩]; norm_num
  · rw [lpOpNorm_clampedClampedMat_inv_eq_of_even hp (by decide) ⟨25, by decide⟩]; norm_num
  · rw [lpOpNorm_clampedClampedMat_inv_eq_of_odd hp ⟨49, by decide⟩]; norm_num
  · rw [lpOpNorm_clampedClampedMat_inv_eq_of_even hp (by decide) ⟨50, by decide⟩]; norm_num
  · rw [lpOpNorm_clampedClampedMat_inv_eq_of_even hp (by decide) ⟨75, by decide⟩]; norm_num

/-- Section 4 benchmark at $n = 99$, $h = 1 / 100$, and $K = 386$: $L_p = 80481 / 80000 > 1$
for $p \in \{1, \infty\}$ (reported as $1.006$ in the preprint), while $L_2 \le 80481 / 80000$. -/
theorem contractionFactor_clampedClampedMat_n99_K386_gt_one :
    (∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], p ∈ ({1, ⊤} : Set ℝ≥0∞) →
      contractionFactor p (clampedClampedMat 99) (1 / 100) 386 = 80481 / 80000 ∧
      (1 : ℝ) < contractionFactor p (clampedClampedMat 99) (1 / 100) 386) ∧
    contractionFactor 2 (clampedClampedMat 99) (1 / 100) 386 ≤ 80481 / 80000 := by
  have h100 : (1 / 100 : ℝ) = 1 / ((99 : ℕ) + 1) := by norm_num
  refine ⟨fun {p} _ hp ↦ ?_, ?_⟩
  · have heq : contractionFactor p (clampedClampedMat 99) (1 / 100) 386 = 80481 / 80000 := by
      rw [h100, contractionFactor_clampedClampedMat_eq_of_odd hp ⟨49, by decide⟩,
        clampedClampedRateFactor_def]; norm_num
    exact ⟨heq, by rw [heq]; norm_num⟩
  · rw [h100]
    refine (contractionFactor_clampedClampedMat_le (by simp) 99 (by norm_num)).trans ?_
    rw [clampedClampedRateFactor_def]; norm_num

end Papers.arxiv_2104_02280
