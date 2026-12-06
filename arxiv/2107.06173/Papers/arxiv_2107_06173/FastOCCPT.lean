module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaik Basheeruddin Shah, Vijay Kumar
   Chakka, Arikatla Satyanarayana Reddy, "Orthogonal and Non-Orthogonal Signal Representations
   Using New Transformation Matrices Having NPM Structure", arXiv:2107.06173 (v1),
   https://arxiv.org/abs/2107.06173, DOI: https://doi.org/10.1109/TSP.2020.2971936. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06173.OCCPTReinterpretation

/-!
# Decimation-in-Time Fast OCCPT Algorithm, Flow Graph, and Complexity

Formalizes Subsections VII-B, VII-C, and VII-D of Shah, Chakka, and Reddy (`arXiv:2107.06173v1`):
modified OCCPT cosine and sine sums $X_x(K)$ and $Y_x(K)$, periodicity, symmetry, and boundary
vanishing; even/odd decimation and radix-2 butterfly mixing equations; the recursive $2^v$-point
DIT-FOCCPT (`ditFoccpt`) algorithm, 3-stage 8-point flow graph, and exactness theorems; and exact
per-stage and total real operation counts with direct-method and radix-2 DIT-FFT comparisons.

## Main declarations

* `Papers.arxiv_2107_06173.occptCosSum`, `occptSinSum`, `mul_occptFreqCoeff_eq_occptCosSum`,
  `mul_occptFreqCoeff_sub_eq_occptSinSum`: modified cosine/sine sums and `occptFreqCoeff` links.
* `Papers.arxiv_2107_06173.evenSubseq`, `oddSubseq`, `occptCosSum_two_mul`,
  `occptSinSum_two_mul`, `mul_occptFreqCoeff_four_mul_cos_lower`,
  `mul_occptFreqCoeff_four_mul_sin_lower`, `mul_occptFreqCoeff_four_mul_cos_upper`,
  `mul_occptFreqCoeff_four_mul_sin_upper`: decimation and radix-2 butterfly mixing equations.
* `Papers.arxiv_2107_06173.ditFoccpt`, `ditFoccpt_eq_mul_occptFreqCoeff`,
  `ditFoccpt8FlowGraph`, `ditFoccpt8FlowGraph_eq_ditFoccpt`,
  `ditFoccpt8FlowGraph_eq_mul_occptFreqCoeff`: $2^v$-point DIT-FOCCPT and 8-point flow graph.
* `Papers.arxiv_2107_06173.foccptStageMul`, `foccptStageAdd`, `foccptRealTotalMul`,
  `foccptRealTotalAdd`, `foccptComplexTotalMul`, `foccptComplexTotalAdd`,
  `direct_transform_complexity_comparison`, `foccpt_vs_fft_complexity_comparison`: complexity.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2107.06173v1`): Subsection VII-B
  ``, ``–``, Figure 1 (lines
  1202–1656); Subsection VII-C (lines 1658–1707); Subsection VII-D, Table I (lines 1709–1809).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_06173

open scoped BigOperators

/-! ### Subsection VII-B.1: Modified OCCPT cosine/sine sums (``) -/

/-- Modified $N$-point OCCPT cosine sum $X_x(K) = \sum_{n=0}^{N-1} x(n) \cos(2 \pi K n / N)$. -/
noncomputable def occptCosSum (N : ℕ) (x : Fin N → ℂ) (K : ℤ) : ℂ :=
  ∑ n : Fin N, x n * (Real.cos (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℂ)
theorem occptCosSum_def (N : ℕ) (x : Fin N → ℂ) (K : ℤ) :
    occptCosSum N x K =
      ∑ n : Fin N, x n * (Real.cos (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℂ) := by rfl

/-- Modified $N$-point OCCPT sine sum $Y_x(K) = \sum_{n=0}^{N-1} x(n) \sin(2 \pi K n / N)$. -/
noncomputable def occptSinSum (N : ℕ) (x : Fin N → ℂ) (K : ℤ) : ℂ :=
  ∑ n : Fin N, x n * (Real.sin (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℂ)
theorem occptSinSum_def (N : ℕ) (x : Fin N → ℂ) (K : ℤ) :
    occptSinSum N x K =
      ∑ n : Fin N, x n * (Real.sin (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℂ) := by rfl

/-- Lower-half frequency relation $N \beta(K) = X_x(K)$ for $0 \le K \le \lfloor N / 2 \rfloor$. -/
theorem mul_occptFreqCoeff_eq_occptCosSum (N : ℕ) [NeZero N] (x : Fin N → ℂ) (K : Fin N)
    (hK : (K : ℕ) ≤ N / 2) : (N : ℂ) * occptFreqCoeff N x K = occptCosSum N x (K : ℤ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [occptFreqCoeff_def, occptCosSum_def]; simp only [hK, ↓reduceIte, Int.cast_natCast]
  exact mul_inv_cancel_left₀ hN0 _

/-- Upper-half frequency relation $N \beta(N - K) = Y_x(K)$ for $1 \le K$ and $2 K < N$. -/
theorem mul_occptFreqCoeff_sub_eq_occptSinSum {N K : ℕ} (x : Fin N → ℂ)
    (hK1 : 1 ≤ K) (hK2 : 2 * K < N) :
    (N : ℂ) * occptFreqCoeff N x ⟨N - K, by omega⟩ = occptSinSum N x (K : ℤ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [occptFreqCoeff_def, occptSinSum_def]
  simp only [show ¬ (N - K ≤ N / 2) by omega, ↓reduceIte, neg_mul, mul_neg,
    mul_inv_cancel_left₀ hN0, ← Finset.sum_neg_distrib, Int.cast_natCast]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hang : 2 * Real.pi * ((N - K : ℕ) : ℝ) * (n : ℝ) / (N : ℝ) =
      -(2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) + (n : ℕ) * (2 * Real.pi) := by
    push_cast [Nat.cast_sub (by omega : K ≤ N)]; field_simp [hNR]; ring
  rw [hang, Real.sin_add_nat_mul_two_pi, Real.sin_neg]; push_cast; ring

/-- Even-length form $N \beta(N - K) = Y_x(K)$ for even $N \ge 4$ and $1 \le K \le N / 2 - 1$. -/
theorem mul_occptFreqCoeff_sub_eq_occptSinSum_of_even {N K : ℕ} (hEven : Even N) (hN : 4 ≤ N)
    (x : Fin N → ℂ) (hK1 : 1 ≤ K) (hK2 : K ≤ N / 2 - 1) :
    (N : ℂ) * occptFreqCoeff N x ⟨N - K, by omega⟩ = occptSinSum N x (K : ℤ) := by
  rcases hEven with ⟨m, rfl⟩; exact mul_occptFreqCoeff_sub_eq_occptSinSum x hK1 (by omega)

private theorem angle_add_period {N : ℕ} [NeZero N] (K : ℤ) (n : Fin N) :
    2 * Real.pi * ((K + N : ℤ) : ℝ) * (n : ℝ) / (N : ℝ) =
      2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ) + (n : ℕ) * (2 * Real.pi) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N); push_cast; field_simp [hNR]

private theorem angle_sub_period {N : ℕ} [NeZero N] (K : ℤ) (n : Fin N) :
    2 * Real.pi * (((N : ℤ) - K : ℤ) : ℝ) * (n : ℝ) / (N : ℝ) =
      -(2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) + (n : ℕ) * (2 * Real.pi) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N); push_cast; field_simp [hNR]; ring

/-- Periodicity $X_x(K + N) = X_x(K)$ of the modified OCCPT cosine sum. -/
theorem occptCosSum_add_period {N : ℕ} [NeZero N] (x : Fin N → ℂ) (K : ℤ) :
    occptCosSum N x (K + N) = occptCosSum N x K := by
  rw [occptCosSum_def, occptCosSum_def]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [angle_add_period, Real.cos_add_nat_mul_two_pi]

/-- Periodicity $Y_x(K + N) = Y_x(K)$ of the modified OCCPT sine sum. -/
theorem occptSinSum_add_period {N : ℕ} [NeZero N] (x : Fin N → ℂ) (K : ℤ) :
    occptSinSum N x (K + N) = occptSinSum N x K := by
  rw [occptSinSum_def, occptSinSum_def]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [angle_add_period, Real.sin_add_nat_mul_two_pi]

/-- Even reflection symmetry $X_x(N - K) = X_x(K)$ of the modified OCCPT cosine sum. -/
theorem occptCosSum_sub {N : ℕ} [NeZero N] (x : Fin N → ℂ) (K : ℤ) :
    occptCosSum N x ((N : ℤ) - K) = occptCosSum N x K := by
  rw [occptCosSum_def, occptCosSum_def]; exact Finset.sum_congr rfl fun n _ ↦ by
    rw [angle_sub_period, Real.cos_add_nat_mul_two_pi, Real.cos_neg]

/-- Odd reflection symmetry $Y_x(N - K) = -Y_x(K)$ of the modified OCCPT sine sum. -/
theorem occptSinSum_sub {N : ℕ} [NeZero N] (x : Fin N → ℂ) (K : ℤ) :
    occptSinSum N x ((N : ℤ) - K) = -occptSinSum N x K := by
  rw [occptSinSum_def, occptSinSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [angle_sub_period, Real.sin_add_nat_mul_two_pi, Real.sin_neg]; push_cast; ring

/-- Boundary vanishing $Y_x(0) = 0$ of the modified OCCPT sine sum at zero frequency. -/
@[simp] theorem occptSinSum_zero (N : ℕ) (x : Fin N → ℂ) : occptSinSum N x 0 = 0 := by
  simp [occptSinSum_def]

private theorem occptSinSum_two_mul_mid (M : ℕ) [NeZero M] (x : Fin (2 * M) → ℂ) :
    occptSinSum (2 * M) x (M : ℤ) = 0 := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [occptSinSum_def]; refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hang : 2 * Real.pi * ((M : ℤ) : ℝ) * (n : ℝ) / ((2 * M : ℕ) : ℝ) = (n : ℕ) * Real.pi := by
    push_cast; field_simp [hMR]
  rw [hang, Real.sin_nat_mul_pi]; simp

/-- Half-period vanishing $Y_x(N / 2) = 0$ for any sequence of positive even length $N$. -/
theorem occptSinSum_half_of_even {N : ℕ} [NeZero N] (hEven : Even N) (x : Fin N → ℂ) :
    occptSinSum N x (N / 2 : ℕ) = 0 := by
  have hNpos : 0 < N := NeZero.pos N; rcases hEven with ⟨M, hM⟩; obtain rfl : N = 2 * M := by omega
  have : NeZero M := ⟨by omega⟩
  rw [show 2 * M / 2 = M by omega]; exact occptSinSum_two_mul_mid M x

/-! ### Subsection VII-B.2: Decimation and mixing (``–``) -/

/-- Even-indexed subsequence $h(n) = x(2n)$ of a length-$2M$ signal $x$. -/
def evenSubseq {M : ℕ} (x : Fin (2 * M) → ℂ) (n : Fin M) : ℂ := x ⟨2 * n.1, by omega⟩
theorem evenSubseq_def {M : ℕ} (x : Fin (2 * M) → ℂ) :
    evenSubseq x = fun n : Fin M ↦ x ⟨2 * n.1, by omega⟩ := by rfl
@[simp] theorem evenSubseq_apply {M : ℕ} (x : Fin (2 * M) → ℂ) (n : Fin M) :
    evenSubseq x n = x ⟨2 * n.1, by omega⟩ := by rfl

/-- Odd-indexed subsequence $g(n) = x(2n + 1)$ of a length-$2M$ signal $x$. -/
def oddSubseq {M : ℕ} (x : Fin (2 * M) → ℂ) (n : Fin M) : ℂ := x ⟨2 * n.1 + 1, by omega⟩
theorem oddSubseq_def {M : ℕ} (x : Fin (2 * M) → ℂ) :
    oddSubseq x = fun n : Fin M ↦ x ⟨2 * n.1 + 1, by omega⟩ := by rfl
@[simp] theorem oddSubseq_apply {M : ℕ} (x : Fin (2 * M) → ℂ) (n : Fin M) :
    oddSubseq x n = x ⟨2 * n.1 + 1, by omega⟩ := by rfl

private theorem sum_fin_two_mul {M : ℕ} (f : Fin (2 * M) → ℂ) :
    (∑ i : Fin (2 * M), f i) =
      (∑ n : Fin M, f ⟨2 * n.1, by omega⟩) + ∑ n : Fin M, f ⟨2 * n.1 + 1, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * M) ↦ i.1 % 2 = 0)]
  congr 1 <;> symm
  · refine Finset.sum_bij (fun n _ ↦ ⟨2 * n.1, by omega⟩) (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ by simp only [Fin.mk.injEq] at h; ext; omega) (fun i hi ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · refine Finset.sum_bij (fun n _ ↦ ⟨2 * n.1 + 1, by omega⟩) (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ by simp only [Fin.mk.injEq] at h; ext; omega) (fun i hi ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

private theorem odd_angle_split {M : ℕ} [NeZero M] (K : ℤ) (n : Fin M) :
    2 * Real.pi * (K : ℝ) * ((2 * n.1 + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ) =
      2 * Real.pi * (K : ℝ) * (n : ℝ) / (M : ℝ) +
        2 * Real.pi * (K : ℝ) / ((2 * M : ℕ) : ℝ) := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M); push_cast; field_simp [hMR]

private theorem half_sub_angle {M : ℕ} [NeZero M] (K : ℤ) :
    2 * Real.pi * (((M : ℤ) - K : ℤ) : ℝ) / ((2 * M : ℕ) : ℝ) =
      Real.pi - 2 * Real.pi * (K : ℝ) / ((2 * M : ℕ) : ℝ) := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M); push_cast; field_simp [hMR]

/-- General radix-2 even/odd decomposition of the modified cosine sum $X_x(K)$ for $N = 2 M$. -/
theorem occptCosSum_two_mul (M : ℕ) [NeZero M] (x : Fin (2 * M) → ℂ) (K : ℤ) :
    occptCosSum (2 * M) x K = occptCosSum M (evenSubseq x) K +
      (Real.cos (2 * Real.pi * (K : ℝ) / ((2 * M : ℕ) : ℝ)) : ℂ) * occptCosSum M (oddSubseq x) K -
      (Real.sin (2 * Real.pi * (K : ℝ) / ((2 * M : ℕ) : ℝ)) : ℂ) *
        occptSinSum M (oddSubseq x) K := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [occptCosSum_def, sum_fin_two_mul, occptCosSum_def, occptCosSum_def, occptSinSum_def,
    Finset.mul_sum, Finset.mul_sum, add_sub_assoc]; congr 1
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [evenSubseq_apply]; congr 2; push_cast; field_simp [hMR]
  · rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [oddSubseq_apply]; rw [odd_angle_split, Real.cos_add]; push_cast; ring

/-- General radix-2 even/odd decomposition of the modified sine sum $Y_x(K)$ for $N = 2 M$. -/
theorem occptSinSum_two_mul (M : ℕ) [NeZero M] (x : Fin (2 * M) → ℂ) (K : ℤ) :
    occptSinSum (2 * M) x K = occptSinSum M (evenSubseq x) K +
      (Real.cos (2 * Real.pi * (K : ℝ) / ((2 * M : ℕ) : ℝ)) : ℂ) * occptSinSum M (oddSubseq x) K +
      (Real.sin (2 * Real.pi * (K : ℝ) / ((2 * M : ℕ) : ℝ)) : ℂ) *
        occptCosSum M (oddSubseq x) K := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [occptSinSum_def, sum_fin_two_mul, occptSinSum_def, occptSinSum_def, occptCosSum_def,
    Finset.mul_sum, Finset.mul_sum, add_assoc]; congr 1
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [evenSubseq_apply]; congr 2; push_cast; field_simp [hMR]
  · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [oddSubseq_apply]; rw [odd_angle_split, Real.sin_add]; push_cast; ring

/-- Reflected radix-2 decomposition of $X_x(M - K)$ for $N = 2 M$ via symmetry. -/
theorem occptCosSum_two_mul_sub (M : ℕ) [NeZero M] (x : Fin (2 * M) → ℂ) (K : ℤ) :
    occptCosSum (2 * M) x ((M : ℤ) - K) = occptCosSum M (evenSubseq x) K -
      (Real.cos (2 * Real.pi * (K : ℝ) / ((2 * M : ℕ) : ℝ)) : ℂ) * occptCosSum M (oddSubseq x) K +
      (Real.sin (2 * Real.pi * (K : ℝ) / ((2 * M : ℕ) : ℝ)) : ℂ) *
        occptSinSum M (oddSubseq x) K := by
  rw [occptCosSum_two_mul, occptCosSum_sub, occptCosSum_sub, occptSinSum_sub,
    half_sub_angle, Real.cos_pi_sub, Real.sin_pi_sub]; push_cast; ring

/-- Reflected radix-2 decomposition of $Y_x(M - K)$ for $N = 2 M$ via symmetry. -/
theorem occptSinSum_two_mul_sub (M : ℕ) [NeZero M] (x : Fin (2 * M) → ℂ) (K : ℤ) :
    occptSinSum (2 * M) x ((M : ℤ) - K) = -occptSinSum M (evenSubseq x) K +
      (Real.cos (2 * Real.pi * (K : ℝ) / ((2 * M : ℕ) : ℝ)) : ℂ) * occptSinSum M (oddSubseq x) K +
      (Real.sin (2 * Real.pi * (K : ℝ) / ((2 * M : ℕ) : ℝ)) : ℂ) *
        occptCosSum M (oddSubseq x) K := by
  rw [occptSinSum_two_mul, occptSinSum_sub, occptSinSum_sub, occptCosSum_sub,
    half_sub_angle, Real.cos_pi_sub, Real.sin_pi_sub]; push_cast; ring

/-- Lower-quarter cosine butterfly equation for $N = 2 (2 Q)$ ($Q \ge 1$) and $0 \le K \le Q$. -/
theorem mul_occptFreqCoeff_four_mul_cos_lower {Q K : ℕ} [NeZero Q] (x : Fin (2 * (2 * Q)) → ℂ)
    (hK : K ≤ Q) :
    ((2 * (2 * Q) : ℕ) : ℂ) *
        occptFreqCoeff (2 * (2 * Q)) x ⟨K, by have := NeZero.pos Q; omega⟩ =
      occptCosSum (2 * Q) (evenSubseq x) (K : ℤ) +
        (Real.cos (2 * Real.pi * (K : ℝ) / ((2 * (2 * Q) : ℕ) : ℝ)) : ℂ) *
          occptCosSum (2 * Q) (oddSubseq x) (K : ℤ) -
        (Real.sin (2 * Real.pi * (K : ℝ) / ((2 * (2 * Q) : ℕ) : ℝ)) : ℂ) *
          occptSinSum (2 * Q) (oddSubseq x) (K : ℤ) := by
  have hQpos := NeZero.pos Q; have : NeZero (2 * (2 * Q)) := ⟨by omega⟩
  have : NeZero (2 * Q) := ⟨by omega⟩
  rw [mul_occptFreqCoeff_eq_occptCosSum _ x _ (by dsimp; omega),
    occptCosSum_two_mul (2 * Q) x (K : ℤ), Int.cast_natCast]

/-- Lower-quarter sine butterfly equation for $N = 2 (2 Q)$ ($Q \ge 1$) and $1 \le K \le Q$. -/
theorem mul_occptFreqCoeff_four_mul_sin_lower {Q K : ℕ} [NeZero Q] (x : Fin (2 * (2 * Q)) → ℂ)
    (hK1 : 1 ≤ K) (hK2 : K ≤ Q) :
    ((2 * (2 * Q) : ℕ) : ℂ) * occptFreqCoeff (2 * (2 * Q)) x ⟨2 * (2 * Q) - K, by omega⟩ =
      occptSinSum (2 * Q) (evenSubseq x) (K : ℤ) +
        (Real.cos (2 * Real.pi * (K : ℝ) / ((2 * (2 * Q) : ℕ) : ℝ)) : ℂ) *
          occptSinSum (2 * Q) (oddSubseq x) (K : ℤ) +
        (Real.sin (2 * Real.pi * (K : ℝ) / ((2 * (2 * Q) : ℕ) : ℝ)) : ℂ) *
          occptCosSum (2 * Q) (oddSubseq x) (K : ℤ) := by
  have : NeZero (2 * Q) := ⟨by have := NeZero.pos Q; omega⟩
  rw [mul_occptFreqCoeff_sub_eq_occptSinSum x hK1 (by omega),
    occptSinSum_two_mul (2 * Q) x (K : ℤ), Int.cast_natCast]

/-- Upper-quarter cosine butterfly for $N = 2 (2 Q)$ ($Q \ge 1$) and $0 \le K \le Q - 1$. -/
theorem mul_occptFreqCoeff_four_mul_cos_upper {Q K : ℕ} [NeZero Q] (x : Fin (2 * (2 * Q)) → ℂ)
    (hK : K ≤ Q - 1) :
    ((2 * (2 * Q) : ℕ) : ℂ) *
        occptFreqCoeff (2 * (2 * Q)) x ⟨2 * Q - K, by have := NeZero.pos Q; omega⟩ =
      occptCosSum (2 * Q) (evenSubseq x) (K : ℤ) -
        (Real.cos (2 * Real.pi * (K : ℝ) / ((2 * (2 * Q) : ℕ) : ℝ)) : ℂ) *
          occptCosSum (2 * Q) (oddSubseq x) (K : ℤ) +
        (Real.sin (2 * Real.pi * (K : ℝ) / ((2 * (2 * Q) : ℕ) : ℝ)) : ℂ) *
          occptSinSum (2 * Q) (oddSubseq x) (K : ℤ) := by
  have hQpos := NeZero.pos Q; have : NeZero (2 * (2 * Q)) := ⟨by omega⟩
  have : NeZero (2 * Q) := ⟨by omega⟩
  rw [mul_occptFreqCoeff_eq_occptCosSum _ x _ (by dsimp; omega),
    show ((2 * Q - K : ℕ) : ℤ) = ((2 * Q : ℕ) : ℤ) - (K : ℤ) by omega,
    occptCosSum_two_mul_sub (2 * Q) x (K : ℤ), Int.cast_natCast]

/-- Upper-quarter sine butterfly equation for $N = 2 (2 Q)$ ($Q \ge 1$) and $1 \le K \le Q - 1$. -/
theorem mul_occptFreqCoeff_four_mul_sin_upper {Q K : ℕ} [NeZero Q] (x : Fin (2 * (2 * Q)) → ℂ)
    (hK1 : 1 ≤ K) (hK2 : K ≤ Q - 1) :
    ((2 * (2 * Q) : ℕ) : ℂ) *
        occptFreqCoeff (2 * (2 * Q)) x ⟨2 * Q + K, by have := NeZero.pos Q; omega⟩ =
      -occptSinSum (2 * Q) (evenSubseq x) (K : ℤ) +
        (Real.cos (2 * Real.pi * (K : ℝ) / ((2 * (2 * Q) : ℕ) : ℝ)) : ℂ) *
          occptSinSum (2 * Q) (oddSubseq x) (K : ℤ) +
        (Real.sin (2 * Real.pi * (K : ℝ) / ((2 * (2 * Q) : ℕ) : ℝ)) : ℂ) *
          occptCosSum (2 * Q) (oddSubseq x) (K : ℤ) := by
  have hQpos := NeZero.pos Q; have : NeZero (2 * Q) := ⟨by omega⟩
  have hidx : (⟨2 * Q + K, by omega⟩ : Fin (2 * (2 * Q))) =
      ⟨2 * (2 * Q) - (2 * Q - K), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx, mul_occptFreqCoeff_sub_eq_occptSinSum x (by omega) (by omega),
    show ((2 * Q - K : ℕ) : ℤ) = ((2 * Q : ℕ) : ℤ) - (K : ℤ) by omega,
    occptSinSum_two_mul_sub (2 * Q) x (K : ℤ), Int.cast_natCast]

/-- Boundary-reduced lower-quarter cosine equation eliminating $Y_g(0) = Y_g(Q) = 0$. -/
theorem occptCosSum_four_mul_reduced_lower {Q : ℕ} [NeZero Q] (x : Fin (2 * (2 * Q)) → ℂ) (K : ℕ) :
    occptCosSum (2 * (2 * Q)) x (K : ℤ) =
      if K = 0 ∨ K = Q then occptCosSum (2 * Q) (evenSubseq x) (K : ℤ) +
        (Real.cos (2 * Real.pi * (K : ℝ) / ((2 * (2 * Q) : ℕ) : ℝ)) : ℂ) *
          occptCosSum (2 * Q) (oddSubseq x) (K : ℤ)
      else occptCosSum (2 * Q) (evenSubseq x) (K : ℤ) +
        (Real.cos (2 * Real.pi * (K : ℝ) / ((2 * (2 * Q) : ℕ) : ℝ)) : ℂ) *
          occptCosSum (2 * Q) (oddSubseq x) (K : ℤ) -
        (Real.sin (2 * Real.pi * (K : ℝ) / ((2 * (2 * Q) : ℕ) : ℝ)) : ℂ) *
          occptSinSum (2 * Q) (oddSubseq x) (K : ℤ) := by
  have : NeZero (2 * Q) := ⟨by have := NeZero.pos Q; omega⟩
  rw [occptCosSum_two_mul (2 * Q) x (K : ℤ), Int.cast_natCast]; split_ifs with h
  · rcases h with rfl | rfl; · simp [occptSinSum_zero]
    · rw [occptSinSum_two_mul_mid K (oddSubseq x)]; ring
  · rfl

/-- Reduced upper-quarter cosine equation eliminating $Y_g(0) = 0$ for $0 \le K \le Q - 1$. -/
theorem occptCosSum_four_mul_reduced_upper {Q K : ℕ} [NeZero Q] (x : Fin (2 * (2 * Q)) → ℂ)
    (hK : K ≤ Q - 1) :
    occptCosSum (2 * (2 * Q)) x ((2 * Q - K : ℕ) : ℤ) =
      if K = 0 then occptCosSum (2 * Q) (evenSubseq x) (K : ℤ) -
        (Real.cos (2 * Real.pi * (K : ℝ) / ((2 * (2 * Q) : ℕ) : ℝ)) : ℂ) *
          occptCosSum (2 * Q) (oddSubseq x) (K : ℤ)
      else occptCosSum (2 * Q) (evenSubseq x) (K : ℤ) -
        (Real.cos (2 * Real.pi * (K : ℝ) / ((2 * (2 * Q) : ℕ) : ℝ)) : ℂ) *
          occptCosSum (2 * Q) (oddSubseq x) (K : ℤ) +
        (Real.sin (2 * Real.pi * (K : ℝ) / ((2 * (2 * Q) : ℕ) : ℝ)) : ℂ) *
          occptSinSum (2 * Q) (oddSubseq x) (K : ℤ) := by
  have hQpos := NeZero.pos Q; have : NeZero (2 * Q) := ⟨by omega⟩
  rw [show ((2 * Q - K : ℕ) : ℤ) = ((2 * Q : ℕ) : ℤ) - (K : ℤ) by omega,
    occptCosSum_two_mul_sub (2 * Q) x (K : ℤ), Int.cast_natCast]
  split_ifs with h
  · subst h; simp [occptSinSum_zero]
  · rfl

/-- Boundary-reduced lower-quarter sine equation eliminating $Y_h(Q) = Y_g(Q) = 0$ at $K = Q$. -/
theorem occptSinSum_four_mul_reduced_lower {Q : ℕ} [NeZero Q] (x : Fin (2 * (2 * Q)) → ℂ) (K : ℕ) :
    occptSinSum (2 * (2 * Q)) x (K : ℤ) =
      if K = Q then (Real.sin (2 * Real.pi * (K : ℝ) / ((2 * (2 * Q) : ℕ) : ℝ)) : ℂ) *
        occptCosSum (2 * Q) (oddSubseq x) (K : ℤ)
      else occptSinSum (2 * Q) (evenSubseq x) (K : ℤ) +
        (Real.cos (2 * Real.pi * (K : ℝ) / ((2 * (2 * Q) : ℕ) : ℝ)) : ℂ) *
          occptSinSum (2 * Q) (oddSubseq x) (K : ℤ) +
        (Real.sin (2 * Real.pi * (K : ℝ) / ((2 * (2 * Q) : ℕ) : ℝ)) : ℂ) *
          occptCosSum (2 * Q) (oddSubseq x) (K : ℤ) := by
  have : NeZero (2 * Q) := ⟨by have := NeZero.pos Q; omega⟩
  rw [occptSinSum_two_mul (2 * Q) x (K : ℤ), Int.cast_natCast]; split_ifs with h
  · subst h; rw [occptSinSum_two_mul_mid K (evenSubseq x), occptSinSum_two_mul_mid K (oddSubseq x)]
    ring
  · rfl

/-! ### Subsection VII-B.3: Recursive $2^v$-point DIT-FOCCPT and Figure 1 8-point flow graph -/

private theorem two_pow_pos (v : ℕ) : 0 < 2 ^ v := by positivity
private theorem two_pow_succ_one (v : ℕ) : 2 ^ (v + 1) = 2 * 2 ^ v := by ring
private theorem two_pow_succ_two (v : ℕ) : 2 ^ (v + 2) = 2 * 2 ^ (v + 1) := by ring
private theorem two_pow_succ_four (v : ℕ) : 2 ^ (v + 2) = 2 * (2 * 2 ^ v) := by ring

/-- Single-stage DIT-FOCCPT butterfly combiner assembling $2^{v+2} \beta(K)$ from `Eh` and `Eg`. -/
noncomputable def ditButterflyStep (v : ℕ) (Eh Eg : Fin (2 ^ (v + 1)) → ℂ)
    (K : Fin (2 ^ (v + 2))) : ℂ :=
  have hp0 := two_pow_pos v; have hp1 := two_pow_succ_one v; have hp2 := two_pow_succ_four v
  let c (k : ℕ) : ℂ := (Real.cos (2 * Real.pi * (k : ℝ) / ((2 ^ (v + 2) : ℕ) : ℝ)) : ℂ)
  let s (k : ℕ) : ℂ := (Real.sin (2 * Real.pi * (k : ℝ) / ((2 ^ (v + 2) : ℕ) : ℝ)) : ℂ)
  if h1 : K.1 ≤ 2 ^ v then
    if h10 : K.1 = 0 ∨ K.1 = 2 ^ v then Eh ⟨K.1, by omega⟩ + c K.1 * Eg ⟨K.1, by omega⟩
    else Eh ⟨K.1, by omega⟩ + c K.1 * Eg ⟨K.1, by omega⟩ - s K.1 * Eg ⟨2 ^ (v + 1) - K.1, by omega⟩
  else if h2 : K.1 ≤ 2 ^ (v + 1) then
    if h20 : 2 ^ (v + 1) - K.1 = 0 then Eh ⟨0, by omega⟩ - c 0 * Eg ⟨0, by omega⟩
    else Eh ⟨2 ^ (v + 1) - K.1, by omega⟩ - c (2 ^ (v + 1) - K.1) * Eg ⟨2 ^ (v + 1) - K.1, by omega⟩
      + s (2 ^ (v + 1) - K.1) * Eg ⟨2 ^ (v + 1) - (2 ^ (v + 1) - K.1), by omega⟩
  else if h3 : K.1 < 3 * 2 ^ v then
    -Eh ⟨2 ^ (v + 1) - (K.1 - 2 ^ (v + 1)), by omega⟩ +
      c (K.1 - 2 ^ (v + 1)) * Eg ⟨2 ^ (v + 1) - (K.1 - 2 ^ (v + 1)), by omega⟩ +
      s (K.1 - 2 ^ (v + 1)) * Eg ⟨K.1 - 2 ^ (v + 1), by omega⟩
  else if h40 : 2 ^ (v + 2) - K.1 = 2 ^ v then
    s (2 ^ (v + 2) - K.1) * Eg ⟨2 ^ (v + 2) - K.1, by omega⟩
  else Eh ⟨2 ^ (v + 1) - (2 ^ (v + 2) - K.1), by omega⟩ +
    c (2 ^ (v + 2) - K.1) * Eg ⟨2 ^ (v + 1) - (2 ^ (v + 2) - K.1), by omega⟩ +
    s (2 ^ (v + 2) - K.1) * Eg ⟨2 ^ (v + 2) - K.1, by omega⟩

/-- Recursive $2^v$-point Decimation-In-Time Fast OCCPT (`ditFoccpt`) computing $2^v \beta(K)$. -/
noncomputable def ditFoccpt : ∀ v : ℕ, (Fin (2 ^ v) → ℂ) → Fin (2 ^ v) → ℂ
  | 0, x, _ => x 0
  | 1, x, K => if K.1 = 0 then x 0 + x 1 else x 0 + (Real.cos (2 * Real.pi * 1 / 2) : ℂ) * x 1
  | v + 2, x, K =>
    let x' : Fin (2 * 2 ^ (v + 1)) → ℂ := fun i ↦ x ⟨i.1, by have := two_pow_succ_two v; omega⟩
    ditButterflyStep v (ditFoccpt (v + 1) (evenSubseq x')) (ditFoccpt (v + 1) (oddSubseq x')) K

@[simp] theorem ditFoccpt_zero (x : Fin 1 → ℂ) (K : Fin 1) : ditFoccpt 0 x K = x 0 := by rfl
theorem ditFoccpt_one (x : Fin 2 → ℂ) (K : Fin 2) : ditFoccpt 1 x K =
    if K.1 = 0 then x 0 + x 1 else x 0 + (Real.cos (2 * Real.pi * 1 / 2) : ℂ) * x 1 := by rfl
theorem ditFoccpt_add_two (v : ℕ) (x : Fin (2 ^ (v + 2)) → ℂ) (K : Fin (2 ^ (v + 2))) :
    ditFoccpt (v + 2) x K =
      let x' : Fin (2 * 2 ^ (v + 1)) → ℂ := fun i ↦ x ⟨i.1, by have := two_pow_succ_two v; omega⟩
      ditButterflyStep v (ditFoccpt (v + 1) (evenSubseq x'))
        (ditFoccpt (v + 1) (oddSubseq x')) K := by rfl

private theorem occptFreqCoeff_congr {N₁ N₂ : ℕ} (hN : N₁ = N₂)
    {x₁ : Fin N₁ → ℂ} {x₂ : Fin N₂ → ℂ} (hx : ∀ i : Fin N₁, x₁ i = x₂ ⟨i.1, by omega⟩)
    (K : Fin N₁) : occptFreqCoeff N₁ x₁ K = occptFreqCoeff N₂ x₂ ⟨K.1, by omega⟩ := by
  subst hN; obtain rfl : x₁ = x₂ := funext hx; rfl

private theorem subseq_half_cos_sin {v : ℕ} {E f₁ : Fin (2 ^ (v + 1)) → ℂ}
    {f₂ : Fin (2 * 2 ^ v) → ℂ}
    (hf : ∀ i : Fin (2 ^ (v + 1)), f₁ i = f₂ ⟨i.1, by have := two_pow_succ_one v; omega⟩)
    (hE : ∀ k, E k = ((2 ^ (v + 1) : ℕ) : ℂ) * occptFreqCoeff (2 ^ (v + 1)) f₁ k) :
    (∀ (k : ℕ) (hk : k ≤ 2 ^ v),
      E ⟨k, by have := two_pow_pos v; have := two_pow_succ_one v; omega⟩ =
        occptCosSum (2 * 2 ^ v) f₂ (k : ℤ)) ∧
    (∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ v - 1),
      E ⟨2 ^ (v + 1) - k, by have := two_pow_succ_one v; omega⟩ =
        occptSinSum (2 * 2 ^ v) f₂ (k : ℤ)) := by
  have hp0 := two_pow_pos v; have hp1 := two_pow_succ_one v; have : NeZero (2 * 2 ^ v) := ⟨by omega⟩
  refine ⟨fun k hk ↦ ?_, fun k hk1 hk2 ↦ ?_⟩
  · rw [hE, occptFreqCoeff_congr hp1 hf]
    change ((2 ^ (v + 1) : ℕ) : ℂ) * occptFreqCoeff (2 * 2 ^ v) f₂ ⟨k, by omega⟩ = _
    rw [hp1, mul_occptFreqCoeff_eq_occptCosSum (2 * 2 ^ v) f₂ ⟨k, by omega⟩ (by dsimp; omega)]
  · rw [hE, occptFreqCoeff_congr hp1 hf]
    have hidx : (⟨(⟨2 ^ (v + 1) - k, by omega⟩ : Fin (2 ^ (v + 1))).1, by omega⟩ :
        Fin (2 * 2 ^ v)) = ⟨2 * 2 ^ v - k, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hp1, mul_occptFreqCoeff_sub_eq_occptSinSum f₂ hk1 (by omega)]

private theorem ditButterflyStep_eq_mul_occptFreqCoeff (v : ℕ) (x : Fin (2 ^ (v + 2)) → ℂ)
    (Eh Eg : Fin (2 ^ (v + 1)) → ℂ)
    (hEh : ∀ k, Eh k = ((2 ^ (v + 1) : ℕ) : ℂ) * occptFreqCoeff (2 ^ (v + 1))
      (evenSubseq fun i : Fin (2 * 2 ^ (v + 1)) ↦ x ⟨i.1, by have := two_pow_succ_two v; omega⟩) k)
    (hEg : ∀ k, Eg k = ((2 ^ (v + 1) : ℕ) : ℂ) * occptFreqCoeff (2 ^ (v + 1))
      (oddSubseq fun i : Fin (2 * 2 ^ (v + 1)) ↦ x ⟨i.1, by have := two_pow_succ_two v; omega⟩) k)
    (K : Fin (2 ^ (v + 2))) :
    ditButterflyStep v Eh Eg K = ((2 ^ (v + 2) : ℕ) : ℂ) * occptFreqCoeff (2 ^ (v + 2)) x K := by
  have hp0 := two_pow_pos v; have hp1 := two_pow_succ_one v; have hp2 := two_pow_succ_four v
  have : NeZero (2 ^ v) := ⟨Nat.ne_of_gt hp0⟩; have : NeZero (2 * (2 * 2 ^ v)) := ⟨by omega⟩
  let y : Fin (2 * (2 * 2 ^ v)) → ℂ := fun i ↦ x ⟨i.1, by omega⟩
  have hy : ∀ J : Fin (2 * (2 * 2 ^ v)), ((2 * (2 * 2 ^ v) : ℕ) : ℂ) *
      occptFreqCoeff (2 * (2 * 2 ^ v)) y J = ((2 ^ (v + 2) : ℕ) : ℂ) *
      occptFreqCoeff (2 ^ (v + 2)) x ⟨J.1, by omega⟩ := fun J ↦
    congr_arg₂ (· * ·) (by exact_mod_cast hp2.symm) (occptFreqCoeff_congr hp2.symm (fun _ ↦ rfl) J)
  rcases subseq_half_cos_sin (f₂ := evenSubseq y) (fun _ ↦ rfl) hEh with ⟨hEhCos, hEhSin⟩
  rcases subseq_half_cos_sin (f₂ := oddSubseq y) (fun _ ↦ rfl) hEg with ⟨hEgCos, hEgSin⟩
  dsimp only [ditButterflyStep]; split_ifs with h1 h10 h2 h20 h3 h40
  · rw [hEhCos K.1 h1, hEgCos K.1 h1]; have hred := occptCosSum_four_mul_reduced_lower y K.1
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h10 hn)] at hred
    have hlow := mul_occptFreqCoeff_eq_occptCosSum _ y ⟨K.1, by omega⟩ (by dsimp; omega)
    rw [hy] at hlow; simp only [hp2] at hred hlow ⊢; exact hred.symm.trans hlow.symm
  · rw [hEhCos K.1 h1, hEgCos K.1 h1, hEgSin K.1 (by omega) (by omega)]
    have hlow := mul_occptFreqCoeff_four_mul_cos_lower y h1
    rw [hy] at hlow; simp only [hp2] at hlow ⊢; exact hlow.symm
  · rw [hEhCos 0 (by omega), hEgCos 0 (by omega)]
    have hred := occptCosSum_four_mul_reduced_upper y (show 0 ≤ 2 ^ v - 1 by omega)
    simp only [↓reduceIte, Nat.sub_zero] at hred
    have hlow := mul_occptFreqCoeff_eq_occptCosSum _ y ⟨2 * 2 ^ v, by omega⟩ (by dsimp; omega)
    rw [hy, show (⟨2 * 2 ^ v, by omega⟩ : Fin (2 ^ (v + 2))) = K from Fin.ext (by dsimp; omega)]
      at hlow; simp only [hp2] at hred hlow ⊢; exact hred.symm.trans hlow.symm
  · set k := 2 ^ (v + 1) - K.1 with hk_def
    rw [hEhCos k (by omega), hEgCos k (by omega), hEgSin k (by omega) (by omega), ← hk_def]
    have hupp := mul_occptFreqCoeff_four_mul_cos_upper y (show k ≤ 2 ^ v - 1 by omega)
    rw [hy, show (⟨2 * 2 ^ v - k, by omega⟩ : Fin (2 ^ (v + 2))) = K from Fin.ext (by dsimp; omega)]
      at hupp; simp only [hp2] at hupp ⊢; exact hupp.symm
  · set k := K.1 - 2 ^ (v + 1) with hk
    rw [hEhSin k (by omega) (by omega), hEgSin k (by omega) (by omega), hEgCos k (by omega), ← hk]
    have hupp := mul_occptFreqCoeff_four_mul_sin_upper y (show 1 ≤ k by omega) (by omega)
    rw [hy, show (⟨2 * 2 ^ v + k, by omega⟩ : Fin (2 ^ (v + 2))) = K from Fin.ext (by dsimp; omega)]
      at hupp; simp only [hp2] at hupp ⊢; exact hupp.symm
  · set k := 2 ^ (v + 2) - K.1 with hk_def
    rw [hEgCos k (by omega), ← hk_def]; have hred := occptSinSum_four_mul_reduced_lower y k
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h40 hn)] at hred
    have hlow := mul_occptFreqCoeff_sub_eq_occptSinSum y (show 1 ≤ k by omega) (by omega)
    rw [hy, show (⟨2 * (2 * 2 ^ v) - k, by omega⟩ : Fin (2 ^ (v + 2))) = K from
      Fin.ext (by dsimp; omega)] at hlow; simp only [hp2] at hred hlow ⊢
    exact hred.symm.trans hlow.symm
  · set k := 2 ^ (v + 2) - K.1 with hk
    rw [hEhSin k (by omega) (by omega), hEgSin k (by omega) (by omega), hEgCos k (by omega), ← hk]
    have hlow := mul_occptFreqCoeff_four_mul_sin_lower y (show 1 ≤ k by omega) (by omega)
    rw [hy, show (⟨2 * (2 * 2 ^ v) - k, by omega⟩ : Fin (2 ^ (v + 2))) = K from
      Fin.ext (by dsimp; omega)] at hlow; simp only [hp2] at hlow ⊢; exact hlow.symm

/-- Main correctness theorem of DIT-FOCCPT: `ditFoccpt v x K = 2^v * occptFreqCoeff (2^v) x K`. -/
theorem ditFoccpt_eq_mul_occptFreqCoeff : ∀ (v : ℕ) (x : Fin (2 ^ v) → ℂ) (K : Fin (2 ^ v)),
    ditFoccpt v x K = ((2 ^ v : ℕ) : ℂ) * occptFreqCoeff (2 ^ v) x K
  | 0, x, K => by fin_cases K; simp [ditFoccpt_zero, occptFreqCoeff_def]
  | 1, x, K => by fin_cases K <;> simp [ditFoccpt_one, occptFreqCoeff_def, Fin.sum_univ_two]
  | v + 2, x, K => by
    rw [ditFoccpt_add_two]; exact ditButterflyStep_eq_mul_occptFreqCoeff v x _ _
      (fun k ↦ ditFoccpt_eq_mul_occptFreqCoeff (v + 1) _ k)
      (fun k ↦ ditFoccpt_eq_mul_occptFreqCoeff (v + 1) _ k) K

/-- Normalized DIT-FOCCPT inversion: `(2^v)⁻¹ * ditFoccpt v x K = occptFreqCoeff (2^v) x K`. -/
theorem inv_mul_ditFoccpt_eq_occptFreqCoeff (v : ℕ) (x : Fin (2 ^ v) → ℂ) (K : Fin (2 ^ v)) :
    ((2 ^ v : ℕ) : ℂ)⁻¹ * ditFoccpt v x K = occptFreqCoeff (2 ^ v) x K := by
  have h0 : ((2 ^ v : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [ditFoccpt_eq_mul_occptFreqCoeff, inv_mul_cancel_left₀ h0]

/-- Real-imaginary linearity of `occptFreqCoeff` on $x = \mathrm{Re}(x) + j\,\mathrm{Im}(x)$. -/
theorem occptFreqCoeff_re_add_im (N : ℕ) (x : Fin N → ℂ) (K : Fin N) :
    occptFreqCoeff N x K = occptFreqCoeff N (fun n ↦ ((x n).re : ℂ)) K +
      Complex.I * occptFreqCoeff N (fun n ↦ ((x n).im : ℂ)) K := by
  rw [occptFreqCoeff_def, occptFreqCoeff_def, occptFreqCoeff_def]
  have hx : ∀ n : Fin N, x n = ((x n).re : ℂ) + ((x n).im : ℂ) * Complex.I := fun n ↦
    (Complex.re_add_im (x n)).symm
  split_ifs <;>
    (rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
     refine Finset.sum_congr rfl fun n _ ↦ ?_; conv_lhs => rw [hx n]
     ring)

/-- Real-imaginary linearity of `ditFoccpt` into independent real-part and imaginary-part runs. -/
theorem ditFoccpt_re_add_im (v : ℕ) (x : Fin (2 ^ v) → ℂ) (K : Fin (2 ^ v)) :
    ditFoccpt v x K = ditFoccpt v (fun n ↦ ((x n).re : ℂ)) K +
      Complex.I * ditFoccpt v (fun n ↦ ((x n).im : ℂ)) K := by
  rw [ditFoccpt_eq_mul_occptFreqCoeff, ditFoccpt_eq_mul_occptFreqCoeff,
    ditFoccpt_eq_mul_occptFreqCoeff, occptFreqCoeff_re_add_im]; ring

/-- Three-bit-reversed input index ordering `[0, 4, 2, 6, 1, 5, 3, 7]` of the 8-point flow graph. -/
def ditBitRev8 : Fin 8 → Fin 8 := ![0, 4, 2, 6, 1, 5, 3, 7]
theorem ditBitRev8_involutive : Function.Involutive ditBitRev8 := fun i ↦ by fin_cases i <;> rfl

/-- Stage 1 of the 8-point DIT-FOCCPT flow graph: four parallel 2-point butterflies. -/
noncomputable def ditStage1_8 (s : Fin 8 → ℂ) (r : Fin 8) : ℂ :=
  let c21 : ℂ := (Real.cos (2 * Real.pi * 1 / 2) : ℂ)
  match r.1 with
  | 0 => s 0 + s 1 | 1 => s 0 + c21 * s 1 | 2 => s 2 + s 3 | 3 => s 2 + c21 * s 3
  | 4 => s 4 + s 5 | 5 => s 4 + c21 * s 5 | 6 => s 6 + s 7 | _ => s 6 + c21 * s 7

/-- Stage 2 of the 8-point DIT-FOCCPT flow graph: two parallel 4-point butterflies. -/
noncomputable def ditStage2_8 (s : Fin 8 → ℂ) (r : Fin 8) : ℂ :=
  let c40 : ℂ := (Real.cos (2 * Real.pi * 0 / 4) : ℂ)
  let c41 : ℂ := (Real.cos (2 * Real.pi * 1 / 4) : ℂ)
  let s41 : ℂ := (Real.sin (2 * Real.pi * 1 / 4) : ℂ)
  match r.1 with
  | 0 => s 0 + c40 * s 2 | 1 => s 1 + c41 * s 3 | 2 => s 0 - c40 * s 2 | 3 => s41 * s 3
  | 4 => s 4 + c40 * s 6 | 5 => s 5 + c41 * s 7 | 6 => s 4 - c40 * s 6 | _ => s41 * s 7

/-- Stage 3 of the 8-point DIT-FOCCPT flow graph: 8-point butterfly combiner. -/
noncomputable def ditStage3_8 (s : Fin 8 → ℂ) (r : Fin 8) : ℂ :=
  let c80 : ℂ := (Real.cos (2 * Real.pi * 0 / 8) : ℂ)
  let c81 : ℂ := (Real.cos (2 * Real.pi * 1 / 8) : ℂ)
  let s81 : ℂ := (Real.sin (2 * Real.pi * 1 / 8) : ℂ)
  let c82 : ℂ := (Real.cos (2 * Real.pi * 2 / 8) : ℂ)
  let s82 : ℂ := (Real.sin (2 * Real.pi * 2 / 8) : ℂ)
  match r.1 with
  | 0 => s 0 + c80 * s 4 | 1 => s 1 + c81 * s 5 - s81 * s 7
  | 2 => s 2 + c82 * s 6 | 3 => s 1 - c81 * s 5 + s81 * s 7
  | 4 => s 0 - c80 * s 4 | 5 => -s 3 + c81 * s 7 + s81 * s 5
  | 6 => s82 * s 6 | _ => s 3 + c81 * s 7 + s81 * s 5

/-- Complete 3-stage 8-point DIT-FOCCPT flow graph on $x : \mathrm{Fin}\ 8 \to \mathbb{C}$. -/
noncomputable def ditFoccpt8FlowGraph (x : Fin 8 → ℂ) : Fin 8 → ℂ :=
  ditStage3_8 (ditStage2_8 (ditStage1_8 (x ∘ ditBitRev8)))
theorem ditFoccpt8FlowGraph_def (x : Fin 8 → ℂ) :
    ditFoccpt8FlowGraph x = ditStage3_8 (ditStage2_8 (ditStage1_8 (x ∘ ditBitRev8))) := by rfl

private theorem ditStage2_8_eq (x : Fin 8 → ℂ) (r : Fin 8) :
    ditStage2_8 (ditStage1_8 (x ∘ ditBitRev8)) r =
      if hr : r.1 < 4 then ditFoccpt 2 (evenSubseq x) ⟨r.1, hr⟩
      else ditFoccpt 2 (oddSubseq x) ⟨r.1 - 4, by omega⟩ := by
  fin_cases r <;>
    (simp only [Fin.isValue, Fin.reduceFinMk, ↓reduceDIte, Nat.reduceLT, Nat.reduceSub,
      ditFoccpt_add_two 0]
     change _ = ditButterflyStep 0 (ditFoccpt 1 _) (ditFoccpt 1 _) _
     dsimp only [ditStage2_8, ditStage1_8, ditBitRev8, ditButterflyStep, Fin.isValue]
     simp only [ditFoccpt_one, evenSubseq_apply, oddSubseq_apply, Function.comp_apply, Fin.isValue,
       Fin.val_zero, Fin.val_one, Nat.reduceMul, Nat.reduceAdd]
     norm_num; first | rfl | (left; rfl))

/-- The 3-stage 8-point DIT-FOCCPT signal flow graph computes `ditFoccpt 3 x`. -/
theorem ditFoccpt8FlowGraph_eq_ditFoccpt (x : Fin 8 → ℂ) :
    ditFoccpt8FlowGraph x = ditFoccpt 3 x := by
  ext K; rw [ditFoccpt8FlowGraph_def, ditFoccpt_add_two 1]
  change ditStage3_8 _ K =
    ditButterflyStep 1 (ditFoccpt 2 (evenSubseq x)) (ditFoccpt 2 (oddSubseq x)) K
  fin_cases K <;> (dsimp only [ditStage3_8, ditButterflyStep, Fin.isValue]
                   simp only [ditStage2_8_eq, Fin.isValue]; norm_num)

/-- Every output rail $K \in \{0, \dots, 7\}$ of the 8-point flow graph equals $8 \beta(K)$. -/
theorem ditFoccpt8FlowGraph_eq_mul_occptFreqCoeff (x : Fin 8 → ℂ) (K : Fin 8) :
    ditFoccpt8FlowGraph x K = (8 : ℂ) * occptFreqCoeff 8 x K := by
  rw [ditFoccpt8FlowGraph_eq_ditFoccpt]; simpa using ditFoccpt_eq_mul_occptFreqCoeff 3 x K

/-! ### Subsections VII-C & VII-D: Computational complexity and transform comparisons (Table I) -/

private theorem two_pow_pred_mul {v : ℕ} (hv : 1 ≤ v) : 2 ^ v = 2 * 2 ^ (v - 1) := by
  conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ']

private theorem seven_pow_le {v : ℕ} (hv : 2 ≤ v) : 7 * 2 ^ (v - 1) ≤ 2 * v * 2 ^ v :=
  calc 7 * 2 ^ (v - 1) ≤ 2 * 2 * (2 * 2 ^ (v - 1)) := by omega
    _ ≤ 2 * v * (2 * 2 ^ (v - 1)) := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * v * 2 ^ v := by rw [← two_pow_pred_mul (by omega)]

/-- Real multiplications in stage $s$ ($1 \le s \le v$) of a $2^v$-point real-input DIT-FOCCPT. -/
def foccptStageMul (v s : ℕ) : ℕ := 2 ^ (v - s) * (2 ^ s - 1)
/-- Real additions in stage $s$ ($1 \le s \le v$) of a $2^v$-point real-input DIT-FOCCPT. -/
def foccptStageAdd (v s : ℕ) : ℕ := if s = 1 then 2 ^ v else 2 ^ (v - s) * (2 * 2 ^ s - 5)

/-- Final-stage ($s = v \ge 2$) cosine-branch, sine-branch, and combined operation counts:
$M_v = 2^{v-1} + (2^{v-1} - 1) = 2^v - 1$ and $A_v = (2^v - 1) + (2^v - 4) = 2 \cdot 2^v - 5$. -/
theorem foccptStage_final {v : ℕ} (hv : 2 ≤ v) :
    2 * (2 ^ (v - 2) - 1) + 2 = 2 ^ (v - 1) ∧ 4 * (2 ^ (v - 2) - 1) + 3 = 2 ^ v - 1 ∧
      2 * (2 ^ (v - 2) - 1) + 1 = 2 ^ (v - 1) - 1 ∧ 4 * (2 ^ (v - 2) - 1) = 2 ^ v - 4 ∧
      foccptStageMul v v = 2 ^ (v - 1) + (2 ^ (v - 1) - 1) ∧ foccptStageMul v v = 2 ^ v - 1 ∧
      foccptStageAdd v v = (2 ^ v - 1) + (2 ^ v - 4) ∧ foccptStageAdd v v = 2 * 2 ^ v - 5 := by
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 2 := ⟨v - 2, by omega⟩
  have hk0 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hk1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hk2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  dsimp only [foccptStageMul, foccptStageAdd]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Nat.sub_self, pow_zero, one_mul,
    show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega, hk1, hk2]; omega

/-- Stage counts at the penultimate stage $s = v - 1$ ($v \ge 3$). -/
theorem foccptStage_penultimate {v : ℕ} (hv : 3 ≤ v) :
    foccptStageMul v (v - 1) = 2 * (2 ^ (v - 1) - 1) ∧
      foccptStageAdd v (v - 1) = 2 * (2 * 2 ^ (v - 1) - 5) := by
  simp [foccptStageMul, foccptStageAdd, show v - (v - 1) = 1 by omega, show v - 1 ≠ 1 by omega]

/-- Stage counts at the first stage $s = 1$ ($v \ge 1$): $M_1 = 2^{v-1}$, $A_1 = 2^v$. -/
theorem foccptStage_first {v : ℕ} (hv : 1 ≤ v) :
    foccptStageMul v 1 = 2 ^ (v - 1) ∧ 2 * foccptStageMul v 1 = 2 ^ v ∧
      foccptStageAdd v 1 = 2 ^ v := by
  refine ⟨by simp [foccptStageMul], ?_, by simp [foccptStageAdd]⟩
  simp only [foccptStageMul, Nat.reducePow, Nat.add_one_sub_one, mul_one]
  exact (two_pow_pred_mul hv).symm

/-- Total real multiplications across all $v$ stages of a $2^v$-point real-input DIT-FOCCPT. -/
def foccptRealTotalMul (v : ℕ) : ℕ := ∑ s ∈ Finset.Icc 1 v, foccptStageMul v s
/-- Total real additions across all $v$ stages of a $2^v$-point real-input DIT-FOCCPT. -/
def foccptRealTotalAdd (v : ℕ) : ℕ := ∑ s ∈ Finset.Icc 1 v, foccptStageAdd v s

private theorem foccptRealTotalMul_succ {v : ℕ} (hv : 1 ≤ v) :
    foccptRealTotalMul (v + 1) = 2 * foccptRealTotalMul v + (2 ^ (v + 1) - 1) := by
  rw [foccptRealTotalMul, foccptRealTotalMul, Finset.sum_Icc_succ_top (by omega), Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_Icc] at hs
    dsimp only [foccptStageMul]; rw [show v + 1 - s = (v - s) + 1 by omega, pow_succ']; ring
  · simp [foccptStageMul]

private theorem foccptRealTotalAdd_succ {v : ℕ} (hv : 1 ≤ v) :
    foccptRealTotalAdd (v + 1) = 2 * foccptRealTotalAdd v + (2 * 2 ^ (v + 1) - 5) := by
  rw [foccptRealTotalAdd, foccptRealTotalAdd, Finset.sum_Icc_succ_top (by omega), Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_Icc] at hs
    dsimp only [foccptStageAdd]; split_ifs
    · ring
    · rw [show v + 1 - s = (v - s) + 1 by omega, pow_succ']; ring
  · simp [foccptStageAdd, show v ≠ 0 by omega]

/-- Exact total real multiplications for $2^v$-point real-input DIT-FOCCPT ($v \ge 1$):
$M_{\mathrm{total}} = v \cdot 2^v - 2^v + 1$ (with $2^v \le v \cdot 2^v$). -/
theorem foccptRealTotalMul_eq {v : ℕ} (hv : 1 ≤ v) :
    2 ^ v ≤ v * 2 ^ v ∧ foccptRealTotalMul v = v * 2 ^ v - 2 ^ v + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih (by omega) with ⟨hle, heq⟩
    have hle2 : 2 ^ (k + 2) ≤ (k + 2) * 2 ^ (k + 2) := Nat.le_mul_of_pos_left _ (by positivity)
    have hp1 : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ 2 (by decide)
    exact ⟨hle2, by rw [foccptRealTotalMul_succ (by omega), heq]; zify [hle, hle2, hp1]
                    push_cast [pow_succ]; ring⟩

/-- Exact signed and `ℕ` total real additions for $2^v$-point real-input DIT-FOCCPT ($v \ge 1$):
$A_{\mathrm{total}} = 2 v \cdot 2^v - 7 \cdot 2^{v-1} + 5 = 2 v \cdot 2^v + 5 - 7 \cdot 2^{v-1}$. -/
theorem foccptRealTotalAdd_coe_int {v : ℕ} (hv : 1 ≤ v) :
    (foccptRealTotalAdd v : ℤ) = 2 * (v : ℤ) * (2 : ℤ) ^ v - 7 * (2 : ℤ) ^ (v - 1) + 5 ∧
      foccptRealTotalAdd v = 2 * v * 2 ^ v + 5 - 7 * 2 ^ (v - 1) := by
  have hint : (foccptRealTotalAdd v : ℤ) =
      2 * (v : ℤ) * (2 : ℤ) ^ v - 7 * (2 : ℤ) ^ (v - 1) + 5 := by
    obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
    induction k with
    | zero => decide
    | succ k ih =>
      have hgt : 5 ≤ 2 * 2 ^ (k + 2) := by
        have := Nat.one_le_pow k 2 (by decide); have : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
        omega
      rw [foccptRealTotalAdd_succ (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub hgt, ih (by omega)]
      simp only [Nat.add_sub_cancel]; push_cast [pow_succ]; ring
  have hle : 7 * 2 ^ (v - 1) ≤ 2 * v * 2 ^ v + 5 := by
    rcases eq_or_lt_of_le hv with rfl | hv2; · decide
    · exact le_trans (seven_pow_le hv2) (Nat.le_add_right _ _)
  refine ⟨hint, ?_⟩; zify [hle]; linarith

/-- Guarded `ℕ` form of $A_{\mathrm{total}}$ for $v \ge 2$ ($7 (2^v / 2) \le 2 v \cdot 2^v$). -/
theorem foccptRealTotalAdd_eq {v : ℕ} (hv : 2 ≤ v) :
    7 * (2 ^ v / 2) ≤ 2 * v * 2 ^ v ∧
      foccptRealTotalAdd v = 2 * v * 2 ^ v - 7 * (2 ^ v / 2) + 5 := by
  have hdiv : 2 ^ v / 2 = 2 ^ (v - 1) := by rw [two_pow_pred_mul (by omega)]; omega
  have hle := seven_pow_le hv; refine ⟨by rw [hdiv]; exact hle, ?_⟩
  rw [hdiv]; have hint := (foccptRealTotalAdd_coe_int (by omega : 1 ≤ v)).1; zify [hle]; exact hint

/-- Total real multiplications for complex-input $2^v$-point DIT-FOCCPT. -/
def foccptComplexTotalMul (v : ℕ) : ℕ := 2 * foccptRealTotalMul v
/-- Total real additions for complex-input $2^v$-point DIT-FOCCPT. -/
def foccptComplexTotalAdd (v : ℕ) : ℕ := 2 * foccptRealTotalAdd v

/-- Closed-form complex-input DIT-FOCCPT complexity for $v \ge 1$. -/
theorem foccptComplexTotal_eq {v : ℕ} (hv : 1 ≤ v) :
    foccptComplexTotalMul v = 2 * v * 2 ^ v - 2 * 2 ^ v + 2 ∧
      (foccptComplexTotalAdd v : ℤ) = 4 * (v : ℤ) * (2 : ℤ) ^ v - 7 * (2 : ℤ) ^ v + 10 := by
  rcases foccptRealTotalMul_eq hv with ⟨hle, hmul⟩
  have hdbl : 2 * v * 2 ^ v = 2 * (v * 2 ^ v) := by ring
  refine ⟨by rw [foccptComplexTotalMul, hmul]; omega, ?_⟩
  rw [foccptComplexTotalAdd, Nat.cast_mul, Nat.cast_ofNat, (foccptRealTotalAdd_coe_int hv).1]
  have hp : (2 : ℤ) ^ v = 2 * (2 : ℤ) ^ (v - 1) := by exact_mod_cast two_pow_pred_mul hv
  rw [hp]; ring

/-- Every entry of the CCPT$^{(1)}$, CCPT$^{(2)}$, OCCPT, and frequency-reinterpreted OCCPT
matrices has zero imaginary part, justifying the real-basis inner-product complexity model. -/
theorem ccpt_occpt_matrices_im_eq_zero (N : ℕ) (n J : Fin N) :
    (ccpt1Matrix N n J).im = 0 ∧ (ccpt2Matrix N n J).im = 0 ∧
      (occptMatrix N n J).im = 0 ∧ (occptFreqMatrix N n J).im = 0 := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (divisorIndexEquiv N).surjective J
  rw [ccpt1Matrix_def, ccpt2Matrix_def, occptMatrix_def, assembleNPM_apply_equiv,
    assembleNPM_apply_equiv, assembleNPM_apply_equiv, ccpt1Block_apply, ccpt2Block_apply,
    occptBlock_apply, ccpt1GenBlock_apply, ccpt2GenBlock_apply, occptGenBlock_apply,
    occptFreqMatrix_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> exact Complex.ofReal_im _

/-- Real multiplications ($4 N$) for a length-$N$ complex-complex inner product. -/
def complexInnerProdMul (N : ℕ) : ℕ := 4 * N
/-- Real additions ($2 N + 2(N - 1)$) for a length-$N$ complex-complex inner product. -/
def complexInnerProdAdd (N : ℕ) : ℕ := 2 * N + 2 * (N - 1)
/-- Real multiplications ($2 N$) for a length-$N$ complex-real inner product. -/
def realBasisInnerProdMul (N : ℕ) : ℕ := 2 * N
/-- Real additions ($2(N - 1)$) for a length-$N$ complex-real inner product. -/
def realBasisInnerProdAdd (N : ℕ) : ℕ := 2 * (N - 1)
/-- Direct-method real multiplications ($4 N^2$) for an $N$-point complex-basis transform (DFT). -/
def directComplexBasisMul (N : ℕ) : ℕ := N * complexInnerProdMul N
/-- Direct-method real additions ($4 N^2 - 2 N$) for an $N$-point complex-basis transform (DFT). -/
def directComplexBasisAdd (N : ℕ) : ℕ := N * complexInnerProdAdd N
/-- Direct-method real multiplications ($2 N^2$) for an $N$-point real-basis transform. -/
def directRealBasisMul (N : ℕ) : ℕ := N * realBasisInnerProdMul N
/-- Direct-method real additions ($2 N^2 - 2 N$) for an $N$-point real-basis transform. -/
def directRealBasisAdd (N : ℕ) : ℕ := N * realBasisInnerProdAdd N
/-- Radix-2 DIT-FFT real multiplications ($2 v \cdot 2^v = 2 N \log_2 N$) for $N = 2^v$. -/
def fftRadix2Mul (v : ℕ) : ℕ := 2 * v * 2 ^ v
/-- Radix-2 DIT-FFT real additions ($3 v \cdot 2^v = 3 N \log_2 N$) for $N = 2^v$. -/
def fftRadix2Add (v : ℕ) : ℕ := 3 * v * 2 ^ v

/-- Direct-method complexity formulas and 50% multiplication savings for $N \ge 1$. -/
theorem direct_transform_complexity_comparison {N : ℕ} (hN : 1 ≤ N) :
    complexInnerProdAdd N = 4 * N - 2 ∧ directComplexBasisMul N = 4 * N ^ 2 ∧
      directComplexBasisAdd N = 4 * N ^ 2 - 2 * N ∧ directRealBasisMul N = 2 * N ^ 2 ∧
      directRealBasisAdd N = 2 * N ^ 2 - 2 * N ∧
      2 * directRealBasisMul N = directComplexBasisMul N ∧
      2 * directRealBasisAdd N + 2 * N = directComplexBasisAdd N := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  dsimp only [directComplexBasisMul, directComplexBasisAdd, directRealBasisMul, directRealBasisAdd,
    complexInnerProdMul, complexInnerProdAdd, realBasisInnerProdMul, realBasisInnerProdAdd]
  simp only [Nat.add_sub_cancel]
  have h1 : 2 * (m + 1) ≤ 4 * (m + 1) ^ 2 := by nlinarith
  have h2 : 2 * (m + 1) ≤ 2 * (m + 1) ^ 2 := by nlinarith
  refine ⟨by omega, by ring, by zify [h1]; ring, by ring, by zify [h2]; ring, by ring, by ring⟩

/-- Comparison between DIT-FOCCPT and radix-2 DIT-FFT for $N = 2^v$ ($v \ge 1$). -/
theorem foccpt_vs_fft_complexity_comparison {v : ℕ} (hv : 1 ≤ v) :
    foccptComplexTotalMul v + (2 * 2 ^ v - 2) = fftRadix2Mul v ∧
      (foccptComplexTotalAdd v : ℤ) - (fftRadix2Add v : ℤ) =
        (v : ℤ) * (2 : ℤ) ^ v - 7 * (2 : ℤ) ^ v + 10 ∧
      foccptRealTotalMul v + (v * 2 ^ v + 2 ^ v - 1) = fftRadix2Mul v ∧
      2 * foccptRealTotalMul v < fftRadix2Mul v ∧
      foccptRealTotalAdd v + (v * 2 ^ v + 7 * 2 ^ (v - 1) - 5) = fftRadix2Add v := by
  rcases foccptRealTotalMul_eq hv with ⟨hle, hrmul⟩
  rcases foccptComplexTotal_eq hv with ⟨hcmul, hcadd⟩
  have hradd := (foccptRealTotalAdd_coe_int hv).1
  have hp1 : 2 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide : 0 < 2) hv
  have hp0 : 1 ≤ 2 ^ (v - 1) := Nat.one_le_pow _ 2 (by decide)
  have hd2 : 2 * v * 2 ^ v = 2 * (v * 2 ^ v) := by ring
  have hd3 : 3 * v * 2 ^ v = 3 * (v * 2 ^ v) := by ring
  dsimp only [fftRadix2Mul, fftRadix2Add]
  refine ⟨by omega, by rw [hcadd]; push_cast; ring, by omega, by omega, ?_⟩
  have hsub : 5 ≤ v * 2 ^ v + 7 * 2 ^ (v - 1) := by omega
  rw [← Int.ofNat_inj, Nat.cast_add, Nat.cast_sub hsub]; push_cast; linear_combination hradd

end Papers.arxiv_2107_06173
