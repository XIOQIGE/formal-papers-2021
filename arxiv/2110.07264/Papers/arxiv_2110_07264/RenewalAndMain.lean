module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Pollicott, Benedict Sewell, "An upper
   bound on the dimension of the Rauzy gasket", arXiv:2110.07264,
   https://arxiv.org/abs/2110.07264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07264.Basic
public import Papers.arxiv_2110_07264.TriangleEstimates
public import Papers.arxiv_2110_07264.CylinderEstimates
public import Papers.arxiv_2110_07264.CoverAndWords
public import Papers.arxiv_2110_07264.InductiveBounds
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Renewal theorem and strict matrix dimension bound (Section 6)

This module formalizes Section 6.1–6.3 of Pollicott–Sewell (`arXiv:2110.07264`):

1. **Theorem 6.1 (`renewal_tendsto_zero`)**: if non-negative sequences $(Y_n)_{n \ge 0}$,
   $(\mu_n)_{n \ge 1}$, and $(\nu_n)_{n \ge 1}$ satisfy $\sum_{n=1}^\infty \mu_n < 1$,
   $\sum_{n=1}^\infty \nu_n < \infty$, and $Y_n \le \nu_n + \sum_{k=1}^n \mu_k Y_{n-k}$, then
   $Y_n \to 0$ as $n \to \infty$.
2. **Lemma 6.3 (`X_total_le_const_mul_X_word_ostar`)**: for $m \ge 2$ and $\delta \in (0, 1)$,
   there exists $C > 0$ such that $X_n \le C \, X_{n + m + 1, \ostar}$ for all $n \ge 1$.
3. **Strict inequality case of Theorem 6.2 (`dimH_rauzyGasket_le_of_matrixB_strict`)**:
   if $m \ge 2$ and $\delta \in (0, 1)$ satisfy
   $\left(\sum_{k=1}^\infty (B^k)_{m, \ostar}\right) \cdot
   \left(\sum_{k=m}^\infty a_k \prod_{i=m}^{k-1} b_i\right) < 1$,
   then $\dim_H(\mathcal{G}) \le 1 + \delta$.
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

open Set Finset Filter Topology
open scoped Matrix NNReal ENNReal

/-! ## Section 6.1: Renewal theorem (Theorem 6.1) -/

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, f k) = ∑ j ∈ Finset.range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- **Theorem 6.1 (Renewal Theorem)**: if non-negative sequences $(Y_n)_{n \ge 0}$,
$(\mu_n)_{n \ge 1}$, and $(\nu_n)_{n \ge 1}$ satisfy $\sum_{n=1}^\infty \mu_n < 1$,
$\sum_{n=1}^\infty \nu_n < \infty$, and $Y_n \le \nu_n + \sum_{k=1}^n \mu_k Y_{n-k}$ for all
$n \ge 1$, then $Y_n \to 0$ as $n \to \infty$. -/
theorem renewal_tendsto_zero {Y μ ν : ℕ → ℝ}
    (hY0 : ∀ n, 0 ≤ Y n) (hμ0 : ∀ n, 0 ≤ μ n) (hν0 : ∀ n, 0 ≤ ν n)
    (hμ_sum : Summable fun n ↦ μ (n + 1))
    (hμ_lt : (∑' n : ℕ, μ (n + 1)) < 1)
    (hν_sum : Summable fun n ↦ ν (n + 1))
    (hrec : ∀ n : ℕ, 1 ≤ n → Y n ≤ ν n + ∑ k ∈ Finset.Icc 1 n, μ k * Y (n - k)) :
    Tendsto Y atTop (𝓝 0) := by
  set M : ℝ := ∑' n : ℕ, μ (n + 1)
  have hM0 : 0 ≤ M := tsum_nonneg fun n ↦ hμ0 (n + 1)
  have h1M : 0 < 1 - M := by linarith
  set Sν : ℝ := ∑' n : ℕ, ν (n + 1)
  have hSν0 : 0 ≤ Sν := tsum_nonneg fun n ↦ hν0 (n + 1)
  set C : ℝ := max (Y 0) (Sν / (1 - M))
  have hC0 : 0 ≤ C := le_trans (hY0 0) (le_max_left _ _)
  have hYC : ∀ n : ℕ, Y n ≤ C := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn1
      · exact le_max_left _ _
      · have hν_le : ν n ≤ Sν := by
          have heq : ν n = ν ((n - 1) + 1) := by congr 1; omega
          rw [heq]
          exact hν_sum.le_tsum (n - 1) (fun j _ ↦ hν0 (j + 1))
        have hμ_le : (∑ k ∈ Finset.Icc 1 n, μ k) ≤ M := by
          rw [sum_Icc_one_eq_sum_range]
          exact hμ_sum.sum_le_tsum (Finset.range n) (fun j _ ↦ hμ0 (j + 1))
        have hsum_le : (∑ k ∈ Finset.Icc 1 n, μ k * Y (n - k)) ≤ M * C := by
          calc ∑ k ∈ Finset.Icc 1 n, μ k * Y (n - k)
              ≤ ∑ k ∈ Finset.Icc 1 n, μ k * C :=
                Finset.sum_le_sum fun k hk ↦
                  mul_le_mul_of_nonneg_left (ih (n - k) (by
                    have := (Finset.mem_Icc.1 hk).1; omega)) (hμ0 k)
            _ = (∑ k ∈ Finset.Icc 1 n, μ k) * C := (Finset.sum_mul _ _ _).symm
            _ ≤ M * C := mul_le_mul_of_nonneg_right hμ_le hC0
        have hSν_le : Sν ≤ (1 - M) * C :=
          (div_le_iff₀' h1M).1 (le_max_right _ _)
        have hstep := hrec n hn1
        linarith
  let q : ℝ := (1 + M) / 2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  let B : ℕ → ℝ := fun r ↦ q ^ r * C
  have hB0 : ∀ r, 0 ≤ B r := fun r ↦ mul_nonneg (pow_nonneg hq0 r) hC0
  have hB_bound : ∀ r : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Y n ≤ B r := by
    intro r
    induction r with
    | zero =>
      refine ⟨0, fun n _ ↦ ?_⟩
      simpa [B] using hYC n
    | succ r ih =>
      obtain ⟨N_r, hN_r⟩ := ih
      rcases eq_or_lt_of_le (hB0 r) with hBr0 | hBr_pos
      · refine ⟨N_r, fun n hn ↦ ?_⟩
        have hBr_eq0 : B r = 0 := hBr0.symm
        have hBn0 : B (r + 1) = 0 := by
          change q ^ (r + 1) * C = 0
          rw [pow_succ, mul_assoc, mul_comm q C, ← mul_assoc]
          change B r * q = 0
          rw [hBr_eq0, zero_mul]
        linarith [hN_r n hn]
      · set η : ℝ := (1 - M) * B r / 4
        have hη : 0 < η := by positivity
        have htail_tendsto : Tendsto (fun K : ℕ ↦ ∑' j : ℕ, μ (j + K + 1) * C) atTop (𝓝 0) := by
          have hsumC : Summable fun j : ℕ ↦ μ (j + 1) * C := hμ_sum.mul_right C
          have hlim_sub : Tendsto
              (fun K : ℕ ↦ (∑' j : ℕ, μ (j + 1) * C) - ∑ j ∈ Finset.range K, μ (j + 1) * C)
              atTop (𝓝 0) := by
            simpa using
              (tendsto_const_nhds (x := ∑' j : ℕ, μ (j + 1) * C)).sub hsumC.hasSum.tendsto_sum_nat
          refine hlim_sub.congr fun K ↦ ?_
          have hsplit_sum := hsumC.sum_add_tsum_nat_add K
          have heq_add : (∑ j ∈ Finset.range K, μ (j + 1) * C) +
              (∑' j : ℕ, μ (j + K + 1) * C) = ∑' j : ℕ, μ (j + 1) * C := by
            convert hsplit_sum using 2
          linarith
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 htail_tendsto η hη
        have hK_lt : (∑' j : ℕ, μ (j + K + 1) * C) < η := by
          have hnn : 0 ≤ ∑' j : ℕ, μ (j + K + 1) * C :=
            tsum_nonneg fun j ↦ mul_nonneg (hμ0 _) hC0
          simpa [Real.dist_eq, abs_of_nonneg hnn] using hK K le_rfl
        obtain ⟨N_ν, hN_ν⟩ := Metric.tendsto_atTop.1 hν_sum.tendsto_atTop_zero η hη
        refine ⟨max (N_ν + 1) (N_r + K), fun n hn ↦ ?_⟩
        have hn_ν : N_ν + 1 ≤ n := le_trans (le_max_left _ _) hn
        have hn_rK : N_r + K ≤ n := le_trans (le_max_right _ _) hn
        have hν_small : ν n ≤ η := by
          have heq : ν n = ν ((n - 1) + 1) := by congr 1; omega
          rw [heq]
          have h1 := hN_ν (n - 1) (by omega)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hν0 _)] at h1
          exact h1.le
        have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 K ∪ Finset.Icc (K + 1) n := by
          intro k hk
          rcases Finset.mem_Icc.1 hk with ⟨hk1, hkn⟩
          by_cases hkK : k ≤ K
          · exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨hk1, hkK⟩)
          · exact Finset.mem_union_right _ (Finset.mem_Icc.2 ⟨by omega, hkn⟩)
        have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) n) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          have := (Finset.mem_Icc.1 hk1).2
          have := (Finset.mem_Icc.1 hk2).1
          omega
        have hsplit : (∑ k ∈ Finset.Icc 1 n, μ k * Y (n - k)) ≤
            (∑ k ∈ Finset.Icc 1 K, μ k * Y (n - k)) +
            (∑ k ∈ Finset.Icc (K + 1) n, μ k * Y (n - k)) := by
          calc ∑ k ∈ Finset.Icc 1 n, μ k * Y (n - k)
              ≤ ∑ k ∈ Finset.Icc 1 K ∪ Finset.Icc (K + 1) n, μ k * Y (n - k) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
                  mul_nonneg (hμ0 k) (hY0 _)
            _ = _ := Finset.sum_union hdisj
        have hhead : (∑ k ∈ Finset.Icc 1 K, μ k * Y (n - k)) ≤ M * B r := by
          have hμK : (∑ k ∈ Finset.Icc 1 K, μ k) ≤ M := by
            rw [sum_Icc_one_eq_sum_range]
            exact hμ_sum.sum_le_tsum (Finset.range K) (fun j _ ↦ hμ0 (j + 1))
          calc ∑ k ∈ Finset.Icc 1 K, μ k * Y (n - k)
              ≤ ∑ k ∈ Finset.Icc 1 K, μ k * B r :=
                Finset.sum_le_sum fun k hk ↦
                  mul_le_mul_of_nonneg_left
                    (hN_r (n - k) (by have := (Finset.mem_Icc.1 hk).2; omega)) (hμ0 k)
            _ = (∑ k ∈ Finset.Icc 1 K, μ k) * B r := (Finset.sum_mul _ _ _).symm
            _ ≤ M * B r := mul_le_mul_of_nonneg_right hμK (hB0 r)
        have htail : (∑ k ∈ Finset.Icc (K + 1) n, μ k * Y (n - k)) ≤ η := by
          have hsumC : Summable fun j : ℕ ↦ μ (j + K + 1) * C := by
            have := (hμ_sum.mul_right C).comp_injective
              (fun a b (hab : a + K = b + K) ↦ Nat.add_right_cancel hab)
            refine this.congr fun j ↦ ?_
            dsimp
          calc ∑ k ∈ Finset.Icc (K + 1) n, μ k * Y (n - k)
              ≤ ∑ k ∈ Finset.Icc (K + 1) n, μ k * C :=
                Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hYC _) (hμ0 k)
            _ = ∑ j ∈ Finset.range (n - K), μ (j + K + 1) * C := by
                rcases le_or_gt (K + 1) n with hKn | hKn
                · rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
                  have hsub_len : Order.succ n - (K + 1) = n - K := by
                    rw [Order.succ_eq_add_one]; omega
                  rw [hsub_len]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  ring_nf
                · have h1 : Finset.Icc (K + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
                  have h2 : n - K = 0 := by omega
                  simp [h1, h2]
            _ ≤ ∑' j : ℕ, μ (j + K + 1) * C :=
                hsumC.sum_le_tsum _ (fun j _ ↦ mul_nonneg (hμ0 _) hC0)
            _ ≤ η := hK_lt.le
        have hB_succ : B (r + 1) = M * B r + 2 * η := by
          dsimp [B, q, η]
          rw [pow_succ]
          ring
        calc Y n ≤ ν n + ∑ k ∈ Finset.Icc 1 n, μ k * Y (n - k) := hrec n (by omega)
          _ ≤ η + (M * B r + η) := add_le_add hν_small (hsplit.trans (add_le_add hhead htail))
          _ = M * B r + 2 * η := by ring
          _ = B (r + 1) := hB_succ.symm
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB_tendsto : Tendsto B atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul (tendsto_const_nhds (x := C))
    rwa [zero_mul] at h1
  obtain ⟨r, hr⟩ := Metric.tendsto_atTop.1 hB_tendsto ε hε
  obtain ⟨N, hN⟩ := hB_bound r
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hY0 n)]
  have hBr_lt : B r < ε := by
    have h1 := hr r le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hB0 r)] at h1
  exact (hN n hn).trans_lt hBr_lt

/-! ## Section 6.2: Lower bound $X_n \le C \, X_{n + m + 1, \ostar}$ (Lemma 6.3) -/

/-- Single-step area lower bound: $\mathrm{area}(\Delta_{j\underline{i}}) \ge \frac{1}{8}
\mathrm{area}(\Delta_{\underline{i}})$. -/
private lemma eighth_mul_wordArea_le_cons (j : Fin 3) {n : ℕ} (w : Fin n → Fin 3) :
    (1 / 8 : ℝ) * wordArea w ≤ wordArea (Fin.cons j w) := by
  rw [wordArea_cons]
  refine mul_le_mul_of_nonneg_right ?_ (wordArea_pos w).le
  rw [Fin.prod_univ_three]
  have hhalf : ∀ r : Fin 3, (1 / 2 : ℝ) ≤ (2 - wordMap w (simplexVertex r) j)⁻¹ := by
    intro r
    have hx := wordMap_mem_stdSimplex3 w (simplexVertex_mem_stdSimplex3 r)
    have hpos := two_sub_coord_pos hx j
    have hle : 2 - wordMap w (simplexVertex r) j ≤ 2 := by
      linarith [hx.1 j]
    rw [one_div]
    exact inv_anti₀ hpos hle
  have h012 : (1 / 2 : ℝ) * (1 / 2) * (1 / 2) = 1 / 8 := by norm_num
  rw [← h012]
  have hnn0 : 0 ≤ (2 - wordMap w (simplexVertex 0) j)⁻¹ := inv_nonneg.2
    (two_sub_coord_pos (wordMap_mem_stdSimplex3 w (simplexVertex_mem_stdSimplex3 0)) j).le
  have hnn1 : 0 ≤ (2 - wordMap w (simplexVertex 1) j)⁻¹ := inv_nonneg.2
    (two_sub_coord_pos (wordMap_mem_stdSimplex3 w (simplexVertex_mem_stdSimplex3 1)) j).le
  have h01 := mul_le_mul (hhalf 0) (hhalf 1) (by norm_num) hnn0
  exact mul_le_mul h01 (hhalf 2) (by norm_num) (mul_nonneg hnn0 hnn1)

/-- Uniform bilipschitz lower bound for $T_j$ on $\Delta$:
$\mathrm{dist}(x, y) \le 9\,\mathrm{dist}(T_j(x), T_j(y))$ for all $x, y \in \Delta$. -/
private lemma dist_le_nine_mul_dist_rauzyMap (j : Fin 3) {x y : Vec3}
    (hx : x ∈ stdSimplex3) (hy : y ∈ stdSimplex3) :
    dist x y ≤ 9 * dist (rauzyMap j x) (rauzyMap j y) := by
  set u := rauzyMap j x
  set v := rauzyMap j y
  have h2x : 1 ≤ 2 - x j ∧ 2 - x j ≤ 2 := ⟨one_le_two_sub_coord hx j, two_sub_coord_le_two hx j⟩
  have h2y : 1 ≤ 2 - y j ∧ 2 - y j ≤ 2 := ⟨one_le_two_sub_coord hy j, two_sub_coord_le_two hy j⟩
  have hv_mem : v ∈ stdSimplex3 := rauzyMap_mem_stdSimplex3 j hy
  have huj : u j = (2 - x j)⁻¹ := rauzyMap_apply_self j x
  have hvj : v j = (2 - y j)⁻¹ := rauzyMap_apply_self j y
  have hdiff_j_eq : (x j - y j) = (2 - x j) * (2 - y j) * (u j - v j) := by
    rw [huj, hvj]
    have hnx : 2 - x j ≠ 0 := by linarith
    have hny : 2 - y j ≠ 0 := by linarith
    field_simp [hnx, hny]
    ring
  have hdiff_j : (x j - y j) ^ 2 ≤ 16 * (u j - v j) ^ 2 := by
    have hprod_le : 0 ≤ (2 - x j) * (2 - y j) ∧ (2 - x j) * (2 - y j) ≤ 4 :=
      ⟨mul_nonneg (by linarith) (by linarith), by nlinarith⟩
    have hsq : ((2 - x j) * (2 - y j)) ^ 2 ≤ 16 := by nlinarith
    calc (x j - y j) ^ 2 = ((2 - x j) * (2 - y j)) ^ 2 * (u j - v j) ^ 2 := by
          rw [hdiff_j_eq]; ring
      _ ≤ 16 * (u j - v j) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hdiff_ne : ∀ i : Fin 3, i ≠ j →
      (x i - y i) ^ 2 ≤ 32 * ((u i - v i) ^ 2 + (u j - v j) ^ 2) := by
    intro i hij
    have hui : u i = x i * (2 - x j)⁻¹ := rauzyMap_apply_of_ne hij x
    have hvi : v i = y i * (2 - y j)⁻¹ := rauzyMap_apply_of_ne hij y
    have hxi : x i = (2 - x j) * u i := by
      rw [hui]
      have hnx : 2 - x j ≠ 0 := by linarith
      field_simp [hnx]
    have hyi : y i = (2 - y j) * v i := by
      rw [hvi]
      have hny : 2 - y j ≠ 0 := by linarith
      field_simp [hny]
    have heq : x i - y i = (2 - x j) * (u i - v i) - (x j - y j) * v i := by
      rw [hxi, hyi]; ring
    have hvi_b : 0 ≤ v i ∧ v i ≤ 1 := ⟨hv_mem.1 i, stdSimplex3_coord_le_one hv_mem i⟩
    have h1 : ((2 - x j) * (u i - v i)) ^ 2 ≤ 4 * (u i - v i) ^ 2 := by
      have hsq : (2 - x j) ^ 2 ≤ 4 := by nlinarith
      calc ((2 - x j) * (u i - v i)) ^ 2 = (2 - x j) ^ 2 * (u i - v i) ^ 2 := by ring
        _ ≤ 4 * (u i - v i) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have h2 : ((x j - y j) * v i) ^ 2 ≤ 16 * (u j - v j) ^ 2 := by
      have hvi_sq : v i ^ 2 ≤ 1 := by nlinarith
      calc ((x j - y j) * v i) ^ 2 = (x j - y j) ^ 2 * v i ^ 2 := by ring
        _ ≤ 16 * (u j - v j) ^ 2 * 1 := mul_le_mul hdiff_j hvi_sq (sq_nonneg _) (by positivity)
        _ = 16 * (u j - v j) ^ 2 := mul_one _
    have h3 : (x i - y i) ^ 2 ≤
        2 * (((2 - x j) * (u i - v i)) ^ 2 + ((x j - y j) * v i) ^ 2) := by
      rw [heq]
      nlinarith [sq_nonneg ((2 - x j) * (u i - v i) + (x j - y j) * v i)]
    linarith [sq_nonneg (u i - v i)]
  have hnorm_sq : dist x y ^ 2 ≤ (9 * dist u v) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj_cases with rfl | rfl | rfl
    · have h1 := hdiff_ne 1 (by decide); have h2 := hdiff_ne 2 (by decide); nlinarith
    · have h0 := hdiff_ne 0 (by decide); have h2 := hdiff_ne 2 (by decide); nlinarith
    · have h0 := hdiff_ne 0 (by decide); have h1 := hdiff_ne 1 (by decide); nlinarith
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := u) (y := v)]

/-- Single-step diameter lower bound: $\mathrm{diam}(\Delta_{j\underline{i}}) \ge \frac{1}{9}
\mathrm{diam}(\Delta_{\underline{i}})$. -/
private lemma ninth_mul_wordDiam_le_cons (j : Fin 3) {n : ℕ} (w : Fin n → Fin 3) :
    (1 / 9 : ℝ) * wordDiam w ≤ wordDiam (Fin.cons j w) := by
  have hsub : rauzyMap j '' wordSimplex w ⊆ wordSimplex (Fin.cons j w) := by
    rintro _ ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, (wordMap_cons j w y).symm⟩
  have hle_diam : Metric.diam (rauzyMap j '' wordSimplex w) ≤ wordDiam (Fin.cons j w) :=
    Metric.diam_mono hsub (isCompact_wordSimplex _).isBounded
  have hdiam_w : wordDiam w ≤ 9 * Metric.diam (rauzyMap j '' wordSimplex w) := by
    rw [wordDiam_def]
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    have hdist := dist_le_nine_mul_dist_rauzyMap j
      (wordSimplex_subset_stdSimplex3 w hx) (wordSimplex_subset_stdSimplex3 w hy)
    have hbdd : Bornology.IsBounded (rauzyMap j '' wordSimplex w) :=
      ((isCompact_wordSimplex w).image_of_continuousOn
        ((continuousOn_rauzyMap j).mono (wordSimplex_subset_stdSimplex3 w))).isBounded
    have hmem : dist (rauzyMap j x) (rauzyMap j y) ≤ Metric.diam (rauzyMap j '' wordSimplex w) :=
      Metric.dist_le_diam_of_mem hbdd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    linarith
  linarith

private lemma wordArea_congr_len {a b : ℕ} (hab : a = b) (u : Fin a → Fin 3) (v : Fin b → Fin 3)
    (huv : ∀ i : Fin b, u ⟨i.val, by omega⟩ = v i) :
    wordArea u = wordArea v := by
  subst hab
  congr 1
  funext i
  exact huv i

private lemma wordDiam_congr_len {a b : ℕ} (hab : a = b) (u : Fin a → Fin 3) (v : Fin b → Fin 3)
    (huv : ∀ i : Fin b, u ⟨i.val, by omega⟩ = v i) :
    wordDiam u = wordDiam v := by
  subst hab
  congr 1
  funext i
  exact huv i

private lemma pow_eighth_mul_wordArea_le_append {r n : ℕ} (u : Fin r → Fin 3) (w : Fin n → Fin 3) :
    (1 / 8 : ℝ) ^ r * wordArea w ≤ wordArea (Fin.append u w) := by
  induction r with
  | zero =>
    have happ : wordArea (Fin.append u w) = wordArea w :=
      wordArea_congr_len (Nat.zero_add n) _ _ fun i ↦ by simp [Fin.append, Fin.addCases]
    simp [happ]
  | succ r ih =>
    have happ : wordArea (Fin.append u w) =
        wordArea (Fin.cons (u 0) (Fin.append (Fin.tail u) w)) := by
      refine wordArea_congr_len (by omega) _ _ fun i ↦ ?_
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro k
        simp only [Fin.cons_succ, Fin.append, Fin.addCases, Fin.val_succ, Nat.add_lt_add_iff_right]
        split_ifs with hk
        · rfl
        · simp only [Fin.subNat, eq_rec_constant]
          exact congrArg w (Fin.ext (by dsimp; omega))
    rw [happ, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (Fin.tail u)) (by norm_num)).trans
      (eighth_mul_wordArea_le_cons (u 0) _)

private lemma pow_ninth_mul_wordDiam_le_append {r n : ℕ} (u : Fin r → Fin 3) (w : Fin n → Fin 3) :
    (1 / 9 : ℝ) ^ r * wordDiam w ≤ wordDiam (Fin.append u w) := by
  induction r with
  | zero =>
    have happ : wordDiam (Fin.append u w) = wordDiam w :=
      wordDiam_congr_len (Nat.zero_add n) _ _ fun i ↦ by simp [Fin.append, Fin.addCases]
    simp [happ]
  | succ r ih =>
    have happ : wordDiam (Fin.append u w) =
        wordDiam (Fin.cons (u 0) (Fin.append (Fin.tail u) w)) := by
      refine wordDiam_congr_len (by omega) _ _ fun i ↦ ?_
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro k
        simp only [Fin.cons_succ, Fin.append, Fin.addCases, Fin.val_succ, Nat.add_lt_add_iff_right]
        split_ifs with hk
        · rfl
        · simp only [Fin.subNat, eq_rec_constant]
          exact congrArg w (Fin.ext (by dsimp; omega))
    rw [happ, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (Fin.tail u)) (by norm_num)).trans
      (ninth_mul_wordDiam_le_cons (u 0) _)

/-- **Lemma 6.3**: for $m \ge 2$ and $\delta \in (0, 1)$, there exists $C > 0$ such that
$X_n \le C \, X_{n + m + 1, \ostar}$ for all $n \ge 1$. -/
theorem X_total_le_const_mul_X_word_ostar {m : ℕ} (hm : 2 ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      X_total n δ ≤ C * X_word m (n + m + 1) δ (Sum.inl (ostarV hm)) := by
  have h8_pos : (0 : ℝ) < (1 / 8 : ℝ) ^ (m + 1) := by positivity
  have h9_pos : (0 : ℝ) < (1 / 9 : ℝ) ^ (m + 1) := by positivity
  let c₀ : ℝ := ((1 / 8 : ℝ) ^ (m + 1)) ^ δ * ((1 / 9 : ℝ) ^ (m + 1)) ^ (1 - δ)
  have hc₀_pos : 0 < c₀ := mul_pos (Real.rpow_pos_of_pos h8_pos _) (Real.rpow_pos_of_pos h9_pos _)
  refine ⟨c₀⁻¹, inv_pos.2 hc₀_pos, fun n _hn1 ↦ ?_⟩
  let emb : (Fin n → Fin 3) → (Fin (n + m + 1) → Fin 3) := fun w i ↦
    if h : i.val < m + 1 then ostarWord m ⟨i.val, h⟩ else w ⟨i.val - (m + 1), by omega⟩
  have hemb_inj : Set.InjOn emb ↑(Finset.univ : Finset (Fin n → Fin 3)) := by
    intro w₁ _ w₂ _ heq
    ext i
    have h1 := congrFun heq ⟨m + 1 + i.val, by omega⟩
    simp only [emb, show ¬(m + 1 + i.val < m + 1) by omega, ↓reduceDIte] at h1
    have hidx : (⟨m + 1 + i.val - (m + 1), by omega⟩ : Fin n) = i :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h1
    exact congrArg Fin.val h1
  have hemb_mem : ∀ w : Fin n → Fin 3,
      emb w ∈ Finset.univ.filter fun u ↦ u ∈ wordCyl m (n + m + 1) (ostarV hm) := by
    intro w
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, by omega, ⟨1, fun i ↦ ?_⟩⟩
    simp only [emb, ostarV_def, i.isLt, ↓reduceDIte, Equiv.Perm.coe_one, id_eq]
  have hemb_term : ∀ w : Fin n → Fin 3,
      c₀ * (wordArea w ^ δ * wordDiam w ^ (1 - δ)) ≤
        wordArea (emb w) ^ δ * wordDiam (emb w) ^ (1 - δ) := by
    intro w
    have harea_eq : wordArea (emb w) = wordArea (Fin.append (ostarWord m) w) := by
      refine wordArea_congr_len (by omega) _ _ fun i ↦ ?_
      simp only [emb, Fin.append, Fin.addCases]
      split_ifs with h1
      · rfl
      · simp only [Fin.subNat, eq_rec_constant]
        exact congrArg w (Fin.ext (by simp))
    have hdiam_eq : wordDiam (emb w) = wordDiam (Fin.append (ostarWord m) w) := by
      refine wordDiam_congr_len (by omega) _ _ fun i ↦ ?_
      simp only [emb, Fin.append, Fin.addCases]
      split_ifs with h1
      · rfl
      · simp only [Fin.subNat, eq_rec_constant]
        exact congrArg w (Fin.ext (by simp))
    rw [harea_eq, hdiam_eq]
    have ha := Real.rpow_le_rpow (mul_nonneg h8_pos.le (wordArea_pos w).le)
      (pow_eighth_mul_wordArea_le_append (ostarWord m) w) hδ0.le
    have hd := Real.rpow_le_rpow (mul_nonneg h9_pos.le (wordDiam_nonneg w))
      (pow_ninth_mul_wordDiam_le_append (ostarWord m) w) (show (0 : ℝ) ≤ 1 - δ by linarith)
    rw [Real.mul_rpow h8_pos.le (wordArea_pos w).le] at ha
    rw [Real.mul_rpow h9_pos.le (wordDiam_nonneg w)] at hd
    calc c₀ * (wordArea w ^ δ * wordDiam w ^ (1 - δ))
        = (((1 / 8 : ℝ) ^ (m + 1)) ^ δ * wordArea w ^ δ) *
            (((1 / 9 : ℝ) ^ (m + 1)) ^ (1 - δ) * wordDiam w ^ (1 - δ)) := by
          dsimp [c₀]; ring
      _ ≤ wordArea (Fin.append (ostarWord m) w) ^ δ *
            wordDiam (Fin.append (ostarWord m) w) ^ (1 - δ) :=
          mul_le_mul ha hd
            (mul_nonneg (Real.rpow_nonneg h9_pos.le _) (Real.rpow_nonneg (wordDiam_nonneg w) _))
            (Real.rpow_nonneg (wordArea_pos _).le _)
  have hsum_le : c₀ * X_total n δ ≤ X_word m (n + m + 1) δ (Sum.inl (ostarV hm)) := by
    calc c₀ * X_total n δ
        = ∑ w : Fin n → Fin 3, c₀ * (wordArea w ^ δ * wordDiam w ^ (1 - δ)) := by
          simp only [X_total_def, Finset.mul_sum]
      _ ≤ ∑ w : Fin n → Fin 3, wordArea (emb w) ^ δ * wordDiam (emb w) ^ (1 - δ) :=
          Finset.sum_le_sum fun w _ ↦ hemb_term w
      _ = ∑ u ∈ Finset.univ.image emb, wordArea u ^ δ * wordDiam u ^ (1 - δ) :=
          (Finset.sum_image (f := fun u : Fin (n + m + 1) → Fin 3 ↦
            wordArea u ^ δ * wordDiam u ^ (1 - δ)) hemb_inj).symm
      _ ≤ X_word m (n + m + 1) δ (Sum.inl (ostarV hm)) := by
          simp only [X_word_def]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ ?_) (fun u _ _ ↦ ?_)
          · rcases Finset.mem_image.1 hu with ⟨w, _, rfl⟩
            exact hemb_mem w
          · exact mul_nonneg (Real.rpow_nonneg (wordArea_pos u).le _)
              (Real.rpow_nonneg (wordDiam_nonneg u) _)
  exact (le_inv_mul_iff₀ hc₀_pos).2 hsum_le

/-! ## Section 6.3: Unrolling inductive bounds and strict Theorem 6.2 -/

lemma matrixB_pow_nonneg (m : ℕ) (δ : ℝ) (k : ℕ) (a b : VSet m ⊕ Unit) :
    0 ≤ (matrixB m δ ^ k) a b := by
  induction k generalizing a b with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (ih a c) (matrixB_nonneg m δ c b)

lemma matrixB_pow_ostar_eq_zero {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (b : VSet m ⊕ Unit) :
    (matrixB m δ ^ k) (Sum.inl (ostarV hm)) b = 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 1 k', pow_succ', Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [matrixB_ostar_eq_zero hm, zero_mul]

/-- Unrolled Lemma 5.1: for $2 \le m \le k < n$ and $\delta \in (0, 1)$,
$X_{n, k} \le \left(\prod_{i=m}^{k-1} b_i\right) X_{n + m - k, m}$. -/
private lemma X_num_le_prod_seqB {m n k : ℕ} (_hm : 2 ≤ m) (hmk : m ≤ k) (hkn : k < n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    X_num n k δ ≤ (∏ i ∈ Finset.Ico m k, seqB δ i) * X_word m (n + m - k) δ (Sum.inr ()) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction r generalizing n with
  | zero =>
    have hidx : n + m - (m + 0) = n := by omega
    rw [hidx]
    simp [X_word_def, X_num_def]
  | succ r ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
    have h1 := X_num_succ_le (show 1 ≤ m + r by omega) (show m + r < n' by omega) hδ0 hδ1
    have h2 := ih (by omega) (show m + r < n' by omega)
    have hprod : (∏ i ∈ Finset.Ico m (m + (r + 1)), seqB δ i) =
        seqB δ (m + r) * ∏ i ∈ Finset.Ico m (m + r), seqB δ i := by
      have heq : m + (r + 1) = (m + r) + 1 := by omega
      rw [heq, Finset.prod_Ico_succ_top (by omega), mul_comm]
    have hidx : 1 + n' + m - (m + (r + 1)) = n' + m - (m + r) := by omega
    rw [hprod, hidx, mul_assoc]
    have h1' : X_num (1 + n') (m + (r + 1)) δ ≤ seqB δ (m + r) * X_num n' (m + r) δ := by
      have hn_eq : 1 + n' = n' + 1 := by omega
      have hk_eq : m + (r + 1) = m + r + 1 := by omega
      rw [hn_eq, hk_eq]
      exact h1
    exact h1'.trans (mul_le_mul_of_nonneg_left h2 (seqB_pos δ _).le)

/-- Unrolled Lemma 5.2(b): for $m \ge 2$, $\delta \in (0, 1)$, $N \ge m + 1$, and $s \ge 0$,
$$X_{N + s, m} \le \sum_{j=1}^s (B^j)_{m, \ostar} X_{N + s - j, \ostar} +
\sum_{u \ne \ostar} (B^s)_{m, u} X_{N, u}.$$ -/
private lemma X_word_m_le_sum_matrixB_aux {m : ℕ} (hm : 2 ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (s : ℕ) :
    ∀ N : ℕ, m + 1 ≤ N →
      X_word m (N + s) δ (Sum.inr ()) ≤
        (∑ j ∈ Finset.Icc 1 s,
          (matrixB m δ ^ j) (Sum.inr ()) (Sum.inl (ostarV hm)) *
            X_word m (N + s - j) δ (Sum.inl (ostarV hm))) +
        ∑ u : VSet m ⊕ Unit with u ≠ Sum.inl (ostarV hm),
          (matrixB m δ ^ s) (Sum.inr ()) u * X_word m N δ u := by
  induction s with
  | zero =>
    intro N _
    have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [add_zero, hemp, Finset.sum_empty, zero_add, pow_zero, Matrix.one_apply]
    have hne : (Sum.inr () : VSet m ⊕ Unit) ≠ Sum.inl (ostarV hm) := by intro h; cases h
    rw [Finset.sum_eq_single (Sum.inr ())]
    · simp
    · intro u _ hu
      simp [Ne.symm hu]
    · intro hmem
      exfalso; apply hmem
      simp [hne]
  | succ s ih =>
    intro N hN
    have hstep_u : ∀ u : VSet m ⊕ Unit, u ≠ Sum.inl (ostarV hm) →
        X_word m (N + 1) δ u ≤
          matrixB m δ u (Sum.inl (ostarV hm)) * X_word m N δ (Sum.inl (ostarV hm)) +
          ∑ w : VSet m ⊕ Unit with w ≠ Sum.inl (ostarV hm),
            matrixB m δ u w * X_word m N δ w := by
      intro u hu
      have h1 := X_word_other_succ_le hm (show m < N by omega) hδ0 hδ1 hu
      have hfull : (∑ w : VSet m ⊕ Unit, matrixB m δ u w * X_word m N δ w) =
          matrixB m δ u (Sum.inl (ostarV hm)) * X_word m N δ (Sum.inl (ostarV hm)) +
          ∑ w : VSet m ⊕ Unit with w ≠ Sum.inl (ostarV hm),
            matrixB m δ u w * X_word m N δ w := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Sum.inl (ostarV hm)))]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext w; simp [and_comm]
      rw [← hfull, Fintype.sum_sum_type]
      simpa using h1
    have hpow_step : ∀ w : VSet m ⊕ Unit,
        (∑ u : VSet m ⊕ Unit with u ≠ Sum.inl (ostarV hm),
          (matrixB m δ ^ s) (Sum.inr ()) u * matrixB m δ u w) =
        (matrixB m δ ^ (s + 1)) (Sum.inr ()) w := by
      intro w
      rw [pow_succ, Matrix.mul_apply,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Sum.inl (ostarV hm)))]
      rw [matrixB_ostar_eq_zero hm, mul_zero, zero_add]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u; simp [and_comm]
    have htail_bound :
        (∑ u : VSet m ⊕ Unit with u ≠ Sum.inl (ostarV hm),
          (matrixB m δ ^ s) (Sum.inr ()) u * X_word m (N + 1) δ u) ≤
        (matrixB m δ ^ (s + 1)) (Sum.inr ()) (Sum.inl (ostarV hm)) *
          X_word m N δ (Sum.inl (ostarV hm)) +
        ∑ w : VSet m ⊕ Unit with w ≠ Sum.inl (ostarV hm),
          (matrixB m δ ^ (s + 1)) (Sum.inr ()) w * X_word m N δ w := by
      have h1 : (∑ u : VSet m ⊕ Unit with u ≠ Sum.inl (ostarV hm),
          (matrixB m δ ^ s) (Sum.inr ()) u * X_word m (N + 1) δ u) ≤
        ∑ u : VSet m ⊕ Unit with u ≠ Sum.inl (ostarV hm),
          (matrixB m δ ^ s) (Sum.inr ()) u *
            (matrixB m δ u (Sum.inl (ostarV hm)) * X_word m N δ (Sum.inl (ostarV hm)) +
            ∑ w : VSet m ⊕ Unit with w ≠ Sum.inl (ostarV hm),
              matrixB m δ u w * X_word m N δ w) := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        exact mul_le_mul_of_nonneg_left (hstep_u u (Finset.mem_filter.1 hu).2)
          (matrixB_pow_nonneg m δ s _ _)
      have h2 :
          (∑ u : VSet m ⊕ Unit with u ≠ Sum.inl (ostarV hm),
            (matrixB m δ ^ s) (Sum.inr ()) u *
              ∑ w : VSet m ⊕ Unit with w ≠ Sum.inl (ostarV hm),
                matrixB m δ u w * X_word m N δ w) =
          ∑ w : VSet m ⊕ Unit with w ≠ Sum.inl (ostarV hm),
            (matrixB m δ ^ (s + 1)) (Sum.inr ()) w * X_word m N δ w := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp_rw [← mul_assoc, ← Finset.sum_mul, hpow_step]
      refine h1.trans_eq ?_
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hpow_step, h2]
    have h_ih := ih (N + 1) (by omega)
    have heq_len : N + (s + 1) = (N + 1) + s := by omega
    rw [heq_len]
    have hidx1 : ∀ j, (N + 1) + s - j = N + (s + 1) - j := fun j ↦ by omega
    have hidx2 : N + (s + 1) - (s + 1) = N := by omega
    calc X_word m ((N + 1) + s) δ (Sum.inr ())
        ≤ (∑ j ∈ Finset.Icc 1 s,
            (matrixB m δ ^ j) (Sum.inr ()) (Sum.inl (ostarV hm)) *
              X_word m ((N + 1) + s - j) δ (Sum.inl (ostarV hm))) +
          ∑ u : VSet m ⊕ Unit with u ≠ Sum.inl (ostarV hm),
            (matrixB m δ ^ s) (Sum.inr ()) u * X_word m (N + 1) δ u := h_ih
      _ ≤ (∑ j ∈ Finset.Icc 1 s,
            (matrixB m δ ^ j) (Sum.inr ()) (Sum.inl (ostarV hm)) *
              X_word m (N + (s + 1) - j) δ (Sum.inl (ostarV hm))) +
          ((matrixB m δ ^ (s + 1)) (Sum.inr ()) (Sum.inl (ostarV hm)) *
            X_word m (N + (s + 1) - (s + 1)) δ (Sum.inl (ostarV hm)) +
          ∑ w : VSet m ⊕ Unit with w ≠ Sum.inl (ostarV hm),
            (matrixB m δ ^ (s + 1)) (Sum.inr ()) w * X_word m N δ w) := by
          refine add_le_add (Finset.sum_congr rfl fun j _ ↦ ?_).le ?_
          · rw [hidx1 j]
          · simpa only [hidx2] using htail_bound
      _ = (∑ j ∈ Finset.Icc 1 (s + 1),
            (matrixB m δ ^ j) (Sum.inr ()) (Sum.inl (ostarV hm)) *
              X_word m (N + 1 + s - j) δ (Sum.inl (ostarV hm))) +
          ∑ w : VSet m ⊕ Unit with w ≠ Sum.inl (ostarV hm),
            (matrixB m δ ^ (s + 1)) (Sum.inr ()) w * X_word m N δ w := by
          rw [← add_assoc, Finset.sum_Icc_succ_top (by omega)]
          simp_rw [hidx1]

lemma X_word_m_le_sum_matrixB {m : ℕ} (hm : 2 ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (s : ℕ) :
    X_word m (m + 1 + s) δ (Sum.inr ()) ≤
      (∑ j ∈ Finset.Icc 1 s,
        (matrixB m δ ^ j) (Sum.inr ()) (Sum.inl (ostarV hm)) *
          X_word m (m + 1 + s - j) δ (Sum.inl (ostarV hm))) +
      ∑ u : VSet m ⊕ Unit with u ≠ Sum.inl (ostarV hm),
        (matrixB m δ ^ s) (Sum.inr ()) u * X_word m (m + 1) δ u :=
  X_word_m_le_sum_matrixB_aux hm hδ0 hδ1 s (m + 1) le_rfl

/-- Strict inequality case of Theorem 6.2 for $\delta \in (0, 1)$, assuming summability of
$(B^s)_{m, u}$ for all $u$. -/
theorem dimH_rauzyGasket_le_of_matrixB_strict_aux {m : ℕ} (hm : 2 ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hB_sum : Summable fun j : ℕ ↦
      (matrixB m δ ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV hm)))
    (hB_all : ∀ u : VSet m ⊕ Unit, Summable fun s : ℕ ↦ (matrixB m δ ^ s) (Sum.inr ()) u)
    (hAB_sum : Summable fun r : ℕ ↦
      seqA δ (m + r) * ∏ i ∈ Finset.Ico m (m + r), seqB δ i)
    (hprod_lt :
      (∑' j : ℕ, (matrixB m δ ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV hm))) *
        (∑' r : ℕ, seqA δ (m + r) * ∏ i ∈ Finset.Ico m (m + r), seqB δ i) < 1) :
    dimH rauzyGasket ≤ ENNReal.ofReal (1 + δ) := by
  let P : ℕ → ℝ := fun r ↦ seqA δ (m + r) * ∏ i ∈ Finset.Ico m (m + r), seqB δ i
  let Q : ℕ → ℝ := fun j ↦ (matrixB m δ ^ (j + 1)) (Sum.inr ()) (Sum.inl (ostarV hm))
  let R : ℕ → ℝ := fun d ↦
    ∑ u : VSet m ⊕ Unit with u ≠ Sum.inl (ostarV hm),
      (matrixB m δ ^ d) (Sum.inr ()) u * X_word m (m + 1) δ u
  let Y : ℕ → ℝ := fun n ↦ X_word m (n + m + 1) δ (Sum.inl (ostarV hm))
  let μ : ℕ → ℝ := fun t ↦
    if t < 2 then 0 else ∑ r ∈ Finset.range (t - 1), P r * Q (t - 2 - r)
  let ν : ℕ → ℝ := fun n ↦
    seqC (n + m) δ + ∑ r ∈ Finset.range n, P r * R (n - 1 - r)
  have hP0 : ∀ r, 0 ≤ P r := fun r ↦
    mul_nonneg (seqA_pos δ _).le (Finset.prod_nonneg fun _ _ ↦ (seqB_pos δ _).le)
  have hQ0 : ∀ j, 0 ≤ Q j := fun j ↦ matrixB_pow_nonneg m δ (j + 1) _ _
  have hR0 : ∀ d, 0 ≤ R d := fun d ↦
    Finset.sum_nonneg fun u _ ↦
      mul_nonneg (matrixB_pow_nonneg m δ d _ _) (X_word_nonneg m (m + 1) δ u)
  have hY0 : ∀ n, 0 ≤ Y n := fun n ↦ X_word_nonneg m _ δ _
  have hμ0 : ∀ t, 0 ≤ μ t := fun t ↦ by
    dsimp only [μ]
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hP0 r) (hQ0 _)
  have hν0 : ∀ n, 0 ≤ ν n := fun n ↦
    add_nonneg (seqC_nonneg _ _) (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hP0 r) (hR0 _))
  have hμ_two_add : ∀ t₀ : ℕ, μ (t₀ + 2) = ∑ r ∈ Finset.range (t₀ + 1), P r * Q (t₀ - r) := by
    intro t₀
    dsimp only [μ]
    simp [show ¬(t₀ + 2 < 2) by omega]
  have hμ_shift_sum : Summable fun t₀ : ℕ ↦ μ (t₀ + 2) := by
    simp_rw [hμ_two_add]
    exact summable_sum_mul_range_of_summable_norm'
      (hAB_sum.congr fun r ↦ (Real.norm_of_nonneg (hP0 r)).symm) hAB_sum
      (hB_sum.congr fun j ↦ (Real.norm_of_nonneg (hQ0 j)).symm) hB_sum
  have hμ_sum : Summable fun t : ℕ ↦ μ (t + 1) := by
    rw [← summable_nat_add_iff 1]
    exact hμ_shift_sum
  have hμ_lt : (∑' t : ℕ, μ (t + 1)) < 1 := by
    have hsplit := hμ_sum.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one] at hsplit
    have hμ1 : μ 1 = 0 := by simp [μ]
    rw [← hsplit, hμ1, zero_add]
    have hshift : (∑' t₀ : ℕ, μ (t₀ + 1 + 1)) = ∑' t₀ : ℕ, μ (t₀ + 2) := by
      refine tsum_congr fun t₀ ↦ ?_
      congr 1
    rw [hshift]
    simp_rw [hμ_two_add]
    rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (hAB_sum.congr fun r ↦ (Real.norm_of_nonneg (hP0 r)).symm)
      (hB_sum.congr fun j ↦ (Real.norm_of_nonneg (hQ0 j)).symm), mul_comm]
    exact hprod_lt
  have hR_sum : Summable R := by
    have hTerm : ∀ u : VSet m ⊕ Unit,
        Summable fun d ↦ (matrixB m δ ^ d) (Sum.inr ()) u * X_word m (m + 1) δ u := fun u ↦
      (hB_all u).mul_right _
    exact summable_sum fun u _ ↦ hTerm u
  have hν_sum : Summable fun s : ℕ ↦ ν (s + 1) := by
    have hC_shift : Summable fun s : ℕ ↦ seqC (s + 1 + m) δ := by
      have := (summable_seqC hδ0 hδ1).comp_injective
        (fun a b (hab : a + (1 + m) = b + (1 + m)) ↦ Nat.add_right_cancel hab)
      refine this.congr fun s ↦ ?_
      dsimp; ring_nf
    have hPR : Summable fun s : ℕ ↦ ∑ r ∈ Finset.range (s + 1), P r * R (s - r) :=
      summable_sum_mul_range_of_summable_norm'
        (hAB_sum.congr fun r ↦ (Real.norm_of_nonneg (hP0 r)).symm) hAB_sum
        (hR_sum.congr fun d ↦ (Real.norm_of_nonneg (hR0 d)).symm) hR_sum
    refine (hC_shift.add hPR).congr fun s ↦ ?_
    simp [ν]
  have hrec : ∀ n : ℕ, 1 ≤ n → Y n ≤ ν n + ∑ t ∈ Finset.Icc 1 n, μ t * Y (n - t) := by
    intro n hn1
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn1
    rw [add_comm]
    have hstep_ostar :
        Y (s + 1) ≤ seqC (s + m + 1) δ +
          ∑ r ∈ Finset.range (s + 1), seqA δ (m + r) * X_num (s + m + 1) (m + r) δ := by
      have hlen : (s + 1) + m + 1 = (s + m + 1) + 1 := by omega
      dsimp only [Y]
      rw [hlen]
      refine (X_word_ostar_succ_le hm (show m < s + m + 1 by omega) hδ0 hδ1).trans_eq ?_
      congr 1
      rw [Finset.sum_Ico_eq_sum_range]
      have hsub : s + m + 1 - m = s + 1 := by omega
      rw [hsub]
    have hterm_r : ∀ r ∈ Finset.range (s + 1),
        seqA δ (m + r) * X_num (s + m + 1) (m + r) δ ≤
          (∑ j' ∈ Finset.range (s - r), P r * Q j' * Y (s - 1 - (r + j'))) + P r * R (s - r) := by
      intro r hr
      have hrs : r ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      have h1 : X_num (s + m + 1) (m + r) δ ≤
          (∏ i ∈ Finset.Ico m (m + r), seqB δ i) *
            X_word m (m + 1 + (s - r)) δ (Sum.inr ()) := by
        have hidx : s + m + 1 + m - (m + r) = m + 1 + (s - r) := by omega
        rw [← hidx]
        exact X_num_le_prod_seqB hm (by omega) (by omega) hδ0 hδ1
      have h2 : X_word m (m + 1 + (s - r)) δ (Sum.inr ()) ≤
          (∑ j' ∈ Finset.range (s - r), Q j' * Y (s - 1 - (r + j'))) + R (s - r) := by
        refine (X_word_m_le_sum_matrixB hm hδ0 hδ1 (s - r)).trans_eq ?_
        congr 1
        rw [sum_Icc_one_eq_sum_range]
        refine Finset.sum_congr rfl fun j' hj' ↦ ?_
        have hj'lt : j' < s - r := Finset.mem_range.1 hj'
        have hidx : m + 1 + (s - r) - (j' + 1) = (s - 1 - (r + j')) + m + 1 := by
          have h1 : m + 1 + (s - r) - (j' + 1) = (s - r - j' - 1) + m + 1 := by
            rw [Nat.add_sub_assoc (show j' + 1 ≤ s - r by omega),
              ← Nat.sub_add_eq (s - r) j' 1]
            ring
          have h2 : s - 1 - (r + j') = s - r - j' - 1 := by
            rw [Nat.sub_right_comm, ← Nat.sub_add_eq s r j']
          rw [h1, h2]
        simp only [Q, Y, hidx]
      calc seqA δ (m + r) * X_num (s + m + 1) (m + r) δ
          ≤ seqA δ (m + r) * ((∏ i ∈ Finset.Ico m (m + r), seqB δ i) *
              X_word m (m + 1 + (s - r)) δ (Sum.inr ())) :=
            mul_le_mul_of_nonneg_left h1 (seqA_pos δ _).le
        _ = P r * X_word m (m + 1 + (s - r)) δ (Sum.inr ()) := by
            dsimp only [P]; ring
        _ ≤ P r * ((∑ j' ∈ Finset.range (s - r), Q j' * Y (s - 1 - (r + j'))) + R (s - r)) :=
            mul_le_mul_of_nonneg_left h2 (hP0 r)
        _ = (∑ j' ∈ Finset.range (s - r), P r * Q j' * Y (s - 1 - (r + j'))) + P r * R (s - r) := by
            rw [mul_add, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j' _ ↦ by ring
    have hdbl :
        (∑ r ∈ Finset.range (s + 1),
          ∑ j' ∈ Finset.range (s - r), P r * Q j' * Y (s - 1 - (r + j'))) ≤
        ∑ t ∈ Finset.Icc 1 (s + 1), μ t * Y ((s + 1) - t) := by
      let Ω := (Finset.range (s + 1)).sigma fun r ↦ Finset.range (s - r)
      have hmaps : ∀ p ∈ Ω, p.1 + p.2 ∈ Finset.range s := by
        intro p hp
        rcases Finset.mem_sigma.1 hp with ⟨hr, hj⟩
        rw [Finset.mem_range] at hr hj ⊢
        omega
      calc (∑ r ∈ Finset.range (s + 1),
              ∑ j' ∈ Finset.range (s - r), P r * Q j' * Y (s - 1 - (r + j')))
          = ∑ p ∈ Ω, (fun r j' ↦ P r * Q j' * Y (s - 1 - (r + j'))) p.1 p.2 := by
            dsimp only [Ω]
            rw [Finset.sum_sigma']
        _ = ∑ t₀ ∈ Finset.range s,
              ∑ p ∈ Ω.filter (fun p ↦ p.1 + p.2 = t₀),
                P p.1 * Q p.2 * Y (s - 1 - (p.1 + p.2)) :=
            (Finset.sum_fiberwise_of_maps_to hmaps _).symm
        _ = ∑ t₀ ∈ Finset.range s, μ (t₀ + 2) * Y (s - 1 - t₀) := by
            refine Finset.sum_congr rfl fun t₀ ht₀ ↦ ?_
            have ht₀_lt : t₀ < s := Finset.mem_range.1 ht₀
            rw [hμ_two_add, Finset.sum_mul]
            refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
            · intro p hp
              rcases Finset.mem_filter.1 hp with ⟨_, heq⟩
              rw [Finset.mem_range]; omega
            · intro p₁ hp₁ p₂ hp₂ hfst
              rcases Finset.mem_filter.1 hp₁ with ⟨_, heq₁⟩
              rcases Finset.mem_filter.1 hp₂ with ⟨_, heq₂⟩
              exact Sigma.ext hfst (heq_of_eq (by omega))
            · intro r hr
              have hrt : r ≤ t₀ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
              have h1 : r < s + 1 := by omega
              have h2 : t₀ - r < s - r := by omega
              refine ⟨⟨r, t₀ - r⟩, Finset.mem_filter.2 ⟨Finset.mem_sigma.2
                ⟨Finset.mem_range.2 h1, Finset.mem_range.2 h2⟩,
                show r + (t₀ - r) = t₀ by omega⟩, rfl⟩
            · intro p hp
              rcases Finset.mem_filter.1 hp with ⟨_, heq⟩
              have hp2 : p.2 = t₀ - p.1 := by omega
              rw [heq, hp2]
        _ ≤ ∑ t₀ ∈ Finset.range (s + 1), μ (t₀ + 1) * Y (s - t₀) := by
            cases s with
            | zero =>
              simp [mul_nonneg (hμ0 1) (hY0 0)]
            | succ s' =>
              rw [Finset.sum_range_succ' (fun t₀ ↦ μ (t₀ + 1) * Y (s' + 1 - t₀)) (s' + 1)]
              have h1 : (∑ k ∈ Finset.range (s' + 1), μ (k + 1 + 1) * Y (s' + 1 - (k + 1))) =
                  ∑ t₀ ∈ Finset.range (s' + 1), μ (t₀ + 2) * Y (s' + 1 - 1 - t₀) := by
                refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
                have hidx1 : t₀ + 1 + 1 = t₀ + 2 := by omega
                have hidx2 : s' + 1 - (t₀ + 1) = s' + 1 - 1 - t₀ := by omega
                rw [hidx1, hidx2]
              rw [h1]
              linarith [mul_nonneg (hμ0 (0 + 1)) (hY0 (s' + 1 - 0))]
        _ = ∑ t ∈ Finset.Icc 1 (s + 1), μ t * Y ((s + 1) - t) := by
            rw [sum_Icc_one_eq_sum_range]
            refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
            have hidx : (s + 1) - (t₀ + 1) = s - t₀ := by omega
            rw [hidx]
    calc Y (s + 1)
        ≤ seqC (s + m + 1) δ +
            ∑ r ∈ Finset.range (s + 1), seqA δ (m + r) * X_num (s + m + 1) (m + r) δ := hstep_ostar
      _ ≤ seqC (s + m + 1) δ +
            ∑ r ∈ Finset.range (s + 1),
              ((∑ j' ∈ Finset.range (s - r), P r * Q j' * Y (s - 1 - (r + j'))) +
                P r * R (s - r)) :=
          add_le_add_right (Finset.sum_le_sum hterm_r) _
      _ ≤ ν (s + 1) + ∑ t ∈ Finset.Icc 1 (s + 1), μ t * Y ((s + 1) - t) := by
          rw [Finset.sum_add_distrib]
          have hC_eq : seqC (s + m + 1) δ = seqC (s + 1 + m) δ := by congr 1; omega
          have hR_eq : (∑ x ∈ Finset.range (s + 1), P x * R (s - x)) =
              ∑ x ∈ Finset.range (s + 1), P x * R (s + 1 - 1 - x) :=
            Finset.sum_congr rfl fun x _ ↦ by congr 2
          dsimp only [ν]
          rw [hC_eq, hR_eq]
          linarith
  have hY_lim : Tendsto Y atTop (𝓝 0) :=
    renewal_tendsto_zero hY0 hμ0 hν0 hμ_sum hμ_lt hν_sum hrec
  obtain ⟨C, _hC_pos, hX_le⟩ := X_total_le_const_mul_X_word_ostar hm hδ0 hδ1
  have hX_lim : Tendsto (fun n ↦ X_total n δ) atTop (𝓝 0) := by
    have hCY_lim : Tendsto (fun n ↦ C * Y n) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := C)).mul hY_lim
      rwa [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hCY_lim (Eventually.of_forall fun n ↦ X_total_nonneg n δ) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hX_le n hn
  exact dimH_rauzyGasket_le_of_tendsto hδ0 hX_lim

end Papers.arxiv_2110_07264
