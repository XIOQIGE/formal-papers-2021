module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Huikang Liu, Zirui Zhou, Anthony
   Man-Cho So, "Optimal Non-Convex Exact Recovery in Stochastic Block Model via Projected Power
   Method", arXiv:2106.05644, https://arxiv.org/abs/2106.05644. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05644.Defs
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Moments.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Contraction Estimate, Binomial-Difference Tail, and Block-Gap Event

This module formalizes Lemmas `lem:contra`, `lem:tail-Bino`, and `lem:block-gap` from
Section 3.1 and Appendix B of `arXiv:2106.05644v1` (Wang–Liu–Zhou–So):

- **Contraction inequality (`frobenius_norm_mul_sub_le_of_isBalanced`)**: for
  `H ∈ discreteFeasibleSet n K`, `H* ∈ balancedClusteringMatrices n K`, permutation `Q`, and
  `‖H - H* Q‖_F ≤ ε √n` with `ε ∈ (0, 1 / √K)`, decomposes `H = (H* Q) Z + G` orthogonally
  via `Z = (1 / m) (H* Q)ᵀ H` (avoiding row-permutation WLOG reductions) and proves
  `‖A (H - H* Q)‖_F ≤ (4 ε n (p - q) / √K + spectralNorm Δ) ‖H - H* Q‖_F`.
- **Binomial-difference lower tail (`measureReal_sum_bernoulli_sub_le`)**: Chernoff upper bound on
  `P(∑ W_i - ∑ Z_i ≤ γ log n)` for independent `Bern(α log n / n)` and `Bern(β log n / n)` sums.
- **High-probability block-gap event (`block_gap_tail_le`, `block_gap_prob_ge`)**: explicit
  constants `ppmGamma` and `ppmC₂` showing `(A H*)_{ik} - (A H*)_{il} ≥ γ log n` simultaneously
  across all `k ≠ l` and `i ∈ I_k` with probability at least `1 - K n^{-c₂}`.

## Main declarations

- `Papers.arxiv_2106_05644.frobenius_norm_mul_sub_le_of_isBalanced`
- `Papers.arxiv_2106_05644.frobenius_norm_mul_sub_le_of_isBalanced_abs`
- `Papers.arxiv_2106_05644.measureReal_sum_bernoulli_sub_le`
- `Papers.arxiv_2106_05644.clusterPartition`
- `Papers.arxiv_2106_05644.ppmGamma`, `Papers.arxiv_2106_05644.ppmGamma_def`
- `Papers.arxiv_2106_05644.ppmC₂`, `Papers.arxiv_2106_05644.ppmC₂_def`
- `Papers.arxiv_2106_05644.block_gap_tail_le`, `Papers.arxiv_2106_05644.block_gap_prob_ge`

## Source correspondence

- `PPM.tex`,
  `\label{lem:block-gap}`.

## Formalization Notes

- In the proof of `\label{lem:block-gap}` (`PPM.tex`, line 1533), `γ (log α - log β) / K` appears as
  a typographical slip for `γ (log α - log β) / 2`; `ppmGamma` and `ppmC₂` follow the corrected
  exponent matching `\label{lem:tail-Bino}` and line 1517.
-/

public section

namespace Papers.arxiv_2106_05644

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius ProbabilityTheory

/-! ### Balanced Partition and Frobenius Inner-Product Helpers -/

section ContractionHelpers

/-- The community partition `{i : Fin n | Hstar i k = 1}` induced by a clustering matrix. -/
noncomputable def clusterPartition {n K : ℕ} (Hstar : Matrix (Fin n) (Fin K) ℝ) (k : Fin K) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ Hstar i k = 1

/-- Definitional unfolding of `clusterPartition`. -/
theorem clusterPartition_def {n K : ℕ} (Hstar : Matrix (Fin n) (Fin K) ℝ) (k : Fin K) :
    clusterPartition Hstar k = Finset.univ.filter fun i ↦ Hstar i k = 1 := by
  rfl

/-- Membership characterization for `clusterPartition`. -/
@[simp, grind =]
theorem mem_clusterPartition_iff {n K : ℕ} {Hstar : Matrix (Fin n) (Fin K) ℝ} {k : Fin K}
    {i : Fin n} :
    i ∈ clusterPartition Hstar k ↔ Hstar i k = 1 := by
  simp [clusterPartition_def]

/-- If `Hstar ∈ balancedClusteringMatrices n K` is built from partition `I`, then
`clusterPartition Hstar = I`. -/
theorem clusterPartition_eq_of_spec {n K : ℕ} {Hstar : Matrix (Fin n) (Fin K) ℝ}
    {I : Fin K → Finset (Fin n)} (hH : ∀ i k, Hstar i k = if i ∈ I k then 1 else 0) (k : Fin K) :
    clusterPartition Hstar k = I k := by
  ext i
  rw [mem_clusterPartition_iff, hH i k]
  split_ifs with hi
  · exact iff_of_true rfl hi
  · exact iff_of_false (by norm_num) hi

/-- Every `Hstar ∈ balancedClusteringMatrices n K` satisfies `K * (n / K) = n` and `K ∣ n`. -/
theorem dvd_of_mem_balancedClusteringMatrices {n K : ℕ} {Hstar : Matrix (Fin n) (Fin K) ℝ}
    (hH : Hstar ∈ balancedClusteringMatrices n K) : K ∣ n := by
  obtain ⟨I, hdisj, hunion, hcard, _⟩ := mem_balancedClusteringMatrices_iff.mp hH
  have hlen : n = ∑ k : Fin K, (I k).card := by
    calc
      n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
      _ = (Finset.univ.biUnion I).card := by rw [hunion]
      _ = ∑ k ∈ (Finset.univ : Finset (Fin K)), (I k).card :=
        Finset.card_biUnion fun k _ l _ hkl ↦ hdisj k l hkl
  have hsum : ∑ k : Fin K, (I k).card = K * (n / K) := by
    simp [hcard]
  exact ⟨n / K, hlen.trans hsum⟩

/-- For `Hstar ∈ balancedClusteringMatrices n K`, `((n / K : ℕ) : ℝ) * K = n`. -/
theorem div_mul_cast_eq_of_mem_balancedClusteringMatrices {n K : ℕ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} (hH : Hstar ∈ balancedClusteringMatrices n K) :
    ((n / K : ℕ) : ℝ) * (K : ℝ) = (n : ℝ) := by
  have hdvd : K ∣ n := dvd_of_mem_balancedClusteringMatrices hH
  exact_mod_cast Nat.div_mul_cancel hdvd

private theorem permMatrix_mul_transpose_self {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q.IsPermutationMatrix) : Q * Qᵀ = 1 := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def Q).mp hQ
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

private theorem permMatrix_transpose_mul_self {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q.IsPermutationMatrix) : Qᵀ * Q = 1 := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def Q).mp hQ
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

private theorem frobenius_inner_mul_left {l r c : ℕ} (A : Matrix (Fin l) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin c) ℝ) (C : Matrix (Fin l) (Fin c) ℝ) :
    ⟪A * B, C⟫_ℝ = ⟪B, Aᵀ * C⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    ∑ i : Fin l, ∑ j : Fin c, ∑ k : Fin r, A i k * B k j * C i j
        = ∑ i : Fin l, ∑ k : Fin r, ∑ j : Fin c, A i k * B k j * C i j :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin r, ∑ i : Fin l, ∑ j : Fin c, A i k * B k j * C i j := Finset.sum_comm
    _ = ∑ k : Fin r, ∑ j : Fin c, ∑ i : Fin l, B k j * (A i k * C i j) := by
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      refine Finset.sum_comm.trans ?_
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem frobenius_norm_mul_left_of_balanced {n K : ℕ} {HQ : Matrix (Fin n) (Fin K) ℝ}
    (hHQ : HQ ∈ discreteFeasibleSet n K) (M : Matrix (Fin K) (Fin K) ℝ) :
    ‖HQ * M‖ = Real.sqrt ((n / K : ℕ) : ℝ) * ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, frobenius_inner_mul_left, ← Matrix.mul_assoc,
    transpose_mul_self_of_mem_discreteFeasibleSet hHQ, Matrix.smul_mul, Matrix.one_mul,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem allOnes_mul_eq_of_colSum {n K : ℕ} {X : Matrix (Fin n) (Fin K) ℝ} {c : ℝ}
    (hcol : ∀ k, ∑ i, X i k = c) :
    Matrix.of (fun (_ _ : Fin n) ↦ (1 : ℝ)) * X = Matrix.of (fun _ _ ↦ c) := by
  ext i k
  simp [Matrix.mul_apply, hcol k]

private theorem frobenius_norm_le_sum_abs {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ) :
    ‖M‖ ≤ ∑ k : Fin K, ∑ l : Fin K, |M k l| := by
  have hnonneg : 0 ≤ ∑ k : Fin K, ∑ l : Fin K, |M k l| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) hnonneg).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  have hsum : ∑ k : Fin K, ∑ l : Fin K, M k l * M k l =
      ∑ x : Fin K × Fin K, |M x.1 x.2| ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sq_abs, sq]
  have hsum_abs : ∑ k : Fin K, ∑ l : Fin K, |M k l| = ∑ x : Fin K × Fin K, |M x.1 x.2| := by
    rw [Fintype.sum_prod_type]
  rw [hsum, hsum_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)

end ContractionHelpers

/-! ### Lemma `lem:contra` -/

section LemmaContra

/-- **Contraction helper (`lem:contra`, absolute-difference form)**: let `Δ = A - E[A]` and
`HQ = H* Q`. When `H* ∈ balancedClusteringMatrices n K`, `H ∈ discreteFeasibleSet n K`,
`Q.IsPermutationMatrix`, `p, q : ℝ`, `0 < ε < 1 / √K`, and `‖H - H* Q‖_F ≤ ε √n`,
`‖A (H - H* Q)‖_F ≤ (4 ε n / √K * |p - q| + spectralNorm Δ) ‖H - H* Q‖_F`. -/
theorem frobenius_norm_mul_sub_le_of_isBalanced_abs {n K : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {p q ε : ℝ}
    {Hstar H : Matrix (Fin n) (Fin K) ℝ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hHstar : Hstar ∈ balancedClusteringMatrices n K)
    (hH : H ∈ discreteFeasibleSet n K)
    (hQ : Q.IsPermutationMatrix)
    (hε0 : 0 < ε) (hε1 : ε < 1 / Real.sqrt K)
    (hdist : ‖H - Hstar * Q‖ ≤ ε * Real.sqrt n) :
    ‖A * (H - Hstar * Q)‖ ≤
      (4 * ε * n / Real.sqrt K * |p - q| +
        Matrix.spectralNorm (A - expectedSbmMatrix p q Hstar)) * ‖H - Hstar * Q‖ := by
  have hK_pos : 0 < K := by
    have hsqrt_pos : 0 < Real.sqrt K := by
      by_contra hle
      push Not at hle
      have h0 : Real.sqrt K = 0 := le_antisymm hle (Real.sqrt_nonneg _)
      rw [h0, div_zero] at hε1
      linarith
    exact Nat.pos_of_ne_zero fun hK0 ↦ by simp [hK0] at hsqrt_pos
  have hdvd : K ∣ n := dvd_of_mem_balancedClusteringMatrices hHstar
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hzero : H - Hstar * Q = 0 := by
      ext i k
      exact Fin.elim0 i
    rw [hzero, Matrix.mul_zero, norm_zero, mul_zero]
  set m : ℕ := n / K
  have hm_eq : K * m = n := Nat.mul_div_cancel' hdvd
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_zero, mul_zero] at hm_eq
    omega
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hn_cast : (n : ℝ) = (K : ℝ) * (m : ℝ) := by exact_mod_cast hm_eq.symm
  set HQ : Matrix (Fin n) (Fin K) ℝ := Hstar * Q
  have hHQ_mem : HQ ∈ discreteFeasibleSet n K :=
    mul_perm_mem_discreteFeasibleSet
      ((discreteFeasibleSet_eq_balancedClusteringMatrices n K).symm ▸ hHstar) hQ
  set Z : Matrix (Fin K) (Fin K) ℝ := ((1 : ℝ) / (m : ℝ)) • (HQᵀ * H)
  set G : Matrix (Fin n) (Fin K) ℝ := H - HQ * Z
  have hHQ_gram : HQᵀ * HQ = (m : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ) :=
    transpose_mul_self_of_mem_discreteFeasibleSet hHQ_mem
  have hHQ_G : HQᵀ * G = 0 := by
    dsimp [G]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hHQ_gram, Matrix.smul_mul, Matrix.one_mul]
    dsimp [Z]
    rw [smul_smul, mul_one_div_cancel hmR_pos.ne', one_smul, sub_self]
  have hHQ_outer : HQ * HQᵀ = Hstar * Hstarᵀ := by
    dsimp [HQ]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ,
      permMatrix_mul_transpose_self hQ, Matrix.one_mul]
  have hE_diff : expectedSbmMatrix p q Hstar * (H - HQ) =
      (((m : ℝ) * (p - q)) : ℝ) • (HQ * (Z - 1)) := by
    have hE1 : Matrix.of (fun (_ _ : Fin n) ↦ (1 : ℝ)) * (H - HQ) = 0 := by
      rw [Matrix.mul_sub,
        allOnes_mul_eq_of_colSum (mem_discreteFeasibleSet_iff.mp hH).2.1,
        allOnes_mul_eq_of_colSum (mem_discreteFeasibleSet_iff.mp hHQ_mem).2.1, sub_self]
    rw [expectedSbmMatrix_def, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hE1, smul_zero,
      zero_add, ← hHQ_outer, Matrix.mul_assoc, Matrix.mul_sub, hHQ_gram]
    have hZeq : HQᵀ * H = (m : ℝ) • Z := by
      dsimp [Z]
      rw [smul_smul, mul_one_div_cancel hmR_pos.ne', one_smul]
    rw [hZeq, ← smul_sub, Matrix.mul_smul, smul_smul, mul_comm (p - q) (m : ℝ)]
  have hZ_nonneg : ∀ k l, 0 ≤ Z k l := fun k l ↦ by
    simp only [Z, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    have h1 : 0 ≤ HQ i k := by
      rcases (mem_discreteFeasibleSet_iff.mp hHQ_mem).2.2 i k with h0 | h1 <;> linarith
    have h2 : 0 ≤ H i l := by
      rcases (mem_discreteFeasibleSet_iff.mp hH).2.2 i l with h0 | h1 <;> linarith
    exact mul_nonneg h1 h2
  have hZ_rowSum : ∀ k, ∑ l : Fin K, Z k l = 1 := fun k ↦ by
    dsimp [Z]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∑ i : Fin n, HQ i k * (∑ l : Fin K, H i l) = (m : ℝ) := by
      simp_rw [(mem_discreteFeasibleSet_iff.mp hH).1, mul_one]
      exact (mem_discreteFeasibleSet_iff.mp hHQ_mem).2.1 k
    have heq : ∑ x : Fin n, ∑ y : Fin K, HQ x k * H x y =
        ∑ i : Fin n, HQ i k * (∑ l : Fin K, H i l) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [heq, hinner, one_div_mul_cancel hmR_pos.ne']
  have hZ_le_one : ∀ k l, Z k l ≤ 1 := fun k l ↦ by
    have hle : Z k l ≤ ∑ l' : Fin K, Z k l' :=
      Finset.single_le_sum (fun l' _ ↦ hZ_nonneg k l') (Finset.mem_univ l)
    linarith [hZ_rowSum k]
  have hdiff_split : H - HQ = HQ * (Z - 1) + G := by
    dsimp [G]
    rw [Matrix.mul_sub, Matrix.mul_one]
    abel
  have horth_diff : ⟪HQ * (Z - 1), G⟫_ℝ = 0 := by
    rw [frobenius_inner_mul_left, hHQ_G, inner_zero_right]
  have hdiff_sq : ‖H - HQ‖ ^ 2 = (m : ℝ) * ‖Z - 1‖ ^ 2 + ‖G‖ ^ 2 := by
    rw [hdiff_split, norm_add_sq_real, horth_diff, mul_zero, add_zero,
      frobenius_norm_mul_left_of_balanced hHQ_mem, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg m)]
  have hG_sq_le : ‖G‖ ^ 2 ≤ ‖H - HQ‖ ^ 2 := by
    have hnonneg : 0 ≤ (m : ℝ) * ‖Z - 1‖ ^ 2 := mul_nonneg hmR_pos.le (sq_nonneg _)
    linarith
  have hG_sq_eq : ‖G‖ ^ 2 = (m : ℝ) * ((K : ℝ) - ∑ k : Fin K, ∑ l : Fin K, Z k l ^ 2) := by
    have horth_Z : ⟪HQ * Z, G⟫_ℝ = 0 := by
      rw [frobenius_inner_mul_left, hHQ_G, inner_zero_right]
    have hH_split : H = HQ * Z + G := by
      dsimp [G]
      abel
    have hH_sq : ‖H‖ ^ 2 = (m : ℝ) * ‖Z‖ ^ 2 + ‖G‖ ^ 2 := by
      conv_lhs => rw [hH_split]
      rw [norm_add_sq_real, horth_Z, mul_zero, add_zero,
        frobenius_norm_mul_left_of_balanced hHQ_mem, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg m)]
    have hH_norm : ‖H‖ ^ 2 = (n : ℝ) := by
      rw [frobenius_norm_of_mem_discreteFeasibleSet hH, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hZ_norm : ‖Z‖ ^ 2 = ∑ k : Fin K, ∑ l : Fin K, Z k l ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ (sq (Z k l)).symm
    rw [hH_norm, hZ_norm, hn_cast] at hH_sq
    linarith
  have hH_HQ_inner : ⟪H, HQ⟫_ℝ = (m : ℝ) * ∑ k : Fin K, Z k k := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Z, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, mul_one_div_cancel hmR_pos.ne', one_mul]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hdiff_trace : ‖H - HQ‖ ^ 2 = 2 * (m : ℝ) * ((K : ℝ) - ∑ k : Fin K, Z k k) := by
    have hH_norm : ‖H‖ ^ 2 = (n : ℝ) := by
      rw [frobenius_norm_of_mem_discreteFeasibleSet hH, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hHQ_norm : ‖HQ‖ ^ 2 = (n : ℝ) := by
      rw [frobenius_norm_of_mem_discreteFeasibleSet hHQ_mem, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [norm_sub_sq_real, hH_norm, hHQ_norm, hH_HQ_inner, hn_cast]
    ring
  have hZ_trace : (1 - ε ^ 2 / 2) * (K : ℝ) ≤ ∑ k : Fin K, Z k k := by
    have hsq : ‖H - HQ‖ ^ 2 ≤ (ε * Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), hn_cast, hdiff_trace] at hsq
    nlinarith
  have hε_sq : ε ^ 2 * (K : ℝ) < 1 := by
    have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK_pos)
    have hsq : ε ^ 2 < (1 / Real.sqrt K) ^ 2 :=
      pow_lt_pow_left₀ hε1 hε0.le two_ne_zero
    rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg K), lt_div_iff₀ (Nat.cast_pos.mpr hK_pos)]
      at hsq
    exact hsq
  have hZ_diag_half : ∀ l : Fin K, (1 / 2 : ℝ) ≤ Z l l := fun l ↦ by
    have hsplit : ∑ k : Fin K, Z k k = Z l l + ∑ k ∈ Finset.univ.erase l, Z k k := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ Z k k) (Finset.mem_univ l)]
    have herase_le : ∑ k ∈ Finset.univ.erase l, Z k k ≤ ((K - 1 : ℕ) : ℝ) := by
      calc
        ∑ k ∈ Finset.univ.erase l, Z k k ≤ ∑ _k ∈ Finset.univ.erase l, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ hZ_le_one k k
        _ = ((Finset.univ.erase l).card : ℝ) := by simp
        _ = ((K - 1 : ℕ) : ℝ) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ l), Fintype.card_fin]
    have hK_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hK_pos), Nat.cast_one]
    rw [hK_cast] at herase_le
    linarith
  have hG_lower : (1 / 2 : ℝ) * ∑ k : Fin K, (1 - Z k k) ≤ ‖G‖ ^ 2 / (m : ℝ) := by
    have hdiv : ‖G‖ ^ 2 / (m : ℝ) = (K : ℝ) - ∑ k : Fin K, ∑ l : Fin K, Z k l ^ 2 := by
      rw [hG_sq_eq, mul_div_cancel_left₀ _ hmR_pos.ne']
    rw [hdiv]
    have hdiag_split : ∑ k : Fin K, ∑ l : Fin K, Z k l ^ 2 =
        ∑ k : Fin K, Z k k ^ 2 + ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, Z k l ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun l ↦ Z k l ^ 2) (Finset.mem_univ k)]
    have hoff_le : ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, Z k l ^ 2 ≤
        ∑ k : Fin K, (1 - Z k k) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      calc
        ∑ l ∈ Finset.univ.erase k, Z k l ^ 2 ≤ ∑ l ∈ Finset.univ.erase k, Z k l := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          nlinarith [hZ_nonneg k l, hZ_le_one k l]
        _ = 1 - Z k k := by
          have hrow := hZ_rowSum k
          rw [← Finset.add_sum_erase Finset.univ (fun l ↦ Z k l) (Finset.mem_univ k)] at hrow
          linarith
    have hK_eq : (K : ℝ) = ∑ _k : Fin K, (1 : ℝ) := by simp
    calc
      (1 / 2 : ℝ) * ∑ k : Fin K, (1 - Z k k) = ∑ k : Fin K, (1 / 2 : ℝ) * (1 - Z k k) := by
        rw [Finset.mul_sum]
      _ ≤ ∑ k : Fin K, Z k k * (1 - Z k k) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hZ_diag_half k) (sub_nonneg.mpr (hZ_le_one k k))
      _ = ∑ k : Fin K, (1 - Z k k ^ 2 - (1 - Z k k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      _ = (K : ℝ) - ∑ k : Fin K, Z k k ^ 2 - ∑ k : Fin K, (1 - Z k k) := by
        rw [hK_eq, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      _ ≤ (K : ℝ) - (∑ k : Fin K, Z k k ^ 2 +
            ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, Z k l ^ 2) := by linarith
      _ = (K : ℝ) - ∑ k : Fin K, ∑ l : Fin K, Z k l ^ 2 := by rw [hdiag_split]
  have hnorm_1_sub_Z : ‖1 - Z‖ ≤ 2 * ∑ k : Fin K, (1 - Z k k) := by
    calc
      ‖1 - Z‖ ≤ ∑ k : Fin K, ∑ l : Fin K, |(1 - Z) k l| := frobenius_norm_le_sum_abs (1 - Z)
      _ = ∑ k : Fin K, (|1 - Z k k| + ∑ l ∈ Finset.univ.erase k, |-Z k l|) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ (fun l ↦ |(1 - Z) k l|) (Finset.mem_univ k)]
        congr 1
        · simp [Matrix.sub_apply]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hlk : k ≠ l := (Finset.mem_erase.mp hl).1.symm
          simp [Matrix.sub_apply, hlk]
      _ = ∑ k : Fin K, ((1 - Z k k) + (1 - Z k k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_of_nonneg (sub_nonneg.mpr (hZ_le_one k k))]
        have hoff : ∑ l ∈ Finset.univ.erase k, |-Z k l| = 1 - Z k k := by
          calc
            ∑ l ∈ Finset.univ.erase k, |-Z k l| = ∑ l ∈ Finset.univ.erase k, Z k l := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [abs_neg, abs_of_nonneg (hZ_nonneg k l)]
            _ = 1 - Z k k := by
              have hrow := hZ_rowSum k
              rw [← Finset.add_sum_erase Finset.univ (fun l ↦ Z k l) (Finset.mem_univ k)] at hrow
              linarith
        rw [hoff]
      _ = 2 * ∑ k : Fin K, (1 - Z k k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hZ_sub_1_bound : (m : ℝ) * ‖Z - 1‖ ≤ 4 * ε * Real.sqrt n * ‖H - HQ‖ := by
    rw [norm_sub_rev Z 1]
    have h1 : ‖1 - Z‖ ≤ 4 * (‖G‖ ^ 2 / (m : ℝ)) := by linarith
    have h2 : (m : ℝ) * ‖1 - Z‖ ≤ 4 * ‖G‖ ^ 2 := by
      have hm_ne : (m : ℝ) ≠ 0 := hmR_pos.ne'
      have hmul := mul_le_mul_of_nonneg_left h1 hmR_pos.le
      have hsimp : (m : ℝ) * (4 * (‖G‖ ^ 2 / (m : ℝ))) = 4 * ‖G‖ ^ 2 := by
        field_simp [hm_ne]
      linarith
    have h3 : 4 * ‖G‖ ^ 2 ≤ 4 * ‖H - HQ‖ ^ 2 := by linarith
    have h4 : 4 * ‖H - HQ‖ ^ 2 ≤ 4 * (ε * Real.sqrt n) * ‖H - HQ‖ := by
      rw [sq]
      nlinarith [norm_nonneg (H - HQ)]
    linarith
  have hΔ : ‖(A - expectedSbmMatrix p q Hstar) * (H - HQ)‖ ≤
      Matrix.spectralNorm (A - expectedSbmMatrix p q Hstar) * ‖H - HQ‖ :=
    Matrix.frobenius_norm_mul_le_spectralNorm_mul (A - expectedSbmMatrix p q Hstar) (H - HQ)
  have hEA_norm : ‖expectedSbmMatrix p q Hstar * (H - HQ)‖ ≤
      (4 * ε * (n : ℝ) / Real.sqrt K * |p - q|) * ‖H - HQ‖ := by
    rw [hE_diff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hmR_pos,
      frobenius_norm_mul_left_of_balanced hHQ_mem]
    have hsqrt_rel : Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) / Real.sqrt K := by
      have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
      have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_posR
      refine (eq_div_iff hsqrtK_pos.ne').mpr ?_
      refine (sq_eq_sq₀ (by positivity) (Nat.cast_nonneg n)).mp ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (Nat.cast_nonneg n),
        Real.sq_sqrt hK_posR.le, hn_cast]
      ring
    calc
      (m : ℝ) * |p - q| * (Real.sqrt (m : ℝ) * ‖Z - 1‖)
          = |p - q| * Real.sqrt (m : ℝ) * ((m : ℝ) * ‖Z - 1‖) := by ring
      _ ≤ |p - q| * Real.sqrt (m : ℝ) * (4 * ε * Real.sqrt (n : ℝ) * ‖H - HQ‖) := by
        exact mul_le_mul_of_nonneg_left hZ_sub_1_bound
          (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      _ = (4 * ε * (Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ)) * |p - q|) * ‖H - HQ‖ := by ring
      _ = (4 * ε * (n : ℝ) / Real.sqrt K * |p - q|) * ‖H - HQ‖ := by
        rw [hsqrt_rel]
        ring
  calc
    ‖A * (H - HQ)‖ = ‖expectedSbmMatrix p q Hstar * (H - HQ) +
        (A - expectedSbmMatrix p q Hstar) * (H - HQ)‖ := by
      congr 1
      rw [← Matrix.add_mul, add_sub_cancel]
    _ ≤ ‖expectedSbmMatrix p q Hstar * (H - HQ)‖ +
        ‖(A - expectedSbmMatrix p q Hstar) * (H - HQ)‖ := norm_add_le _ _
    _ ≤ (4 * ε * (n : ℝ) / Real.sqrt K * |p - q| +
          Matrix.spectralNorm (A - expectedSbmMatrix p q Hstar)) * ‖H - HQ‖ := by
      linarith

/-- Assortative specialization (`q ≤ p`) of Lemma `lem:contra`. -/
theorem frobenius_norm_mul_sub_le_of_isBalanced {n K : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {p q ε : ℝ}
    {Hstar H : Matrix (Fin n) (Fin K) ℝ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hHstar : Hstar ∈ balancedClusteringMatrices n K)
    (hH : H ∈ discreteFeasibleSet n K)
    (hQ : Q.IsPermutationMatrix)
    (hpq : q ≤ p) (hε0 : 0 < ε) (hε1 : ε < 1 / Real.sqrt K)
    (hdist : ‖H - Hstar * Q‖ ≤ ε * Real.sqrt n) :
    ‖A * (H - Hstar * Q)‖ ≤
      (4 * ε * n / Real.sqrt K * (p - q) +
        Matrix.spectralNorm (A - expectedSbmMatrix p q Hstar)) * ‖H - Hstar * Q‖ := by
  have h := frobenius_norm_mul_sub_le_of_isBalanced_abs (A := A) (p := p) (q := q)
    hHstar hH hQ hε0 hε1 hdist
  rwa [abs_of_nonneg (sub_nonneg.mpr hpq)] at h

end LemmaContra

/-! ### Lemma `lem:tail-Bino` -/

section TailBino

/-- **Binomial-difference lower tail (`lem:tail-Bino`)**: if `W_i ~ Bern(α log n / n)` and
`Z_i ~ Bern(β log n / n)` are jointly independent across `i ∈ Fin (n / K)` with `0 < β < α`
and `K ∣ n`, then for every `γ : ℝ`,
`P(∑ W_i - ∑ Z_i ≤ γ log n) ≤ n ^ (-((√α - √β)^2 / K) + γ log (α / β) / 2)`. -/
theorem measureReal_sum_bernoulli_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n K : ℕ} (hn : 0 < n) (hK : 0 < K) (hdvd : K ∣ n)
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hp : α * Real.log n / n ≤ 1) (hq : β * Real.log n / n ≤ 1)
    {W Z : Fin (n / K) → Ω → ℝ} (hindep : iIndepFun (Sum.elim W Z) P)
    (hW : ∀ i, HasLaw (W i) Ber((1 : ℝ), 0, ⟨α * Real.log n / n, by
      have hlog : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
      exact ⟨mul_nonneg (mul_nonneg (by linarith) hlog) (by positivity), hp⟩⟩) P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), 0, ⟨β * Real.log n / n, by
      have hlog : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
      exact ⟨mul_nonneg (mul_nonneg hβ.le hlog) (by positivity), hq⟩⟩) P)
    (γ : ℝ) :
    P.real {ω | ∑ i, W i ω - ∑ i, Z i ω ≤ γ * Real.log n} ≤
      (n : ℝ) ^ (-((Real.sqrt α - Real.sqrt β) ^ 2 / K) + γ * Real.log (α / β) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hα_pos : 0 < α := lt_trans hβ hβα
  let pU : unitInterval := ⟨α * Real.log n / n, ⟨by positivity, hp⟩⟩
  let qU : unitInterval := ⟨β * Real.log n / n, ⟨by positivity, hq⟩⟩
  let t : ℝ := (1 / 2 : ℝ) * Real.log (β / α)
  have ht_neg : t < 0 := by
    have hfrac : β / α < 1 := (div_lt_one hα_pos).mpr hβα
    have hlog_neg : Real.log (β / α) < 0 := Real.log_neg (div_pos hβ hα_pos) hfrac
    dsimp [t]
    linarith
  let X : Fin (n / K) ⊕ Fin (n / K) → Ω → ℝ := Sum.elim W (fun j ω ↦ - Z j ω)
  have hindepX : iIndepFun X P := by
    let g : Fin (n / K) ⊕ Fin (n / K) → ℝ → ℝ := Sum.elim (fun _ x ↦ x) (fun _ x ↦ -x)
    have hg : ∀ x, Measurable (g x) := fun x ↦ by
      rcases x with i | j
      · exact measurable_id
      · exact measurable_neg
    have hcomp := hindep.comp g hg
    refine hcomp.congr fun x ↦ Filter.EventuallyEq.of_eq ?_
    ext ω
    rcases x with i | j <;> simp [X, g]
  have hX_meas : ∀ x, AEMeasurable (X x) P := fun x ↦ by
    rcases x with i | j
    · exact (hW i).aemeasurable
    · exact (hZ j).aemeasurable.neg
  have hW_int : ∀ i, Integrable (fun ω ↦ Real.exp (t * W i ω)) P := fun i ↦ by
    have hber : Integrable (fun x : ℝ ↦ Real.exp (t * x)) Ber((1 : ℝ), 0, pU) :=
      integrable_bernoulliMeasure (1 : ℝ) 0 pU (fun x ↦ Real.exp (t * x))
    exact (hW i).integrable_comp hber
  have hZ_int : ∀ j, Integrable (fun ω ↦ Real.exp (t * (- Z j ω))) P := fun j ↦ by
    have hber : Integrable (fun x : ℝ ↦ Real.exp (t * (-x))) Ber((1 : ℝ), 0, qU) :=
      integrable_bernoulliMeasure (1 : ℝ) 0 qU (fun x ↦ Real.exp (t * (-x)))
    exact (hZ j).integrable_comp hber
  have hX_int : ∀ x ∈ (Finset.univ : Finset (Fin (n / K) ⊕ Fin (n / K))),
      Integrable (fun ω ↦ Real.exp (t * X x ω)) P := fun x _ ↦ by
    rcases x with i | j
    · exact hW_int i
    · exact hZ_int j
  have hS_int : Integrable (fun ω ↦ Real.exp (t * ∑ x, X x ω)) P :=
    hindepX.integrable_exp_mul_sum_of_aemeasurable (fun x _ ↦ hX_meas x) hX_int
  have hS_eq : (fun ω ↦ ∑ i, W i ω - ∑ i, Z i ω) = fun ω ↦ ∑ x, X x ω := by
    ext ω
    rw [Fintype.sum_sum_type]
    simp [X, sub_eq_add_neg]
  have hchernoff : P.real {ω | ∑ x, X x ω ≤ γ * Real.log n} ≤
      Real.exp (-t * (γ * Real.log n)) * mgf (fun ω ↦ ∑ x, X x ω) P t :=
    measure_le_le_exp_mul_mgf (γ * Real.log n) ht_neg.le hS_int
  have hmgf_W : ∀ i, mgf (W i) P t = 1 - (pU : ℝ) + (pU : ℝ) * Real.exp t := fun i ↦ by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (t * x)) Ber((1 : ℝ), 0, pU) := by
      fun_prop
    rw [mgf]
    change P[(fun x : ℝ ↦ Real.exp (t * x)) ∘ W i] = _
    rw [(hW i).integral_comp hmeas]
    simpa [mgf] using TauCeti.Probability.mgf_id_bernoulliMeasure pU t
  have hmgf_Z : ∀ j, mgf (fun ω ↦ -Z j ω) P t =
      1 - (qU : ℝ) + (qU : ℝ) * Real.exp (-t) := fun j ↦ by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp ((-t) * x)) Ber((1 : ℝ), 0, qU) := by
      fun_prop
    have heq : (fun ω ↦ Real.exp (t * -Z j ω)) = (fun x : ℝ ↦ Real.exp ((-t) * x)) ∘ Z j := by
      ext ω
      simp [mul_neg, neg_mul]
    rw [mgf]
    change ∫ ω, Real.exp (t * -Z j ω) ∂P = _
    rw [heq]
    change P[(fun x : ℝ ↦ Real.exp ((-t) * x)) ∘ Z j] = _
    rw [(hZ j).integral_comp hmeas]
    simpa [mgf] using TauCeti.Probability.mgf_id_bernoulliMeasure qU (-t)
  have hmgf_sum : mgf (fun ω ↦ ∑ x, X x ω) P t =
      (1 + (pU : ℝ) * (Real.exp t - 1)) ^ (n / K) *
        (1 + (qU : ℝ) * (Real.exp (-t) - 1)) ^ (n / K) := by
    rw [hindepX.mgf_sum_of_aemeasurable (fun x _ ↦ hX_meas x), Fintype.prod_sum_type]
    simp only [X, Sum.elim_inl, Sum.elim_inr, hmgf_W, hmgf_Z, Finset.prod_const, Finset.card_fin]
    congr 1 <;> ring_nf
  have hp_pos_factor : 0 ≤ 1 + (pU : ℝ) * (Real.exp t - 1) := by
    have h1 : (pU : ℝ) ≤ 1 := pU.2.2
    have h2 : 0 ≤ (pU : ℝ) := pU.2.1
    nlinarith [Real.exp_pos t]
  have hq_pos_factor : 0 ≤ 1 + (qU : ℝ) * (Real.exp (-t) - 1) := by
    have h1 : (qU : ℝ) ≤ 1 := qU.2.2
    have h2 : 0 ≤ (qU : ℝ) := qU.2.1
    nlinarith [Real.exp_pos (-t)]
  have hpow_p : (1 + (pU : ℝ) * (Real.exp t - 1)) ^ (n / K) ≤
      Real.exp (((n / K : ℕ) : ℝ) * (pU : ℝ) * (Real.exp t - 1)) := by
    calc
      (1 + (pU : ℝ) * (Real.exp t - 1)) ^ (n / K)
          ≤ (Real.exp ((pU : ℝ) * (Real.exp t - 1))) ^ (n / K) := by
        refine pow_le_pow_left₀ hp_pos_factor ?_ _
        linarith [Real.add_one_le_exp ((pU : ℝ) * (Real.exp t - 1))]
      _ = Real.exp (((n / K : ℕ) : ℝ) * (pU : ℝ) * (Real.exp t - 1)) := by
        rw [← Real.exp_nat_mul]
        congr 1; ring
  have hpow_q : (1 + (qU : ℝ) * (Real.exp (-t) - 1)) ^ (n / K) ≤
      Real.exp (((n / K : ℕ) : ℝ) * (qU : ℝ) * (Real.exp (-t) - 1)) := by
    calc
      (1 + (qU : ℝ) * (Real.exp (-t) - 1)) ^ (n / K)
          ≤ (Real.exp ((qU : ℝ) * (Real.exp (-t) - 1))) ^ (n / K) := by
        refine pow_le_pow_left₀ hq_pos_factor ?_ _
        linarith [Real.add_one_le_exp ((qU : ℝ) * (Real.exp (-t) - 1))]
      _ = Real.exp (((n / K : ℕ) : ℝ) * (qU : ℝ) * (Real.exp (-t) - 1)) := by
        rw [← Real.exp_nat_mul]
        congr 1; ring
  have hexp_t : Real.exp t = Real.sqrt (β / α) := by
    dsimp [t]
    rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos hβ hα_pos), Real.sqrt_eq_rpow]
  have hlog_neg_eq : -Real.log (β / α) = Real.log (α / β) := by
    rw [← Real.log_inv, inv_div]
  have hexp_neg_t : Real.exp (-t) = Real.sqrt (α / β) := by
    have hnt : -t = Real.log (α / β) * (1 / 2 : ℝ) := by
      dsimp [t]
      linarith [hlog_neg_eq]
    rw [hnt, Real.exp_mul, Real.exp_log (div_pos hα_pos hβ), Real.sqrt_eq_rpow]
  have hm_div : ((n / K : ℕ) : ℝ) / (n : ℝ) = 1 / (K : ℝ) := by
    have hm_eq : (K : ℝ) * ((n / K : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    field_simp [hn_pos.ne', hK_ne]
    linarith
  have hm_p : ((n / K : ℕ) : ℝ) * (pU : ℝ) * (Real.exp t - 1) +
      ((n / K : ℕ) : ℝ) * (qU : ℝ) * (Real.exp (-t) - 1) =
      -((Real.sqrt α - Real.sqrt β) ^ 2 / (K : ℝ)) * Real.log n := by
    have hp_val : ((n / K : ℕ) : ℝ) * (pU : ℝ) = (α / (K : ℝ)) * Real.log n := by
      change ((n / K : ℕ) : ℝ) * (α * Real.log n / n) = _
      calc
        ((n / K : ℕ) : ℝ) * (α * Real.log n / n)
            = α * (((n / K : ℕ) : ℝ) / (n : ℝ)) * Real.log n := by ring
        _ = α * (1 / (K : ℝ)) * Real.log n := by rw [hm_div]
        _ = (α / (K : ℝ)) * Real.log n := by ring
    have hq_val : ((n / K : ℕ) : ℝ) * (qU : ℝ) = (β / (K : ℝ)) * Real.log n := by
      change ((n / K : ℕ) : ℝ) * (β * Real.log n / n) = _
      calc
        ((n / K : ℕ) : ℝ) * (β * Real.log n / n)
            = β * (((n / K : ℕ) : ℝ) / (n : ℝ)) * Real.log n := by ring
        _ = β * (1 / (K : ℝ)) * Real.log n := by rw [hm_div]
        _ = (β / (K : ℝ)) * Real.log n := by ring
    have hsqrt_ab : α * Real.sqrt (β / α) = Real.sqrt α * Real.sqrt β := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hβ hα_pos).le,
        Real.sq_sqrt hα_pos.le, Real.sq_sqrt hβ.le]
      field_simp [hα_pos.ne']
    have hsqrt_ba : β * Real.sqrt (α / β) = Real.sqrt α * Real.sqrt β := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hα_pos hβ).le,
        Real.sq_sqrt hα_pos.le, Real.sq_sqrt hβ.le]
      field_simp [hβ.ne']
    rw [hp_val, hq_val, hexp_t, hexp_neg_t]
    have hsub : α * (Real.sqrt (β / α) - 1) + β * (Real.sqrt (α / β) - 1) =
        -(Real.sqrt α - Real.sqrt β) ^ 2 := by
      calc
        α * (Real.sqrt (β / α) - 1) + β * (Real.sqrt (α / β) - 1)
            = α * Real.sqrt (β / α) - α + β * Real.sqrt (α / β) - β := by ring
        _ = 2 * (Real.sqrt α * Real.sqrt β) - Real.sqrt α ^ 2 - Real.sqrt β ^ 2 := by
          rw [hsqrt_ab, hsqrt_ba, Real.sq_sqrt hα_pos.le, Real.sq_sqrt hβ.le]
          ring
        _ = -(Real.sqrt α - Real.sqrt β) ^ 2 := by ring
    calc
      α / (K : ℝ) * Real.log n * (Real.sqrt (β / α) - 1) +
          β / (K : ℝ) * Real.log n * (Real.sqrt (α / β) - 1)
          = (α * (Real.sqrt (β / α) - 1) + β * (Real.sqrt (α / β) - 1)) / (K : ℝ) *
            Real.log n := by ring
      _ = -((Real.sqrt α - Real.sqrt β) ^ 2 / (K : ℝ)) * Real.log n := by rw [hsub]; ring
  have hneg_t_eq : -t * (γ * Real.log n) = (γ * Real.log (α / β) / 2) * Real.log n := by
    dsimp [t]
    have h1 : -(1 / 2 * Real.log (β / α)) = (1 / 2) * Real.log (α / β) := by linarith [hlog_neg_eq]
    rw [h1]
    ring
  have hS_pt : ∀ ω, ∑ i, W i ω - ∑ i, Z i ω = ∑ x, X x ω := fun ω ↦ by
    rw [Fintype.sum_sum_type]
    simp [X, sub_eq_add_neg]
  calc
    P.real {ω | ∑ i, W i ω - ∑ i, Z i ω ≤ γ * Real.log n}
        = P.real {ω | ∑ x, X x ω ≤ γ * Real.log n} := by simp_rw [hS_pt]
    _ ≤ Real.exp (-t * (γ * Real.log n)) * mgf (fun ω ↦ ∑ x, X x ω) P t := hchernoff
    _ ≤ Real.exp (-t * (γ * Real.log n)) *
          (Real.exp (((n / K : ℕ) : ℝ) * (pU : ℝ) * (Real.exp t - 1)) *
            Real.exp (((n / K : ℕ) : ℝ) * (qU : ℝ) * (Real.exp (-t) - 1))) := by
      rw [hmgf_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hpow_p hpow_q (by positivity) (by positivity))
        (by positivity)
    _ = Real.exp ((-((Real.sqrt α - Real.sqrt β) ^ 2 / (K : ℝ)) + γ * Real.log (α / β) / 2) *
          Real.log n) := by
      rw [← Real.exp_add, ← Real.exp_add, hm_p, hneg_t_eq]
      congr 1; ring
    _ = (n : ℝ) ^ (-((Real.sqrt α - Real.sqrt β) ^ 2 / K) + γ * Real.log (α / β) / 2) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]

end TailBino

/-! ### Lemma `lem:block-gap` -/

section BlockGap

/-- Explicit block-gap margin constant
`γ = ((√α - √β)^2 / K - 1) / (log α - log β)`. -/
noncomputable def ppmGamma (K : ℕ) (α β : ℝ) : ℝ :=
  ((Real.sqrt α - Real.sqrt β) ^ 2 / K - 1) / (Real.log α - Real.log β)

/-- Definitional unfolding of `ppmGamma`. -/
theorem ppmGamma_def (K : ℕ) (α β : ℝ) :
    ppmGamma K α β = ((Real.sqrt α - Real.sqrt β) ^ 2 / K - 1) / (Real.log α - Real.log β) := by
  rfl

/-- Explicit polynomial tail exponent `c₂ = ((√α - √β)^2 / K - 1) / 2` from Lemma
`lem:block-gap`. -/
noncomputable def ppmC₂ (K : ℕ) (α β : ℝ) : ℝ :=
  ((Real.sqrt α - Real.sqrt β) ^ 2 / K - 1) / 2

/-- Definitional unfolding of `ppmC₂`. -/
theorem ppmC₂_def (K : ℕ) (α β : ℝ) :
    ppmC₂ K α β = ((Real.sqrt α - Real.sqrt β) ^ 2 / K - 1) / 2 := by
  rfl

/-- Under the information-theoretic threshold `√K < √α - √β`, `0 < ppmC₂ K α β`. -/
theorem ppmC₂_pos {K : ℕ} (hK : 0 < K) {α β : ℝ}
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β) :
    0 < ppmC₂ K α β := by
  have hsqrtK_nn : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hsq : (K : ℝ) < (Real.sqrt α - Real.sqrt β) ^ 2 := by
    have hlt := pow_lt_pow_left₀ hthr hsqrtK_nn two_ne_zero
    rwa [Real.sq_sqrt (Nat.cast_nonneg K)] at hlt
  have hdiv : 1 < (Real.sqrt α - Real.sqrt β) ^ 2 / K :=
    (one_lt_div (Nat.cast_pos.mpr hK)).mpr hsq
  rw [ppmC₂_def]
  linarith

/-- Under `0 < β` and `√K < √α - √β`, `0 < ppmGamma K α β`. -/
theorem ppmGamma_pos {K : ℕ} (hK : 0 < K) {α β : ℝ} (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β) :
    0 < ppmGamma K α β := by
  have hc2 := ppmC₂_pos hK hthr
  rw [ppmC₂_def] at hc2
  have hnum : 0 < (Real.sqrt α - Real.sqrt β) ^ 2 / K - 1 := by linarith
  have hsqrt_lt : Real.sqrt β < Real.sqrt α := by
    have hK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
    linarith
  have hβα : β < α := (Real.sqrt_lt_sqrt_iff hβ.le).mp hsqrt_lt
  have hlog : 0 < Real.log α - Real.log β := sub_pos.mpr (Real.log_lt_log hβ hβα)
  rw [ppmGamma_def]
  exact div_pos hnum hlog

/-- Key exponent identity for `lem:block-gap`:
`-(√α - √β)^2 / K + ppmGamma K α β * log(α / β) / 2 = -1 - ppmC₂ K α β`. -/
theorem ppmGamma_exponent_eq {K : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    -((Real.sqrt α - Real.sqrt β) ^ 2 / K) +
      ppmGamma K α β * Real.log (α / β) / 2 = -1 - ppmC₂ K α β := by
  have hα : 0 < α := lt_trans hβ hβα
  have hlog_ne : Real.log α - Real.log β ≠ 0 :=
    (sub_pos.mpr (Real.log_lt_log hβ hβα)).ne'
  rw [ppmGamma_def, ppmC₂_def, Real.log_div hα.ne' hβ.ne']
  field_simp [hlog_ne]
  ring

private theorem row_iIndepFun_of_isSymmetricSBM {Ω : Type*} [MeasurableSpace Ω]
    {n K : ℕ} {P : Measure Ω} {p q : ℝ} {Hstar : Matrix (Fin n) (Fin K) ℝ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (h : IsSymmetricSBM P p q Hstar A) (i : Fin n) :
    iIndepFun (fun j ω ↦ A ω i j) P := by
  let e : Fin n → {u : Fin n × Fin n // u.1 ≤ u.2} := fun j ↦
    if hij : i ≤ j then ⟨(i, j), hij⟩ else ⟨(j, i), le_of_not_ge hij⟩
  have he : Function.Injective e := by
    intro j₁ j₂ heq
    dsimp [e] at heq
    by_cases h1 : i ≤ j₁ <;> by_cases h2 : i ≤ j₂
    · simp only [h1, h2, dite_true] at heq
      exact congrArg (fun u ↦ u.1.2) heq
    · simp only [h1, h2, dite_true, dite_false] at heq
      have hi1 : i = j₂ := congrArg (fun u ↦ u.1.1) heq
      exact False.elim (h2 (le_of_eq hi1))
    · simp only [h1, h2, dite_true, dite_false] at heq
      have hi2 : j₁ = i := congrArg (fun u ↦ u.1.1) heq
      exact False.elim (h1 (le_of_eq hi2.symm))
    · simp only [h1, h2, dite_false] at heq
      exact congrArg (fun u ↦ u.1.1) heq
  refine (h.iIndepFun_upper.precomp he).congr fun j ↦ Filter.EventuallyEq.of_eq ?_
  ext ω
  dsimp [Function.comp_def, e]
  split_ifs with hij
  · rfl
  · exact (h.apply_symm ω j i).symm

/-- **Block-gap tail bound (`lem:block-gap`)**: under the symmetric SBM with
`p = α log n / n`, `q = β log n / n`, `0 < β`, and `√K < √α - √β`, the failure probability of
`∀ k ≠ l, ∀ i ∈ clusterPartition H* k, (A H*)_{ik} - (A H*)_{il} ≥ ppmGamma K α β * log n`
is at most `K * n ^ (-ppmC₂ K α β)`. -/
theorem block_gap_tail_le {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q α β : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β)
    (hp_eq : p = α * Real.log n / n) (hq_eq : q = β * Real.log n / n) :
    P.real {ω | ∃ k l : Fin K, k ≠ l ∧ ∃ i ∈ clusterPartition Hstar k,
      (A ω * Hstar) i k - (A ω * Hstar) i l < ppmGamma K α β * Real.log n} ≤
      (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hn : 2 ≤ n := h.two_le_n
  have hK : 2 ≤ K := h.two_le_K
  have hn_pos : 0 < n := lt_of_lt_of_le (by decide) hn
  have hK_pos : 0 < K := lt_of_lt_of_le (by decide) hK
  have hβα : β < α := by
    have hsqrt_lt : Real.sqrt β < Real.sqrt α := by
      have hK_sqrt : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK_pos)
      linarith
    exact (Real.sqrt_lt_sqrt_iff hβ.le).mp hsqrt_lt
  have hdvd : K ∣ n := dvd_of_mem_balancedClusteringMatrices h.Hstar_mem
  obtain ⟨I, hdisj, hunion, hcard, hIk⟩ := mem_balancedClusteringMatrices_iff.mp h.Hstar_mem
  have hpart : ∀ k, clusterPartition Hstar k = I k := fun k ↦ clusterPartition_eq_of_spec hIk k
  have hp_mem : α * Real.log n / n ∈ Set.Icc (0 : ℝ) 1 := hp_eq ▸ h.p_mem_Icc
  have hq_mem : β * Real.log n / n ∈ Set.Icc (0 : ℝ) 1 := hq_eq ▸ h.q_mem_Icc
  let E : Fin K → Fin K → Fin n → Set Ω := fun k l i ↦
    {ω | (A ω * Hstar) i k - (A ω * Hstar) i l < ppmGamma K α β * Real.log n}
  have hsub : {ω | ∃ k l : Fin K, k ≠ l ∧ ∃ i ∈ clusterPartition Hstar k,
      (A ω * Hstar) i k - (A ω * Hstar) i l < ppmGamma K α β * Real.log n} ⊆
      ⋃ k ∈ (Finset.univ : Finset (Fin K)), ⋃ l ∈ Finset.univ.erase k, ⋃ i ∈ I k, E k l i := by
    intro ω hω
    rcases hω with ⟨k, l, hkl, i, hi, hlt⟩
    rw [hpart k] at hi
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_univ k,
      Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨Finset.mem_erase.mpr
        ⟨hkl.symm, Finset.mem_univ _⟩, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hlt⟩⟩⟩⟩⟩⟩
  have htriple : ∀ k l : Fin K, k ≠ l → ∀ i ∈ I k,
      P.real (E k l i) ≤ (n : ℝ) ^ (-1 - ppmC₂ K α β) := by
    intro k l hkl i hi
    have hmul_sum : ∀ (ω : Ω) (c : Fin K), (A ω * Hstar) i c = ∑ j ∈ I c, A ω i j := by
      intro ω c
      rw [Matrix.mul_apply]
      simp_rw [hIk, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    let m : ℕ := n / K
    let ek : Fin m ≃ {j : Fin n // j ∈ I k} :=
      Fintype.equivFinOfCardEq (by simp [m, hcard k]) |>.symm
    let el : Fin m ≃ {j : Fin n // j ∈ I l} :=
      Fintype.equivFinOfCardEq (by simp [m, hcard l]) |>.symm
    let W : Fin m → Ω → ℝ := fun a ω ↦ A ω i (ek a).1
    let Z : Fin m → Ω → ℝ := fun b ω ↦ A ω i (el b).1
    let idx : Fin m ⊕ Fin m → Fin n := Sum.elim (fun a ↦ (ek a).1) (fun b ↦ (el b).1)
    have hidx_inj : Function.Injective idx := by
      intro x₁ x₂ heq
      rcases x₁ with a₁ | b₁ <;> rcases x₂ with a₂ | b₂
      · exact congrArg Sum.inl (ek.injective (Subtype.ext heq))
      · have hk_mem : idx (Sum.inl a₁) ∈ I k := (ek a₁).2
        have hl_mem : idx (Sum.inr b₂) ∈ I l := (el b₂).2
        rw [heq] at hk_mem
        exact False.elim ((Finset.disjoint_left.mp (hdisj k l hkl)) hk_mem hl_mem)
      · have hl_mem : idx (Sum.inr b₁) ∈ I l := (el b₁).2
        have hk_mem : idx (Sum.inl a₂) ∈ I k := (ek a₂).2
        rw [heq] at hl_mem
        exact False.elim ((Finset.disjoint_left.mp (hdisj k l hkl)) hk_mem hl_mem)
      · exact congrArg Sum.inr (el.injective (Subtype.ext heq))
    have hindep_WZ : iIndepFun (Sum.elim W Z) P := by
      refine ((row_iIndepFun_of_isSymmetricSBM h i).precomp hidx_inj).congr fun x ↦ ?_
      refine Filter.EventuallyEq.of_eq ?_
      ext ω
      rcases x with a | b <;> rfl
    have hdot_k : ∀ a : Fin m, (Hstar * Hstarᵀ) i (ek a).1 = 1 := fun a ↦ by
      rw [Matrix.mul_apply]
      refine (Finset.sum_eq_single k (fun r _ hr ↦ ?_)
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))).trans ?_
      · rw [Matrix.transpose_apply, hIk i r, hIk (ek a).1 r]
        have hi_not : i ∉ I r := fun hir ↦
          (Finset.disjoint_left.mp (hdisj k r hr.symm)) hi hir
        simp [hi_not]
      · rw [Matrix.transpose_apply, hIk i k, hIk (ek a).1 k]
        simp [hi, (ek a).2]
    have hdot_l : ∀ b : Fin m, (Hstar * Hstarᵀ) i (el b).1 = 0 := fun b ↦ by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Matrix.transpose_apply, hIk i r, hIk (el b).1 r]
      by_cases hrk : r = k
      · subst hrk
        have hnot : (el b).1 ∉ I r := fun hmem ↦
          (Finset.disjoint_left.mp (hdisj r l hkl)) hmem (el b).2
        simp [hnot]
      · have hnot : i ∉ I r := fun hmem ↦
          (Finset.disjoint_left.mp (hdisj k r (Ne.symm hrk))) hi hmem
        simp [hnot]
    have hW_law : ∀ a, HasLaw (W a) Ber((1 : ℝ), 0, ⟨α * Real.log n / n, hp_mem⟩) P := fun a ↦ by
      have hl := h.hasLaw_entry i (ek a).1
      rw [hdot_k a] at hl
      simp only [ite_true] at hl
      convert hl using 2
      exact Subtype.ext hp_eq.symm
    have hZ_law : ∀ b, HasLaw (Z b) Ber((1 : ℝ), 0, ⟨β * Real.log n / n, hq_mem⟩) P := fun b ↦ by
      have hl := h.hasLaw_entry i (el b).1
      rw [hdot_l b] at hl
      have h01 : (0 : ℝ) ≠ 1 := by norm_num
      simp only [h01, ite_false] at hl
      convert hl using 2
      exact Subtype.ext hq_eq.symm
    have hE_sub : E k l i ⊆ {ω | ∑ a, W a ω - ∑ b, Z b ω ≤ ppmGamma K α β * Real.log n} := by
      intro ω hω
      change (A ω * Hstar) i k - (A ω * Hstar) i l < ppmGamma K α β * Real.log n at hω
      rw [hmul_sum ω k, hmul_sum ω l] at hω
      have hW_eq : ∑ a : Fin m, W a ω = ∑ j ∈ I k, A ω i j := by
        calc
          ∑ a : Fin m, W a ω = ∑ j : {j : Fin n // j ∈ I k}, A ω i j.1 :=
            Fintype.sum_equiv ek (fun a ↦ A ω i (ek a).1) (fun j ↦ A ω i j.1) fun _ ↦ rfl
          _ = ∑ j ∈ I k, A ω i j := (Finset.sum_coe_sort (I k) (fun j ↦ A ω i j))
      have hZ_eq : ∑ b : Fin m, Z b ω = ∑ j ∈ I l, A ω i j := by
        calc
          ∑ b : Fin m, Z b ω = ∑ j : {j : Fin n // j ∈ I l}, A ω i j.1 :=
            Fintype.sum_equiv el (fun b ↦ A ω i (el b).1) (fun j ↦ A ω i j.1) fun _ ↦ rfl
          _ = ∑ j ∈ I l, A ω i j := (Finset.sum_coe_sort (I l) (fun j ↦ A ω i j))
      change ∑ a, W a ω - ∑ b, Z b ω ≤ ppmGamma K α β * Real.log n
      rw [hW_eq, hZ_eq]
      exact hω.le
    have htail := measureReal_sum_bernoulli_sub_le hn_pos hK_pos hdvd hβ hβα
      hp_mem.2 hq_mem.2 hindep_WZ hW_law hZ_law (ppmGamma K α β)
    rw [ppmGamma_exponent_eq hβ hβα] at htail
    exact (measureReal_mono hE_sub).trans htail
  have hunion_le :
      P.real {ω | ∃ k l : Fin K, k ≠ l ∧ ∃ i ∈ clusterPartition Hstar k,
          (A ω * Hstar) i k - (A ω * Hstar) i l < ppmGamma K α β * Real.log n} ≤
        ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, ∑ i ∈ I k, P.real (E k l i) := by
    refine (measureReal_mono hsub (measure_ne_top P _)).trans ?_
    refine (measureReal_biUnion_finset_le (Finset.univ : Finset (Fin K)) _).trans ?_
    refine Finset.sum_le_sum fun k _ ↦ ?_
    refine (measureReal_biUnion_finset_le (Finset.univ.erase k) _).trans ?_
    refine Finset.sum_le_sum fun l _ ↦ ?_
    exact measureReal_biUnion_finset_le (I k) _
  have hsum_bound :
      ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, ∑ i ∈ I k, P.real (E k l i) ≤
        ((K * n : ℕ) : ℝ) * (n : ℝ) ^ (-1 - ppmC₂ K α β) := by
    let B : ℝ := (n : ℝ) ^ (-1 - ppmC₂ K α β)
    have hinner : ∀ k : Fin K,
        ∑ l ∈ Finset.univ.erase k, ∑ i ∈ I k, P.real (E k l i) ≤
          ((Finset.univ.erase k).card * (I k).card : ℝ) * B := fun k ↦ by
      calc
        ∑ l ∈ Finset.univ.erase k, ∑ i ∈ I k, P.real (E k l i)
            ≤ ∑ l ∈ Finset.univ.erase k, ∑ _i ∈ I k, B := by
          refine Finset.sum_le_sum fun l hl ↦ Finset.sum_le_sum fun i hi ↦ ?_
          exact htriple k l (Finset.mem_erase.mp hl).1.symm i hi
        _ = ((Finset.univ.erase k).card * (I k).card : ℝ) * B := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
    calc
      ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, ∑ i ∈ I k, P.real (E k l i)
          ≤ ∑ k : Fin K, ((Finset.univ.erase k).card * (I k).card : ℝ) * B :=
        Finset.sum_le_sum fun k _ ↦ hinner k
      _ = ((∑ k : Fin K, (Finset.univ.erase k).card * (I k).card : ℕ) : ℝ) * B := by
        rw [← Finset.sum_mul, Nat.cast_sum]
        refine congrArg (· * B) (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [Nat.cast_mul]
      _ ≤ ((K * n : ℕ) : ℝ) * B := by
        gcongr
        have hcount : ∑ k : Fin K, (Finset.univ.erase k).card * (I k).card ≤
            ∑ k : Fin K, K * (I k).card := by
          refine Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_right _ ?_
          calc
            (Finset.univ.erase k).card ≤ (Finset.univ : Finset (Fin K)).card :=
              Finset.card_le_univ _
            _ = K := Fintype.card_fin K
        have htot : ∑ k : Fin K, K * (I k).card = K * n := by
          rw [← Finset.mul_sum]
          congr 1
          calc
            ∑ k : Fin K, (I k).card = (Finset.univ.biUnion I).card :=
              (Finset.card_biUnion fun k _ l _ hkl ↦ hdisj k l hkl).symm
            _ = (Finset.univ : Finset (Fin n)).card := by rw [hunion]
            _ = n := Fintype.card_fin n
        exact hcount.trans_eq htot
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hrpow_simp : ((K * n : ℕ) : ℝ) * (n : ℝ) ^ (-1 - ppmC₂ K α β) =
      (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) := by
    rw [show (-1 - ppmC₂ K α β : ℝ) = (-1 : ℝ) + (-ppmC₂ K α β) from sub_eq_add_neg _ _,
      Real.rpow_add hn_cast_pos, Real.rpow_neg_one, Nat.cast_mul]
    field_simp [hn_cast_pos.ne']
  exact hunion_le.trans (hsum_bound.trans_eq hrpow_simp)

/-- Complement high-probability form of Lemma `lem:block-gap`. -/
theorem block_gap_prob_ge {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q α β : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β)
    (hp_eq : p = α * Real.log n / n) (hq_eq : q = β * Real.log n / n) :
    1 - (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) ≤
      P.real {ω | ∀ k l : Fin K, k ≠ l → ∀ i ∈ clusterPartition Hstar k,
        ppmGamma K α β * Real.log n ≤ (A ω * Hstar) i k - (A ω * Hstar) i l} := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  let S : Set Ω := ⋃ (k : Fin K) (l : {l : Fin K // k ≠ l})
      (i : {i : Fin n // i ∈ clusterPartition Hstar k}),
    {ω | (A ω * Hstar) i.1 k - (A ω * Hstar) i.1 l.1 < ppmGamma K α β * Real.log n}
  have hmeas_entry : ∀ i k, Measurable fun ω ↦ (A ω * Hstar) i k := fun i k ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (h.measurable_entry i j).mul measurable_const
  have hS_meas : MeasurableSet S := by
    dsimp [S]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun l ↦
      MeasurableSet.iUnion fun i ↦ ?_
    exact measurableSet_lt ((hmeas_entry i.1 k).sub (hmeas_entry i.1 l.1)) measurable_const
  have hS_eq : S = {ω | ∃ k l : Fin K, k ≠ l ∧ ∃ i ∈ clusterPartition Hstar k,
      (A ω * Hstar) i k - (A ω * Hstar) i l < ppmGamma K α β * Real.log n} := by
    ext ω
    simp [S]
  have hcompl : Sᶜ = {ω | ∀ k l : Fin K, k ≠ l → ∀ i ∈ clusterPartition Hstar k,
      ppmGamma K α β * Real.log n ≤ (A ω * Hstar) i k - (A ω * Hstar) i l} := by
    rw [hS_eq]
    ext ω
    simp
  have htail := hS_eq ▸ block_gap_tail_le h hβ hthr hp_eq hq_eq
  rw [← hcompl, measureReal_compl hS_meas, probReal_univ]
  linarith

end BlockGap

end Papers.arxiv_2106_05644
