module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Farnan, Franklin H. J. Kenter, "A
   Tale of Two Limits: An Extremal Pagerank Problem", arXiv:2104.07727,
   https://arxiv.org/abs/2104.07727. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_07727.GeneralConstruction
public import Papers.arxiv_2104_07727.Asymptotics

/-!
# Rigorous Asymptotic $\ell_2$ Theory and Unimodality for $\Gamma_{m, k}$

This module formalizes Section 3 (`ATaleOfLimitsPageRank.tex:978-1067`) of Farnan and Kenter,
*A Tale of Two Limits: An Extremal Pagerank Problem* (`arXiv:2104.07727v1`, 2021).

## Main declarations

- `Papers.arxiv_2104_07727.genLadder_stationary_c_eq`,
  `Papers.arxiv_2104_07727.genLadder_stationary_c_reduced`: cluster symmetry and reduced
  stationary equation on $\Gamma_{m, k}$.
- `Papers.arxiv_2104_07727.tendsto_genLadder_stationary_c`: exact convergence
  `π (.c j) → m / (m ^ 2 + 1)` as $k \to \infty$ at $\alpha = 1 - 1 / (k + 1)$.
- `Papers.arxiv_2104_07727.tendsto_genLadder_l2_norm_sq`,
  `Papers.arxiv_2104_07727.tendsto_genLadder_l2_norm_sq_rational`,
  `Papers.arxiv_2104_07727.tendsto_genLadder_diff_l2_norm`,
  `Papers.arxiv_2104_07727.tendsto_genLadder_diff_l2_norm_rational`,
  `Papers.arxiv_2104_07727.tendsto_genLadder_one_diff_l2_norm`: rigorous Section 3 limiting
  squared $\ell_2$-norm and discrepancy formulas on $\Gamma_{m, k}$ (including the $m = 1 \implies
  \sqrt{4 / 3}$ specialization).
- `Papers.arxiv_2104_07727.strictMonoOn_genLadderSqNormApprox_Icc`,
  `Papers.arxiv_2104_07727.strictAntiOn_genLadderSqNormApprox_Ici`,
  `Papers.arxiv_2104_07727.genLadderSqNormApprox_peak_bounds`: continuous monotonicity on
  $[0, 1]$, antitone decay on $[2, \infty)$, and numerical peak bounds for Figure `fig:fgraph`.

## Source correspondence

- `ATaleOfLimitsPageRank.tex` (`arXiv:2104.07727v1`, Section 3,
  lines 978–1067, Figure `\ref{fig:fgraph}`).
-/

public section

namespace Papers.arxiv_2104_07727

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators ENNReal Topology

section ClusterStationary

private lemma sum_genLadderVertex_aux (m k : ℕ) (f : GenLadderVertex m k → ℝ) :
    (∑ v : GenLadderVertex m k, f v) =
      (∑ j : Fin m, f (.c j)) + (∑ i : Fin k, f (.b i)) + f .a := by
  let e : GenLadderVertex m k ≃ Fin m ⊕ Fin k ⊕ Unit :=
    { toFun := fun | .c j => .inl j | .b i => .inr (.inl i) | .a => .inr (.inr ())
      invFun := fun | .inl j => .c j | .inr (.inl i) => .b i | .inr (.inr ()) => .a
      left_inv := fun v ↦ by cases v <;> rfl
      right_inv := fun v ↦ by rcases v with _ | (_ | ⟨⟩) <;> rfl }
  let g := Sum.elim (fun j ↦ f (.c j)) (Sum.elim (fun i ↦ f (.b i)) fun _ : Unit ↦ f .a)
  rw [Fintype.sum_equiv e f g (fun v ↦ by cases v <;> rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [g, Sum.elim_inl, Sum.elim_inr, Fintype.univ_punit, Finset.sum_singleton]; ring

private lemma outDegree_genLadder_ne_zero {m k : ℕ} (v : GenLadderVertex m k) :
    (genLadderDigraph m k).outDegree v ≠ 0 := by
  cases v with
  | c j => exact Nat.ne_of_gt ((genLadderDigraph m k).outDegree_pos_iff.mpr ⟨.c j, by simp⟩)
  | b i => simp [outDegree_genLadderDigraph_b]
  | a => simp [outDegree_genLadderDigraph_a]

/-- Symmetry of cluster weights on `genLadderDigraph m k`: for `1 ≤ m` and `0 ≤ α < 1`,
`π (.c j₁) = π (.c j₂)` for all `j₁, j₂ : Fin m`. -/
theorem genLadder_stationary_c_eq {m k : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (j₁ j₂ : Fin m) :
    let π := pageRankVector (genLadderDigraph m k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
    π (.c j₁) = π (.c j₂) := by
  intro π; let jLast : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  have hlast (j : Fin m) : π (.c j) = π (.c jLast) := by
    have hpr : IsPageRankVector (genLadderDigraph m k) α π := isPageRankVector_pageRankVector _ _ _
    rw [← congrFun hpr.2 (.c j), ← congrFun hpr.2 (.c jLast)]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; congr 1
    have hadj_iff :
        (genLadderDigraph m k).Adj u (.c j) ↔ (genLadderDigraph m k).Adj u (.c jLast) := by
      cases u <;> simp
    by_cases hadj : (genLadderDigraph m k).Adj u (.c j)
    · rw [pageRankMatrix_apply_of_adj α hadj, pageRankMatrix_apply_of_adj α (hadj_iff.mp hadj)]
    · rw [pageRankMatrix_apply_of_not_adj α (outDegree_genLadder_ne_zero u) hadj,
        pageRankMatrix_apply_of_not_adj α (outDegree_genLadder_ne_zero u) (mt hadj_iff.mpr hadj)]
  rw [hlast j₁, hlast j₂]

/-- Reduced stationary equation for `c := π (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)` on
`genLadderDigraph m k` for `1 ≤ m`, `1 ≤ k`, and `0 ≤ α < 1`. -/
theorem genLadder_stationary_c_reduced {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    let π := pageRankVector (genLadderDigraph m k) α
      (isUnichain_pageRankMatrix_transpose_of_lt_one _ hα₀ hα₁)
    let c := π (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
    c = (1 - α) / ((m : ℝ) + k + 1) +
      α * (((m : ℝ) - 1) / (m : ℝ) + 1 / ((m : ℝ) + 1)) * c +
      (α / ((m : ℝ) + 1)) * ∑ i : Fin k, π (.b i) := by
  intro π c; let jLast : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  have hpr : IsPageRankVector (genLadderDigraph m k) α π := isPageRankVector_pageRankVector _ _ _
  have hceq : c = (pageRankMatrix (genLadderDigraph m k) α *ᵥ π) (.c jLast) :=
    (congrFun hpr.2 (.c jLast)).symm
  simp only [Matrix.mulVec, dotProduct] at hceq
  have hcard : (Fintype.card (GenLadderVertex m k) : ℝ) = (m : ℝ) + k + 1 := by
    rw [card_genLadderVertex]; push_cast; ring
  have hterm (u : GenLadderVertex m k) :
      pageRankMatrix (genLadderDigraph m k) α (.c jLast) u * π u =
        (if (genLadderDigraph m k).Adj u (.c jLast) then
          (α / ((genLadderDigraph m k).outDegree u : ℝ)) * π u else 0) +
        ((1 - α) / ((m : ℝ) + k + 1)) * π u := by
    by_cases hadj : (genLadderDigraph m k).Adj u (.c jLast)
    · rw [pageRankMatrix_apply_of_adj α hadj, hcard]; split_ifs; ring
    · rw [pageRankMatrix_apply_of_not_adj α (outDegree_genLadder_ne_zero u) hadj, hcard]
      split_ifs; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hpr.1.sum_eq_one, mul_one,
    sum_genLadderVertex_aux, genLadderDigraph_adj_c_c, genLadderDigraph_adj_b_c,
    genLadderDigraph_adj_a_c, ite_true, ite_false] at hceq
  have hc_sum :
      (∑ j : Fin m, (α / ((genLadderDigraph m k).outDegree (.c j) : ℝ)) * π (.c j)) =
      α * (((m : ℝ) - 1) / (m : ℝ) + 1 / ((m : ℝ) + 1)) * c := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jLast)]
    have hlast_term : (α / ((genLadderDigraph m k).outDegree (.c jLast) : ℝ)) * π (.c jLast) =
        α * c / ((m : ℝ) + 1) := by
      rw [outDegree_genLadderDigraph_c_last hk jLast (by dsimp [jLast]; omega)]; push_cast; ring
    have herase_term :
        (∑ j ∈ Finset.univ.erase jLast,
          (α / ((genLadderDigraph m k).outDegree (.c j) : ℝ)) * π (.c j)) =
        ((m : ℝ) - 1) * (α * c / (m : ℝ)) := by
      have hcongr :
          (∑ j ∈ Finset.univ.erase jLast,
            (α / ((genLadderDigraph m k).outDegree (.c j) : ℝ)) * π (.c j)) =
          ∑ _j ∈ Finset.univ.erase jLast, α * c / (m : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt : j.1 + 1 < m := by
          have hne := Finset.ne_of_mem_erase hj
          have : j.1 ≠ m - 1 := fun hval ↦ hne (Fin.ext hval); omega
        have hcj : π (.c j) = c := genLadder_stationary_c_eq hm hα₀ hα₁ j jLast
        rw [outDegree_genLadderDigraph_c_of_lt j hlt, hcj]; ring
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ jLast),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [hlast_term, herase_term]; field_simp; ring
  have hb_sum :
      (∑ i : Fin k, (α / ((genLadderDigraph m k).outDegree (.b i) : ℝ)) * π (.b i)) =
      (α / ((m : ℝ) + 1)) * ∑ i : Fin k, π (.b i) := by
    simp only [outDegree_genLadderDigraph_b, Nat.cast_add, Nat.cast_one, Finset.mul_sum]
  rw [hc_sum, hb_sum] at hceq; linarith

end ClusterStationary

section AsymptoticL2

private noncomputable def genLadderPR (m k : ℕ) (hk : 1 ≤ k) : GenLadderVertex m k → ℝ :=
  pageRankVector (genLadderDigraph m k) (alphaSubOne k)
    (isUnichain_pageRankMatrix_transpose_of_lt_one _ (alphaSubOne_nonneg hk)
      (alphaSubOne_lt_one hk))

private lemma isPageRankVector_genLadderPR {m k : ℕ} (hk : 1 ≤ k) :
    IsPageRankVector (genLadderDigraph m k) (alphaSubOne k) (genLadderPR m k hk) :=
  isPageRankVector_pageRankVector _ _ _

private lemma sum_fin_geom_mul (k : ℕ) {s : ℝ} (hs : s ≠ 1) (A : ℝ) :
    (∑ i : Fin k, s ^ (i.1 + 1) * A) = A * (s - s ^ (k + 1)) / (1 - s) := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  calc ∑ i : Fin k, s ^ (i.1 + 1) * A
      = (A * s) * ∑ j ∈ Finset.range k, s ^ j := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ s ^ j), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ']; ring
    _ = (A * s) * ((s ^ k - 1) / (s - 1)) := by rw [geom_sum_eq hs k]
    _ = A * (s - s ^ (k + 1)) / (1 - s) := by rw [pow_succ]; field_simp; ring

private lemma genLadderPR_pos {m k : ℕ} (hk : 1 ≤ k) (v : GenLadderVertex m k) :
    0 < genLadderPR m k hk v := by
  have hpr := isPageRankVector_genLadderPR (m := m) hk
  have ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by linarith [hpr.1.sum_eq_one] : ∑ x, genLadderPR m k hk x ≠ 0)
  have hstat := congrFun hpr.2 v; simp only [Matrix.mulVec, dotProduct] at hstat; rw [← hstat]
  exact Finset.sum_pos'
    (fun w _ ↦ mul_nonneg (pageRankMatrix_nonneg _ (alphaSubOne_nonneg hk)
      (alphaSubOne_lt_one hk).le v w) (hpr.1.nonneg w))
    ⟨u, Finset.mem_univ u, mul_pos
      (pageRankMatrix_pos_of_lt_one _ (alphaSubOne_nonneg hk) (alphaSubOne_lt_one hk) v u)
      (lt_of_le_of_ne (hpr.1.nonneg u) (Ne.symm hu))⟩

private lemma genLadderPR_sum_eq_one {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (m : ℝ) * genLadderPR m k hk (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) +
      (∑ i : Fin k, genLadderPR m k hk (.b i)) + genLadderPR m k hk .a = 1 := by
  have hsum := (isPageRankVector_genLadderPR (m := m) hk).1.sum_eq_one
  rw [sum_genLadderVertex_aux] at hsum
  have hc : (∑ j : Fin m, genLadderPR m k hk (.c j)) =
      (m : ℝ) * genLadderPR m k hk (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) := by
    have hcongr : (∑ j : Fin m, genLadderPR m k hk (.c j)) =
        ∑ _j : Fin m, genLadderPR m k hk (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) :=
      Finset.sum_congr rfl fun j _ ↦
        genLadder_stationary_c_eq hm (alphaSubOne_nonneg hk) (alphaSubOne_lt_one hk) j _
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

private lemma genLadderPR_b_gt {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (i : Fin k) :
    (alphaSubOne k / ((m : ℝ) + 1)) ^ (i.1 + 1) *
        genLadderPR m k hk (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) <
      genLadderPR m k hk (.b i) := by
  have heq := genLadder_stationary_b_eq (m := m) hm (alphaSubOne_nonneg hk)
    (alphaSubOne_lt_one hk) i
  dsimp only at heq
  change genLadderPR m k hk (.b i) = (alphaSubOne k / ((m : ℝ) + 1)) ^ (i.1 + 1) *
    genLadderPR m k hk (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) + _ at heq
  rw [heq, one_sub_alphaSubOne k]
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hge1 : 1 ≤ ∑ j ∈ Finset.range (i.1 + 1), (alphaSubOne k / ((m : ℝ) + 1)) ^ j :=
    (pow_zero _).symm.trans_le (Finset.single_le_sum
      (fun j _ ↦ pow_nonneg (div_nonneg (alphaSubOne_nonneg hk) (by positivity)) j)
      (Finset.mem_range.mpr (Nat.succ_pos i.1)))
  linarith [mul_pos (show 0 < (1 / (k : ℝ)) / ((m : ℝ) + k + 1) by positivity)
    (lt_of_lt_of_le zero_lt_one hge1)]

private lemma genLadderPR_c_lt {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    let r : ℝ := alphaSubOne k / ((m : ℝ) + 1)
    genLadderPR m k hk (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) <
      (1 - r) / ((m : ℝ) * (1 - r) + r - r ^ (k + 1)) := by
  intro r; set c := genLadderPR m k hk (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hr₀ : 0 ≤ r := div_nonneg (alphaSubOne_nonneg hk) (by positivity)
  have hr₁ : r < 1 / 2 := lt_of_lt_of_le
    (div_lt_div_of_pos_right (alphaSubOne_lt_one hk) (by positivity))
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have h1mr_pos : 0 < 1 - r := by linarith
  have hsum_b_gt : c * (r - r ^ (k + 1)) / (1 - r) < ∑ i : Fin k, genLadderPR m k hk (.b i) := by
    rw [← sum_fin_geom_mul k (by linarith) c]
    exact Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      fun i _ ↦ genLadderPR_b_gt hm hk i
  have hrpow_le : r ^ (k + 1) ≤ r :=
    (pow_le_pow_of_le_one hr₀ (by linarith) (Nat.succ_pos k)).trans_eq (pow_one r)
  have hden_pos : 0 < (m : ℝ) * (1 - r) + r - r ^ (k + 1) := by nlinarith
  have hlt1 : (m : ℝ) * c + c * (r - r ^ (k + 1)) / (1 - r) < 1 := by
    linarith [genLadderPR_sum_eq_one hm hk, genLadderPR_pos (m := m) hk .a]
  have h1mr : 1 - r ≠ 0 := h1mr_pos.ne'
  have hfactor : (m : ℝ) * c + c * (r - r ^ (k + 1)) / (1 - r) =
      c * ((m : ℝ) * (1 - r) + r - r ^ (k + 1)) / (1 - r) := by field_simp; ring
  rw [hfactor, div_lt_iff₀ h1mr_pos, one_mul] at hlt1
  exact (lt_div_iff₀ hden_pos).mpr hlt1

private lemma genLadderPR_c_gt {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    let α : ℝ := alphaSubOne k
    let r : ℝ := α / ((m : ℝ) + 1)
    let q : ℝ := (1 - α * (((m : ℝ) - 1) / (m : ℝ) + 1 / ((m : ℝ) + 1))) / r
    (1 - genLadderPR m k (Nat.le_of_succ_le hk) .a) / ((m : ℝ) + q) <
      genLadderPR m k (Nat.le_of_succ_le hk) (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) := by
  intro α r q; have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  set c := genLadderPR m k hk1 (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
  have hc_eq := genLadder_stationary_c_reduced hm hk1 (alphaSubOne_nonneg hk1)
    (alphaSubOne_lt_one hk1)
  dsimp only at hc_eq
  change c = (1 - alphaSubOne k) / ((m : ℝ) + k + 1) +
    alphaSubOne k * (((m : ℝ) - 1) / (m : ℝ) + 1 / ((m : ℝ) + 1)) * c +
    (alphaSubOne k / ((m : ℝ) + 1)) * ∑ i : Fin k, genLadderPR m k hk1 (.b i) at hc_eq
  have hjump : 0 < (1 - α) / ((m : ℝ) + k + 1) := by rw [one_sub_alphaSubOne k]; positivity
  have hr_pos : 0 < r := div_pos (alphaSubOne_pos hk) (by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hcoeff_lt_one : ((m : ℝ) - 1) / (m : ℝ) + 1 / ((m : ℝ) + 1) < 1 := by
    rw [div_add_div _ _ hm_pos.ne' hm1_pos.ne', div_lt_one (mul_pos hm_pos hm1_pos)]; nlinarith
  have hcoeff_nonneg : 0 ≤ ((m : ℝ) - 1) / (m : ℝ) + 1 / ((m : ℝ) + 1) := by positivity
  have hnum_pos : 0 < 1 - α * (((m : ℝ) - 1) / (m : ℝ) + 1 / ((m : ℝ) + 1)) := by
    have hα_lt := alphaSubOne_lt_one hk1; nlinarith
  have hden_pos : 0 < (m : ℝ) + q := by linarith [div_pos hnum_pos hr_pos]
  have hrb_lt : r * ∑ i : Fin k, genLadderPR m k hk1 (.b i) <
      (1 - α * (((m : ℝ) - 1) / (m : ℝ) + 1 / ((m : ℝ) + 1))) * c := by
    dsimp only [α, r] at hc_eq ⊢; linarith
  have hb_lt : ∑ i : Fin k, genLadderPR m k hk1 (.b i) < q * c := by
    dsimp [q]; rw [div_mul_eq_mul_div, lt_div_iff₀ hr_pos, mul_comm]; exact hrb_lt
  exact (div_lt_iff₀ hden_pos).mpr (by linarith [genLadderPR_sum_eq_one hm hk1])

private lemma tendsto_alphaSubOne_gen :
    Tendsto (fun k : ℕ ↦ alphaSubOne (k + 1)) atTop (𝓝 1) := by
  simp only [alphaSubOne_apply]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_ratio_pow_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦ (alphaSubOne (k + 1) / ((m : ℝ) + 1)) ^ (k + 1)) atTop (𝓝 0) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) + 1 := by
    linarith [show (1 : ℝ) ≤ (m : ℝ) from Nat.one_le_cast.mpr hm]
  have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k ↦ pow_nonneg (div_nonneg (alphaSubOne_nonneg (Nat.succ_pos k)) (by positivity)) _)
    (fun k ↦ pow_le_pow_left₀ (div_nonneg (alphaSubOne_nonneg (Nat.succ_pos k)) (by positivity))
      ((div_le_div_of_nonneg_right (alphaSubOne_lt_one (Nat.succ_pos k)).le (by positivity)).trans
        (one_div_le_one_div_of_le (by norm_num) hm2)) _)

/-- For `1 ≤ m`, as `k → ∞` with `α = 1 - 1 / (k + 1)`, every cluster entry `π (.c j)` on
$\Gamma_{m, k + 1}$ converges to `m / (m ^ 2 + 1)`. -/
theorem tendsto_genLadder_stationary_c {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    Tendsto (fun k : ℕ ↦
      pageRankVector (genLadderDigraph m (k + 1)) (1 - 1 / ((k + 1 : ℕ) : ℝ))
        (isUnichain_pageRankMatrix_transpose_of_lt_one _
          (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr (Nat.succ_pos k))
            (Nat.cast_nonneg _)))
          (sub_lt_self 1 (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))))) (.c j))
      atTop (𝓝 ((m : ℝ) / ((m : ℝ) ^ 2 + 1))) := by
  let jLast : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 + 1 := by positivity
  have hr := tendsto_alphaSubOne_gen.div_const ((m : ℝ) + 1)
  have hup_lim : Tendsto (fun k : ℕ ↦
      let r := alphaSubOne (k + 1) / ((m : ℝ) + 1)
      (1 - r) / ((m : ℝ) * (1 - r) + r - r ^ ((k + 1) + 1)))
      atTop (𝓝 ((m : ℝ) / ((m : ℝ) ^ 2 + 1))) := by
    have hr_pow : Tendsto (fun k : ℕ ↦ (alphaSubOne (k + 1) / ((m : ℝ) + 1)) ^ ((k + 1) + 1))
        atTop (𝓝 0) :=
      (by simpa using hr.mul (tendsto_ratio_pow_zero hm) :
        Tendsto (fun k : ℕ ↦ (alphaSubOne (k + 1) / ((m : ℝ) + 1)) *
          (alphaSubOne (k + 1) / ((m : ℝ) + 1)) ^ (k + 1)) atTop (𝓝 0)).congr
        fun k ↦ (pow_succ' _ _).symm
    have hden : (m : ℝ) * (1 - 1 / ((m : ℝ) + 1)) + 1 / ((m : ℝ) + 1) - 0 =
        ((m : ℝ) ^ 2 + 1) / ((m : ℝ) + 1) := by field_simp; ring
    have hden0 : (m : ℝ) * (1 - 1 / ((m : ℝ) + 1)) + 1 / ((m : ℝ) + 1) - 0 ≠ 0 := by
      rw [hden]; positivity
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hr).div
      ((((tendsto_const_nhds (x := (m : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hr)).add
        hr).sub hr_pow) hden0
    have heq : (1 - 1 / ((m : ℝ) + 1)) /
        ((m : ℝ) * (1 - 1 / ((m : ℝ) + 1)) + 1 / ((m : ℝ) + 1) - 0) =
        (m : ℝ) / ((m : ℝ) ^ 2 + 1) := by
      have h1 : (1 : ℝ) - 1 / ((m : ℝ) + 1) = (m : ℝ) / ((m : ℝ) + 1) := by field_simp; ring
      rw [hden, h1, div_div_div_cancel_right₀ hm1_pos.ne']
    exact heq ▸ hlim.congr fun _ ↦ rfl
  have hlow_lim : Tendsto (fun k : ℕ ↦
      let α := alphaSubOne (k + 1); let r := α / ((m : ℝ) + 1)
      let q := (1 - α * (((m : ℝ) - 1) / (m : ℝ) + 1 / ((m : ℝ) + 1))) / r
      (1 - genLadderPR m (k + 1) (Nat.succ_pos k) .a) / ((m : ℝ) + q))
      atTop (𝓝 ((m : ℝ) / ((m : ℝ) ^ 2 + 1))) := by
    have hq_lim := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_alphaSubOne_gen.mul (tendsto_const_nhds (x := ((m : ℝ) - 1) / (m : ℝ) +
        1 / ((m : ℝ) + 1))))).div hr (by positivity)
    have hden : (m : ℝ) + (1 - 1 * (((m : ℝ) - 1) / (m : ℝ) + 1 / ((m : ℝ) + 1))) /
        (1 / ((m : ℝ) + 1)) = ((m : ℝ) ^ 2 + 1) / (m : ℝ) := by field_simp; ring
    have hden0 : (m : ℝ) + (1 - 1 * (((m : ℝ) - 1) / (m : ℝ) + 1 / ((m : ℝ) + 1))) /
        (1 / ((m : ℝ) + 1)) ≠ 0 := by rw [hden]; positivity
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_genLadder_stationary_a hm)).div
      ((tendsto_const_nhds (x := (m : ℝ))).add hq_lim) hden0
    have heq : (1 - 0) / ((m : ℝ) + (1 - 1 * (((m : ℝ) - 1) / (m : ℝ) + 1 / ((m : ℝ) + 1))) /
        (1 / ((m : ℝ) + 1))) = (m : ℝ) / ((m : ℝ) ^ 2 + 1) := by
      rw [sub_zero, hden, one_div_div]
    exact heq ▸ hlim.congr fun _ ↦ rfl
  have hlast_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim
    (eventually_atTop.mpr ⟨1, fun k hk ↦ (genLadderPR_c_gt hm (Nat.succ_le_succ hk)).le⟩)
    (Eventually.of_forall fun k ↦ (genLadderPR_c_lt hm (Nat.succ_pos k)).le)
  exact hlast_lim.congr fun k ↦
    (genLadder_stationary_c_eq hm (alphaSubOne_nonneg (Nat.succ_pos k))
      (alphaSubOne_lt_one (Nat.succ_pos k)) j jLast).symm

private lemma genLadderPR_b_sq_lt {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (i : Fin k) :
    let B : ℝ := 2 / ((k : ℝ) * ((m : ℝ) + k + 1))
    genLadderPR m k hk (.b i) ^ 2 <
      (1 / ((m : ℝ) + 1) ^ 2) ^ (i.1 + 1) *
        genLadderPR m k hk (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) ^ 2 + B + B ^ 2 := by
  intro B; set r : ℝ := alphaSubOne k / ((m : ℝ) + 1)
  set c := genLadderPR m k hk (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩); set a := r ^ (i.1 + 1) * c
  have hm2 : (2 : ℝ) ≤ (m : ℝ) + 1 := by
    linarith [show (1 : ℝ) ≤ (m : ℝ) from Nat.one_le_cast.mpr hm]
  have hr₀ : 0 ≤ r := div_nonneg (alphaSubOne_nonneg hk) (by positivity)
  have hr_le_m : r ≤ 1 / ((m : ℝ) + 1) :=
    div_le_div_of_nonneg_right (alphaSubOne_lt_one hk).le (by positivity)
  have hr₁ : r ≤ 1 / 2 := hr_le_m.trans (one_div_le_one_div_of_le (by norm_num) hm2)
  have hsum : ∑ j ∈ Finset.range (i.1 + 1), r ^ j < 2 := by
    have hle := Finset.sum_le_sum (s := Finset.range (i.1 + 1)) fun j _ ↦ pow_le_pow_left₀ hr₀ hr₁ j
    have hgeom : ∑ j ∈ Finset.range (i.1 + 1), (1 / 2 : ℝ) ^ j =
        2 - 2 * (1 / 2 : ℝ) ^ (i.1 + 1) := by rw [geom_sum_eq (by norm_num)]; ring
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (i.1 + 1) := by positivity
    linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hblt : genLadderPR m k hk (.b i) < a + B := by
    have heq := genLadder_stationary_b_eq (m := m) hm (alphaSubOne_nonneg hk)
      (alphaSubOne_lt_one hk) i
    dsimp only at heq
    change genLadderPR m k hk (.b i) = r ^ (i.1 + 1) * c +
      ((1 - alphaSubOne k) / ((m : ℝ) + k + 1)) * ∑ j ∈ Finset.range (i.1 + 1), r ^ j at heq
    rw [heq, one_sub_alphaSubOne k]
    have hmul := mul_lt_mul_of_pos_left hsum
      (show 0 < (1 / (k : ℝ)) / ((m : ℝ) + k + 1) by positivity)
    have hright : ((1 / (k : ℝ)) / ((m : ℝ) + k + 1)) * 2 = B := by dsimp [B]; field_simp
    dsimp [a]; linarith
  have ha0 : 0 ≤ a := mul_nonneg (pow_nonneg hr₀ _) (genLadderPR_pos hk _).le
  have hB : 0 < B := by positivity
  have hb0 : 0 ≤ genLadderPR m k hk (.b i) := (genLadderPR_pos hk (.b i)).le
  have hsq : genLadderPR m k hk (.b i) ^ 2 < (a + B) ^ 2 := by nlinarith
  have hpow_half : r ^ (i.1 + 1) ≤ 1 / 2 := (pow_le_pow_left₀ hr₀ hr₁ _).trans
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos i.1)).trans_eq (pow_one _))
  have ha_le : a ≤ 1 / 2 := (mul_le_mul hpow_half
    ((isPageRankVector_genLadderPR (m := m) hk).1.le_one _) (genLadderPR_pos hk _).le
    (by norm_num)).trans_eq (mul_one _)
  have hcross : 2 * a * B ≤ B := by nlinarith
  have ha_sq : a ^ 2 ≤ (1 / ((m : ℝ) + 1) ^ 2) ^ (i.1 + 1) * c ^ 2 := by
    dsimp [a]; rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg c)
    rw [← pow_mul, ← _root_.one_div_pow, ← pow_mul, mul_comm 2]
    exact pow_le_pow_left₀ hr₀ hr_le_m _
  linarith [show (a + B) ^ 2 = a ^ 2 + 2 * a * B + B ^ 2 by ring]

private lemma genLadderPR_l2_norm_sq_eq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    let c : ℝ := genLadderPR m k hk (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
    ‖WithLp.toLp 2 (genLadderPR m k hk)‖ ^ 2 =
      (m : ℝ) * c ^ 2 + (∑ i : Fin k, genLadderPR m k hk (.b i) ^ 2) +
        genLadderPR m k hk .a ^ 2 := by
  intro c; rw [PiLp.norm_sq_eq_of_L2]
  have hcongr : (∑ v : GenLadderVertex m k, ‖genLadderPR m k hk v‖ ^ 2) =
      ∑ v : GenLadderVertex m k, genLadderPR m k hk v ^ 2 :=
    Finset.sum_congr rfl fun v _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hcongr, sum_genLadderVertex_aux]
  have hc_sum : (∑ j : Fin m, genLadderPR m k hk (.c j) ^ 2) = (m : ℝ) * c ^ 2 := by
    have hcongr2 : (∑ j : Fin m, genLadderPR m k hk (.c j) ^ 2) = ∑ _j : Fin m, c ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hcj : genLadderPR m k hk (.c j) = c :=
          genLadder_stationary_c_eq hm (alphaSubOne_nonneg hk) (alphaSubOne_lt_one hk) j _
        rw [hcj]
    rw [hcongr2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

private lemma genLadderPR_l2_norm_sq_bounds {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    let r : ℝ := alphaSubOne k / ((m : ℝ) + 1); let q : ℝ := 1 / ((m : ℝ) + 1) ^ 2
    let B : ℝ := 2 / ((k : ℝ) * ((m : ℝ) + k + 1))
    let c : ℝ := genLadderPR m k hk (.c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
    (m : ℝ) * c ^ 2 + c ^ 2 * (r ^ 2 - (r ^ 2) ^ (k + 1)) / (1 - r ^ 2) +
        genLadderPR m k hk .a ^ 2 ≤
      ‖WithLp.toLp 2 (genLadderPR m k hk)‖ ^ 2 ∧
    ‖WithLp.toLp 2 (genLadderPR m k hk)‖ ^ 2 ≤
      (m : ℝ) * c ^ 2 + c ^ 2 * q / (1 - q) + (k : ℝ) * (B + B ^ 2) +
        genLadderPR m k hk .a ^ 2 := by
  intro r q B c; have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hr₀ : 0 ≤ r := div_nonneg (alphaSubOne_nonneg hk) (by positivity)
  have hr₁ : r < 1 / 2 := lt_of_lt_of_le
    (div_lt_div_of_pos_right (alphaSubOne_lt_one hk) (by positivity))
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 / 4 := by dsimp [q]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  rw [genLadderPR_l2_norm_sq_eq hm hk]; constructor
  · rw [← sum_fin_geom_mul k hr2_lt.ne (c ^ 2)]
    have hlt_b :
        ∑ i : Fin k, (r ^ 2) ^ (i.1 + 1) * c ^ 2 < ∑ i : Fin k, genLadderPR m k hk (.b i) ^ 2 := by
      refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
      have hbi := genLadderPR_b_gt hm hk i
      have hlhs0 : 0 ≤ r ^ (i.1 + 1) * c := mul_nonneg (pow_nonneg hr₀ _) (genLadderPR_pos hk _).le
      have hsq : (r ^ (i.1 + 1) * c) ^ 2 < genLadderPR m k hk (.b i) ^ 2 := by nlinarith
      simpa [mul_pow, ← pow_mul, mul_comm] using hsq
    linarith
  · have hsum_b : ∑ i : Fin k, genLadderPR m k hk (.b i) ^ 2 <
        (∑ i : Fin k, q ^ (i.1 + 1) * c ^ 2) + (k : ℝ) * (B + B ^ 2) := by
      have hlt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        fun i _ ↦ genLadderPR_b_sq_lt hm hk i
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hlt
      linarith
    have hsum_q : ∑ i : Fin k, q ^ (i.1 + 1) * c ^ 2 ≤ c ^ 2 * q / (1 - q) := by
      rw [sum_fin_geom_mul k (by linarith) (c ^ 2)]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have hqpow : 0 ≤ q ^ (k + 1) := pow_nonneg hq0.le _
      nlinarith [sq_nonneg c]
    linarith

/-- For `1 ≤ m`, as `k → ∞` with `α = 1 - 1 / (k + 1)`, the squared $\ell_2$-norm of the
PageRank vector of $\Gamma_{m, k + 1}$ converges to `genLadderSqNormApprox (m : ℝ)`. -/
theorem tendsto_genLadder_l2_norm_sq {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦
      ‖WithLp.toLp 2
        (pageRankVector (genLadderDigraph m (k + 1)) (1 - 1 / ((k + 1 : ℕ) : ℝ))
          (isUnichain_pageRankMatrix_transpose_of_lt_one _
            (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr (Nat.succ_pos k))
              (Nat.cast_nonneg _)))
            (sub_lt_self 1 (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))))))‖ ^ 2)
      atTop (𝓝 (genLadderSqNormApprox (m : ℝ))) := by
  let jLast : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 + 1 := by positivity
  have hc2_lim := (tendsto_genLadder_stationary_c hm jLast).pow 2
  have ha_lim : Tendsto (fun k : ℕ ↦ genLadderPR m (k + 1) (Nat.succ_pos k) .a) atTop (𝓝 0) :=
    tendsto_genLadder_stationary_a hm
  have ha2_lim : Tendsto (fun k : ℕ ↦ genLadderPR m (k + 1) (Nat.succ_pos k) .a ^ 2)
      atTop (𝓝 0) := by simpa using ha_lim.pow 2
  let q : ℝ := 1 / ((m : ℝ) + 1) ^ 2
  have htarget_eq : (m : ℝ) * ((m : ℝ) / ((m : ℝ) ^ 2 + 1)) ^ 2 +
      ((m : ℝ) / ((m : ℝ) ^ 2 + 1)) ^ 2 * q / (1 - q) + 0 = genLadderSqNormApprox (m : ℝ) := by
    dsimp [q]; rw [genLadderSqNormApprox_def, show 1 + (m : ℝ) = (m : ℝ) + 1 by ring]
    have hsub_eq : 1 - 1 / ((m : ℝ) + 1) ^ 2 = ((m : ℝ) * ((m : ℝ) + 2)) / ((m : ℝ) + 1) ^ 2 := by
      rw [one_sub_div (by positivity)]; ring
    have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
    rw [hsub_eq]; field_simp; ring
  have hlow_lim : Tendsto (fun k : ℕ ↦
      let r := alphaSubOne (k + 1) / ((m : ℝ) + 1)
      let c := genLadderPR m (k + 1) (Nat.succ_pos k) (.c jLast)
      (m : ℝ) * c ^ 2 + c ^ 2 * (r ^ 2 - (r ^ 2) ^ ((k + 1) + 1)) / (1 - r ^ 2) +
        genLadderPR m (k + 1) (Nat.succ_pos k) .a ^ 2)
      atTop (𝓝 (genLadderSqNormApprox (m : ℝ))) := by
    have hr := tendsto_alphaSubOne_gen.div_const ((m : ℝ) + 1); have hr2 := hr.pow 2
    have hr2_pow : Tendsto (fun k : ℕ ↦ ((alphaSubOne (k + 1) / ((m : ℝ) + 1)) ^ 2) ^ ((k + 1) + 1))
        atTop (𝓝 0) :=
      (by simpa using hr2.mul ((tendsto_ratio_pow_zero hm).pow 2) :
        Tendsto (fun k : ℕ ↦ ((alphaSubOne (k + 1) / ((m : ℝ) + 1)) ^ 2) *
          ((alphaSubOne (k + 1) / ((m : ℝ) + 1)) ^ (k + 1)) ^ 2) atTop (𝓝 0)).congr
        fun k ↦ by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    have h1mr2 : 1 - (1 / ((m : ℝ) + 1)) ^ 2 ≠ 0 := by
      have : 1 - (1 / ((m : ℝ) + 1)) ^ 2 = ((m : ℝ) * ((m : ℝ) + 2)) / ((m : ℝ) + 1) ^ 2 := by
        field_simp; ring
      rw [this]; positivity
    have hlim := (((tendsto_const_nhds (x := (m : ℝ))).mul hc2_lim).add
      ((hc2_lim.mul (hr2.sub hr2_pow)).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hr2) h1mr2)).add
      ha2_lim
    have heq : (m : ℝ) * ((m : ℝ) / ((m : ℝ) ^ 2 + 1)) ^ 2 +
        ((m : ℝ) / ((m : ℝ) ^ 2 + 1)) ^ 2 * ((1 / ((m : ℝ) + 1)) ^ 2 - 0) /
          (1 - (1 / ((m : ℝ) + 1)) ^ 2) + 0 = genLadderSqNormApprox (m : ℝ) := by
      rw [← htarget_eq]; dsimp [q]; rw [_root_.one_div_pow]; ring
    exact heq ▸ hlim.congr fun _ ↦ rfl
  have hup_lim : Tendsto (fun k : ℕ ↦
      let B := 2 / (((k + 1 : ℕ) : ℝ) * ((m : ℝ) + ((k + 1 : ℕ) : ℝ) + 1))
      let c := genLadderPR m (k + 1) (Nat.succ_pos k) (.c jLast)
      (m : ℝ) * c ^ 2 + c ^ 2 * q / (1 - q) + ((k + 1 : ℕ) : ℝ) * (B + B ^ 2) +
        genLadderPR m (k + 1) (Nat.succ_pos k) .a ^ 2)
      atTop (𝓝 (genLadderSqNormApprox (m : ℝ))) := by
    have hden : Tendsto (fun k : ℕ ↦ (m : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) atTop atTop :=
      ((tendsto_const_nhds (x := (m : ℝ) + 1)).add_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr fun k ↦ by
          dsimp only [Function.comp_apply]; ring
    have hKB : Tendsto (fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) * (2 / (((k + 1 : ℕ) : ℝ) * ((m : ℝ) + ((k + 1 : ℕ) : ℝ) + 1))))
        atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hden).congr fun k ↦ by
        have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
    have hB0 : Tendsto (fun k : ℕ ↦ 2 / (((k + 1 : ℕ) : ℝ) * ((m : ℝ) + ((k + 1 : ℕ) : ℝ) + 1)))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hden) (fun _ ↦ by positivity) fun k ↦ by
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          have hp : (0 : ℝ) < (m : ℝ) + ((k + 1 : ℕ) : ℝ) + 1 := by positivity
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have hB_term : Tendsto (fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) *
          (2 / (((k + 1 : ℕ) : ℝ) * ((m : ℝ) + ((k + 1 : ℕ) : ℝ) + 1)) +
            (2 / (((k + 1 : ℕ) : ℝ) * ((m : ℝ) + ((k + 1 : ℕ) : ℝ) + 1))) ^ 2))
        atTop (𝓝 0) := by simpa [mul_add, mul_assoc, sq] using hKB.add (hKB.mul hB0)
    have hlim := ((((tendsto_const_nhds (x := (m : ℝ))).mul hc2_lim).add
      ((hc2_lim.mul_const q).div_const (1 - q))).add hB_term).add ha2_lim
    have heq : (m : ℝ) * ((m : ℝ) / ((m : ℝ) ^ 2 + 1)) ^ 2 +
        ((m : ℝ) / ((m : ℝ) ^ 2 + 1)) ^ 2 * q / (1 - q) + 0 + 0 =
        genLadderSqNormApprox (m : ℝ) := by rw [← htarget_eq]; ring
    exact heq ▸ hlim.congr fun _ ↦ rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hup_lim
    (fun k ↦ (genLadderPR_l2_norm_sq_bounds hm (Nat.succ_pos k)).1)
    (fun k ↦ (genLadderPR_l2_norm_sq_bounds hm (Nat.succ_pos k)).2)

/-- Rational limit form of `tendsto_genLadder_l2_norm_sq` for `1 ≤ m`. -/
theorem tendsto_genLadder_l2_norm_sq_rational {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦
      ‖WithLp.toLp 2
        (pageRankVector (genLadderDigraph m (k + 1)) (1 - 1 / ((k + 1 : ℕ) : ℝ))
          (isUnichain_pageRankMatrix_transpose_of_lt_one _
            (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr (Nat.succ_pos k))
              (Nat.cast_nonneg _)))
            (sub_lt_self 1 (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))))))‖ ^ 2)
      atTop
      (𝓝 (((m : ℝ) ^ 4 + 2 * (m : ℝ) ^ 3 + (m : ℝ)) /
        (((m : ℝ) + 2) * ((m : ℝ) ^ 2 + 1) ^ 2))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h := tendsto_genLadder_l2_norm_sq hm
  rwa [genLadderSqNormApprox_eq (by linarith) (by linarith) (by linarith)] at h

/-- For `1 ≤ m`, as `k → ∞` with `α = 1 - 1 / (k + 1)`, the $\ell_2$-distance
`‖π_{α=1} - π_{α=1-1/(k+1)}‖₂` on $\Gamma_{m, k + 1}$ converges to
`√(1 + genLadderSqNormApprox (m : ℝ))`. -/
theorem tendsto_genLadder_diff_l2_norm {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦
      ‖WithLp.toLp 2
        (pageRankVector (genLadderDigraph m (k + 1)) 1
            (isUnichain_pageRankMatrix_genLadderDigraph_one hm (Nat.succ_pos k)) -
          pageRankVector (genLadderDigraph m (k + 1)) (1 - 1 / ((k + 1 : ℕ) : ℝ))
            (isUnichain_pageRankMatrix_transpose_of_lt_one _
              (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr (Nat.succ_pos k))
                (Nat.cast_nonneg _)))
              (sub_lt_self 1 (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))))))‖)
      atTop (𝓝 (Real.sqrt (1 + genLadderSqNormApprox (m : ℝ)))) := by
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_genLadder_stationary_a hm))).add
    (tendsto_genLadder_l2_norm_sq hm)
  have hsq : Tendsto (fun k : ℕ ↦
      ‖WithLp.toLp 2 (pageRankVector (genLadderDigraph m (k + 1)) 1
        (isUnichain_pageRankMatrix_genLadderDigraph_one hm (Nat.succ_pos k)) -
        genLadderPR m (k + 1) (Nat.succ_pos k))‖ ^ 2)
      atTop (𝓝 (1 + genLadderSqNormApprox (m : ℝ))) := by
    refine (show 1 - 2 * 0 + genLadderSqNormApprox (m : ℝ) = 1 + genLadderSqNormApprox (m : ℝ) by
      ring) ▸ hlim.congr fun k ↦ ?_
    rw [pageRankVector_genLadderDigraph_one hm (Nat.succ_pos k),
      l2_norm_sq_pi_single_sub .a (genLadderPR m (k + 1) (Nat.succ_pos k))]; rfl
  exact ((Real.continuous_sqrt.tendsto (1 + genLadderSqNormApprox (m : ℝ))).comp hsq).congr
    fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- Rational limit form of `tendsto_genLadder_diff_l2_norm` for `1 ≤ m`. -/
theorem tendsto_genLadder_diff_l2_norm_rational {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦
      ‖WithLp.toLp 2
        (pageRankVector (genLadderDigraph m (k + 1)) 1
            (isUnichain_pageRankMatrix_genLadderDigraph_one hm (Nat.succ_pos k)) -
          pageRankVector (genLadderDigraph m (k + 1)) (1 - 1 / ((k + 1 : ℕ) : ℝ))
            (isUnichain_pageRankMatrix_transpose_of_lt_one _
              (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr (Nat.succ_pos k))
                (Nat.cast_nonneg _)))
              (sub_lt_self 1 (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))))))‖)
      atTop
      (𝓝 (Real.sqrt (1 + ((m : ℝ) ^ 4 + 2 * (m : ℝ) ^ 3 + (m : ℝ)) /
        (((m : ℝ) + 2) * ((m : ℝ) ^ 2 + 1) ^ 2)))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h := tendsto_genLadder_diff_l2_norm hm
  rwa [genLadderSqNormApprox_eq (by linarith) (by linarith) (by linarith)] at h

/-- **Section 3 (single-$C$ specialization, `m = 1`)**: on $\Gamma_{1, k + 1}$,
`‖π_{α=1} - π_{α=1-1/(k+1)}‖₂ → √(4 / 3)` as `k → ∞`. -/
theorem tendsto_genLadder_one_diff_l2_norm :
    Tendsto (fun k : ℕ ↦
      ‖WithLp.toLp 2
        (pageRankVector (genLadderDigraph 1 (k + 1)) 1
            (isUnichain_pageRankMatrix_genLadderDigraph_one le_rfl (Nat.succ_pos k)) -
          pageRankVector (genLadderDigraph 1 (k + 1)) (1 - 1 / ((k + 1 : ℕ) : ℝ))
            (isUnichain_pageRankMatrix_transpose_of_lt_one _
              (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr (Nat.succ_pos k))
                (Nat.cast_nonneg _)))
              (sub_lt_self 1 (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))))))‖)
      atTop (𝓝 (Real.sqrt (4 / 3))) := by
  have h := tendsto_genLadder_diff_l2_norm (m := 1) le_rfl
  rwa [Nat.cast_one, sqrt_one_add_genLadderSqNormApprox_one] at h

end AsymptoticL2

section UnimodalityAndPeak

private lemma genLadder_cross_poly_factor (x y : ℝ) :
    (y ^ 4 + 2 * y ^ 3 + y) * ((x + 2) * (x ^ 2 + 1) ^ 2) -
      (x ^ 4 + 2 * x ^ 3 + x) * ((y + 2) * (y ^ 2 + 1) ^ 2) =
    (y - x) *
      ((4 * x ^ 2 * y ^ 2 * (y + x) + 8 * x ^ 2 * y ^ 2 +
          2 * (y + x) * (y ^ 2 + x ^ 2) + 4 * (y ^ 2 + x * y + x ^ 2) + 2) -
        (x ^ 4 * y ^ 4 + 2 * x ^ 3 * y ^ 3 * (y + x) + 2 * x ^ 3 * y ^ 3 +
          x * y * (y + x) * (y ^ 2 + x ^ 2) + x * y * (y ^ 2 + x * y + x ^ 2) + 4 * x * y)) := by
  ring

/-- `genLadderSqNormApprox` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_genLadderSqNormApprox_Icc :
    StrictMonoOn genLadderSqNormApprox (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx_nn : 0 ≤ x := hx.1; have hy_pos : 0 < y := lt_of_le_of_lt hx_nn hxy
  rcases eq_or_lt_of_le hx_nn with rfl | hx0
  · have h0 : genLadderSqNormApprox 0 = 0 := by rw [genLadderSqNormApprox_def]; norm_num
    rw [h0, genLadderSqNormApprox_eq (by linarith) (by linarith) (by linarith)]; positivity
  · rw [genLadderSqNormApprox_eq (by linarith) (by linarith) (by linarith),
      genLadderSqNormApprox_eq (by linarith) (by linarith) (by linarith),
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have hxy_nn : 0 ≤ x * y := by positivity
    have hxy_le : x * y ≤ 1 := by nlinarith [hx.2, hy.2]
    have hxy_sq : x ^ 2 * y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - x * y)]
    have hp1 : 0 ≤ x ^ 2 * y ^ 2 * (y + x) := by positivity
    have hp2 : 0 ≤ x ^ 2 * y ^ 2 := by positivity
    have hp3 : 0 ≤ (y + x) * (y ^ 2 + x ^ 2) := by positivity
    have hp4 : 0 ≤ y ^ 2 + x * y + x ^ 2 := by positivity
    have ht1 : x ^ 4 * y ^ 4 ≤ x ^ 2 * y ^ 2 := by
      have h1 := mul_nonneg hp2 (sub_nonneg.mpr hxy_sq)
      linarith [show x ^ 2 * y ^ 2 - x ^ 4 * y ^ 4 = (x ^ 2 * y ^ 2) * (1 - x ^ 2 * y ^ 2) by ring]
    have ht2 : 2 * x ^ 3 * y ^ 3 * (y + x) ≤ 2 * x ^ 2 * y ^ 2 * (y + x) := by nlinarith
    have ht3 : 2 * x ^ 3 * y ^ 3 ≤ 2 * x ^ 2 * y ^ 2 := by nlinarith [sq_nonneg (x * y)]
    have ht4 : x * y * (y + x) * (y ^ 2 + x ^ 2) ≤ (y + x) * (y ^ 2 + x ^ 2) := by nlinarith
    have ht5 : x * y * (y ^ 2 + x * y + x ^ 2) ≤ y ^ 2 + x * y + x ^ 2 := by nlinarith
    have ht6 : 4 * x * y ≤ 2 * (y ^ 2 + x * y + x ^ 2) := by nlinarith [sq_nonneg (y - x)]
    have hfac := genLadder_cross_poly_factor x y; have hyx : 0 < y - x := sub_pos.mpr hxy
    have hinner : 0 < (4 * x ^ 2 * y ^ 2 * (y + x) + 8 * x ^ 2 * y ^ 2 +
        2 * (y + x) * (y ^ 2 + x ^ 2) + 4 * (y ^ 2 + x * y + x ^ 2) + 2) -
      (x ^ 4 * y ^ 4 + 2 * x ^ 3 * y ^ 3 * (y + x) + 2 * x ^ 3 * y ^ 3 +
        x * y * (y + x) * (y ^ 2 + x ^ 2) + x * y * (y ^ 2 + x * y + x ^ 2) + 4 * x * y) := by
      linarith
    nlinarith

/-- `genLadderSqNormApprox` is strictly decreasing on `[2, ∞)`. -/
theorem strictAntiOn_genLadderSqNormApprox_Ici :
    StrictAntiOn genLadderSqNormApprox (Set.Ici (2 : ℝ)) := by
  intro x hx y hy hxy
  have hx2 : 2 ≤ x := hx; have hy2 : 2 ≤ y := hy
  rw [genLadderSqNormApprox_eq (by linarith) (by linarith) (by linarith),
    genLadderSqNormApprox_eq (by linarith) (by linarith) (by linarith),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have hxy4 : 4 ≤ x * y := by nlinarith
  have hsq : 16 ≤ x ^ 2 * y ^ 2 := by nlinarith
  have hp1 : 0 ≤ x ^ 2 * y ^ 2 * (y + x) := by positivity
  have hp2 : 0 ≤ (y + x) * (y ^ 2 + x ^ 2) := by positivity
  have hp3 : 0 ≤ y ^ 2 + x * y + x ^ 2 := by positivity
  have ht1 : 8 * x ^ 2 * y ^ 2 + 2 < x ^ 4 * y ^ 4 := by nlinarith
  have ht2 : 4 * x ^ 2 * y ^ 2 * (y + x) ≤ 2 * x ^ 3 * y ^ 3 * (y + x) := by nlinarith
  have ht3 : 2 * (y + x) * (y ^ 2 + x ^ 2) ≤ x * y * (y + x) * (y ^ 2 + x ^ 2) := by nlinarith
  have ht4 : 4 * (y ^ 2 + x * y + x ^ 2) ≤ x * y * (y ^ 2 + x * y + x ^ 2) := by nlinarith
  have ht5 : 0 ≤ 2 * x ^ 3 * y ^ 3 + 4 * x * y := by positivity
  have hfac := genLadder_cross_poly_factor x y; have hyx : 0 < y - x := sub_pos.mpr hxy
  nlinarith

/-- Numerical bounds bracketing the continuous peak `1 + genLadderSqNormApprox 1.445036`
between `1.360389` and `1.360391` (Figure `\ref{fig:fgraph}`). -/
theorem genLadderSqNormApprox_peak_bounds :
    1.360389 < 1 + genLadderSqNormApprox (1.445036 : ℝ) ∧
      1 + genLadderSqNormApprox (1.445036 : ℝ) < 1.360391 := by
  rw [genLadderSqNormApprox_def]; constructor <;> norm_num

end UnimodalityAndPeak

end Papers.arxiv_2104_07727
