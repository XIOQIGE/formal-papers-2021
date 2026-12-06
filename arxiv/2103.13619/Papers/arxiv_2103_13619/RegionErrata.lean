module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import Papers.arxiv_2103_13619.JordanRegions

import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2103_13619.DirichletGcd

/-!
# Source Discrepancy Counterexamples and Repaired Bounds for Regions and Spacing Sums

This module formalizes compiling counterexamples and sharp repaired bounds for two source
discrepancies in `BalancedWords4.tex`:

1. **Corollary 3 remainder (Section 1, lines 144–153)**:
   While every Jordan measurable subset $W \subseteq [0, 1) \times [0, 1]$ satisfies the $o(n^3)$
   asymptotic (`Papers.arxiv_2103_13619.card_balancedWordsInRegion_jordan_isLittleO`), and finite
   unions of axis-aligned rectangles satisfy the $O(n^2 (\log n)^{15/2})$ bound
   (`Papers.arxiv_2103_13619.card_balancedWordsInRegion_biUnion_rect_sub_isBigO`), the theorem
   `Papers.arxiv_2103_13619.exists_compact_jordan_not_isBigO` constructs a compact Jordan
   measurable subset $W \subseteq [0, 1) \times [0, 1]$ of Lebesgue area zero for which the
   remainder is not $O(n^2 (\log n)^{15/2})$.
2. **Large-sieve spacing sum (Section 5, lines 774–776)**:
   Line 774 writes $|m / b_1 - m / b_2| < 1 / (4 L M)$ instead of $|m_1 / b_1 - m_2 / b_2| < 1 /
   (4 L M)$, and line 776 bounds the spacing sum by $K N (N^2 / (4 L M K) + 1)$. Defining
   `Papers.arxiv_2103_13619.line776SpacingSum` for the corrected pair condition,
   `Papers.arxiv_2103_13619.not_isBigO_line776_spacing_sum` shows that for $K = L = M = N$ the
   diagonal $m_1 / b_1 = m_2 / b_2$ contributes $\gg N^2 \log N$, refuting the stated $O(N^2)$
   bound, while `Papers.arxiv_2103_13619.exists_line776SpacingSum_le` proves the sharp repaired
   bound $O(K N \log(2 \min(K, N)) + K N (N^2 / (L M) + 1))$.

## Main declarations

- `Papers.arxiv_2103_13619.exists_compact_jordan_not_isBigO`
- `Papers.arxiv_2103_13619.line776SpacingSum`
- `Papers.arxiv_2103_13619.line776SpacingSum_def`
- `Papers.arxiv_2103_13619.not_isBigO_line776_spacing_sum`
- `Papers.arxiv_2103_13619.exists_line776SpacingSum_le`

## Source correspondence

- `BalancedWords4.tex`, Section 1 (Corollary 3, lines 144–153)
  and Section 5 (lines 774–776).

## Formalization Notes

See `README.md#formalization-notes` for full details on both statement discrepancies.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2103_13619

section JordanRegionErratum

private lemma exists_n_gt_balancedBoxCount_delta (C₀ : ℝ) (k m : ℕ) :
    ∃ n ≥ max 2 m,
      ((k : ℝ) + 1) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) <
        (balancedBoxCount n (1 / ((k : ℝ) + 4)) (1 / ((k : ℝ) + 4)) : ℝ) := by
  let δ : ℝ := 1 / ((k : ℝ) + 4)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hδ_Icc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ_pos.le, hδ_le⟩
  have hcoef_pos : 0 < δ ^ 2 / Real.pi ^ 2 :=
    div_pos (sq_pos_of_pos hδ_pos) (sq_pos_of_pos Real.pi_pos)
  have hrpow_o :
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ))
        =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
    have hlog_o : (fun n : ℕ ↦ Real.log (n : ℝ))
        =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 15 : ℝ)) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 15)).comp_tendsto
        tendsto_natCast_atTop_atTop
    rw [Asymptotics.isLittleO_iff]
    intro ε hε_pos
    have htend_inv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹)
        Filter.atTop (nhds 0) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).congr fun n ↦ by
          simp [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg n)]
    filter_upwards [Filter.eventually_ge_atTop 2, hlog_o.bound zero_lt_one,
      htend_inv.eventually (gt_mem_nhds hε_pos)] with n hn hln hinv
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [one_mul, Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at hln
    have hpow : (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      calc (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)
          ≤ ((n : ℝ) ^ (1 / 15 : ℝ)) ^ (15 / 2 : ℝ) :=
            Real.rpow_le_rpow hlog_nn hln (by norm_num)
        _ = (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul hn_pos.le]; norm_num
    have hsqrt_pos : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hnorm1 : ‖(n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)‖ =
        (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) :=
      Real.norm_of_nonneg (by positivity)
    have hnorm2 : ‖(n : ℝ) ^ 3‖ = (n : ℝ) ^ 3 := Real.norm_of_nonneg (by positivity)
    rw [hnorm1, hnorm2]
    have hsqrt_mul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hinv_le : 1 ≤ ε * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hlt : ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ < ε := by simpa using hinv
      exact (inv_lt_iff_one_lt_mul₀ hsqrt_pos).mp hlt |>.le
    calc (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)
        ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by gcongr
      _ = (n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) * (ε * (n : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
      _ = ε * ((n : ℝ) ^ 2 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))) := by ring
      _ = ε * (n : ℝ) ^ 3 := by rw [hsqrt_mul]; ring
  obtain ⟨C, _, hbox⟩ := exists_abs_balancedBoxCount_sub_le_rpow
  let Ksum : ℝ := |C₀| + C + ((k : ℝ) + 1) + 1
  have hKsum_pos : 0 < Ksum := by positivity
  let ε : ℝ := (δ ^ 2 / Real.pi ^ 2) / (2 * Ksum)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Asymptotics.isLittleO_iff.mp hrpow_o hε_pos)
  let n : ℕ := max (max 2 m) (max N₁ 2)
  refine ⟨n, le_max_left _ _, ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 m).trans (le_max_left _ _)
  have hnN₁ : N₁ ≤ n := (le_max_left N₁ 2).trans (le_max_right _ _)
  have hbd := hN₁ n hnN₁
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hrpow_nn : 0 ≤ (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by positivity
  rw [Real.norm_of_nonneg hrpow_nn, Real.norm_of_nonneg (by positivity)] at hbd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hKsum_mul : Ksum * ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)) ≤
      (δ ^ 2 / Real.pi ^ 2 / 2) * (n : ℝ) ^ 3 := by
    calc Ksum * ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ))
        ≤ Ksum * (ε * (n : ℝ) ^ 3) := by gcongr
      _ = (δ ^ 2 / Real.pi ^ 2 / 2) * (n : ℝ) ^ 3 := by
          dsimp [ε]; field_simp [hKsum_pos.ne']
  have hstrict : Ksum * ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)) <
      (δ ^ 2 / Real.pi ^ 2) * (n : ℝ) ^ 3 := by
    have hn3_pos : 0 < (δ ^ 2 / Real.pi ^ 2 / 2) * (n : ℝ) ^ 3 := by positivity
    linarith
  have hbox_n := hbox n hn2 δ hδ_Icc δ hδ_Icc
  have hlo : δ * δ * (n : ℝ) ^ 3 / Real.pi ^ 2 -
      C * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) ≤
      (balancedBoxCount n δ δ : ℝ) := by
    linarith [(abs_le.mp hbox_n).1]
  have hmain_eq : δ * δ * (n : ℝ) ^ 3 / Real.pi ^ 2 = (δ ^ 2 / Real.pi ^ 2) * (n : ℝ) ^ 3 := by
    ring
  have hcoef_le : (C + ((k : ℝ) + 1)) * ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)) <
      Ksum * ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)) := by
    have hlog2 : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hrpow_pos : 0 < (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) :=
      mul_pos (sq_pos_of_pos hn_pos) (Real.rpow_pos_of_pos hlog2 _)
    have hlt_k : C + ((k : ℝ) + 1) < Ksum := by
      dsimp [Ksum]; linarith [abs_nonneg C₀]
    exact mul_lt_mul_of_pos_right hlt_k hrpow_pos
  linarith

/-- **Counterexample to the $O(n^2 (\log n)^{15/2})$ remainder of Corollary 3
(`BalancedWords4.tex:145-149`)**: there exists a compact, Jordan measurable subset
`W ⊆ [0, 1) × [0, 1]` of Lebesgue area zero whose balanced-word counting error
`#(balancedWordsInRegion n W) - (volume W).toReal / π^2 * n^3` is **not**
`O(n^2 (log n)^{15/2})` as `n → ∞`. -/
theorem exists_compact_jordan_not_isBigO :
    ∃ W : Set (ℝ × ℝ), W ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
      IsCompact W ∧ IsJordanMeasurable W ∧ MeasureTheory.volume W = 0 ∧
      ¬ ((fun n : ℕ ↦ ((balancedWordsInRegion n W).card : ℝ) -
          (MeasureTheory.volume W).toReal / Real.pi ^ 2 * (n : ℝ) ^ 3)
        =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ))) := by
  classical
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 4)
  let B : ℕ → Set (ℝ × ℝ) := fun k ↦ Set.Ico (0 : ℝ) (δ k) ×ˢ Set.Icc (1 - δ k) 1
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hδ_le_quarter : ∀ k, δ k ≤ 1 / 4 := fun k ↦ by
    dsimp [δ]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hB_sub : ∀ k, B k ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro k ⟨x, y⟩ ⟨hx, hy⟩
    have hk := hδ_le_quarter k
    exact ⟨⟨hx.1, hx.2.trans_le (hk.trans (by norm_num))⟩,
      ⟨by linarith [hy.1, hk], hy.2⟩⟩
  have hB_dist : ∀ k, ∀ p ∈ B k, dist p ((0 : ℝ), (1 : ℝ)) ≤ δ k := by
    intro k ⟨x, y⟩ ⟨hx, hy⟩
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hx.1,
      abs_le]
    exact ⟨hx.2.le, ⟨by linarith [hy.1], by linarith [hy.2, hδ_pos k]⟩⟩
  have hchoose : ∀ k m : ℕ, {n : ℕ // n ≥ max 2 m ∧
      ((k : ℝ) + 1) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) <
        (balancedBoxCount n (δ k) (δ k) : ℝ)} := fun k m ↦
    ⟨Classical.choose (exists_n_gt_balancedBoxCount_delta 0 k m),
      Classical.choose_spec (exists_n_gt_balancedBoxCount_delta 0 k m)⟩
  let nSeq : ℕ → ℕ := Nat.rec (hchoose 0 2).1 (fun k prev ↦ (hchoose (k + 1) (prev + 1)).1)
  have hnSeq_spec : ∀ k, 2 ≤ nSeq k ∧
      ((k : ℝ) + 1) * (Nat.cast (nSeq k) : ℝ) ^ 2 *
        (Real.log (Nat.cast (nSeq k) : ℝ)) ^ (15 / 2 : ℝ) <
        (balancedBoxCount (nSeq k) (δ k) (δ k) : ℝ) := by
    intro k
    induction k with
    | zero =>
      have hs := (hchoose 0 2).2
      dsimp only [nSeq]
      exact ⟨(le_max_left 2 2).trans hs.1, by simpa using hs.2⟩
    | succ k _ =>
      have hs := (hchoose (k + 1) (nSeq k + 1)).2
      dsimp only [nSeq]
      exact ⟨(le_max_left 2 _).trans hs.1, by simpa using hs.2⟩
  have hnSeq_strictMono : StrictMono nSeq := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hs := (hchoose (k + 1) (nSeq k + 1)).2
    have hlt : nSeq k + 1 ≤ nSeq (k + 1) := (le_max_right 2 (nSeq k + 1)).trans hs.1
    omega
  have hk_le_nSeq : ∀ k, k ≤ nSeq k := fun k ↦ hnSeq_strictMono.id_le k
  let pick : ℕ → List Bool → ℝ × ℝ := fun k w ↦
    if h : ∃ p ∈ B k, lowerMechWord (nSeq k) p.2 p.1 = w
    then Classical.choose h else ((0 : ℝ), (1 : ℝ))
  let F : ℕ → Finset (ℝ × ℝ) := fun k ↦
    (balancedWordsInRegion (nSeq k) (B k)).image (pick k)
  let W : Set (ℝ × ℝ) := {((0 : ℝ), (1 : ℝ))} ∪ ⋃ k : ℕ, (F k : Set (ℝ × ℝ))
  have hF_sub_B : ∀ k, (F k : Set (ℝ × ℝ)) ⊆ B k := by
    intro k p hp
    rcases Finset.mem_coe.mp hp with hp'
    rcases Finset.mem_image.mp hp' with ⟨w, hw, rfl⟩
    rw [mem_balancedWordsInRegion] at hw
    dsimp only [pick]
    split_ifs with hex
    · exact (Classical.choose_spec hex).1
    · exact absurd hw.2 hex
  have hW_sub : W ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro p (rfl | hp)
    · exact ⟨⟨le_rfl, zero_lt_one⟩, ⟨zero_le_one, le_rfl⟩⟩
    · rcases Set.mem_iUnion.mp hp with ⟨k, hpk⟩
      exact hB_sub k (hF_sub_B k hpk)
  have hW_vol : MeasureTheory.volume W = 0 := by
    have hW_count : W.Countable :=
      (Set.countable_singleton _).union (Set.countable_iUnion fun k ↦ (F k).countable_toSet)
    have hpt : ∀ p : ℝ × ℝ, MeasureTheory.volume ({p} : Set (ℝ × ℝ)) = 0 := fun ⟨x, y⟩ ↦ by
      rw [← Set.singleton_prod_singleton, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod,
        Real.volume_singleton, zero_mul]
    rw [← Set.biUnion_of_singleton W, MeasureTheory.measure_biUnion_null_iff hW_count]
    intro p _
    exact hpt p
  have hW_closed : IsClosed W := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    have hx01 : x ≠ ((0 : ℝ), (1 : ℝ)) := fun h ↦ hx (Or.inl h)
    let r : ℝ := dist x ((0 : ℝ), (1 : ℝ))
    have hr : 0 < r := dist_pos.mpr hx01
    let K : ℕ := Nat.ceil (2 / r) + 1
    have hδK : δ K < r / 2 := by
      have hK_ge : 2 / r ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have hK_lt : 2 / r < (K : ℝ) + 4 := by linarith
      have hmul : 1 < (r / 2) * ((K : ℝ) + 4) := by
        have := (div_lt_iff₀ hr).mp hK_lt
        linarith
      dsimp [δ]
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 4)).mpr (by linarith)
    let S : Set (ℝ × ℝ) := {((0 : ℝ), (1 : ℝ))} ∪ ⋃ k ∈ Finset.range K, (F k : Set (ℝ × ℝ))
    have hS_fin : S.Finite :=
      (Set.finite_singleton _).union ((Finset.finite_toSet (Finset.range K)).biUnion
        fun k _ ↦ (F k).finite_toSet)
    have hS_closed : IsClosed S := hS_fin.isClosed
    refine ⟨Metric.ball x (r / 2) ∩ Sᶜ, fun y hy ↦ ?_,
      Metric.isOpen_ball.inter hS_closed.isOpen_compl,
      ⟨Metric.mem_ball_self (by positivity), fun hyS ↦ hx ?_⟩⟩
    · intro hyW
      rcases hyW with rfl | hyU
      · exact hy.2 (Or.inl rfl)
      · rcases Set.mem_iUnion.mp hyU with ⟨k, hyFk⟩
        by_cases hkK : k < K
        · exact hy.2 (Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hkK) hyFk))
        · have hk_ge : K ≤ k := Nat.le_of_not_lt hkK
          have hδ_le : δ k ≤ δ K := by
            dsimp [δ]
            exact div_le_div_of_nonneg_left zero_le_one (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hk_ge 4)
          have hdy : dist y ((0 : ℝ), (1 : ℝ)) < r / 2 :=
            lt_of_le_of_lt (le_trans (hB_dist k y (hF_sub_B k hyFk)) hδ_le) hδK
          have hxy : dist x y < r / 2 := by
            simpa [Metric.mem_ball, dist_comm] using hy.1
          have htri : r ≤ dist x y + dist y ((0 : ℝ), (1 : ℝ)) :=
            dist_triangle x y ((0 : ℝ), (1 : ℝ))
          linarith
    · rcases hyS with rfl | hyU
      · exact Or.inl rfl
      · rcases Set.mem_iUnion₂.mp hyU with ⟨k, _, hyFk⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨k, hyFk⟩)
  have hW_compact : IsCompact W := by
    have hsub_cc : W ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      hW_sub.trans (Set.prod_mono Set.Ico_subset_Icc_self Subset.rfl)
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hW_closed hsub_cc
  have hW_jm : IsJordanMeasurable W := by
    refine ⟨hW_compact.isBounded, ?_⟩
    have hfront_sub : frontier W ⊆ W := by
      have h1 : frontier W = closure W \ interior W := rfl
      rw [h1, hW_closed.closure_eq]
      exact Set.sdiff_subset
    exact nonpos_iff_eq_zero.mp ((measure_mono hfront_sub).trans hW_vol.le)
  refine ⟨W, hW_sub, hW_compact, hW_jm, hW_vol, fun hO ↦ ?_⟩
  obtain ⟨C, hC_pos, hbd⟩ := hO.exists_pos
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hbd.bound
  let k : ℕ := max N₀ (Nat.ceil C + 1)
  have hn_ge_N₀ : N₀ ≤ nSeq k := (le_max_left N₀ _).trans (hk_le_nSeq k)
  have hbn := hN₀ (nSeq k) hn_ge_N₀
  have hn_ge2 : 2 ≤ nSeq k := (hnSeq_spec k).1
  have hlog_nn : 0 ≤ Real.log (Nat.cast (nSeq k) : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ nSeq k))
  have hrpow_nn : 0 ≤ (Nat.cast (nSeq k) : ℝ) ^ 2 *
      (Real.log (Nat.cast (nSeq k) : ℝ)) ^ (15 / 2 : ℝ) := by positivity
  rw [hW_vol, ENNReal.toReal_zero, zero_div, zero_mul, sub_zero,
    Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrpow_nn] at hbn
  have hcard_le : (balancedBoxCount (nSeq k) (δ k) (δ k) : ℝ) ≤
      ((balancedWordsInRegion (nSeq k) W).card : ℝ) := by
    have hsub_fin : balancedWordsInRegion (nSeq k) (B k) ⊆ balancedWordsInRegion (nSeq k) W := by
      intro w hw
      rw [mem_balancedWordsInRegion] at hw ⊢
      refine ⟨hw.1, pick k w, ?_, ?_⟩
      · exact Or.inr (Set.mem_iUnion.mpr ⟨k, Finset.mem_coe.mpr (Finset.mem_image_of_mem _
          (mem_balancedWordsInRegion.mpr hw))⟩)
      · dsimp only [pick]
        split_ifs with hex
        · exact (Classical.choose_spec hex).2
        · exact absurd hw.2 hex
    have hbox_eq : balancedBoxCount (nSeq k) (δ k) (δ k) =
        (balancedWordsInRegion (nSeq k) (B k)).card := by
      rw [balancedBoxCount_def]
    rw [hbox_eq]
    exact_mod_cast Finset.card_le_card hsub_fin
  have hC_lt : C < (k : ℝ) + 1 := by
    have h1 : (Nat.ceil C + 1 : ℕ) ≤ k := le_max_right _ _
    have h2 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have h3 : ((Nat.ceil C + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hC_mul : C * ((Nat.cast (nSeq k) : ℝ) ^ 2 *
      (Real.log (Nat.cast (nSeq k) : ℝ)) ^ (15 / 2 : ℝ)) ≤
      ((k : ℝ) + 1) * (Nat.cast (nSeq k) : ℝ) ^ 2 *
        (Real.log (Nat.cast (nSeq k) : ℝ)) ^ (15 / 2 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hC_lt.le hrpow_nn
    linarith
  linarith [(hnSeq_spec k).2]

end JordanRegionErratum

section DyadicRatioSpacing

/-- Section 5 dyadic rational-ratio spacing sum at `BalancedWords4.tex:774-776` (in the proof of
Theorem 2, distinct from Lemma 7 at `BalancedWords4.tex:591-600`):
$$\sum_{K < m_1, m_2 \le 2K} \sum_{\substack{N < b_1, b_2 \le 2N \\
|m_1/b_1 - m_2/b_2| < 1/(4LM)}} 1.$$ -/
@[expose, nolint defsWithUnderscore] noncomputable def line776SpacingSum (K L M N : ℕ) : ℝ :=
  ∑ m₁ ∈ Finset.Ioc K (2 * K), ∑ m₂ ∈ Finset.Ioc K (2 * K),
    ∑ b₁ ∈ Finset.Ioc N (2 * N), ∑ b₂ ∈ Finset.Ioc N (2 * N),
      if |(m₁ : ℝ) / (b₁ : ℝ) - (m₂ : ℝ) / (b₂ : ℝ)| < 1 / (4 * (L : ℝ) * (M : ℝ))
      then (1 : ℝ) else 0

/-- Definitional unfolding of `Papers.arxiv_2103_13619.line776SpacingSum`. -/
theorem line776SpacingSum_def (K L M N : ℕ) :
    line776SpacingSum K L M N =
      ∑ m₁ ∈ Finset.Ioc K (2 * K), ∑ m₂ ∈ Finset.Ioc K (2 * K),
        ∑ b₁ ∈ Finset.Ioc N (2 * N), ∑ b₂ ∈ Finset.Ioc N (2 * N),
          if |(m₁ : ℝ) / (b₁ : ℝ) - (m₂ : ℝ) / (b₂ : ℝ)| < 1 / (4 * (L : ℝ) * (M : ℝ))
          then (1 : ℝ) else 0 := rfl

private lemma line776SpacingSum_eq_sum_card (K L M N : ℕ) :
    line776SpacingSum K L M N =
      ∑ m₁ ∈ Finset.Ioc K (2 * K), ∑ b₁ ∈ Finset.Ioc N (2 * N),
        (((Finset.Ioc K (2 * K) ×ˢ Finset.Ioc N (2 * N)).filter fun p : ℕ × ℕ ↦
          |(m₁ : ℝ) / (b₁ : ℝ) - (p.1 : ℝ) / (p.2 : ℝ)| <
            1 / (4 * (L : ℝ) * (M : ℝ))).card : ℝ) := by
  rw [line776SpacingSum_def]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [← Finset.sum_product', Finset.sum_boole]

private lemma card_Ioc_linear_eq_le_gcd {K N m₁ b₁ : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N)
    (hm₁ : m₁ ∈ Finset.Ioc K (2 * K)) (hb₁ : b₁ ∈ Finset.Ioc N (2 * N)) (r : ℤ) :
    ((Finset.Ioc K (2 * K) ×ˢ Finset.Ioc N (2 * N)).filter
      (fun p : ℕ × ℕ ↦ (m₁ : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) * (b₁ : ℤ) = r)).card ≤
      Nat.gcd m₁ b₁ := by
  have hm₁_ge : K + 1 ≤ m₁ := (Finset.mem_Ioc.mp hm₁).1
  have hb₁_ge : N + 1 ≤ b₁ := (Finset.mem_Ioc.mp hb₁).1
  have hm₁_pos : 0 < m₁ := by omega
  have hb₁_pos : 0 < b₁ := by omega
  let d : ℕ := Nat.gcd m₁ b₁
  let u : ℕ := m₁ / d
  let q : ℕ := b₁ / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b₁ hm₁_pos
  have hdu : d * u = m₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left m₁ b₁)
  have hdq : d * q = b₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right m₁ b₁)
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with hq0 | hq
    · exfalso; rw [hq0, mul_zero] at hdq; omega
    · exact hq
  have hgcd_qu : Nat.gcd q u = 1 := by
    have h1 : d * Nat.gcd q u = d * 1 := by
      rw [← Nat.gcd_mul_left, hdq, hdu, Nat.gcd_comm, mul_one]
    exact mul_left_cancel₀ hd_pos.ne' h1
  let S := (Finset.Ioc K (2 * K) ×ˢ Finset.Ioc N (2 * N)).filter
    (fun p : ℕ × ℕ ↦ (m₁ : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) * (b₁ : ℤ) = r)
  let φ : ℕ × ℕ → ℕ := fun p ↦ (p.2 - (N + 1)) / q
  have hmaps : Set.MapsTo φ S (Finset.range d) := fun p hp ↦ by
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hp
    simp only [φ, Finset.mem_coe, Finset.mem_range, Nat.div_lt_iff_lt_mul hq_pos]
    have hltN : p.2 - (N + 1) < N := by omega
    have hle_dq : N + 1 ≤ d * q := by rw [hdq]; exact hb₁_ge
    omega
  have hinj : (S : Set (ℕ × ℕ)).InjOn φ := fun ⟨m₂, b₂⟩ hp ⟨m₂', b₂'⟩ hp' hφ ↦ by
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Ioc] at hp hp'
    simp only [φ] at hφ
    have hlin : (m₁ : ℤ) * ((b₂ : ℤ) - (b₂' : ℤ)) = (b₁ : ℤ) * ((m₂ : ℤ) - (m₂' : ℤ)) := by
      linarith [hp.2, hp'.2]
    have hlin_u : (u : ℤ) * ((b₂ : ℤ) - (b₂' : ℤ)) = (q : ℤ) * ((m₂ : ℤ) - (m₂' : ℤ)) := by
      have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      apply mul_left_cancel₀ hd_ne
      have hdu_z : (d : ℤ) * (u : ℤ) = (m₁ : ℤ) := by exact_mod_cast hdu
      have hdq_z : (d : ℤ) * (q : ℤ) = (b₁ : ℤ) := by exact_mod_cast hdq
      calc (d : ℤ) * ((u : ℤ) * ((b₂ : ℤ) - (b₂' : ℤ)))
          = ((d : ℤ) * (u : ℤ)) * ((b₂ : ℤ) - (b₂' : ℤ)) := by ring
        _ = (m₁ : ℤ) * ((b₂ : ℤ) - (b₂' : ℤ)) := by rw [hdu_z]
        _ = (b₁ : ℤ) * ((m₂ : ℤ) - (m₂' : ℤ)) := hlin
        _ = ((d : ℤ) * (q : ℤ)) * ((m₂ : ℤ) - (m₂' : ℤ)) := by rw [hdq_z]
        _ = (d : ℤ) * ((q : ℤ) * ((m₂ : ℤ) - (m₂' : ℤ))) := by ring
    have hbez : (1 : ℤ) = (q : ℤ) * Nat.gcdA q u + (u : ℤ) * Nat.gcdB q u := by
      simpa [hgcd_qu] using Nat.gcd_eq_gcd_ab q u
    let t : ℤ := Nat.gcdA q u * ((b₂ : ℤ) - (b₂' : ℤ)) + Nat.gcdB q u * ((m₂ : ℤ) - (m₂' : ℤ))
    have hqt : (b₂ : ℤ) - (b₂' : ℤ) = (q : ℤ) * t := by
      calc (b₂ : ℤ) - (b₂' : ℤ)
          = 1 * ((b₂ : ℤ) - (b₂' : ℤ)) := (one_mul _).symm
        _ = ((q : ℤ) * Nat.gcdA q u + (u : ℤ) * Nat.gcdB q u) * ((b₂ : ℤ) - (b₂' : ℤ)) := by
            rw [← hbez]
        _ = (q : ℤ) * Nat.gcdA q u * ((b₂ : ℤ) - (b₂' : ℤ)) +
              Nat.gcdB q u * ((u : ℤ) * ((b₂ : ℤ) - (b₂' : ℤ))) := by ring
        _ = (q : ℤ) * Nat.gcdA q u * ((b₂ : ℤ) - (b₂' : ℤ)) +
              Nat.gcdB q u * ((q : ℤ) * ((m₂ : ℤ) - (m₂' : ℤ))) := by rw [hlin_u]
        _ = (q : ℤ) * t := by dsimp only [t]; ring
    have hdiv1 : b₂ - (N + 1) = q * ((b₂ - (N + 1)) / q) + (b₂ - (N + 1)) % q :=
      (Nat.div_add_mod (b₂ - (N + 1)) q).symm
    have hdiv2 : b₂' - (N + 1) = q * ((b₂ - (N + 1)) / q) + (b₂' - (N + 1)) % q := by
      rw [hφ]; exact (Nat.div_add_mod (b₂' - (N + 1)) q).symm
    have hrem1 : (b₂ - (N + 1)) % q < q := Nat.mod_lt _ hq_pos
    have hrem2 : (b₂' - (N + 1)) % q < q := Nat.mod_lt _ hq_pos
    have hb₂_ge : N + 1 ≤ b₂ := hp.1.2.1
    have hb₂'_ge : N + 1 ≤ b₂' := hp'.1.2.1
    have hdiff_lt : -((q : ℤ)) < (b₂ : ℤ) - (b₂' : ℤ) ∧ (b₂ : ℤ) - (b₂' : ℤ) < (q : ℤ) := by
      have hb₂_eq : b₂ = q * ((b₂ - (N + 1)) / q) + (b₂ - (N + 1)) % q + (N + 1) := by omega
      have hb₂'_eq : b₂' = q * ((b₂ - (N + 1)) / q) + (b₂' - (N + 1)) % q + (N + 1) := by omega
      omega
    have ht0 : t = 0 := by
      have hq_z : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq_pos
      rcases lt_trichotomy t 0 with ht_neg | ht_zero | ht_pos
      · exfalso
        have ht_le : t ≤ -1 := by omega
        have hle : (q : ℤ) * t ≤ (q : ℤ) * (-1) := mul_le_mul_of_nonneg_left ht_le hq_z.le
        linarith [hdiff_lt.1, hqt]
      · exact ht_zero
      · exfalso
        have ht_ge : 1 ≤ t := by omega
        have hge : (q : ℤ) * 1 ≤ (q : ℤ) * t := mul_le_mul_of_nonneg_left ht_ge hq_z.le
        linarith [hdiff_lt.2, hqt]
    have hb_eq : b₂ = b₂' := by rw [ht0, mul_zero] at hqt; omega
    subst hb_eq
    have hm_eq : m₂ = m₂' := by
      rw [sub_self, mul_zero] at hlin
      have hb₁_ne : (b₁ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁_pos.ne'
      have hsub0 : (m₂ : ℤ) - (m₂' : ℤ) = 0 := (mul_eq_zero.mp hlin.symm).resolve_left hb₁_ne
      omega
    subst hm_eq
    rfl
  exact (Finset.card_le_card_of_injOn φ hmaps hinj).trans_eq (Finset.card_range d)

/-- **Counterexample to the Section 5 spacing-sum bound (`BalancedWords4.tex:774-776`, in the
proof of Theorem 2)**: for `K = L = M = N`, the equal-ratio pairs `m₁ / b₁ = m₂ / b₂` contribute
at least `c N^2 log N`, so `line776SpacingSum N N N N` is **not** `O(N^2 (N^2 / (4 N^3) + 1))`
as `N → ∞`. -/
theorem not_isBigO_line776_spacing_sum :
    ¬ ((fun N : ℕ ↦ line776SpacingSum N N N N)
        =O[Filter.atTop]
          (fun N : ℕ ↦
            (N : ℝ) * (N : ℝ) *
              ((N : ℝ) ^ 2 / (4 * (N : ℝ) * (N : ℝ) * (N : ℝ)) + 1))) := by
  obtain ⟨c₁, hc₁, _, _, N₀, _, htot⟩ := Nat.exists_sum_totient_div_sq_bounds
  have hlower : ∀ N ≥ max (3 * N₀) 16,
      (c₁ / 72) * (N : ℝ) ^ 2 * Real.log (N : ℝ) ≤ line776SpacingSum N N N N := by
    intro N hN
    have hN16 : 16 ≤ N := (le_max_right _ _).trans hN
    have hN30 : 3 * N₀ ≤ N := (le_max_left _ _).trans hN
    have hN3_ge : N₀ ≤ N / 3 := by omega
    let S : Finset ℕ := Finset.Ioc (4 * N / 3) (2 * N)
    let P : ℕ → ℕ → Finset (ℕ × ℕ) := fun m₁ b₁ ↦
      (Finset.Ioc N (2 * N) ×ˢ Finset.Ioc N (2 * N)).filter fun p : ℕ × ℕ ↦
        |(m₁ : ℝ) / (b₁ : ℝ) - (p.1 : ℝ) / (p.2 : ℝ)| < 1 / (4 * (N : ℝ) * (N : ℝ))
    have hS_sub : S ⊆ Finset.Ioc N (2 * N) := by
      intro x hx
      rw [Finset.mem_Ioc] at hx ⊢
      omega
    have hline_lb :
        (∑ m₁ ∈ S, ∑ b₁ ∈ S,
            ((Finset.Ioc (3 * Nat.gcd m₁ b₁ / 4) (Nat.gcd m₁ b₁)).card : ℝ)) ≤
          line776SpacingSum N N N N := by
      have hcard_row : ∀ m₁ ∈ S, ∀ b₁ ∈ S,
          ((Finset.Ioc (3 * Nat.gcd m₁ b₁ / 4) (Nat.gcd m₁ b₁)).card : ℝ) ≤
            ((P m₁ b₁).card : ℝ) := by
        intro m₁ hm₁ b₁ hb₁
        rw [Finset.mem_Ioc] at hm₁ hb₁
        let g : ℕ := Nat.gcd m₁ b₁
        have hm₁_pos : 0 < m₁ := by omega
        have hb₁_pos : 0 < b₁ := by omega
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b₁ hm₁_pos
        have hgm₁ : g * (m₁ / g) = m₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left m₁ b₁)
        have hgb₁ : g * (b₁ / g) = b₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right m₁ b₁)
        have hm₁_3 : 4 * N < 3 * m₁ := by
          have := Nat.lt_mul_div_succ (4 * N) (by decide : 0 < 3)
          omega
        have hb₁_3 : 4 * N < 3 * b₁ := by
          have := Nat.lt_mul_div_succ (4 * N) (by decide : 0 < 3)
          omega
        refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn
          (fun k ↦ (k * (m₁ / g), k * (b₁ / g))) ?_ ?_)
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_Ioc] at hk
          have hk_4 : 3 * g < 4 * k := by
            have := Nat.lt_mul_div_succ (3 * g) (by decide : 0 < 4)
            omega
          have hk_pos : 0 < k := by omega
          have hm₂_gt : N < k * (m₁ / g) := by
            have h12 : (4 * N) * (3 * g) < (3 * m₁) * (4 * k) :=
              (Nat.mul_lt_mul_of_pos_right hm₁_3 (by positivity)).trans
                (Nat.mul_lt_mul_of_pos_left hk_4 (by positivity))
            have hlhs : (4 * N) * (3 * g) = 12 * g * N := by ring
            have hrhs : (3 * m₁) * (4 * k) = 12 * g * (k * (m₁ / g)) := by
              calc (3 * m₁) * (4 * k) = 12 * m₁ * k := by ring
                _ = 12 * (g * (m₁ / g)) * k := by rw [hgm₁]
                _ = 12 * g * (k * (m₁ / g)) := by ring
            rw [hlhs, hrhs] at h12
            exact Nat.lt_of_mul_lt_mul_left h12
          have hb₂_gt : N < k * (b₁ / g) := by
            have h12 : (4 * N) * (3 * g) < (3 * b₁) * (4 * k) :=
              (Nat.mul_lt_mul_of_pos_right hb₁_3 (by positivity)).trans
                (Nat.mul_lt_mul_of_pos_left hk_4 (by positivity))
            have hlhs : (4 * N) * (3 * g) = 12 * g * N := by ring
            have hrhs : (3 * b₁) * (4 * k) = 12 * g * (k * (b₁ / g)) := by
              calc (3 * b₁) * (4 * k) = 12 * b₁ * k := by ring
                _ = 12 * (g * (b₁ / g)) * k := by rw [hgb₁]
                _ = 12 * g * (k * (b₁ / g)) := by ring
            rw [hlhs, hrhs] at h12
            exact Nat.lt_of_mul_lt_mul_left h12
          have hm₂_le : k * (m₁ / g) ≤ 2 * N :=
            (Nat.mul_le_mul_right _ hk.2).trans (hgm₁.le.trans hm₁.2)
          have hb₂_le : k * (b₁ / g) ≤ 2 * N :=
            (Nat.mul_le_mul_right _ hk.2).trans (hgb₁.le.trans hb₁.2)
          simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc]
          refine ⟨⟨⟨hm₂_gt, hm₂_le⟩, ⟨hb₂_gt, hb₂_le⟩⟩, ?_⟩
          have hb₁R : (b₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁_pos.ne'
          have hb₂R : ((k * (b₁ / g) : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (by omega : k * (b₁ / g) ≠ 0)
          have heq_cross : (m₁ : ℝ) * ((k * (b₁ / g) : ℕ) : ℝ) =
              ((k * (m₁ / g) : ℕ) : ℝ) * (b₁ : ℝ) := by
            have hZ : m₁ * (k * (b₁ / g)) = (k * (m₁ / g)) * b₁ := by
              apply mul_left_cancel₀ hg_pos.ne'
              calc g * (m₁ * (k * (b₁ / g))) = m₁ * k * (g * (b₁ / g)) := by ring
                _ = m₁ * k * b₁ := by rw [hgb₁]
                _ = k * (g * (m₁ / g)) * b₁ := by rw [hgm₁]; ring
                _ = g * ((k * (m₁ / g)) * b₁) := by ring
            exact_mod_cast hZ
          have hdiff0 : (m₁ : ℝ) / (b₁ : ℝ) -
              ((k * (m₁ / g) : ℕ) : ℝ) / ((k * (b₁ / g) : ℕ) : ℝ) = 0 := by
            rw [sub_eq_zero, div_eq_div_iff hb₁R hb₂R]
            exact heq_cross
          rw [hdiff0, abs_zero]
          positivity
        · intro k _ k' _ heq
          have hdiv_pos : 0 < m₁ / g :=
            Nat.div_pos (Nat.le_of_dvd hm₁_pos (Nat.gcd_dvd_left m₁ b₁)) hg_pos
          have hk_eq : k * (m₁ / g) = k' * (m₁ / g) := (Prod.ext_iff.mp heq).1
          exact mul_right_cancel₀ hdiv_pos.ne' hk_eq
      have hS_sum :
          (∑ m₁ ∈ S, ∑ b₁ ∈ S,
              ((Finset.Ioc (3 * Nat.gcd m₁ b₁ / 4) (Nat.gcd m₁ b₁)).card : ℝ)) ≤
            ∑ m₁ ∈ S, ∑ b₁ ∈ S, ((P m₁ b₁).card : ℝ) :=
        Finset.sum_le_sum fun m₁ hm₁ ↦ Finset.sum_le_sum fun b₁ hb₁ ↦ hcard_row m₁ hm₁ b₁ hb₁
      have hsub_sum :
          (∑ m₁ ∈ S, ∑ b₁ ∈ S, ((P m₁ b₁).card : ℝ)) ≤
            ∑ m₁ ∈ Finset.Ioc N (2 * N), ∑ b₁ ∈ Finset.Ioc N (2 * N), ((P m₁ b₁).card : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _).trans
          (Finset.sum_le_sum fun _ _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ Nat.cast_nonneg _)
      rw [line776SpacingSum_eq_sum_card]
      exact hS_sum.trans hsub_sum
    have hgcd_lb :
        (1 / 4 : ℝ) * ∑ p ∈ S ×ˢ S, (Nat.gcd p.1 p.2 : ℝ) ≤
          ∑ m₁ ∈ S, ∑ b₁ ∈ S,
            ((Finset.Ioc (3 * Nat.gcd m₁ b₁ / 4) (Nat.gcd m₁ b₁)).card : ℝ) := by
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_le_sum fun m₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b₁ _ ↦ ?_
      rw [Nat.card_Ioc]
      have h4 : (Nat.gcd m₁ b₁ : ℝ) ≤
          4 * ((Nat.gcd m₁ b₁ - 3 * Nat.gcd m₁ b₁ / 4 : ℕ) : ℝ) := by
        have hnat : Nat.gcd m₁ b₁ ≤ 4 * (Nat.gcd m₁ b₁ - 3 * Nat.gcd m₁ b₁ / 4) := by omega
        exact_mod_cast hnat
      linarith
    have hdiv_lb :
        (N : ℝ) ^ 2 / 9 * ∑ d ∈ Finset.Icc 1 (N / 3), (d.totient : ℝ) / (d : ℝ) ^ 2 ≤
          ∑ p ∈ S ×ˢ S, (Nat.gcd p.1 p.2 : ℝ) := by
      have hsum_phi : ∀ p ∈ S ×ˢ S,
          (∑ d ∈ Finset.Icc 1 (N / 3), if d ∣ p.1 ∧ d ∣ p.2 then (d.totient : ℝ) else 0) ≤
            (Nat.gcd p.1 p.2 : ℝ) := fun p hp ↦ by
        have htot_g : (Nat.gcd p.1 p.2 : ℝ) =
            ∑ d ∈ (Nat.gcd p.1 p.2).divisors, (d.totient : ℝ) := by
          exact_mod_cast (Nat.sum_totient (Nat.gcd p.1 p.2)).symm
        rw [htot_g, ← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.cast_nonneg _)
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdIcc, hd1, hd2⟩
        have hp1_pos : 0 < p.1 := by
          rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
          have := (Finset.mem_Ioc.mp hp1).1
          omega
        have hg_pos : Nat.gcd p.1 p.2 ≠ 0 := (Nat.gcd_pos_of_pos_left p.2 hp1_pos).ne'
        exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hd1 hd2, hg_pos⟩
      have hswap :
          (∑ p ∈ S ×ˢ S, ∑ d ∈ Finset.Icc 1 (N / 3),
              if d ∣ p.1 ∧ d ∣ p.2 then (d.totient : ℝ) else 0) =
            ∑ d ∈ Finset.Icc 1 (N / 3), (d.totient : ℝ) * (((S.filter (d ∣ ·)).card : ℝ) ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hprod_filt :
            (∑ p ∈ S ×ˢ S, if d ∣ p.1 ∧ d ∣ p.2 then (d.totient : ℝ) else 0) =
              ((S.filter (d ∣ ·) ×ˢ S.filter (d ∣ ·)).card : ℝ) * (d.totient : ℝ) := by
          have heq : (S ×ˢ S).filter (fun p : ℕ × ℕ ↦ d ∣ p.1 ∧ d ∣ p.2) =
              S.filter (d ∣ ·) ×ˢ S.filter (d ∣ ·) := by
            ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product]; tauto
          rw [← Finset.sum_filter, heq, Finset.sum_const, nsmul_eq_mul]
        rw [hprod_filt, Finset.card_product, Nat.cast_mul, sq]
        ring
      have hmult_lb : ∀ d ∈ Finset.Icc 1 (N / 3),
          (N : ℝ) / (3 * (d : ℝ)) ≤ ((S.filter (d ∣ ·)).card : ℝ) := fun d hd ↦ by
        rcases Finset.mem_Icc.mp hd with ⟨hd1, hdN⟩
        have hcard_q : (Finset.Ioc (4 * N / (3 * d)) (2 * N / d)).card ≤
            (S.filter (d ∣ ·)).card := by
          refine Finset.card_le_card_of_injOn (fun q ↦ d * q) ?_ ?_
          · intro q hq
            rw [Finset.mem_coe, Finset.mem_Ioc] at hq
            simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
            refine ⟨⟨?_, ?_⟩, dvd_mul_right d q⟩
            · have hlt : 4 * N < 3 * (d * q) := by
                have h1 : 4 * N < (3 * d) * (4 * N / (3 * d) + 1) :=
                  Nat.lt_mul_div_succ (4 * N) (by omega)
                have h2 : (3 * d) * (4 * N / (3 * d) + 1) ≤ 3 * (d * q) := by
                  calc (3 * d) * (4 * N / (3 * d) + 1) ≤ (3 * d) * q := Nat.mul_le_mul_left _ hq.1
                    _ = 3 * (d * q) := by ring
                exact h1.trans_le h2
              have h3 : 3 * (4 * N / 3) ≤ 4 * N := Nat.mul_div_le (4 * N) 3
              omega
            · exact (Nat.mul_le_mul_left d hq.2).trans (Nat.mul_div_le (2 * N) d)
          · intro a _ b _ hab
            exact mul_left_cancel₀ (by omega : d ≠ 0) hab
        have hsub_le : 4 * N / (3 * d) ≤ 2 * N / d := by
          rw [← Nat.div_div_eq_div_mul]
          exact Nat.div_le_div_right (by omega)
        have hle_diff : (N : ℝ) / (3 * (d : ℝ)) ≤
            ((2 * N / d - 4 * N / (3 * d) : ℕ) : ℝ) := by
          have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
          have h3d_pos : (0 : ℝ) < 3 * (d : ℝ) := by positivity
          have hup : (2 * (N : ℝ)) / (d : ℝ) - 1 < ((2 * N / d : ℕ) : ℝ) := by
            have h1 : 2 * N < d * (2 * N / d + 1) := Nat.lt_mul_div_succ (2 * N) hd1
            have h1R : 2 * (N : ℝ) < (d : ℝ) * (((2 * N / d : ℕ) : ℝ) + 1) := by
              exact_mod_cast h1
            rw [div_sub_one hdR.ne', div_lt_iff₀ hdR]
            linarith
          have hlo : ((4 * N / (3 * d) : ℕ) : ℝ) ≤ (4 * (N : ℝ)) / (3 * (d : ℝ)) := by
            have h1 : (3 * d) * (4 * N / (3 * d)) ≤ 4 * N := Nat.mul_div_le (4 * N) (3 * d)
            have h1R : ((4 * N / (3 * d) : ℕ) : ℝ) * (3 * (d : ℝ)) ≤ 4 * (N : ℝ) := by
              have h1R' : (3 * (d : ℝ)) * ((4 * N / (3 * d) : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
                exact_mod_cast h1
              linarith
            exact (le_div_iff₀ h3d_pos).mpr h1R
          have h1le : (1 : ℝ) ≤ (N : ℝ) / (3 * (d : ℝ)) := by
            rw [one_le_div h3d_pos]
            exact_mod_cast (by omega : 3 * d ≤ N)
          have hcast_sub : ((2 * N / d - 4 * N / (3 * d) : ℕ) : ℝ) =
              ((2 * N / d : ℕ) : ℝ) - ((4 * N / (3 * d) : ℕ) : ℝ) := by
            rw [Nat.cast_sub hsub_le]
          rw [hcast_sub]
          have hcalc : (2 * (N : ℝ)) / (d : ℝ) - 1 - (4 * (N : ℝ)) / (3 * (d : ℝ)) =
              2 * ((N : ℝ) / (3 * (d : ℝ))) - 1 := by
            field_simp [hdR.ne']; ring
          linarith
        have hcast_card : ((Finset.Ioc (4 * N / (3 * d)) (2 * N / d)).card : ℝ) =
            ((2 * N / d - 4 * N / (3 * d) : ℕ) : ℝ) := by
          rw [Nat.card_Ioc]
        exact hle_diff.trans (hcast_card ▸ Nat.cast_le.mpr hcard_q)
      calc (N : ℝ) ^ 2 / 9 * ∑ d ∈ Finset.Icc 1 (N / 3), (d.totient : ℝ) / (d : ℝ) ^ 2
          = ∑ d ∈ Finset.Icc 1 (N / 3), (d.totient : ℝ) * ((N : ℝ) / (3 * (d : ℝ))) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d hd ↦ ?_
            have hd_ne : (d : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
            field_simp [hd_ne]; ring
        _ ≤ ∑ d ∈ Finset.Icc 1 (N / 3), (d.totient : ℝ) * (((S.filter (d ∣ ·)).card : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            have h3d_pos : (0 : ℝ) ≤ (N : ℝ) / (3 * (d : ℝ)) := by positivity
            have hsq : ((N : ℝ) / (3 * (d : ℝ))) ^ 2 ≤ ((S.filter (d ∣ ·)).card : ℝ) ^ 2 :=
              pow_le_pow_left₀ h3d_pos (hmult_lb d hd) 2
            exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
        _ = ∑ p ∈ S ×ˢ S, ∑ d ∈ Finset.Icc 1 (N / 3),
              if d ∣ p.1 ∧ d ∣ p.2 then (d.totient : ℝ) else 0 := hswap.symm
        _ ≤ ∑ p ∈ S ×ˢ S, (Nat.gcd p.1 p.2 : ℝ) := Finset.sum_le_sum hsum_phi
    have hlog_half : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((N / 3 : ℕ) : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hdiv_ge : (N : ℝ) / 4 ≤ ((N / 3 : ℕ) : ℝ) := by
        have hnat : N ≤ 4 * (N / 3) := by omega
        have hR : (N : ℝ) ≤ 4 * ((N / 3 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hsqrt_le : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / 4 := by
        have h16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
        have hsq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ ((N : ℝ) / 4) ^ 2 := by
          rw [← Real.rpow_two ((N : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hNpos.le]
          norm_num
          nlinarith
        exact le_of_sq_le_sq hsq (by positivity)
      have h1 : Real.log ((N : ℝ) ^ (1 / 2 : ℝ)) ≤ Real.log ((N / 3 : ℕ) : ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos hNpos _) (hsqrt_le.trans hdiv_ge)
      simpa only [Real.log_rpow hNpos] using h1
    have hsum_phi_lb := (htot (N / 3) hN3_ge).1
    calc (c₁ / 72) * (N : ℝ) ^ 2 * Real.log (N : ℝ)
        = (1 / 36) * (N : ℝ) ^ 2 * (c₁ * ((1 / 2 : ℝ) * Real.log (N : ℝ))) := by ring
      _ ≤ (1 / 36) * (N : ℝ) ^ 2 * (c₁ * Real.log ((N / 3 : ℕ) : ℝ)) := by gcongr
      _ ≤ (1 / 36) * (N : ℝ) ^ 2 *
            ∑ d ∈ Finset.Icc 1 (N / 3), (d.totient : ℝ) / (d : ℝ) ^ 2 := by gcongr
      _ = (1 / 4) * ((N : ℝ) ^ 2 / 9 *
            ∑ d ∈ Finset.Icc 1 (N / 3), (d.totient : ℝ) / (d : ℝ) ^ 2) := by ring
      _ ≤ (1 / 4) * ∑ p ∈ S ×ˢ S, (Nat.gcd p.1 p.2 : ℝ) := by gcongr
      _ ≤ ∑ m₁ ∈ S, ∑ b₁ ∈ S,
            ((Finset.Ioc (3 * Nat.gcd m₁ b₁ / 4) (Nat.gcd m₁ b₁)).card : ℝ) := hgcd_lb
      _ ≤ line776SpacingSum N N N N := hline_lb
  intro hO
  obtain ⟨C, hC_pos, hbd⟩ := hO.exists_pos
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hbd.bound
  let kC : ℝ := 144 * C / c₁
  have hlog_lim : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hlog_lim.eventually_gt_atTop kC)
  let N : ℕ := max (max (3 * N₀) 16) (max N₁ N₂)
  have hN16 : 16 ≤ N := (le_max_right (3 * N₀) 16).trans (le_max_left _ _)
  have hN_ge : max (3 * N₀) 16 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbound := hN₁ N ((le_max_left N₁ N₂).trans (le_max_right _ _))
  have hlog_gt : kC < Real.log (N : ℝ) := hN₂ N ((le_max_right N₁ N₂).trans (le_max_right _ _))
  have hrhs_le :
      |(N : ℝ) * (N : ℝ) * ((N : ℝ) ^ 2 / (4 * (N : ℝ) * (N : ℝ) * (N : ℝ)) + 1)| ≤
        2 * (N : ℝ) ^ 2 := by
    have hnn : 0 ≤ (N : ℝ) * (N : ℝ) * ((N : ℝ) ^ 2 / (4 * (N : ℝ) * (N : ℝ) * (N : ℝ)) + 1) := by
      positivity
    rw [abs_of_nonneg hnn]
    have hdiv_le : (N : ℝ) ^ 2 / (4 * (N : ℝ) * (N : ℝ) * (N : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith
    calc (N : ℝ) * (N : ℝ) * ((N : ℝ) ^ 2 / (4 * (N : ℝ) * (N : ℝ) * (N : ℝ)) + 1)
        ≤ (N : ℝ) * (N : ℝ) * (1 + 1) := by gcongr
      _ = 2 * (N : ℝ) ^ 2 := by ring
  have hline_nn : 0 ≤ line776SpacingSum N N N N := by
    rw [line776SpacingSum_def]
    refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
    split_ifs <;> norm_num
  rw [Real.norm_of_nonneg hline_nn, Real.norm_eq_abs] at hbound
  have hle_2C : line776SpacingSum N N N N ≤ 2 * C * (N : ℝ) ^ 2 :=
    hbound.trans (by calc C * _ ≤ C * (2 * (N : ℝ) ^ 2) := by gcongr
      _ = 2 * C * (N : ℝ) ^ 2 := by ring)
  have hlt_lb : 2 * C * (N : ℝ) ^ 2 < (c₁ / 72) * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by
    have h1 : 2 * C < (c₁ / 72) * Real.log (N : ℝ) := by
      have h2 := mul_lt_mul_of_pos_left hlog_gt (by positivity : 0 < c₁ / 72)
      have h3 : (c₁ / 72) * kC = 2 * C := by dsimp [kC]; field_simp [hc₁.ne']; ring
      linarith
    exact (mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hN_pos)).trans_eq (by ring)
  linarith [hlower N hN_ge]

/-- **Repaired Section 5 spacing-sum bound (`BalancedWords4.tex:774-776`, in the proof of
Theorem 2)**: uniform upper bound for the dyadic rational-ratio spacing sum: there exists `C > 0`
such that for all integers `1 ≤ K, L, M, N`,
`line776SpacingSum K L M N ≤ C * (K * N * Real.log (2 * min K N) + K * N * (N^2 / (L * M) + 1))`.
-/
theorem exists_line776SpacingSum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ K L M N : ℕ, 1 ≤ K → 1 ≤ L → 1 ≤ M → 1 ≤ N →
      line776SpacingSum K L M N ≤
        C * ((K : ℝ) * (N : ℝ) * Real.log (2 * (min K N : ℝ)) +
          (K : ℝ) * (N : ℝ) * ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ)) + 1)) := by
  refine ⟨19, by norm_num, fun K L M N hK hL hM hN ↦ ?_⟩
  rw [line776SpacingSum_eq_sum_card]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrow : ∀ m₁ ∈ Finset.Ioc K (2 * K), ∀ b₁ ∈ Finset.Ioc N (2 * N),
      (((Finset.Ioc K (2 * K) ×ˢ Finset.Ioc N (2 * N)).filter fun p : ℕ × ℕ ↦
        |(m₁ : ℝ) / (b₁ : ℝ) - (p.1 : ℝ) / (p.2 : ℝ)| <
          1 / (4 * (L : ℝ) * (M : ℝ))).card : ℝ) ≤
        2 * ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ))) + (Nat.gcd m₁ b₁ : ℝ) := by
    intro m₁ hm₁ b₁ hb₁
    have hm₁_ge : K + 1 ≤ m₁ := (Finset.mem_Ioc.mp hm₁).1
    have hb₁_ge : N + 1 ≤ b₁ := (Finset.mem_Ioc.mp hb₁).1
    have hb₁_le : b₁ ≤ 2 * N := (Finset.mem_Ioc.mp hb₁).2
    have hb₁_pos : 0 < b₁ := by omega
    let d : ℕ := Nat.gcd m₁ b₁
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b₁ (by omega)
    have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    let Q : ℤ := ⌊(N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ) * (d : ℝ))⌋
    have hQ_nn : 0 ≤ Q := Int.floor_nonneg.mpr (by positivity)
    let P := (Finset.Ioc K (2 * K) ×ˢ Finset.Ioc N (2 * N)).filter fun p : ℕ × ℕ ↦
      |(m₁ : ℝ) / (b₁ : ℝ) - (p.1 : ℝ) / (p.2 : ℝ)| < 1 / (4 * (L : ℝ) * (M : ℝ))
    have hP_sub : P ⊆ (Finset.Icc (-Q) Q).biUnion fun k ↦
        (Finset.Ioc K (2 * K) ×ˢ Finset.Ioc N (2 * N)).filter fun p : ℕ × ℕ ↦
          (m₁ : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) * (b₁ : ℤ) = (d : ℤ) * k := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_prod, hlt⟩
      rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
      have hp2_ge : N + 1 ≤ p.2 := (Finset.mem_Ioc.mp hp2).1
      have hp2_le : p.2 ≤ 2 * N := (Finset.mem_Ioc.mp hp2).2
      have hp2_pos : 0 < p.2 := by omega
      let r : ℤ := (m₁ : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) * (b₁ : ℤ)
      have hdr : (d : ℤ) ∣ r := by
        have h1 : (d : ℤ) ∣ (m₁ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m₁ b₁)
        have h2 : (d : ℤ) ∣ (b₁ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m₁ b₁)
        exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
      rcases hdr with ⟨k, hk_eq⟩
      have hb₁R_pos : (0 : ℝ) < (b₁ : ℝ) := Nat.cast_pos.mpr hb₁_pos
      have hp2R_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr hp2_pos
      have hprod_pos : 0 < (b₁ : ℝ) * (p.2 : ℝ) := mul_pos hb₁R_pos hp2R_pos
      have hprod_le : (b₁ : ℝ) * (p.2 : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by
        have h1 : (b₁ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hb₁_le
        have h2 : (p.2 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hp2_le
        calc (b₁ : ℝ) * (p.2 : ℝ) ≤ (2 * (N : ℝ)) * (2 * (N : ℝ)) := by gcongr
          _ = 4 * (N : ℝ) ^ 2 := by ring
      have hrR_eq : (r : ℝ) = ((m₁ : ℝ) / (b₁ : ℝ) - (p.1 : ℝ) / (p.2 : ℝ)) *
          ((b₁ : ℝ) * (p.2 : ℝ)) := by
        dsimp [r]; push_cast; field_simp [hb₁R_pos.ne', hp2R_pos.ne']
      have hr_lt : |(r : ℝ)| < (N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ)) := by
        rw [hrR_eq, abs_mul, abs_of_pos hprod_pos]
        calc |(m₁ : ℝ) / (b₁ : ℝ) - (p.1 : ℝ) / (p.2 : ℝ)| * ((b₁ : ℝ) * (p.2 : ℝ))
            < (1 / (4 * (L : ℝ) * (M : ℝ))) * ((b₁ : ℝ) * (p.2 : ℝ)) :=
              mul_lt_mul_of_pos_right hlt hprod_pos
          _ ≤ (1 / (4 * (L : ℝ) * (M : ℝ))) * (4 * (N : ℝ) ^ 2) := by gcongr
          _ = (N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ)) := by field_simp [hL_pos.ne', hM_pos.ne']
      have hk_lt : |(k : ℝ)| < (N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ) * (d : ℝ)) := by
        have hrk : |(r : ℝ)| = (d : ℝ) * |(k : ℝ)| := by
          rw [hk_eq, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hdR_pos]
        rw [hrk] at hr_lt
        rw [lt_div_iff₀ (by positivity)]
        calc |(k : ℝ)| * ((L : ℝ) * (M : ℝ) * (d : ℝ))
            = ((d : ℝ) * |(k : ℝ)|) * ((L : ℝ) * (M : ℝ)) := by ring
          _ < ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ))) * ((L : ℝ) * (M : ℝ)) :=
              mul_lt_mul_of_pos_right hr_lt (by positivity)
          _ = (N : ℝ) ^ 2 := by field_simp [hL_pos.ne', hM_pos.ne']
      have hk_mem : k ∈ Finset.Icc (-Q) Q := by
        have hfl : (N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ) * (d : ℝ)) < (Q : ℝ) + 1 :=
          Int.lt_floor_add_one _
        have hk1 : (k : ℝ) < ((Q + 1 : ℤ) : ℝ) := by
          push_cast; linarith [(abs_lt.mp hk_lt).2]
        have hk2 : ((-k : ℤ) : ℝ) < ((Q + 1 : ℤ) : ℝ) := by
          push_cast; linarith [(abs_lt.mp hk_lt).1]
        have hkz1 : k < Q + 1 := Int.cast_lt.mp hk1
        have hkz2 : -k < Q + 1 := Int.cast_lt.mp hk2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact Finset.mem_biUnion.mpr ⟨k, hk_mem, Finset.mem_filter.mpr ⟨hp_prod, hk_eq⟩⟩
    have hcard_le : P.card ≤ (Finset.Icc (-Q) Q).card * d := by
      refine (Finset.card_le_card hP_sub).trans (Finset.card_biUnion_le.trans ?_)
      calc ∑ k ∈ Finset.Icc (-Q) Q,
              ((Finset.Ioc K (2 * K) ×ˢ Finset.Ioc N (2 * N)).filter fun p : ℕ × ℕ ↦
                (m₁ : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) * (b₁ : ℤ) = (d : ℤ) * k).card
          ≤ ∑ _k ∈ Finset.Icc (-Q) Q, d := Finset.sum_le_sum fun k _ ↦
              card_Ioc_linear_eq_le_gcd hK hN hm₁ hb₁ ((d : ℤ) * k)
        _ = (Finset.Icc (-Q) Q).card * d := by rw [Finset.sum_const, smul_eq_mul]
    have hIcc_card : ((Finset.Icc (-Q) Q).card : ℝ) = 2 * (Q : ℝ) + 1 := by
      have hcardZ : ((Finset.Icc (-Q) Q).card : ℤ) = 2 * Q + 1 := by
        rw [Int.card_Icc]
        have hle : 0 ≤ Q + 1 - -Q := by omega
        rw [Int.toNat_of_nonneg hle]
        ring
      exact_mod_cast hcardZ
    have hcardR : (P.card : ℝ) ≤ (Finset.Icc (-Q) Q).card * (d : ℝ) := by exact_mod_cast hcard_le
    have hQ_le : (Q : ℝ) ≤ (N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ) * (d : ℝ)) := Int.floor_le _
    calc (P.card : ℝ) ≤ (2 * (Q : ℝ) + 1) * (d : ℝ) := hIcc_card ▸ hcardR
      _ ≤ (2 * ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ) * (d : ℝ))) + 1) * (d : ℝ) := by gcongr
      _ = 2 * ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ))) + (d : ℝ) := by
          field_simp [hdR_pos.ne']
  have hsum_step :
      (∑ m₁ ∈ Finset.Ioc K (2 * K), ∑ b₁ ∈ Finset.Ioc N (2 * N),
          (((Finset.Ioc K (2 * K) ×ˢ Finset.Ioc N (2 * N)).filter fun p : ℕ × ℕ ↦
            |(m₁ : ℝ) / (b₁ : ℝ) - (p.1 : ℝ) / (p.2 : ℝ)| <
              1 / (4 * (L : ℝ) * (M : ℝ))).card : ℝ)) ≤
        2 * (K : ℝ) * (N : ℝ) * ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ))) +
          ∑ m₁ ∈ Finset.Ioc K (2 * K), ∑ b₁ ∈ Finset.Ioc N (2 * N), (Nat.gcd m₁ b₁ : ℝ) := by
    have h1 :
        (∑ m₁ ∈ Finset.Ioc K (2 * K), ∑ b₁ ∈ Finset.Ioc N (2 * N),
            (((Finset.Ioc K (2 * K) ×ˢ Finset.Ioc N (2 * N)).filter fun p : ℕ × ℕ ↦
              |(m₁ : ℝ) / (b₁ : ℝ) - (p.1 : ℝ) / (p.2 : ℝ)| <
                1 / (4 * (L : ℝ) * (M : ℝ))).card : ℝ)) ≤
          ∑ m₁ ∈ Finset.Ioc K (2 * K), ∑ b₁ ∈ Finset.Ioc N (2 * N),
            (2 * ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ))) + (Nat.gcd m₁ b₁ : ℝ)) :=
      Finset.sum_le_sum fun m₁ hm₁ ↦ Finset.sum_le_sum fun b₁ hb₁ ↦ hrow m₁ hm₁ b₁ hb₁
    have hconst :
        (∑ _m₁ ∈ Finset.Ioc K (2 * K), ∑ _b₁ ∈ Finset.Ioc N (2 * N),
            (2 * ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ))))) =
          2 * (K : ℝ) * (N : ℝ) * ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ))) := by
      simp only [Finset.sum_const, Nat.card_Ioc, show 2 * K - K = K by omega,
        show 2 * N - N = N by omega, nsmul_eq_mul]
      ring
    simpa only [Finset.sum_add_distrib, hconst] using h1
  have hgcd_bd := (abs_le.mp (abs_sum_Ioc_gcd_sub_le hK hN)).2
  have hlog_nn : 0 ≤ Real.log (2 * (min K N : ℝ)) := by
    have hmin1 : (1 : ℝ) ≤ (min K N : ℝ) := by exact_mod_cast le_min hK hN
    exact Real.log_nonneg (by linarith)
  have h6pi : 6 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hgcd_le :
      ∑ m₁ ∈ Finset.Ioc K (2 * K), ∑ b₁ ∈ Finset.Ioc N (2 * N), (Nat.gcd m₁ b₁ : ℝ) ≤
        (K : ℝ) * (N : ℝ) * Real.log (2 * (min K N : ℝ)) + 19 * (K : ℝ) * (N : ℝ) := by
    have h1 : (6 * (K : ℝ) * (N : ℝ) / Real.pi ^ 2) * Real.log (2 * (min K N : ℝ)) ≤
        (K : ℝ) * (N : ℝ) * Real.log (2 * (min K N : ℝ)) := by
      calc (6 * (K : ℝ) * (N : ℝ) / Real.pi ^ 2) * Real.log (2 * (min K N : ℝ))
          = (6 / Real.pi ^ 2) * ((K : ℝ) * (N : ℝ) * Real.log (2 * (min K N : ℝ))) := by ring
        _ ≤ 1 * ((K : ℝ) * (N : ℝ) * Real.log (2 * (min K N : ℝ))) := by gcongr
        _ = (K : ℝ) * (N : ℝ) * Real.log (2 * (min K N : ℝ)) := one_mul _
    linarith
  have hKN_nn : 0 ≤ (K : ℝ) * (N : ℝ) := by positivity
  have hNLM_nn : 0 ≤ (N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ)) := by positivity
  have hKNlog_nn : 0 ≤ (K : ℝ) * (N : ℝ) * Real.log (2 * (min K N : ℝ)) :=
    mul_nonneg hKN_nn hlog_nn
  have hKNLM_nn : 0 ≤ (K : ℝ) * (N : ℝ) * ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ))) :=
    mul_nonneg hKN_nn hNLM_nn
  have hcomb :
      2 * (K : ℝ) * (N : ℝ) * ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ))) +
          ((K : ℝ) * (N : ℝ) * Real.log (2 * (min K N : ℝ)) + 19 * (K : ℝ) * (N : ℝ)) ≤
        19 * ((K : ℝ) * (N : ℝ) * Real.log (2 * (min K N : ℝ)) +
          (K : ℝ) * (N : ℝ) * ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ)) + 1)) := by
    have ha : (K : ℝ) * (N : ℝ) * Real.log (2 * (min K N : ℝ)) ≤
        19 * ((K : ℝ) * (N : ℝ) * Real.log (2 * (min K N : ℝ))) := by linarith
    have hb : 2 * ((K : ℝ) * (N : ℝ) * ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ)))) ≤
        19 * ((K : ℝ) * (N : ℝ) * ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ)))) := by linarith
    calc 2 * (K : ℝ) * (N : ℝ) * ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ))) +
            ((K : ℝ) * (N : ℝ) * Real.log (2 * (min K N : ℝ)) + 19 * (K : ℝ) * (N : ℝ))
        = (K : ℝ) * (N : ℝ) * Real.log (2 * (min K N : ℝ)) +
            2 * ((K : ℝ) * (N : ℝ) * ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ)))) +
            19 * (K : ℝ) * (N : ℝ) := by ring
      _ ≤ 19 * ((K : ℝ) * (N : ℝ) * Real.log (2 * (min K N : ℝ))) +
            19 * ((K : ℝ) * (N : ℝ) * ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ)))) +
            19 * (K : ℝ) * (N : ℝ) := add_le_add (add_le_add ha hb) le_rfl
      _ = 19 * ((K : ℝ) * (N : ℝ) * Real.log (2 * (min K N : ℝ)) +
            (K : ℝ) * (N : ℝ) * ((N : ℝ) ^ 2 / ((L : ℝ) * (M : ℝ)) + 1)) := by ring
  exact hsum_step.trans ((add_le_add le_rfl hgcd_le).trans hcomb)

end DyadicRatioSpacing

end Papers.arxiv_2103_13619
