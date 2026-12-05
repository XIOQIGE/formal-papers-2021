module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "Exact
   Limit Theorems for Restricted Integer Partitions", arXiv:2104.02692,
   https://arxiv.org/abs/2104.02692. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02692.ExtremalSets
public import Papers.arxiv_2104_02692.LowerBoundBridge

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics

/-!
# Exact Lower-Density Limit Theorem for Restricted Integer Partitions

This module completes the lower-density extremal theory for restricted integer partitions
$p_A(n)$ from Section 2 (``, ``,
``) of *Exact Limit Theorems for Restricted Integer Partitions*
(`arXiv:2104.02692v1`) by Asaf Cohen and Asaf Shapira, proved under standard Lean axioms.

## Main declarations

- **Extremal lower-density bound (``, `\eqref{eqTheo3}`)**:
  `Papers.arxiv_2104_02692.exists_lowerExtremalSet_eventually_le_log_restrictedCount`,
  `Papers.arxiv_2104_02692.exists_lowerExtremalSet_liminf_ge_sub_log_log`,
  `Papers.arxiv_2104_02692.exists_set_lowerDensity_liminf_ge`.
- **Uniform subsequence upper bound (``,
  `\eqref{eqTheo4}`)**:
  `Papers.arxiv_2104_02692.exists_log_restrictedCount_mul_ncard_le_uniform`,
  `Papers.arxiv_2104_02692.exists_restrictedCount_le_exp_of_ncard_eq`,
  `Papers.arxiv_2104_02692.liminf_log_restrictedCount_div_log_partition_le_of_lowerDensity`,
  `Papers.arxiv_2104_02692.exists_err_liminf_log_restrictedCount_le_of_lowerDensity`.
- **Unified exact limit theorem and negative answer to Nathanson's question (``)**:
  `Papers.arxiv_2104_02692.exact_limit_theorem_lowerDensity`,
  `Papers.arxiv_2104_02692.exists_lowerDensity_liminf_gt`,
  `Papers.arxiv_2104_02692.exists_lowerDensity_liminf_gt_one`,
  `Papers.arxiv_2104_02692.lowerBound_nonvacuity_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_02692

open Nat.Partition
open scoped BigOperators

/-! ### 1. Extremal Construction Lower Bound for Lower Asymptotic Density -/

section ExtremalLowerBound

private lemma le_log_log_one_div {α c : ℝ} (hα0 : 0 < α) (h : α < Real.exp (-Real.exp c)) :
    c ≤ Real.log (Real.log (1 / α)) := by
  have hinv : Real.exp (Real.exp c) < 1 / α := by
    rw [lt_div_iff₀ hα0]
    calc Real.exp (Real.exp c) * α
        < Real.exp (Real.exp c) * Real.exp (-Real.exp c) :=
          mul_lt_mul_of_pos_left h (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hl1 : Real.exp c < Real.log (1 / α) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hinv
  exact (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos c) hl1 :
    c < Real.log (Real.log (1 / α))).le

/-- Eventual $\sqrt{\alpha m}$-scale lower bound on `lowerExtremalSet α n₀` for small densities:
there exist $\alpha_0 \in (0, 1)$ and $C > 0$ such that for every $0 < \alpha < \alpha_0$, there
exists $n_0 \in \mathbb{N}$ with $1 / \alpha < n_0$ for which
$(2 \log(1 / \alpha) - C \log \log(1 / \alpha)) \sqrt{\alpha m} \le
\log p_{\mathrm{lowerExtremalSet}(\alpha, n_0)}(m)$ holds for all sufficiently large
$m \in \mathbb{N}$. -/
theorem exists_lowerExtremalSet_eventually_le_log_restrictedCount :
    ∃ α₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ ⦃α : ℝ⦄, 0 < α → α < α₀ →
      ∃ n₀ : ℕ, 1 / α < (n₀ : ℝ) ∧
        ∀ᶠ m : ℕ in Filter.atTop,
          (2 * Real.log (1 / α) - C * Real.log (Real.log (1 / α))) * Real.sqrt (α * (m : ℝ)) ≤
            Real.log (restrictedCount (lowerExtremalSet α n₀) m : ℝ) := by
  obtain ⟨lam₀, hlam₀_ge, hDN_unif⟩ :=
    exists_le_log_restrictedCount_Icc_ceil_sqrt_floor_mul_uniform (ε := 1 / 32) (by norm_num)
  have hlam₀_pos : 0 < lam₀ := (Real.exp_pos _).trans_le hlam₀_ge
  let α₀ : ℝ := min (1 / 10000) (min (1 / Real.exp (Real.exp 4)) (1 / (16 * lam₀ ^ 2)))
  have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; positivity
  have hα₀_lt1 : α₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨α₀, ⟨hα₀_pos, hα₀_lt1⟩, 336, by norm_num, fun α hα0 hα_lt ↦ ?_⟩
  have hα1 : α < 1 := hα_lt.trans hα₀_lt1
  have hα_10000 : α < 1 / 10000 := hα_lt.trans_le (min_le_left _ _)
  have hα_e4 : α < Real.exp (-Real.exp 4) := by
    rw [Real.exp_neg, ← one_div]
    exact hα_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hα_lam0 : α < 1 / (16 * lam₀ ^ 2) :=
    hα_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsq_α : Real.sqrt α ≤ 1 / 100 := (Real.sqrt_le_sqrt hα_10000.le).trans_eq
    (by rw [show (1 / 10000 : ℝ) = (1 / 100) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hlog_log : 4 ≤ Real.log (Real.log (1 / α)) := le_log_log_one_div hα0 hα_e4
  have hlog_gt16 := sixteen_lt_log_inv_of_log_log_ge_four hα0 hα1 hlog_log
  have hlog_inv_pos : 0 < Real.log (1 / α) := by linarith
  set δ : ℝ := 1 / Real.log (1 / α)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp only [δ]; rw [div_le_div_iff₀ hlog_inv_pos (by norm_num)]; linarith
  obtain ⟨n₁, hn₁⟩ := exists_le_log_restrictedCount_insert_one_Icc hα0 hα1
  obtain ⟨N_Sz, hN_Sz⟩ := Nat.Partition.exists_log_restrictedCount_Icc_sqrt_bounds_uniform
    (γ₀ := Real.sqrt (α / (16 * δ))) (by positivity)
  have hlam1_ge : lam₀ ≤ 1 / (4 * Real.sqrt α) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 16 * lam₀ ^ 2 * α < 1 := by
      linarith [(lt_div_iff₀ (by positivity : 0 < 16 * lam₀ ^ 2)).mp hα_lam0]
    have h2 : (lam₀ * (4 * Real.sqrt α)) ^ 2 < 1 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hα0.le]; linarith
    nlinarith [h2, show 0 ≤ lam₀ * (4 * Real.sqrt α) by positivity]
  have hlam12 : 1 / (4 * Real.sqrt α) ≤ Real.sqrt (32 / α) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 32), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sqrt_pos.mpr hα0, (by simp : (1 : ℝ) ≤ Real.sqrt 32)]
  obtain ⟨N_DN, hN_DN⟩ := hDN_unif hlam1_ge hlam12
  let B_real : ℝ := max ((12 / α) ^ 2)
    (max (16 * ((N_Sz : ℝ) + 2) / (δ * α)) (32 * ((N_DN : ℝ) + 1) / α))
  let n₀ : ℕ := max (n₁ + 1) (⌈B_real⌉₊ + 1)
  have hn₀_gt_B : B_real < (n₀ : ℝ) :=
    (Nat.le_ceil B_real).trans_lt (by exact_mod_cast Nat.lt_of_succ_le (le_max_right _ _))
  have hn₀_12α : (12 / α) ^ 2 < (n₀ : ℝ) := (le_max_left _ _).trans_lt hn₀_gt_B
  have hn₀_Sz : 16 * ((N_Sz : ℝ) + 2) / (δ * α) < (n₀ : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn₀_gt_B
  have hn₀_DN : 32 * ((N_DN : ℝ) + 1) / α < (n₀ : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn₀_gt_B
  have hn₀_inv : 1 / α < (n₀ : ℝ) := by
    have hgt1 : 1 < 12 / α := (one_lt_div hα0).mpr (by linarith)
    exact ((div_lt_div_of_pos_right (by norm_num) hα0).trans_le
      (by nlinarith [hgt1] : 12 / α ≤ (12 / α) ^ 2)).trans hn₀_12α
  have hn₀2 : 2 ≤ n₀ :=
    Nat.succ_le_of_lt (Nat.one_lt_cast.mp ((one_lt_one_div hα0 hα1).trans hn₀_inv))
  have hmono := strictMono_lowerExtremalScale hn₀2
  refine ⟨n₀, hn₀_inv, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop
    ⌈α * (lowerExtremalScale n₀ 3 : ℝ) / 16⌉₊] with m hm_ge
  have hm_ge_f3 : α * (lowerExtremalScale n₀ 3 : ℝ) / 16 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hm_ge)
  have hex : ∃ j : ℕ, (m : ℝ) < α * (lowerExtremalScale n₀ (j + 3) : ℝ) / 16 := by
    let J : ℕ := ⌈16 * (m : ℝ) / α⌉₊ + 1
    have hJ1 : 16 * (m : ℝ) / α < (J : ℝ) :=
      (Nat.le_ceil _).trans_lt (by dsimp only [J]; push_cast; linarith)
    have hJ2 : (J : ℝ) ≤ (lowerExtremalScale n₀ (J + 3) : ℝ) := by
      exact_mod_cast (Nat.le_add_right J 3).trans (hmono.id_le (J + 3))
    exact ⟨J, (lt_div_iff₀ (by norm_num)).mpr
      (by linarith [(div_lt_iff₀ hα0).mp (hJ1.trans_le hJ2)])⟩
  classical
  let j := Nat.find hex
  have hj_spec : (m : ℝ) < α * (lowerExtremalScale n₀ (j + 3) : ℝ) / 16 := Nat.find_spec hex
  have hj_pos : 1 ≤ j := by
    by_contra h0; rw [show j = 0 by omega, zero_add] at hj_spec; linarith
  let i : ℕ := j - 1
  rw [show j + 3 = i + 4 by omega] at hj_spec
  have hi_lo : α * (lowerExtremalScale n₀ (i + 3) : ℝ) / 16 ≤ (m : ℝ) := by
    by_contra! hlt; exact Nat.find_min hex (by omega : i < j) hlt
  let s := lowerExtremalScale n₀ (i + 1)
  let N := lowerExtremalScale n₀ (i + 2)
  have hs_ge_n₀ : n₀ ≤ s := by
    simpa only [s, lowerExtremalScale_one] using hmono.monotone (Nat.le_add_left 1 i)
  have hN_eq : N = s ^ 2 := lowerExtremalScale_succ_succ n₀ i
  have hf3_eq : lowerExtremalScale n₀ (i + 3) = N ^ 2 := lowerExtremalScale_succ_succ n₀ (i + 1)
  have hf4_eq : lowerExtremalScale n₀ (i + 4) = (N ^ 2) ^ 2 := by
    rw [← hf3_eq]; exact lowerExtremalScale_succ_succ n₀ (i + 2)
  have hm_lo_N : α * (N : ℝ) ^ 2 / 16 ≤ (m : ℝ) := by
    rwa [show (lowerExtremalScale n₀ (i + 3) : ℝ) = (N : ℝ) ^ 2 by rw [hf3_eq]; push_cast; rfl]
      at hi_lo
  have hm_hi_N4 : (m : ℝ) ≤ α * (N : ℝ) ^ 4 / 16 := by
    rw [show (lowerExtremalScale n₀ (i + 4) : ℝ) = (N : ℝ) ^ 4 by
      rw [hf4_eq]; push_cast; ring] at hj_spec
    exact hj_spec.le
  have hn₀_le_N : n₀ ≤ N := hs_ge_n₀.trans (hmono (Nat.lt_succ_self (i + 1))).le
  have hN1 : 1 ≤ N := le_trans (by omega : 1 ≤ n₀) hn₀_le_N
  rcases le_total (m : ℝ) (16 * α * (N : ℝ) ^ 2) with hgap | hbridge
  · have hN_ge_n₀ : (n₀ : ℝ) ≤ (N : ℝ) ^ 2 := by
      exact_mod_cast hn₀_le_N.trans (Nat.le_self_pow (by decide) N)
    have hδm_gt : (N_Sz : ℝ) + 2 < δ * (m : ℝ) := by
      have h1 : (N_Sz : ℝ) + 2 < (n₀ : ℝ) * (δ * α) / 16 := by
        rw [lt_div_iff₀ (by norm_num)]
        linarith [(div_lt_iff₀ (by positivity : 0 < δ * α)).mp hn₀_Sz]
      have h2 : (n₀ : ℝ) * (δ * α) / 16 ≤ δ * (α * (N : ℝ) ^ 2 / 16) := by
        have := mul_le_mul_of_nonneg_right hN_ge_n₀ (by positivity : 0 ≤ δ * α); linarith
      linarith [mul_le_mul_of_nonneg_left hm_lo_N hδ_pos.le]
    have hm₁_gt : N_Sz < ⌊δ * (m : ℝ)⌋₊ := by
      exact_mod_cast (show (N_Sz : ℝ) < (⌊δ * (m : ℝ)⌋₊ : ℝ) by
        linarith [Nat.sub_one_lt_floor (δ * (m : ℝ))])
    have hfl_le_m : ⌊δ * (m : ℝ)⌋₊ ≤ m :=
      (Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith : δ ≤ 1)
        (Nat.cast_nonneg m))).trans_eq (by rw [one_mul, Nat.floor_natCast])
    have hm₂_gt : N_DN < m - ⌊δ * (m : ℝ)⌋₊ := by
      have h1 : (N_DN : ℝ) + 1 < (n₀ : ℝ) * α / 32 := by
        rw [lt_div_iff₀ (by norm_num)]; linarith [(div_lt_iff₀ hα0).mp hn₀_DN]
      have h2 : (n₀ : ℝ) * α / 32 ≤ (1 / 2) * (m : ℝ) := by
        have := mul_le_mul_of_nonneg_right hN_ge_n₀ hα0.le
        linarith [mul_le_mul_of_nonneg_left hm_lo_N (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hfl_half : (⌊δ * (m : ℝ)⌋₊ : ℝ) ≤ (1 / 2) * (m : ℝ) :=
        (Nat.floor_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right hδ_le_half (Nat.cast_nonneg m))
      exact_mod_cast (show (N_DN : ℝ) < ((m - ⌊δ * (m : ℝ)⌋₊ : ℕ) : ℝ) by
        rw [Nat.cast_sub hfl_le_m]; linarith)
    obtain ⟨hpos1, hlo1⟩ := log_restrictedCount_insert_one_block_ge_szekeres hα0 hα1 hlog_log
      hsq_α (hn₀_12α.le.trans (Nat.cast_le.mpr hs_ge_n₀)) (by rwa [← hN_eq])
      (by rwa [← hN_eq]) (by linarith) hN_Sz hm₁_gt
    obtain ⟨hpos2, hlo2⟩ := log_restrictedCount_block_ge_dixmier_nicolas hα0 hα1 hlog_log hsq_α
      hN1 hm_lo_N hgap hN_DN hm₂_gt
    rw [← hN_eq] at hpos1 hlo1
    have hB1_eq : Set.Icc s ⌊α * (N : ℝ)⌋₊ = lowerExtremalBlock α n₀ (i + 1) :=
      (lowerExtremalBlock_def α n₀ (i + 1)).symm
    have hB2_eq : Set.Icc N ⌊α * (N : ℝ) ^ 2⌋₊ = lowerExtremalBlock α n₀ (i + 2) := by
      rw [lowerExtremalBlock_def, hf3_eq]; push_cast; rfl
    rw [hB1_eq] at hpos1 hlo1; rw [hB2_eq] at hpos2 hlo2
    have hdisj : Disjoint ((insert 1 (lowerExtremalBlock α n₀ (i + 1))) \ {0})
        ((lowerExtremalBlock α n₀ (i + 2)) \ {0}) :=
      Disjoint.mono Set.sdiff_subset Set.sdiff_subset
        (disjoint_insert_one_lowerExtremalBlock_succ hα0 hα1 hn₀2 (i + 1))
    have hsub_A : insert 1 (lowerExtremalBlock α n₀ (i + 1)) ∪ lowerExtremalBlock α n₀ (i + 2) ⊆
        lowerExtremalSet α n₀ :=
      Set.union_subset (insert_one_lowerExtremalBlock_subset hα0 hn₀_inv (i + 1))
        (subset_lowerExtremalSet α n₀ (i + 2))
    have hprod_le := (mul_le_restrictedCount_union hdisj hfl_le_m).trans
      (restrictedCount_mono hsub_A m)
    have hlog_sum :
        Real.log (restrictedCount (insert 1 (lowerExtremalBlock α n₀ (i + 1)))
            ⌊δ * (m : ℝ)⌋₊ : ℝ) +
          Real.log (restrictedCount (lowerExtremalBlock α n₀ (i + 2))
            (m - ⌊δ * (m : ℝ)⌋₊) : ℝ) ≤
          Real.log (restrictedCount (lowerExtremalSet α n₀) m : ℝ) := by
      rw [← Real.log_mul (Nat.cast_pos.mpr hpos1).ne' (Nat.cast_pos.mpr hpos2).ne']
      exact Real.log_le_log (mul_pos (Nat.cast_pos.mpr hpos1) (Nat.cast_pos.mpr hpos2))
        (by exact_mod_cast hprod_le)
    set c : ℝ := (m : ℝ) / (α * (N : ℝ) ^ 2)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hc_lo : 1 / 16 ≤ c := by
      dsimp only [c]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hc_pos : 0 < c := by linarith
    have hsq_c_lo : 1 / 4 ≤ Real.sqrt c :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)).symm.trans_le
        (Real.sqrt_le_sqrt (by norm_num; exact hc_lo))
    have hsq_αm : Real.sqrt (α * (m : ℝ)) = Real.sqrt c * (α * (N : ℝ)) := by
      rw [show α * (m : ℝ) = c * (α * (N : ℝ)) ^ 2 by
        dsimp only [c]; field_simp [hα0.ne', hN_pos.ne'],
        Real.sqrt_mul hc_pos.le, Real.sqrt_sq (by positivity)]
    have hamgm : 2 * Real.sqrt c ≤ 1 + c := by
      linarith [sq_nonneg (1 - Real.sqrt c),
        show (1 - Real.sqrt c) ^ 2 = 1 - 2 * Real.sqrt c + c by
          rw [sub_sq, one_pow, mul_one, Real.sq_sqrt hc_pos.le]]
    have hstep : (2 * Real.log (1 / α) - 336 * Real.log (Real.log (1 / α))) *
        (Real.sqrt c * (α * (N : ℝ))) ≤
        ((1 + c) * Real.log (1 / α) - 84 * Real.log (Real.log (1 / α))) * (α * (N : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hamgm hlog_inv_pos.le
      have h2 := mul_le_mul_of_nonneg_right (by linarith : 84 ≤ 336 * Real.sqrt c)
        (by linarith : 0 ≤ Real.log (Real.log (1 / α)))
      have h3 : (2 * Real.log (1 / α) - 336 * Real.log (Real.log (1 / α))) * Real.sqrt c ≤
          (1 + c) * Real.log (1 / α) - 84 * Real.log (Real.log (1 / α)) := by linarith
      calc (2 * Real.log (1 / α) - 336 * Real.log (Real.log (1 / α))) *
            (Real.sqrt c * (α * (N : ℝ)))
          = ((2 * Real.log (1 / α) - 336 * Real.log (Real.log (1 / α))) * Real.sqrt c) *
              (α * (N : ℝ)) := by ring
        _ ≤ ((1 + c) * Real.log (1 / α) - 84 * Real.log (Real.log (1 / α))) *
              (α * (N : ℝ)) := mul_le_mul_of_nonneg_right h3 (by positivity)
    rw [hsq_αm]; linarith
  · obtain ⟨hpos_br, hlo_br⟩ := hn₁ N ((Nat.lt_of_succ_le (le_max_left _ _)).trans_le hn₀_le_N)
      m hbridge hm_hi_N4
    rw [show Set.Icc N ⌊α * (N : ℝ) ^ 2⌋₊ = lowerExtremalBlock α n₀ (i + 2) by
      rw [lowerExtremalBlock_def, hf3_eq]; push_cast; rfl] at hpos_br hlo_br
    have hlog_mono := Real.log_le_log (Nat.cast_pos.mpr hpos_br)
      (Nat.cast_le.mpr (restrictedCount_mono
        (insert_one_lowerExtremalBlock_subset hα0 hn₀_inv (i + 2)) m))
    have hcoef := mul_le_mul_of_nonneg_right
      (by linarith : 2 * Real.log (1 / α) - 336 * Real.log (Real.log (1 / α)) ≤
        2 * Real.log (1 / α) - 8)
      (Real.sqrt_nonneg (α * (m : ℝ)))
    linarith

/-- Quantitative small-$\alpha$ lower bound on the partition log-ratio `liminf` for
`lowerExtremalSet α n₀`: there exist $\alpha_0 \in (0, 1)$ and $C > 0$ such that for every
$0 < \alpha < \alpha_0$, there exists $n_0 \in \mathbb{N}$ with $1 / \alpha < n_0$ satisfying
$(1 - C \log \log(1 / \alpha) / \log(1 / \alpha)) (\sqrt{6} / \pi \cdot \log(1 / \alpha)) \le
\liminf_{n \to \infty} \log p_{\mathrm{lowerExtremalSet}(\alpha, n_0)}(n) /
\log p(\lfloor \alpha n \rfloor)$. -/
theorem exists_lowerExtremalSet_liminf_ge_sub_log_log :
    ∃ α₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ ⦃α : ℝ⦄, 0 < α → α < α₀ →
      ∃ n₀ : ℕ, 1 / α < (n₀ : ℝ) ∧
        (1 - C * Real.log (Real.log (1 / α)) / Real.log (1 / α)) *
            (Real.sqrt 6 / Real.pi * Real.log (1 / α)) ≤
          Filter.liminf
            (fun n : ℕ ↦
              Real.log (restrictedCount (lowerExtremalSet α n₀) n : ℝ) /
                Real.log (Fintype.card (Nat.Partition ⌊α * (n : ℝ)⌋₊) : ℝ))
            Filter.atTop := by
  obtain ⟨α₀, hα₀_mem, C₀, _, hev_all⟩ :=
    exists_lowerExtremalSet_eventually_le_log_restrictedCount
  refine ⟨α₀, hα₀_mem, C₀ / 2, by positivity, fun α hα0 hα_lt ↦ ?_⟩
  have hα1 : α < 1 := hα_lt.trans hα₀_mem.2
  have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos (by rw [one_lt_div hα0]; exact hα1)
  obtain ⟨n₀, hn₀_inv, hev⟩ := hev_all hα0 hα_lt
  refine ⟨n₀, hn₀_inv, ?_⟩
  let A := lowerExtremalSet α n₀
  have h1_mem : 1 ∈ A := one_mem_lowerExtremalSet hα0 hn₀_inv
  have hg_le : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (restrictedCount A n : ℝ) ≤ Real.log (Fintype.card (Nat.Partition n) : ℝ) :=
    Filter.Eventually.of_forall fun n ↦
      Real.log_le_log (Nat.cast_pos.mpr (one_le_restrictedCount_of_one_mem h1_mem n))
        (by exact_mod_cast restrictedCount_le_card_partition A n)
  let K : ℝ := Real.log (1 / α) - (C₀ / 2) * Real.log (Real.log (1 / α))
  have hev' : ∀ᶠ n : ℕ in Filter.atTop,
      (2 * K - 0) * Real.sqrt (α * (n : ℝ)) ≤ Real.log (restrictedCount A n : ℝ) :=
    hev.mono fun n hn ↦ by
      rwa [show 2 * K - 0 = 2 * Real.log (1 / α) - C₀ * Real.log (Real.log (1 / α)) by
        dsimp only [K]; ring]
  rw [show (1 - (C₀ / 2) * Real.log (Real.log (1 / α)) / Real.log (1 / α)) *
      (Real.sqrt 6 / Real.pi * Real.log (1 / α)) = Real.sqrt 6 / Real.pi * K by
    dsimp only [K]; field_simp [hlog_pos.ne']]
  exact le_liminf_div_log_card_partition_floor hα0 hg_le tendsto_const_nhds hev'

private lemma tendsto_log_inv_atTop_nhdsGT_zero :
    Filter.Tendsto (fun α : ℝ ↦ Real.log (1 / α)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hinv : Filter.Tendsto (fun α : ℝ ↦ 1 / α) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.congr fun α ↦ (one_div α).symm
  exact Real.tendsto_log_atTop.comp hinv

private lemma tendsto_log_log_div_log_nhdsGT_zero :
    Filter.Tendsto (fun α : ℝ ↦ Real.log (Real.log (1 / α)) / Real.log (1 / α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hdiv : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x ↦ by simp
  exact hdiv.comp tendsto_log_inv_atTop_nhdsGT_zero

/-- Full $(0, 1)$ lower-limit existence theorem: there exists an error function
$\mathrm{err} : \mathbb{R} \to \mathbb{R}$ with $\lim_{\alpha \to 0^+} \mathrm{err}(\alpha) = 0$
such that for every $0 < \alpha < 1$, there exists a subset $A \subseteq \mathbb{N}$ of positive
integers with $\gcd(A) = 1$ and lower asymptotic density $\underline{d}(A) = \alpha$ satisfying
$(1 - \mathrm{err}(\alpha)) (\sqrt{6} / \pi \cdot \log(1 / \alpha)) \le
\liminf_{n \to \infty} \log p_A(n) / \log p(\lfloor \alpha n \rfloor)$. -/
theorem exists_set_lowerDensity_liminf_ge :
    ∃ err : ℝ → ℝ,
      Filter.Tendsto err (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ ⦃α : ℝ⦄, 0 < α → α < 1 →
        ∃ A : Set ℕ, (∀ a ∈ A, 1 ≤ a) ∧ Nat.setGcd A = 1 ∧
          ProbabilityTheory.lowerAsymptoticDensity A = α ∧
          (1 - err α) * (Real.sqrt 6 / Real.pi * Real.log (1 / α)) ≤
            Filter.liminf
              (fun n : ℕ ↦
                Real.log (restrictedCount A n : ℝ) /
                  Real.log (Fintype.card (Nat.Partition ⌊α * (n : ℝ)⌋₊) : ℝ))
              Filter.atTop := by
  obtain ⟨α₀, hα₀_mem, C, _, hsmall⟩ := exists_lowerExtremalSet_liminf_ge_sub_log_log
  classical
  let err : ℝ → ℝ := fun α ↦
    if 0 < α ∧ α < α₀ then C * Real.log (Real.log (1 / α)) / Real.log (1 / α) else 1
  have herr_lim : Filter.Tendsto err (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine (by simpa only [mul_zero] using tendsto_log_log_div_log_nhdsGT_zero.const_mul C :
      Filter.Tendsto (fun α : ℝ ↦ C * (Real.log (Real.log (1 / α)) / Real.log (1 / α)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)).congr' ?_
    filter_upwards [Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hα₀_mem.1))] with α hα
    dsimp only [err]
    split_ifs with h
    · rw [mul_div_assoc]
    · exact absurd ⟨hα.1, hα.2⟩ h
  refine ⟨err, herr_lim, fun α hα0 hα1 ↦ ?_⟩
  by_cases hlt : α < α₀
  · obtain ⟨n₀, hn₀_inv, hlim⟩ := hsmall hα0 hlt
    have hn₀_pos : 0 < n₀ := by
      have := Nat.succ_le_of_lt (Nat.one_lt_cast.mp ((one_lt_one_div hα0 hα1).trans hn₀_inv))
      omega
    refine ⟨lowerExtremalSet α n₀,
      fun a ha ↦ pos_of_mem_lowerExtremalSet hn₀_pos ha,
      setGcd_lowerExtremalSet hα0 hn₀_inv,
      lowerAsymptoticDensity_lowerExtremalSet hα0 hα1 hn₀_inv, ?_⟩
    simpa only [err, hα0, hlt, and_self, ↓reduceIte] using hlim
  · let n₀ : ℕ := ⌈1 / α⌉₊ + 1
    have hn₀_inv : 1 / α < (n₀ : ℝ) :=
      (Nat.le_ceil (1 / α)).trans_lt (by dsimp only [n₀]; push_cast; linarith)
    let A := lowerExtremalSet α n₀
    have h1_mem : 1 ∈ A := one_mem_lowerExtremalSet hα0 hn₀_inv
    refine ⟨A, fun a ha ↦ pos_of_mem_lowerExtremalSet (by dsimp only [n₀]; omega) ha,
      setGcd_lowerExtremalSet hα0 hn₀_inv,
      lowerAsymptoticDensity_lowerExtremalSet hα0 hα1 hn₀_inv, ?_⟩
    rw [show err α = 1 by simp only [err, hlt, and_false, ↓reduceIte], sub_self, zero_mul]
    have hg_le : ∀ᶠ n : ℕ in Filter.atTop,
        Real.log (restrictedCount A n : ℝ) ≤ Real.log (Fintype.card (Nat.Partition n) : ℝ) :=
      Filter.Eventually.of_forall fun n ↦
        Real.log_le_log (Nat.cast_pos.mpr (one_le_restrictedCount_of_one_mem h1_mem n))
          (by exact_mod_cast restrictedCount_le_card_partition A n)
    have hg_ge : ∀ᶠ n : ℕ in Filter.atTop,
        (2 * (0 : ℝ) - 0) * Real.sqrt (α * (n : ℝ)) ≤ Real.log (restrictedCount A n : ℝ) :=
      Filter.Eventually.of_forall fun n ↦ by
        simpa using Real.log_nonneg (by exact_mod_cast one_le_restrictedCount_of_one_mem h1_mem n)
    simpa using le_liminf_div_log_card_partition_floor hα0 hg_le tendsto_const_nhds hg_ge

end ExtremalLowerBound

/-! ### 2. Subsequence Upper Bound and Optimality of Lower Limit -/

section SubsequenceUpperBound

private lemma log_natCast_nonneg (k : ℕ) : 0 ≤ Real.log (k : ℝ) := by
  rcases k with _ | k
  · simp
  · exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos k)

private lemma restrictedCount_le_Icc_div_of_ge {A : Set ℕ} {L j : ℕ} (hL : 1 ≤ L)
    (hA : ∀ a ∈ A, L ≤ a) :
    restrictedCount A j ≤ restrictedCount (Set.Icc 1 (j / L)) j := by
  classical
  let F : Finset (Nat.Partition j) := Finset.univ.filter fun p : Nat.Partition j ↦
    p.parts.card ≤ j / L
  rw [restrictedCount_def, restrictedCount_Icc_one_eq_card_parts_le, ← Set.ncard_coe_finset F]
  refine Set.ncard_le_ncard (fun p hp ↦ ?_) F.finite_toSet
  rw [Finset.mem_coe, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, (Nat.le_div_iff_mul_le hL).mpr ?_⟩
  simpa [p.parts_sum] using p.parts.card_nsmul_le_sum (a := L) fun a ha ↦ hA a (hp a ha)

/-- Uniform quantitative upper bound on $\log p_A(q n)$ along prefix densities: given
$\alpha_1 > 0$, there exists $n_0 \in \mathbb{N}$ depending only on $\alpha_1$ such that for all
$n > n_0$ and every $A \subseteq \mathbb{N}$ whose prefix count
$q := |A \cap \{1, \dots, n\}|$ satisfies $\alpha_1 \le q / n < 1$, setting $\alpha' := q / n$ and
$m := q n$, we have
$\log p_A(m) \le (2 \log(1 / \alpha') + 9) \sqrt{\alpha' m}$. -/
theorem exists_log_restrictedCount_mul_ncard_le_uniform {α₁ : ℝ} (hα₁ : 0 < α₁) :
    ∃ n₀ : ℕ, ∀ n > n₀, ∀ A : Set ℕ,
      α₁ ≤ ((A ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ) →
      ((A ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ) < 1 →
        Real.log (restrictedCount A ((A ∩ Set.Icc 1 n).ncard * n) : ℝ) ≤
          (2 * Real.log (1 / (((A ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ))) + 9) *
            Real.sqrt ((((A ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)) *
              (((A ∩ Set.Icc 1 n).ncard * n : ℕ) : ℝ)) := by
  obtain ⟨N_Sz, hN_Sz⟩ :=
    Nat.Partition.exists_log_restrictedCount_Icc_sqrt_bounds_uniform (Real.sqrt_pos.mpr hα₁)
  let n₀ : ℕ := max 3 (max N_Sz ⌈(6 / α₁) ^ 2⌉₊)
  refine ⟨n₀, fun n hn A hα'_lo hα'_hi ↦ ?_⟩
  have hn_gt3 : 3 < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn_gt_Sz : N_Sz < n := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hn
  have hn_gt_6 : ⌈(6 / α₁) ^ 2⌉₊ < n :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < n := by positivity
  set q := (A ∩ Set.Icc 1 n).ncard
  set α' : ℝ := (q : ℝ) / (n : ℝ)
  set m := q * n
  have hα'_pos : 0 < α' := hα₁.trans_le hα'_lo
  have hq_pos_r : (0 : ℝ) < q := (div_pos_iff_of_pos_right hn_pos).mp hα'_pos
  have hq1 : 1 ≤ q := by exact_mod_cast (show 0 < q by exact_mod_cast hq_pos_r)
  have hq_le_n : q ≤ n := by exact_mod_cast ((div_lt_one hn_pos).mp hα'_hi).le
  have hn_le_m : n ≤ m := Nat.le_mul_of_pos_left n hq1
  have hm_gt_Sz : N_Sz < m := hn_gt_Sz.trans_le hn_le_m
  have hm_cast : (m : ℝ) = (q : ℝ) * (n : ℝ) := by dsimp only [m]; push_cast; rfl
  have hm_eq_α' : (m : ℝ) = α' * (n : ℝ) ^ 2 := by
    rw [hm_cast]; dsimp only [α']; field_simp [hn_pos.ne']
  have hsq_α'm : Real.sqrt (α' * (m : ℝ)) = (q : ℝ) := by
    rw [show α' * (m : ℝ) = (q : ℝ) ^ 2 by rw [hm_cast]; dsimp only [α']; field_simp [hn_pos.ne']]
    exact Real.sqrt_sq hq_pos_r.le
  have hfl_q : ⌊Real.sqrt α' * Real.sqrt (m : ℝ)⌋₊ = q := by
    rw [← Real.sqrt_mul hα'_pos.le, hsq_α'm, Nat.floor_natCast]
  have hγ_lo : Real.sqrt α₁ ≤ Real.sqrt α' := Real.sqrt_le_sqrt hα'_lo
  have hγ_hi : Real.sqrt α' < 1 := by simpa using Real.sqrt_lt_sqrt hα'_pos.le hα'_hi
  have hlog_inv_pos : 0 < Real.log (1 / α') :=
    Real.log_pos (by rw [one_lt_div hα'_pos]; exact hα'_hi)
  have hsz_ident : ∀ k : ℕ,
      (2 * Real.sqrt α' * Real.log (1 / Real.sqrt α') + 4 * Real.sqrt α') * Real.sqrt k =
        (Real.log (1 / α') + 4) * Real.sqrt (α' * (k : ℝ)) := fun k ↦ by
    have hlog_sq : 2 * Real.log (1 / Real.sqrt α') = Real.log (1 / α') := by
      rw [show 1 / α' = (1 / Real.sqrt α') ^ 2 by
        rw [div_pow, one_pow, Real.sq_sqrt hα'_pos.le], Real.log_pow]
      ring
    rw [← hlog_sq, Real.sqrt_mul hα'_pos.le]; ring
  set E : ℝ := Real.exp ((Real.log (1 / α') + 4) * Real.sqrt (α' * (m : ℝ)))
  have hE_ge1 : 1 ≤ E := Real.one_le_exp (by positivity)
  let A₁ : Set ℕ := A ∩ Set.Icc 1 n
  let A₂ : Set ℕ := A ∩ Set.Icc (n + 1) m
  have hA₁_ub : ∀ k ≤ m, (restrictedCount A₁ k : ℝ) ≤ E := fun k hkm ↦ by
    have hc1 := restrictedCount_le_restrictedCount_Icc_inter A n k
    have hins : insert 1 (Set.Icc 1 q) = Set.Icc 1 q := Set.insert_eq_of_mem ⟨le_rfl, hq1⟩
    have hc2 : restrictedCount (Set.Icc 1 q) k ≤ restrictedCount (Set.Icc 1 q) m := by
      rw [← hins]; exact restrictedCount_insert_one_mono (Set.Icc 1 q) hkm
    obtain ⟨hpos_m, _, hup_m⟩ := hN_Sz hγ_lo hγ_hi m hm_gt_Sz
    rw [hfl_q] at hpos_m hup_m
    rw [hsz_ident m] at hup_m
    exact (Nat.cast_le.mpr (hc1.trans hc2)).trans
      ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hpos_m)).mp hup_m)
  have hA₂_ub : ∀ j ≤ m, (restrictedCount A₂ j : ℝ) ≤ E := fun j hjm ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simpa using hE_ge1
    · rcases le_or_gt j n with hjn | hnj
      · have hempty : A₂ ∩ Set.Icc 1 j = ∅ := by
          ext x; simp only [A₂, Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
          omega
        have hz : restrictedCount A₂ j = 0 := by
          rw [← restrictedCount_inter_Icc A₂ j, hempty, restrictedCount_empty]
          simp [hj_pos.ne']
        rw [hz, Nat.cast_zero]; positivity
      · have hj_gt_Sz : N_Sz < j := hn_gt_Sz.trans hnj
        have hdiv_le : j / (n + 1) ≤ ⌊Real.sqrt α' * Real.sqrt (j : ℝ)⌋₊ := by
          refine Nat.le_floor ?_
          set u := j / (n + 1)
          have hr : (u : ℝ) * ((n : ℝ) + 1) ≤ (j : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self j (n + 1)
          have hu_mul : (u : ℝ) * (n : ℝ) ≤ (j : ℝ) := by
            nlinarith [hr, Nat.cast_nonneg (α := ℝ) u]
          have hsq : (u : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤
              (Real.sqrt α' * Real.sqrt (j : ℝ)) ^ 2 * (n : ℝ) ^ 2 := by
            have hjm_r : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hjm
            calc (u : ℝ) ^ 2 * (n : ℝ) ^ 2 = ((u : ℝ) * (n : ℝ)) ^ 2 := by ring
              _ ≤ (j : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hu_mul 2
              _ ≤ (m : ℝ) * (j : ℝ) :=
                  (sq (j : ℝ)).trans_le (mul_le_mul_of_nonneg_right hjm_r (Nat.cast_nonneg j))
              _ = (Real.sqrt α' * Real.sqrt (j : ℝ)) ^ 2 * (n : ℝ) ^ 2 := by
                  rw [hm_eq_α', mul_pow, Real.sq_sqrt hα'_pos.le,
                    Real.sq_sqrt (Nat.cast_nonneg j)]; ring
          have hu2 := le_of_mul_le_mul_right hsq (by positivity : 0 < (n : ℝ) ^ 2)
          exact (Real.sqrt_sq (Nat.cast_nonneg u)).symm.trans_le
            ((Real.sqrt_le_sqrt hu2).trans_eq (Real.sqrt_sq (by positivity)))
        have hc1 : restrictedCount A₂ j ≤
            restrictedCount (Set.Icc 1 ⌊Real.sqrt α' * Real.sqrt (j : ℝ)⌋₊) j :=
          (restrictedCount_le_Icc_div_of_ge (Nat.succ_pos n) (fun a (ha : a ∈ A₂) ↦ ha.2.1)).trans
            (restrictedCount_mono (Set.Icc_subset_Icc_right hdiv_le) j)
        obtain ⟨hpos_j, _, hup_j⟩ := hN_Sz hγ_lo hγ_hi j hj_gt_Sz
        rw [hsz_ident j] at hup_j
        have hup_jm := hup_j.trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjm) hα'_pos.le))
          (by positivity))
        exact (Nat.cast_le.mpr hc1).trans
          ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hpos_j)).mp hup_jm)
  have hunion : A ∩ Set.Icc 1 m = A₁ ∪ A₂ := by
    ext x; simp only [A₁, A₂, Set.mem_union, Set.mem_inter_iff, Set.mem_Icc]
    rcases le_or_gt x n with hxn | hnx
    · constructor
      · rintro ⟨hxA, hx1, _⟩; exact Or.inl ⟨hxA, hx1, hxn⟩
      · rintro (⟨hxA, hx1, hxn'⟩ | ⟨_, hn1, _⟩)
        · exact ⟨hxA, hx1, hxn'.trans hn_le_m⟩
        · omega
    · constructor
      · rintro ⟨hxA, _, hxm⟩; exact Or.inr ⟨hxA, hnx, hxm⟩
      · rintro (⟨_, _, hxn'⟩ | ⟨hxA, hn1, hxm⟩)
        · omega
        · exact ⟨hxA, hn1.trans' (by omega), hxm⟩
  have hdisj : Disjoint (A₁ \ {0}) (A₂ \ {0}) := by
    rw [Set.disjoint_left]
    rintro x ⟨hx1, _⟩ ⟨hx2, _⟩; have := hx1.2.2; have := hx2.2.1; omega
  have hconv_ub : (restrictedCount A m : ℝ) ≤ ((m : ℝ) + 1) * (E * E) := by
    rw [← restrictedCount_inter_Icc A m, hunion, restrictedCount_union_eq_sum hdisj m]
    push_cast
    calc ∑ k ∈ Finset.range (m + 1),
          (restrictedCount A₁ k : ℝ) * (restrictedCount A₂ (m - k) : ℝ)
        ≤ ∑ _k ∈ Finset.range (m + 1), E * E :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul
            (hA₁_ub k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
            (hA₂_ub (m - k) (Nat.sub_le m k)) (by positivity) (by positivity)
      _ = ((m : ℝ) + 1) * (E * E) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rcases Nat.eq_zero_or_pos (restrictedCount A m) with h0 | hpos_Am
  · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
  · have hlog_Am := Real.log_le_log (Nat.cast_pos.mpr hpos_Am) hconv_ub
    have hEE : E * E = Real.exp ((2 * Real.log (1 / α') + 8) * Real.sqrt (α' * (m : ℝ))) := by
      dsimp only [E]; rw [← Real.exp_add]; congr 1; ring
    rw [hEE, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog_Am
    have hlog_m1 : Real.log ((m : ℝ) + 1) ≤ Real.sqrt (α' * (m : ℝ)) := by
      have hm1_n3 : (m : ℝ) + 1 ≤ (n : ℝ) ^ 3 := by
        have hqn : (q : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hq_le_n
        have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_gt3
        rw [hm_cast]; nlinarith [hqn, hn4]
      have h1 : Real.log ((m : ℝ) + 1) ≤ 6 * Real.sqrt n := by
        have hl1 : Real.log ((m : ℝ) + 1) ≤ 3 * Real.log n := by
          simpa [Real.log_pow] using Real.log_le_log (by positivity) hm1_n3
        linarith [log_nat_le_two_mul_sqrt (by omega : 1 ≤ n)]
      have h6_le : 6 / α₁ ≤ Real.sqrt n := (Real.sqrt_sq (by positivity)).symm.trans_le
        (Real.sqrt_le_sqrt ((Nat.le_ceil _).trans_lt (by exact_mod_cast hn_gt_6)).le)
      have hα1_n : 6 * Real.sqrt n ≤ α₁ * (n : ℝ) := by
        have h2 : 6 ≤ Real.sqrt n * α₁ := (div_le_iff₀ hα₁).mp h6_le
        calc 6 * Real.sqrt n ≤ (Real.sqrt n * α₁) * Real.sqrt n :=
              mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg n)
          _ = α₁ * (n : ℝ) := by rw [mul_assoc, mul_comm α₁, ← mul_assoc,
              Real.mul_self_sqrt hn_pos.le]; ring
      have hq_ge : α₁ * (n : ℝ) ≤ (q : ℝ) := (le_div_iff₀ hn_pos).mp hα'_lo
      rw [hsq_α'm]; linarith
    linarith

/-- Quantitative $\sqrt{\alpha m}$-scale exponential upper bound (``): there exist $\alpha_0 >
0$ and $C > 0$ such that for all
$0 < \alpha < \alpha_0$, there exists $n_0 \in \mathbb{N}$ such that for all $n > n_0$, every
subset $A \subseteq \mathbb{N}$ with $|A \cap \{1, \dots, n\}| = \alpha n$, and every
$m \in \mathbb{N}$ with $m = \alpha n^2$, we have
$p_A(m) \le \exp((2 \log(1 / \alpha) + C \log \log(1 / \alpha)) \sqrt{\alpha m})$. -/
theorem exists_restrictedCount_le_exp_of_ncard_eq :
    ∃ α₀ > 0, ∃ C > 0, ∀ ⦃α : ℝ⦄, 0 < α → α < α₀ →
      ∃ n₀ : ℕ, ∀ n > n₀, ∀ A : Set ℕ,
        ((A ∩ Set.Icc 1 n).ncard : ℝ) = α * (n : ℝ) →
        ∀ m : ℕ, (m : ℝ) = α * (n : ℝ) ^ 2 →
          (restrictedCount A m : ℝ) ≤
            Real.exp ((2 * Real.log (1 / α) + C * Real.log (Real.log (1 / α))) *
              Real.sqrt (α * (m : ℝ))) := by
  refine ⟨Real.exp (-Real.exp 1), Real.exp_pos _, 9, by norm_num, fun α hα0 hα_lt ↦ ?_⟩
  have hα1 : α < 1 :=
    hα_lt.trans ((Real.exp_lt_exp.mpr (neg_lt_zero.mpr (Real.exp_pos 1))).trans_eq Real.exp_zero)
  have hlog_log : 1 ≤ Real.log (Real.log (1 / α)) := le_log_log_one_div hα0 hα_lt
  obtain ⟨n₀, hn₀⟩ := exists_log_restrictedCount_mul_ncard_le_uniform hα0
  refine ⟨n₀, fun n hn A hncard m hm_eq ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have hdiv_eq : ((A ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ) = α := by
    rw [hncard, mul_div_cancel_right₀ _ hn_pos.ne']
  have hm_nat : (A ∩ Set.Icc 1 n).ncard * n = m := by
    exact_mod_cast (by push_cast; rw [hncard]; linear_combination -hm_eq :
      (((A ∩ Set.Icc 1 n).ncard * n : ℕ) : ℝ) = (m : ℝ))
  have hlog_ub := hn₀ n hn A hdiv_eq.ge (hdiv_eq ▸ hα1)
  rw [hdiv_eq, hm_nat] at hlog_ub
  have h9_le : (2 * Real.log (1 / α) + 9) * Real.sqrt (α * (m : ℝ)) ≤
      (2 * Real.log (1 / α) + 9 * Real.log (Real.log (1 / α))) * Real.sqrt (α * (m : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  rcases Nat.eq_zero_or_pos (restrictedCount A m) with h0 | hpos
  · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
  · exact (Real.exp_log (Nat.cast_pos.mpr hpos)).symm.trans_le
      (Real.exp_le_exp.mpr (hlog_ub.trans h9_le))

/-- Sharp explicit upper bound on $\liminf_{n \to \infty} \log p_A(n) /
\log p(\lfloor \alpha n \rfloor)$: for every $0 < \alpha < 1$ and every subset
$A \subseteq \mathbb{N}$ of lower asymptotic density $\underline{d}(A) = \alpha$,
$\liminf_{n \to \infty} \log p_A(n) / \log p(\lfloor \alpha n \rfloor) \le
(\sqrt{6} / \pi) (\log(1 / \alpha) + 9 / 2)$. -/
theorem liminf_log_restrictedCount_div_log_partition_le_of_lowerDensity {α : ℝ} {A : Set ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hdens : ProbabilityTheory.lowerAsymptoticDensity A = α) :
    Filter.liminf
        (fun n : ℕ ↦
          Real.log (restrictedCount A n : ℝ) /
            Real.log (Fintype.card (Nat.Partition ⌊α * (n : ℝ)⌋₊) : ℝ))
        Filter.atTop ≤
      Real.sqrt 6 / Real.pi * (Real.log (1 / α) + 9 / 2) := by
  obtain ⟨n_seq, hn_mono, hn_pos, hα_tendsto⟩ :=
    exists_strictMono_pos_tendsto_lowerAsymptoticDensity_Icc A
  rw [hdens] at hα_tendsto
  simp_rw [Dynamics.prefixCardIcc_def] at hα_tendsto
  obtain ⟨n₀, hn₀⟩ :=
    exists_log_restrictedCount_mul_ncard_le_uniform (α₁ := α / 2) (by positivity)
  let q_seq : ℕ → ℕ := fun i ↦ (A ∩ Set.Icc 1 (n_seq i)).ncard
  let α_seq : ℕ → ℝ := fun i ↦ (q_seq i : ℝ) / (n_seq i : ℝ)
  let m_seq : ℕ → ℕ := fun i ↦ q_seq i * n_seq i
  let U_seq : ℕ → ℝ := fun i ↦ (Real.log (1 / α_seq i) + 9 / 2) * Real.sqrt (α_seq i / α)
  have hev_ioo : ∀ᶠ i : ℕ in Filter.atTop, α / 2 < α_seq i ∧ α_seq i < 1 :=
    hα_tendsto.eventually (isOpen_Ioo.mem_nhds ⟨by linarith, hα1⟩)
  have hm_atTop : Filter.Tendsto m_seq Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hn_mono.tendsto_atTop
    filter_upwards [hev_ioo] with i hi
    have hni_pos : (0 : ℝ) < n_seq i := Nat.cast_pos.mpr (hn_pos i)
    have hqi_pos : 0 < q_seq i := by
      exact_mod_cast (div_pos_iff_of_pos_right hni_pos).mp (lt_trans (by positivity) hi.1)
    exact Nat.le_mul_of_pos_left (n_seq i) hqi_pos
  have hU_lim : Filter.Tendsto U_seq Filter.atTop (nhds (Real.log (1 / α) + 9 / 2)) := by
    have hinv : Filter.Tendsto (fun i ↦ 1 / α_seq i) Filter.atTop (nhds (1 / α)) :=
      tendsto_const_nhds.div hα_tendsto hα0.ne'
    have hlog : Filter.Tendsto (fun i ↦ Real.log (1 / α_seq i) + 9 / 2) Filter.atTop
        (nhds (Real.log (1 / α) + 9 / 2)) :=
      ((Real.continuousAt_log (by positivity)).tendsto.comp hinv).add tendsto_const_nhds
    have hsq : Filter.Tendsto (fun i ↦ Real.sqrt (α_seq i / α)) Filter.atTop (nhds 1) := by
      have hdiv : Filter.Tendsto (fun i ↦ α_seq i / α) Filter.atTop (nhds 1) := by
        simpa only [div_self hα0.ne'] using hα_tendsto.div_const α
      have hc := Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
      rw [Real.sqrt_one] at hc
      exact hc.congr fun _ ↦ rfl
    simpa only [mul_one] using hlog.mul hsq
  have hsub : ∀ᶠ i : ℕ in Filter.atTop,
      Real.log (restrictedCount A (m_seq i) : ℝ) ≤
        2 * U_seq i * Real.sqrt (α * (m_seq i : ℝ)) := by
    filter_upwards [hev_ioo, hn_mono.tendsto_atTop.eventually_gt_atTop n₀] with i hi hni_gt
    have hub := hn₀ (n_seq i) hni_gt A hi.1.le hi.2
    have hαi_pos : 0 < α_seq i := lt_trans (by positivity) hi.1
    have hrhs_eq : (2 * Real.log (1 / α_seq i) + 9) * Real.sqrt (α_seq i * (m_seq i : ℝ)) =
        2 * U_seq i * Real.sqrt (α * (m_seq i : ℝ)) := by
      dsimp only [U_seq]
      have hsq_eq : Real.sqrt (α_seq i * (m_seq i : ℝ)) =
          Real.sqrt (α_seq i / α) * Real.sqrt (α * (m_seq i : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [hα0.ne']
      rw [hsq_eq]; ring
    exact hub.trans_eq hrhs_eq
  exact liminf_div_log_card_partition_floor_le_of_subseq hα0
    (Filter.Eventually.of_forall fun _ ↦ log_natCast_nonneg _) hm_atTop hU_lim hsub

/-- Full $(0, 1)$ optimality upper bound with $o_\alpha(1)$ relative error: there exists
$\mathrm{err} : \mathbb{R} \to \mathbb{R}$ with $\lim_{\alpha \to 0^+} \mathrm{err}(\alpha) = 0$
such that for every $0 < \alpha < 1$ and every $A \subseteq \mathbb{N}$ of lower asymptotic density
$\underline{d}(A) = \alpha$,
$\liminf_{n \to \infty} \log p_A(n) / \log p(\lfloor \alpha n \rfloor) \le
(1 + \mathrm{err}(\alpha)) (\sqrt{6} / \pi \cdot \log(1 / \alpha))$. -/
theorem exists_err_liminf_log_restrictedCount_le_of_lowerDensity :
    ∃ err : ℝ → ℝ,
      Filter.Tendsto err (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ ⦃α : ℝ⦄, 0 < α → α < 1 → ∀ A : Set ℕ,
        ProbabilityTheory.lowerAsymptoticDensity A = α →
          Filter.liminf
            (fun n : ℕ ↦
              Real.log (restrictedCount A n : ℝ) /
                Real.log (Fintype.card (Nat.Partition ⌊α * (n : ℝ)⌋₊) : ℝ))
            Filter.atTop ≤
          (1 + err α) * (Real.sqrt 6 / Real.pi * Real.log (1 / α)) := by
  let err : ℝ → ℝ := fun α ↦ (9 / 2 : ℝ) / Real.log (1 / α)
  have herr_lim : Filter.Tendsto err (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_inv_atTop_nhdsGT_zero
  refine ⟨err, herr_lim, fun α hα0 hα1 A hdens ↦ ?_⟩
  have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos (by rw [one_lt_div hα0]; exact hα1)
  refine (liminf_log_restrictedCount_div_log_partition_le_of_lowerDensity hα0 hα1 hdens).trans_eq ?_
  dsimp only [err]
  field_simp [hlog_pos.ne']

end SubsequenceUpperBound

/-! ### 3. Unified Exact Limit Theorem and Negative Answer to Nathanson's Question -/

section MainLowerDensityTheorem

/-- Exact extremal limit theorem for restricted integer partitions under prescribed lower asymptotic
density: there exist error functions $\mathrm{err}_1, \mathrm{err}_2 : \mathbb{R} \to \mathbb{R}$
both tending to $0$ as $\alpha \to 0^+$ such that for every $0 < \alpha < 1$:
1. There exists a set $A \subseteq \mathbb{N}$ of positive integers with $\gcd(A) = 1$ and
   $\underline{d}(A) = \alpha$ satisfying
   $(1 - \mathrm{err}_1(\alpha)) (\sqrt{6} / \pi \cdot \log(1 / \alpha)) \le
   \liminf_{n \to \infty} \log p_A(n) / \log p(\lfloor \alpha n \rfloor)$.
2. Every set $A \subseteq \mathbb{N}$ with $\underline{d}(A) = \alpha$ satisfies
   $\liminf_{n \to \infty} \log p_A(n) / \log p(\lfloor \alpha n \rfloor) \le
   (1 + \mathrm{err}_2(\alpha)) (\sqrt{6} / \pi \cdot \log(1 / \alpha))$. -/
theorem exact_limit_theorem_lowerDensity :
    ∃ err₁ err₂ : ℝ → ℝ,
      Filter.Tendsto err₁ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto err₂ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ ⦃α : ℝ⦄, 0 < α → α < 1 →
        ∃ A : Set ℕ, (∀ a ∈ A, 1 ≤ a) ∧ Nat.setGcd A = 1 ∧
          ProbabilityTheory.lowerAsymptoticDensity A = α ∧
          (1 - err₁ α) * (Real.sqrt 6 / Real.pi * Real.log (1 / α)) ≤
            Filter.liminf (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
              Real.log (Fintype.card (Nat.Partition ⌊α * (n : ℝ)⌋₊) : ℝ)) Filter.atTop) ∧
      (∀ ⦃α : ℝ⦄, 0 < α → α < 1 → ∀ A : Set ℕ,
        ProbabilityTheory.lowerAsymptoticDensity A = α →
          Filter.liminf (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
            Real.log (Fintype.card (Nat.Partition ⌊α * (n : ℝ)⌋₊) : ℝ)) Filter.atTop ≤
          (1 + err₂ α) * (Real.sqrt 6 / Real.pi * Real.log (1 / α))) := by
  obtain ⟨err₁, herr₁, hex⟩ := exists_set_lowerDensity_liminf_ge
  obtain ⟨err₂, herr₂, hub⟩ := exists_err_liminf_log_restrictedCount_le_of_lowerDensity
  exact ⟨err₁, err₂, herr₁, herr₂, hex, hub⟩

/-- Unboundedness of the lower-density partition log-ratio for small densities: for every
$M \in \mathbb{R}$, there exists $\alpha_0 > 0$ such that for every $0 < \alpha < \alpha_0$, there
is a set $A \subseteq \mathbb{N}$ of positive integers with $\gcd(A) = 1$ and lower asymptotic
density $\underline{d}(A) = \alpha$ satisfying
$M < \liminf_{n \to \infty} \log p_A(n) / \log p(\lfloor \alpha n \rfloor)$. -/
theorem exists_lowerDensity_liminf_gt (M : ℝ) :
    ∃ α₀ > 0, ∀ ⦃α : ℝ⦄, 0 < α → α < α₀ →
      ∃ A : Set ℕ, (∀ a ∈ A, 1 ≤ a) ∧ Nat.setGcd A = 1 ∧
        ProbabilityTheory.lowerAsymptoticDensity A = α ∧
        M < Filter.liminf (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
          Real.log (Fintype.card (Nat.Partition ⌊α * (n : ℝ)⌋₊) : ℝ)) Filter.atTop := by
  obtain ⟨err, herr_lim, hex⟩ := exists_set_lowerDensity_liminf_ge
  have hev_half : ∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0), 1 / 2 ≤ 1 - err α := by
    have h1 : Filter.Tendsto (fun α : ℝ ↦ 1 - err α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub herr_lim
    exact (h1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ h ↦ h.le
  have hev_large : ∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0),
      2 * max 1 M < Real.sqrt 6 / Real.pi * Real.log (1 / α) :=
    (tendsto_log_inv_atTop_nhdsGT_zero.const_mul_atTop
      (by positivity : 0 < Real.sqrt 6 / Real.pi)).eventually_gt_atTop (2 * max 1 M)
  have hev_lt1 : ∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0), α < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hev_half.and (hev_large.and hev_lt1))
  refine ⟨r, hr_pos, fun α hα0 hαr ↦ ?_⟩
  have hmem : α ∈ Metric.ball (0 : ℝ) r ∩ Set.Ioi 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα0]; exact hαr, hα0⟩
  obtain ⟨hhalf, hlarge, hα1⟩ := hr_sub hmem
  obtain ⟨A, hpos, hgcd, hdens, hlim⟩ := hex hα0 hα1
  have hgtM : M < (1 - err α) * (Real.sqrt 6 / Real.pi * Real.log (1 / α)) := by
    nlinarith [hhalf, hlarge, le_max_left (1 : ℝ) M, le_max_right (1 : ℝ) M]
  exact ⟨A, hpos, hgcd, hdens, hgtM.trans_le hlim⟩

/-- Negative resolution of Nathanson's lower-density question: there exists $\alpha_0 > 0$ such that
for every $0 < \alpha < \alpha_0$, there is a set $A \subseteq \mathbb{N}$ of positive integers with
$\gcd(A) = 1$ and lower asymptotic density $\underline{d}(A) = \alpha$ whose partition log-ratio
satisfies $1 < \liminf_{n \to \infty} \log p_A(n) / \log p(\lfloor \alpha n \rfloor)$. -/
theorem exists_lowerDensity_liminf_gt_one :
    ∃ α₀ > 0, ∀ ⦃α : ℝ⦄, 0 < α → α < α₀ →
      ∃ A : Set ℕ, (∀ a ∈ A, 1 ≤ a) ∧ Nat.setGcd A = 1 ∧
        ProbabilityTheory.lowerAsymptoticDensity A = α ∧
        1 < Filter.liminf (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
          Real.log (Fintype.card (Nat.Partition ⌊α * (n : ℝ)⌋₊) : ℝ)) Filter.atTop :=
  exists_lowerDensity_liminf_gt 1

/-! ### 4. Concrete Non-Vacuity and Separation Witness -/

/-- Active non-vacuity and separation witness:
1. At explicit density $\alpha = 1 / 2$ and scale $n_0 = 3$, `lowerExtremalSet (1 / 2) 3` consists
   of positive integers, has set gcd $1$ and lower asymptotic density $1 / 2$, satisfies
   $p_A(4) \ge 1$ with active denominator $p(\lfloor (1 / 2) \cdot 4 \rfloor) = 2$, and obeys the
   explicit upper bound $\liminf_{n \to \infty} \log p_A(n) / \log p(\lfloor n / 2 \rfloor) \le
   (\sqrt{6} / \pi) (\log 2 + 9 / 2)$.
2. There exist $\alpha \in (0, 1)$ and $A \subseteq \mathbb{N}$ of positive integers with
   $\gcd(A) = 1$ and $\underline{d}(A) = \alpha$ simultaneously satisfying the strict separation
   $1 < \liminf_{n \to \infty} \log p_A(n) / \log p(\lfloor \alpha n \rfloor) \le
   (\sqrt{6} / \pi) (\log(1 / \alpha) + 9 / 2)$ refuting Nathanson's equality. -/
theorem lowerBound_nonvacuity_witness :
    ((∀ a ∈ lowerExtremalSet (1 / 2) 3, 1 ≤ a) ∧
      Nat.setGcd (lowerExtremalSet (1 / 2) 3) = 1 ∧
      ProbabilityTheory.lowerAsymptoticDensity (lowerExtremalSet (1 / 2) 3) = 1 / 2 ∧
      1 ≤ restrictedCount (lowerExtremalSet (1 / 2) 3) 4 ∧
      Fintype.card (Nat.Partition ⌊(1 / 2 : ℝ) * (4 : ℝ)⌋₊) = 2 ∧
      Filter.liminf (fun n : ℕ ↦ Real.log (restrictedCount (lowerExtremalSet (1 / 2) 3) n : ℝ) /
        Real.log (Fintype.card (Nat.Partition ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊) : ℝ)) Filter.atTop ≤
        Real.sqrt 6 / Real.pi * (Real.log 2 + 9 / 2)) ∧
    (∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ A : Set ℕ,
      (∀ a ∈ A, 1 ≤ a) ∧ Nat.setGcd A = 1 ∧
      ProbabilityTheory.lowerAsymptoticDensity A = α ∧
      1 < Filter.liminf (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
        Real.log (Fintype.card (Nat.Partition ⌊α * (n : ℝ)⌋₊) : ℝ)) Filter.atTop ∧
      Filter.liminf (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
        Real.log (Fintype.card (Nat.Partition ⌊α * (n : ℝ)⌋₊) : ℝ)) Filter.atTop ≤
      Real.sqrt 6 / Real.pi * (Real.log (1 / α) + 9 / 2)) := by
  refine ⟨?_, ?_⟩
  · have hdens := lowerAsymptoticDensity_lowerExtremalSet (α := 1 / 2) (n₀ := 3)
      (by norm_num) (by norm_num) (by norm_num)
    have hp4 := one_le_restrictedCount_of_one_mem
      (one_mem_lowerExtremalSet (α := 1 / 2) (n₀ := 3) (by norm_num) (by norm_num)) 4
    have hfl4 : ⌊(1 / 2 : ℝ) * (4 : ℝ)⌋₊ = 2 := by
      rw [show (1 / 2 : ℝ) * (4 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
    have hub := liminf_log_restrictedCount_div_log_partition_le_of_lowerDensity
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hdens
    rw [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num] at hub
    exact ⟨fun a ha ↦ pos_of_mem_lowerExtremalSet (by decide) ha,
      setGcd_lowerExtremalSet (by norm_num) (by norm_num),
      hdens, hp4, by rw [hfl4]; exact card_partition_two, hub⟩
  · obtain ⟨α₀, hα₀, hex⟩ := exists_lowerDensity_liminf_gt_one
    let α : ℝ := min (α₀ / 2) (1 / 2)
    have hα0 : 0 < α := by dsimp only [α]; positivity
    have hα1 : α < 1 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨A, hpos, hgcd, hdens, hgt1⟩ := hex hα0 ((min_le_left _ _).trans_lt (by linarith))
    exact ⟨α, ⟨hα0, hα1⟩, A, hpos, hgcd, hdens, hgt1,
      liminf_log_restrictedCount_div_log_partition_le_of_lowerDensity hα0 hα1 hdens⟩

end MainLowerDensityTheorem

end Papers.arxiv_2104_02692
