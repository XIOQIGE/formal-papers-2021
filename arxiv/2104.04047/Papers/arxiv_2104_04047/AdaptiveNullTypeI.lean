module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingao Yuan, Zuofeng Shang, "Heterogeneous
   Dense Subhypergraph Detection", arXiv:2104.04047 (v1), https://arxiv.org/abs/2104.04047.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04047.AdaptiveNullCutBias

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev

/-!
# Null Type I Error Control for the Adaptive Hypergraphic Scan Test

This module establishes the asymptotic Type I error convergence $\mathbb{P}_0(\widehat{T}_{n_k}
\ge 1 + \epsilon / 3) \to 0$ of the adaptive scan test under rank-1 null heterogeneity
(`RankOneHeterogeneityCond`), $n_k \to \infty$, and $n_k / N_k \to 0$, as required by Theorem 3.1
(`main.tex:387–391`) of Mingao Yuan and Zuofeng Shang, *Heterogeneous Dense Subhypergraph Detection*
(`arXiv:2104.04047v1`):

- `Papers.arxiv_2104_04047.rank1_nullMeasure_adaptiveScanStat_ge_tendsto_zero`: for every
  $\epsilon > 0$,
  $$\mathbb{P}_0\bigl(\widehat{T}_{n_k} \ge 1 + \epsilon / 3\bigr) \to 0.$$

## Source correspondence

- `main.tex`:
  - Section 3 (Proof of Theorem 3.1, `main.tex:450–482`):
    `rank1_nullMeasure_adaptiveScanStat_ge_tendsto_zero`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ProbabilityTheory unitInterval ENNReal NNReal Topology

namespace Papers.arxiv_2104_04047

section AdaptiveNullTypeI

private lemma card_mul_wMin_le_weightSum {N : ℕ} (W : Fin N → unitInterval)
    (D : Finset (Fin N)) : (D.card : ℝ) * wMin W ≤ weightSum W D := by
  rw [weightSum_def]
  calc
    (D.card : ℝ) * wMin W = ∑ _i ∈ D, wMin W := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ D, (W i : ℝ) := Finset.sum_le_sum fun i _ ↦ wMin_le W i

private lemma weightSum_le_card_mul_wMax {N : ℕ} (W : Fin N → unitInterval)
    (D : Finset (Fin N)) : weightSum W D ≤ (D.card : ℝ) * wMax W := by
  rw [weightSum_def]
  calc
    ∑ i ∈ D, (W i : ℝ) ≤ ∑ _i ∈ D, wMax W := Finset.sum_le_sum fun i _ ↦ le_wMax W i
    _ = (D.card : ℝ) * wMax W := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma nonInjectiveWeightSum_one_eq_zero {N : ℕ} (W : Fin N → unitInterval)
    (D : Finset (Fin N)) : nonInjectiveWeightSum 1 W D = 0 := by
  rw [nonInjectiveWeightSum_def]
  exact Finset.sum_eq_zero fun idx hidx ↦
    ((Finset.mem_filter.mp hidx).2 fun i j _ ↦ Subsingleton.elim i j).elim

private lemma nonInjectiveWeightSum_sub_one_le {m N : ℕ} (hm : 2 ≤ m)
    (W : Fin N → unitInterval) {D : Finset (Fin N)} (hD : 1 ≤ D.card) (hw : 0 < wMin W) :
    nonInjectiveWeightSum (m - 1) W D ≤
      ((m - 1).choose 2 : ℝ) * (wMax W / ((D.card : ℝ) * wMin W)) * (weightSum W D) ^ (m - 1) := by
  by_cases hm3 : 3 ≤ m
  · exact nonInjectiveWeightSum_le_div_card_mul_weightSum_pow (by omega) W hD hw
  · have hm2 : m = 2 := by omega
    subst hm2
    simp [nonInjectiveWeightSum_one_eq_zero]

private lemma idealOddCutWeightSum_le_one_add_mul {m N : ℕ} (hm : 1 ≤ m)
    (W : Fin N → unitInterval) (D : Finset (Fin N)) (hWV : 0 < weightSum W Finset.univ) :
    idealOddCutWeightSum m W D ≤
      (1 + (m : ℝ) * (2 : ℝ) ^ m * (weightSum W D / weightSum W Finset.univ)) *
        ((m : ℝ) * weightSum W D * (weightSum W Finset.univ) ^ (m - 1) / (m.factorial : ℝ)) := by
  let WV := weightSum W Finset.univ
  let WD := weightSum W D
  let WDc := weightSum W Dᶜ
  have hWD_nonneg : 0 ≤ WD := weightSum_nonneg W D
  have hWDc_nonneg : 0 ≤ WDc := weightSum_nonneg W Dᶜ
  have hsum_eq : WDc + WD = WV := by
    dsimp only [WD, WDc, WV]
    rw [add_comm, weightSum_def, weightSum_def, weightSum_def]
    exact Finset.sum_add_sum_compl D (fun i : Fin N ↦ (W i : ℝ))
  have hWD_le : WD ≤ WV := by linarith
  have hWDc_le : WDc ≤ WV := by linarith
  have hmem1 : 1 ∈ Finset.Icc 1 (halfIndex m) := by
    rw [Finset.mem_Icc, halfIndex_eq_add_one_div_two]
    omega
  rw [idealOddCutWeightSum_def, ← Finset.add_sum_erase _ _ hmem1]
  have hj1 :
      (m.choose (2 * 1 - 1) : ℝ) * WDc ^ (m - (2 * 1 - 1)) * WD ^ (2 * 1 - 1) ≤
        (m : ℝ) * WD * WV ^ (m - 1) := by
    change (m.choose 1 : ℝ) * WDc ^ (m - 1) * WD ^ 1 ≤ (m : ℝ) * WD * WV ^ (m - 1)
    rw [Nat.choose_one_right, pow_one,
      show (m : ℝ) * WDc ^ (m - 1) * WD = ((m : ℝ) * WD) * WDc ^ (m - 1) by ring]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hWDc_nonneg hWDc_le (m - 1))
      (mul_nonneg (Nat.cast_nonneg m) hWD_nonneg)).trans_eq (by ring)
  have hj_rest :
      ∀ j ∈ (Finset.Icc 1 (halfIndex m)).erase 1,
        (m.choose (2 * j - 1) : ℝ) * WDc ^ (m - (2 * j - 1)) * WD ^ (2 * j - 1) ≤
          (2 : ℝ) ^ m * (WD / WV) * ((m : ℝ) * WD * WV ^ (m - 1)) := by
    intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hj_ne1, hj_mem⟩
    have hj_ge2 : 2 ≤ j := by have := (Finset.mem_Icc.mp hj_mem).1; omega
    by_cases h2j : 2 * j - 1 ≤ m
    · have hchoose_le : (m.choose (2 * j - 1) : ℝ) ≤ (2 : ℝ) ^ m * (m : ℝ) := by
        have h1 : (m.choose (2 * j - 1) : ℝ) ≤ (2 : ℝ) ^ m := by
          exact_mod_cast (Nat.choose_le_two_pow (n := m) (k := 2 * j - 1))
        have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      have hpow_split : WDc ^ (m - (2 * j - 1)) * WD ^ (2 * j - 1) ≤ WD ^ 2 * WV ^ (m - 2) := by
        have hWD_split : WD ^ (2 * j - 1) = WD ^ 2 * WD ^ (2 * j - 3) := by
          rw [← pow_add]; congr 1; omega
        have hWV_join : WV ^ (m - (2 * j - 1)) * WV ^ (2 * j - 3) = WV ^ (m - 2) := by
          rw [← pow_add]; congr 1; omega
        rw [hWD_split, ← mul_assoc, mul_comm (WDc ^ _) (WD ^ 2), mul_assoc, ← hWV_join]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ hWDc_nonneg hWDc_le _)
            (pow_le_pow_left₀ hWD_nonneg hWD_le _)
            (pow_nonneg hWD_nonneg _) (pow_nonneg hWV.le _))
          (sq_nonneg WD)
      have hWV_pow : WV ^ (m - 1) = WV * WV ^ (m - 2) := by
        rw [← pow_succ']; congr 1; omega
      have halg : WD ^ 2 * WV ^ (m - 2) = (WD / WV) * (WD * WV ^ (m - 1)) := by
        rw [hWV_pow,
          show (WD / WV) * (WD * (WV * WV ^ (m - 2))) = (WD ^ 2 * WV ^ (m - 2)) * (WV / WV) by ring,
          div_self hWV.ne', mul_one]
      rw [mul_assoc (m.choose (2 * j - 1) : ℝ)]
      exact (mul_le_mul hchoose_le hpow_split
        (mul_nonneg (pow_nonneg hWDc_nonneg _) (pow_nonneg hWD_nonneg _)) (by positivity)).trans_eq
        (by rw [halg]; ring)
    · push Not at h2j
      rw [Nat.choose_eq_zero_of_lt h2j]
      simp only [Nat.cast_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (by positivity) (div_nonneg hWD_nonneg hWV.le))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hWD_nonneg) (pow_nonneg hWV.le _))
  have hcard_le : (((Finset.Icc 1 (halfIndex m)).erase 1).card : ℝ) ≤ (m : ℝ) := by
    have h1 : ((Finset.Icc 1 (halfIndex m)).erase 1).card ≤ m := by
      refine (Finset.card_erase_le).trans ?_
      rw [Nat.card_Icc, halfIndex_eq_add_one_div_two]
      omega
    exact_mod_cast h1
  have hsum_rest :
      (∑ j ∈ (Finset.Icc 1 (halfIndex m)).erase 1,
          (m.choose (2 * j - 1) : ℝ) * WDc ^ (m - (2 * j - 1)) * WD ^ (2 * j - 1)) ≤
        (m : ℝ) * ((2 : ℝ) ^ m * (WD / WV) * ((m : ℝ) * WD * WV ^ (m - 1))) := by
    refine (Finset.sum_le_sum hj_rest).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_le
      (mul_nonneg (mul_nonneg (by positivity) (div_nonneg hWD_nonneg hWV.le))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hWD_nonneg) (pow_nonneg hWV.le _)))
  refine (mul_le_mul_of_nonneg_left (add_le_add hj1 hsum_rest)
    (by positivity : (0 : ℝ) ≤ 1 / (m.factorial : ℝ))).trans_eq ?_
  dsimp only [WD, WV]
  ring

private lemma one_sub_mul_le_pow_of_le_one {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (k : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
    push_cast
    linarith [show (1 - (k : ℝ) * x) * (1 - x) =
      1 - ((k : ℝ) + 1) * x + (k : ℝ) * x ^ 2 by ring]

private lemma adaptiveEdgeEstimator_ge_of_good_counts {m N n : ℕ} (hm : 2 ≤ m)
    (W : Fin N → unitInterval) (hwMin : 0 < wMin W) (hn : m ≤ n ∧ n < N) (h2nN : 2 * n ≤ N)
    {c_τ δ τ : ℝ} (hc_τ_le : c_τ ≤ 1 / 2) (hτ_pos : 0 < τ) (hτ_le : τ ≤ c_τ)
    (hδ_pos : 0 < δ) (hδ_256 : 256 * (m : ℝ) * δ ≤ τ)
    (ht_small :
      (m : ℝ) ^ 4 * (2 : ℝ) ^ (m + 1) * (((n : ℝ) / (N : ℝ)) * (wMax W / wMin W)) ≤ 1 / 16)
    {D : Finset (Fin N)} (hmD : m ≤ D.card) (hDn : D.card ≤ n)
    {ω : HypergraphSample m N}
    (hAV_good :
      |subEdgeCount Finset.univ ω / nullExpectedEdges (rankOneProb (m := m) W) Finset.univ - 1| ≤
        δ)
    (hCut_good :
      |oddCutEdgeCount D ω / nullExpectedOddCut (rankOneProb (m := m) W) D - 1| ≤ δ) :
    (1 - τ) * nullExpectedEdges (rankOneProb (m := m) W) D ≤ adaptiveEdgeEstimator D ω := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hN0 : 0 < N := by omega
  have hn1 : 1 ≤ n := hm1.trans hn.1
  have hD1 : 1 ≤ D.card := hm1.trans hmD
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hwMax_pos : 0 < wMax W :=
    hwMin.trans_le ((wMin_le W ⟨0, hN0⟩).trans (le_wMax W ⟨0, hN0⟩))
  let p := rankOneProb (m := m) W
  have hτ_le_half : τ ≤ 1 / 2 := hτ_le.trans hc_τ_le
  have hδ_le_256 : δ ≤ 1 / (256 * (m : ℝ)) := by
    have h1 : 256 * (m : ℝ) * δ ≤ 1 / 2 := hδ_256.trans hτ_le_half
    have h2 : 256 * (m : ℝ) * δ ≤ 1 := by linarith only [h1]
    exact (le_div_iff₀' (by positivity : (0 : ℝ) < 256 * (m : ℝ))).mpr h2
  have hδ_lt_quarter : δ < 1 / 4 :=
    hδ_le_256.trans_lt (div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith))
  have hδ_lt1 : δ < 1 := by linarith only [hδ_lt_quarter]
  let WV := weightSum W Finset.univ
  let WD := weightSum W D
  have hWV_ge : (N : ℝ) * wMin W ≤ WV := by
    simpa [WV] using card_mul_wMin_le_weightSum W (Finset.univ : Finset (Fin N))
  have hWV_pos : 0 < WV := (mul_pos hN_pos hwMin).trans_le hWV_ge
  have hWD_ge : (D.card : ℝ) * wMin W ≤ WD := card_mul_wMin_le_weightSum W D
  have hWD_pos : 0 < WD := (mul_pos (Nat.cast_pos.mpr hD1) hwMin).trans_le hWD_ge
  let t : ℝ := ((n : ℝ) / (N : ℝ)) * (wMax W / wMin W)
  have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
  have ht_le_quarter : t ≤ 1 / 4 := by
    have hcoef_ge1 : 1 ≤ (m : ℝ) ^ 4 * (2 : ℝ) ^ (m + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by norm_num))
    nlinarith [ht_small]
  let S2 : ℝ := ∑ i ∈ D, (W i : ℝ) ^ 2
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let q_diag : ℝ := S2 / WD ^ 2
  have hq_diag_nn : 0 ≤ q_diag := div_nonneg hS2_nn (sq_nonneg WD)
  have hq_diag_le1 : q_diag ≤ 1 := by
    dsimp only [q_diag, S2]
    rw [div_le_one (pow_pos hWD_pos 2)]
    dsimp only [WD]
    rw [weightSum_def]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ unitInterval.nonneg (W i)
  let η_cut : ℝ :=
    (m : ℝ) ^ 3 * (2 : ℝ) ^ (m - 1) *
      (2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) + S2 / WV ^ 2)
  have hη_cut_nn : 0 ≤ η_cut := by dsimp only [η_cut]; positivity
  have hWD_div_WV : WD / WV ≤ t := by
    have hWD_upp : WD ≤ (n : ℝ) * wMax W :=
      (weightSum_le_card_mul_wMax W D).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hDn) hwMax_pos.le)
    dsimp only [t]; rw [div_mul_div_comm]
    exact div_le_div₀ (by positivity) hWD_upp (mul_pos hN_pos hwMin) hWV_ge
  have hm_eta_le : (m : ℝ) * η_cut ≤ (1 / 8) * q_diag := by
    have hcs : 1 / (n : ℝ) ≤ q_diag := by
      have h1 : WD ^ 2 ≤ (D.card : ℝ) * S2 := by
        simpa [WD, S2, weightSum_def] using
          (sq_sum_le_card_mul_sum_sq (s := D) (f := fun i : Fin N ↦ (W i : ℝ)))
      have h2 : (D.card : ℝ) * S2 ≤ (n : ℝ) * S2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hDn) hS2_nn
      dsimp only [q_diag]
      rw [div_le_div_iff₀ hn_pos (pow_pos hWD_pos 2), one_mul, mul_comm]
      exact h1.trans h2
    have hterm1 : 2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) ≤ (2 * t) * q_diag := by
      have heq : 2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) = (2 * t) * (1 / (n : ℝ)) := by
        dsimp only [t]; field_simp [hn_pos.ne', hN_pos.ne', hwMin.ne']
      rw [heq]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
    have hterm2 : S2 / WV ^ 2 ≤ t * q_diag := by
      have hid : S2 / WV ^ 2 = (WD / WV) ^ 2 * q_diag := by
        dsimp only [q_diag]; rw [div_pow]; field_simp [hWV_pos.ne', hWD_pos.ne']
      rw [hid]
      have htsq : (WD / WV) ^ 2 ≤ t := by
        calc
          (WD / WV) ^ 2 ≤ t ^ 2 :=
            pow_le_pow_left₀ (div_nonneg hWD_pos.le hWV_pos.le) hWD_div_WV 2
          _ = t * t := sq t
          _ ≤ t * 1 :=
            mul_le_mul_of_nonneg_left (ht_le_quarter.trans (by norm_num)) ht_nn
          _ = t := mul_one t
      exact mul_le_mul_of_nonneg_right htsq hq_diag_nn
    have h2pow : (2 : ℝ) ^ (m + 1) = 4 * (2 : ℝ) ^ (m - 1) := by
      have hexp : m + 1 = 2 + (m - 1) := by omega
      rw [hexp, pow_add]; norm_num
    have hcoef_le : (m : ℝ) * ((m : ℝ) ^ 3 * (2 : ℝ) ^ (m - 1)) * (3 * t) ≤ 1 / 8 := by
      have h_id : (m : ℝ) * ((m : ℝ) ^ 3 * (2 : ℝ) ^ (m - 1)) * (3 * t) =
          (3 / 4) * ((m : ℝ) ^ 4 * (2 : ℝ) ^ (m + 1) * t) := by
        rw [h2pow]; ring
      have ht_small' : (m : ℝ) ^ 4 * (2 : ℝ) ^ (m + 1) * t ≤ 1 / 16 := ht_small
      rw [h_id]; linarith only [ht_small']
    have hsum : 2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) + S2 / WV ^ 2 ≤ (3 * t) * q_diag := by
      calc
        2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) + S2 / WV ^ 2
          ≤ (2 * t) * q_diag + t * q_diag := add_le_add hterm1 hterm2
        _ = (3 * t) * q_diag := by ring
    have hstep1 :
        (m : ℝ) * η_cut ≤ ((m : ℝ) * ((m : ℝ) ^ 3 * (2 : ℝ) ^ (m - 1))) * ((3 * t) * q_diag) := by
      have h_id : (m : ℝ) * η_cut =
          ((m : ℝ) * ((m : ℝ) ^ 3 * (2 : ℝ) ^ (m - 1))) *
            (2 * ((1 / (N : ℝ)) * (wMax W / wMin W)) + S2 / WV ^ 2) := by
        dsimp only [η_cut]; ring
      rw [h_id]
      exact mul_le_mul_of_nonneg_left hsum
        (mul_nonneg hm_pos.le (mul_nonneg (pow_nonneg hm_pos.le 3) (pow_nonneg zero_le_two _)))
    calc
      (m : ℝ) * η_cut
        ≤ ((m : ℝ) * ((m : ℝ) ^ 3 * (2 : ℝ) ^ (m - 1))) * ((3 * t) * q_diag) := hstep1
      _ = ((m : ℝ) * ((m : ℝ) ^ 3 * (2 : ℝ) ^ (m - 1)) * (3 * t)) * q_diag := by ring
      _ ≤ (1 / 8) * q_diag := mul_le_mul_of_nonneg_right hcoef_le hq_diag_nn
  have hη_cut_le_1_16 : η_cut ≤ 1 / 16 := by
    have h1 : 2 * η_cut ≤ (m : ℝ) * η_cut := mul_le_mul_of_nonneg_right h2m hη_cut_nn
    have h2 : (1 / 8) * q_diag ≤ 1 / 8 := by linarith only [hq_diag_le1]
    linarith only [h1, hm_eta_le, h2]
  have hη_cut_le1 : η_cut ≤ 1 := by linarith only [hη_cut_le_1_16]
  let x0 := WV ^ m / (m.factorial : ℝ)
  let y0 := idealOddCutWeightSum m W D
  let x := subEdgeCount Finset.univ ω
  let y := oddCutEdgeCount D ω
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hx0_pos : 0 < x0 := div_pos (pow_pos hWV_pos m) hfact_pos
  have hy0_nn : 0 ≤ y0 := idealOddCutWeightSum_nonneg m W D
  have hWD_le_half : WD ≤ (1 / 2) * WV := by
    have h1 : WD ≤ t * WV := (div_le_iff₀ hWV_pos).mp hWD_div_WV
    have h2 : t * WV ≤ (1 / 2) * WV :=
      mul_le_mul_of_nonneg_right (ht_le_quarter.trans (by norm_num)) hWV_pos.le
    exact h1.trans h2
  have hx_upp : x ≤ (1 + δ) * x0 := by
    have hx0_le : nullExpectedEdges p Finset.univ ≤ x0 := by
      have hdec := weightSum_pow_eq_factorial_mul_nullExpectedEdges_add m W Finset.univ
      have hnn := nonInjectiveWeightSum_nonneg m W Finset.univ
      dsimp only [x0]; rw [le_div_iff₀ hfact_pos, mul_comm]; linarith only [hdec, hnn]
    have hx0_ev_pos : 0 < nullExpectedEdges p Finset.univ :=
      lt_of_lt_of_le (by positivity) (nullExpectedEdges_rankOneProb_univ_ge hm1 (by omega) W)
    have hAV_upp : subEdgeCount Finset.univ ω / nullExpectedEdges p Finset.univ - 1 ≤ δ :=
      (abs_le.mp hAV_good).2
    have hx_le : x ≤ (1 + δ) * nullExpectedEdges p Finset.univ := by
      change subEdgeCount Finset.univ ω ≤ (1 + δ) * nullExpectedEdges p Finset.univ
      rw [← div_le_iff₀ hx0_ev_pos]; linarith only [hAV_upp]
    exact hx_le.trans (mul_le_mul_of_nonneg_left hx0_le (by linarith only [hδ_pos]))
  have hcut_pos : 0 < nullExpectedOddCut p D := by
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hDc_pos : 0 < N - D.card := by omega
    have hDc_cast : (0 : ℝ) < ((N - D.card : ℕ) : ℝ) := Nat.cast_pos.mpr hDc_pos
    have hpos_lb :
        0 < (D.card : ℝ) * (((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) *
          (wMin W) ^ m :=
      mul_pos (mul_pos (Nat.cast_pos.mpr hD1) (pow_pos (div_pos hDc_cast hm1_pos) _))
        (pow_pos hwMin m)
    exact lt_of_lt_of_le hpos_lb
      (nullExpectedOddCut_rankOneProb_ge hm W (by omega : m - 1 ≤ N - D.card))
  have hy_low : ((1 - δ) * (1 - η_cut)) * y0 ≤ y := by
    have hcut_bias :
        (1 - η_cut) * y0 ≤ nullExpectedOddCut p D :=
      idealOddCutWeightSum_sub_nullExpectedOddCut_le hm W hwMin hn h2nN hD1 hWD_le_half
    have hCut_low : -δ ≤ oddCutEdgeCount D ω / nullExpectedOddCut p D - 1 :=
      (abs_le.mp hCut_good).1
    have hy_ge : (1 - δ) * nullExpectedOddCut p D ≤ y := by
      change (1 - δ) * nullExpectedOddCut p D ≤ oddCutEdgeCount D ω
      rw [← le_div_iff₀ hcut_pos]; linarith only [hCut_low]
    calc
      ((1 - δ) * (1 - η_cut)) * y0 = (1 - δ) * ((1 - η_cut) * y0) := by ring
      _ ≤ (1 - δ) * nullExpectedOddCut p D :=
          mul_le_mul_of_nonneg_left hcut_bias (by linarith only [hδ_lt1])
      _ ≤ y := hy_ge
  have hmt_le : (m : ℝ) * t ≤ 1 / 64 := by
    have h_id : (m : ℝ) * t * ((m : ℝ) ^ 3 * (2 : ℝ) ^ (m + 1)) =
        (m : ℝ) ^ 4 * (2 : ℝ) ^ (m + 1) * t := by ring
    have hcoef_ge : (4 : ℝ) ≤ (m : ℝ) ^ 3 * (2 : ℝ) ^ (m + 1) := by
      have hm3 : (8 : ℝ) ≤ (m : ℝ) ^ 3 := by
        have hpow : (2 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h2m 3
        linarith only [hpow]
      have h2m1 : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        have hnat : 2 ^ 2 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast hnat
      have hmul := mul_le_mul hm3 h2m1 (by norm_num) (by positivity)
      linarith only [hmul]
    have hprod1 : (m : ℝ) * t * 4 ≤ (m : ℝ) * t * ((m : ℝ) ^ 3 * (2 : ℝ) ^ (m + 1)) :=
      mul_le_mul_of_nonneg_left hcoef_ge (mul_nonneg hm_pos.le ht_nn)
    have hsmall' : (m : ℝ) ^ 4 * (2 : ℝ) ^ (m + 1) * t ≤ 1 / 16 := ht_small
    linarith only [h_id, hprod1, hsmall']
  have hy0_le_x0 : y0 ≤ (1 / 8) * x0 := by
    have hy0_upp := idealOddCutWeightSum_le_one_add_mul hm1 W D hWV_pos
    have hid : (m : ℝ) * WD * WV ^ (m - 1) / (m.factorial : ℝ) = ((m : ℝ) * (WD / WV)) * x0 := by
      dsimp only [x0]
      have hpow : WV ^ m = WV * WV ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm1]
      rw [hpow]; field_simp [hWV_pos.ne', hfact_pos.ne']
    have h1 : 1 + (m : ℝ) * (2 : ℝ) ^ m * (WD / WV) ≤ 2 := by
      have hcoef : (m : ℝ) * (2 : ℝ) ^ m * t ≤ 1 := by
        have hle1 : (m : ℝ) ≤ (m : ℝ) ^ 4 := by
          have hpow : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by linarith only [h2m])
          calc
            (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
            _ ≤ (m : ℝ) * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hpow hm_pos.le
            _ = (m : ℝ) ^ 4 := by ring
        have hle2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega : m ≤ m + 1)
        have hmul : (m : ℝ) * (2 : ℝ) ^ m * t ≤ (m : ℝ) ^ 4 * (2 : ℝ) ^ (m + 1) * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul hle1 hle2 (by positivity) (by positivity)) ht_nn
        have hsmall' : (m : ℝ) ^ 4 * (2 : ℝ) ^ (m + 1) * t ≤ 1 / 16 := ht_small
        linarith only [hmul, hsmall']
      have hmul2 : (m : ℝ) * (2 : ℝ) ^ m * (WD / WV) ≤ (m : ℝ) * (2 : ℝ) ^ m * t :=
        mul_le_mul_of_nonneg_left hWD_div_WV (by positivity)
      linarith only [hmul2, hcoef]
    have hterm_le : ((m : ℝ) * (WD / WV)) * x0 ≤ (1 / 64) * x0 := by
      have hmul : (m : ℝ) * (WD / WV) ≤ (m : ℝ) * t :=
        mul_le_mul_of_nonneg_left hWD_div_WV hm_pos.le
      exact mul_le_mul_of_nonneg_right (hmul.trans hmt_le) hx0_pos.le
    dsimp only [y0]
    calc
      idealOddCutWeightSum m W D
        ≤ (1 + (m : ℝ) * (2 : ℝ) ^ m * (WD / WV)) *
            ((m : ℝ) * WD * WV ^ (m - 1) / (m.factorial : ℝ)) := hy0_upp
      _ ≤ 2 * (((m : ℝ) * (WD / WV)) * x0) := by
          rw [hid]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 2 * ((1 / 64) * x0) := mul_le_mul_of_nonneg_left hterm_le (by norm_num)
      _ ≤ (1 / 8) * x0 := by linarith only [hx0_pos]
  have h2y0_lt_x0 : 2 * y0 < x0 := by linarith only [hy0_le_x0, hx0_pos]
  have h2yx : 2 * y ≤ x := by
    have hy_le_y0 : y ≤ (1 + δ) * y0 := by
      have hCut_upp : oddCutEdgeCount D ω / nullExpectedOddCut p D - 1 ≤ δ :=
        (abs_le.mp hCut_good).2
      have hy_le : y ≤ (1 + δ) * nullExpectedOddCut p D := by
        change oddCutEdgeCount D ω ≤ (1 + δ) * nullExpectedOddCut p D
        rw [← div_le_iff₀ hcut_pos]; linarith only [hCut_upp]
      exact hy_le.trans (mul_le_mul_of_nonneg_left
        (nullExpectedOddCut_le_idealOddCutWeightSum hm1 W D) (by linarith only [hδ_pos]))
    have hx_low : (3 / 8) * x0 ≤ x := by
      have hx0_ev_pos : 0 < nullExpectedEdges p Finset.univ :=
        lt_of_lt_of_le (by positivity) (nullExpectedEdges_rankOneProb_univ_ge hm1 (by omega) W)
      have hAV_low : -δ ≤ subEdgeCount Finset.univ ω / nullExpectedEdges p Finset.univ - 1 :=
        (abs_le.mp hAV_good).1
      have hx_ge : (1 - δ) * nullExpectedEdges p Finset.univ ≤ x := by
        change (1 - δ) * nullExpectedEdges p Finset.univ ≤ subEdgeCount Finset.univ ω
        rw [← le_div_iff₀ hx0_ev_pos]; linarith only [hAV_low]
      have hx0_ev_ge : (1 / 2) * x0 ≤ nullExpectedEdges p Finset.univ := by
        have hdiag := nonInjectiveWeightSum_le_div_card_mul_weightSum_pow hm W
          (D := (Finset.univ : Finset (Fin N))) (by simp; omega) hwMin
        rw [Finset.card_univ, Fintype.card_fin] at hdiag
        have hch_t : (m.choose 2 : ℝ) * (wMax W / ((N : ℝ) * wMin W)) ≤ 1 / 2 := by
          have h1 : (m.choose 2 : ℝ) * (wMax W / ((N : ℝ) * wMin W)) ≤ (m.choose 2 : ℝ) * t := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            dsimp only [t]; rw [div_mul_div_comm]
            have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
            have hnum : wMax W ≤ (n : ℝ) * wMax W := le_mul_of_one_le_left hwMax_pos.le hn_ge1
            exact div_le_div_of_nonneg_right hnum (by positivity)
          have hch_le : (m.choose 2 : ℝ) ≤ (m : ℝ) ^ 4 * (2 : ℝ) ^ (m + 1) := by
            have hch2 : (m.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
              have hnat : m.choose 2 ≤ m ^ 2 := by
                have := Nat.descFactorial_le_pow m 2
                rw [Nat.descFactorial_eq_factorial_mul_choose] at this
                nlinarith only [Nat.factorial_pos 2, this]
              exact_mod_cast hnat
            have hm2_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by linarith only [h2m])
            have h2m1_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
            have hprod : (m : ℝ) ^ 2 * 1 ≤ (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hm2_ge1 h2m1_ge1)
                (sq_nonneg _)
            have hid : (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)) =
                (m : ℝ) ^ 4 * (2 : ℝ) ^ (m + 1) := by ring
            linarith only [hch2, hprod, hid]
          have h2 : (m.choose 2 : ℝ) * t ≤ (m : ℝ) ^ 4 * (2 : ℝ) ^ (m + 1) * t :=
            mul_le_mul_of_nonneg_right hch_le ht_nn
          have hsmall' : (m : ℝ) ^ 4 * (2 : ℝ) ^ (m + 1) * t ≤ 1 / 16 := ht_small
          linarith only [h1, h2, hsmall']
        have hdecomp := weightSum_pow_eq_factorial_mul_nullExpectedEdges_add m W Finset.univ
        have hWV_pow_nn : 0 ≤ WV ^ m := pow_nonneg hWV_pos.le m
        have hdiag' : nonInjectiveWeightSum m W Finset.univ ≤ (1 / 2) * WV ^ m := by
          calc
            nonInjectiveWeightSum m W Finset.univ
              ≤ ((m.choose 2 : ℝ) * (wMax W / ((N : ℝ) * wMin W))) * WV ^ m := hdiag
            _ ≤ (1 / 2) * WV ^ m := mul_le_mul_of_nonneg_right hch_t hWV_pow_nn
        dsimp only [x0]; rw [← mul_div_assoc, div_le_iff₀ hfact_pos]
        have hdecomp' : (m.factorial : ℝ) * nullExpectedEdges p Finset.univ +
            nonInjectiveWeightSum m W Finset.univ = WV ^ m := hdecomp.symm
        linarith only [hdiag', hdecomp']
      have h1 : (3 / 8) * x0 ≤ (1 - δ) * ((1 / 2) * x0) := by
        have h34 : (3 / 4 : ℝ) ≤ 1 - δ := by linarith only [hδ_lt_quarter]
        calc
          (3 / 8) * x0 = (3 / 4) * ((1 / 2) * x0) := by ring
          _ ≤ (1 - δ) * ((1 / 2) * x0) :=
              mul_le_mul_of_nonneg_right h34 (by linarith only [hx0_pos])
      have h2 : (1 - δ) * ((1 / 2) * x0) ≤ (1 - δ) * nullExpectedEdges p Finset.univ :=
        mul_le_mul_of_nonneg_left hx0_ev_ge (by linarith only [hδ_lt1])
      exact (h1.trans h2).trans hx_ge
    have hy_upp : 2 * y ≤ (5 / 16) * x0 := by
      have hδ_le_1_4 : 1 + δ ≤ 5 / 4 := by linarith only [hδ_lt_quarter]
      have hy1 : y ≤ (5 / 4) * y0 :=
        hy_le_y0.trans (mul_le_mul_of_nonneg_right hδ_le_1_4 hy0_nn)
      have hy2 : (5 / 4) * y0 ≤ (5 / 4) * ((1 / 8) * x0) :=
        mul_le_mul_of_nonneg_left hy0_le_x0 (by norm_num)
      have h2y1 : 2 * y ≤ 2 * ((5 / 4) * ((1 / 8) * x0)) :=
        mul_le_mul_of_nonneg_left (hy1.trans hy2) (by norm_num)
      exact h2y1.trans_eq (by ring)
    have hx_low' : (6 / 16) * x0 ≤ x := by
      have h1 : (6 / 16) * x0 = (3 / 8) * x0 := by ring
      rw [h1]; exact hx_low
    linarith only [hy_upp, hx_low', hx0_pos]
  let α_est : ℝ := (1 - δ) * (1 - η_cut)
  let β_est : ℝ := 1 + δ
  let r_est : ℝ := (1 - α_est / β_est) / (1 - 2 * y0 / x0)
  have h1δ_nn : 0 ≤ 1 - δ := sub_nonneg.mpr hδ_lt1.le
  have h1η_nn : 0 ≤ 1 - η_cut := sub_nonneg.mpr hη_cut_le1
  have hα_est_nn : 0 ≤ α_est := mul_nonneg h1δ_nn h1η_nn
  have hα_est_le1 : α_est ≤ 1 := by
    have h1d : 1 - δ ≤ 1 := by linarith only [hδ_pos]
    have h1e : 1 - η_cut ≤ 1 := by linarith only [hη_cut_nn]
    dsimp only [α_est]
    exact (mul_le_mul_of_nonneg_right h1d h1η_nn).trans (by linarith only [h1e])
  have hβ_est_ge1 : 1 ≤ β_est := by dsimp only [β_est]; linarith only [hδ_pos]
  have hβ_est_pos : 0 < β_est := zero_lt_one.trans_le hβ_est_ge1
  have hr_est_upp : r_est ≤ 4 * δ + (4 / 3) * η_cut := by
    have hdenom_ge : 3 / 4 ≤ 1 - 2 * y0 / x0 := by
      have : 2 * y0 / x0 ≤ 1 / 4 := (div_le_iff₀ hx0_pos).mpr (by linarith only [hy0_le_x0])
      linarith only [this]
    have hnum_le : 1 - α_est / β_est ≤ 3 * δ + η_cut := by
      have h1 : 1 - α_est / β_est = (2 * δ + η_cut - δ * η_cut) / (1 + δ) := by
        dsimp only [α_est, β_est]; field_simp [hβ_est_pos.ne']; ring
      have h_rhs : 2 * δ + η_cut - δ * η_cut ≤ (3 * δ + η_cut) * (1 + δ) := by
        have hprod1 : 0 ≤ δ * η_cut := mul_nonneg hδ_pos.le hη_cut_nn
        have hprod2 : 0 ≤ δ * (3 * δ + η_cut) :=
          mul_nonneg hδ_pos.le (add_nonneg (mul_nonneg (by norm_num) hδ_pos.le) hη_cut_nn)
        have hid : (3 * δ + η_cut) * (1 + δ) = 3 * δ + η_cut + δ * (3 * δ + η_cut) := by ring
        linarith only [hprod1, hprod2, hid, hδ_pos]
      rw [h1, div_le_iff₀ hβ_est_pos]
      exact h_rhs
    calc
      r_est ≤ (3 * δ + η_cut) / (3 / 4) :=
        div_le_div₀ (by linarith only [hδ_pos, hη_cut_nn]) hnum_le (by norm_num) hdenom_ge
      _ = 4 * δ + (4 / 3) * η_cut := by ring
  have hr_est_le1 : r_est ≤ 1 := by
    have hδ_le_512 : δ ≤ 1 / 512 :=
      hδ_le_256.trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [h2m]))
    have h1 : 4 * δ + (4 / 3) * η_cut ≤ 1 := by
      linarith only [hδ_le_512, hη_cut_le_1_16]
    exact hr_est_upp.trans h1
  have hgeom := adaptiveRootDiff_ge_of_ideal_close hm1 hα_est_nn hα_est_le1 hβ_est_ge1
    hy0_nn h2y0_lt_x0 hx_upp hy_low h2yx (sub_nonneg.mpr hr_est_le1)
  have hWD_compl_ge : WD ≤ weightSum W Dᶜ := by
    have hsum_eq : weightSum W Dᶜ + WD = WV := by
      dsimp only [WD, WV]; rw [add_comm, weightSum_def, weightSum_def, weightSum_def]
      exact Finset.sum_add_sum_compl D (fun i : Fin N ↦ (W i : ℝ))
    linarith only [hWD_le_half, hsum_eq]
  rw [adaptiveRootDiff_ideal_eq_weightSum_pow_div_factorial hm1 W hWD_compl_ge,
    ← adaptiveEdgeEstimator_def] at hgeom
  have hcomb_ge : 1 - τ ≤ (1 - r_est) ^ m * (1 + q_diag) := by
    have hbern := one_sub_mul_le_pow_of_le_one hr_est_le1 m
    have hη_part : 1 - (m : ℝ) * ((4 / 3) * η_cut) ≥ 1 - (1 / 6) * q_diag := by
      have h_id : (m : ℝ) * ((4 / 3) * η_cut) = (4 / 3) * ((m : ℝ) * η_cut) := by ring
      linarith only [h_id, hm_eta_le]
    have hδ_part : (m : ℝ) * (4 * δ) ≤ τ / 64 := by linarith only [hδ_256]
    have hstep1 : 1 - τ / 64 - (1 / 6) * q_diag ≤ (1 - r_est) ^ m := by
      have hmul_le := mul_le_mul_of_nonneg_left hr_est_upp hm_pos.le
      have hdist : (m : ℝ) * (4 * δ + (4 / 3) * η_cut) =
          (m : ℝ) * (4 * δ) + (m : ℝ) * ((4 / 3) * η_cut) := by ring
      linarith only [hmul_le, hdist, hδ_part, hη_part, hbern]
    have hstep2 :
        (1 - τ / 64 - (1 / 6) * q_diag) * (1 + q_diag) ≤ (1 - r_est) ^ m * (1 + q_diag) :=
      mul_le_mul_of_nonneg_right hstep1 (by linarith only [hq_diag_nn])
    have hstep3 : 1 - τ ≤ (1 - τ / 64 - (1 / 6) * q_diag) * (1 + q_diag) := by
      have hq_quad : 0 ≤ (1 / 6) * q_diag * (1 - q_diag) :=
        mul_nonneg (mul_nonneg (by norm_num) hq_diag_nn) (sub_nonneg.mpr hq_diag_le1)
      have hτq : (τ / 64) * q_diag ≤ (1 / 128) * q_diag :=
        mul_le_mul_of_nonneg_right (by linarith only [hτ_le_half]) hq_diag_nn
      have hid : (1 - τ / 64 - (1 / 6) * q_diag) * (1 + q_diag) =
          1 - τ / 64 + (5 / 6) * q_diag - (τ / 64) * q_diag - (1 / 6) * q_diag ^ 2 := by ring
      have hid_quad : (1 / 6) * q_diag - (1 / 6) * q_diag ^ 2 =
          (1 / 6) * q_diag * (1 - q_diag) := by ring
      linarith only [hid, hid_quad, hq_quad, hτq, hτ_pos, hq_diag_nn]
    exact hstep3.trans hstep2
  have hexp_part := one_add_sum_sq_div_mul_nullExpectedEdges_le hm W hWD_pos
  change (1 + q_diag) * nullExpectedEdges p D ≤ WD ^ m / (m.factorial : ℝ) at hexp_part
  have h1 : (1 - τ) * nullExpectedEdges p D ≤
      ((1 - r_est) ^ m * (1 + q_diag)) * nullExpectedEdges p D :=
    mul_le_mul_of_nonneg_right hcomb_ge (nullExpectedEdges_nonneg p D)
  have h2 : ((1 - r_est) ^ m * (1 + q_diag)) * nullExpectedEdges p D =
      (1 - r_est) ^ m * ((1 + q_diag) * nullExpectedEdges p D) := by ring
  have h3 : (1 - r_est) ^ m * ((1 + q_diag) * nullExpectedEdges p D) ≤
      (1 - r_est) ^ m * (WD ^ m / (m.factorial : ℝ)) :=
    mul_le_mul_of_nonneg_left hexp_part (pow_nonneg (sub_nonneg.mpr hr_est_le1) m)
  exact (h1.trans (h2 ▸ h3)).trans hgeom

private lemma rank1_nullMeasure_largeMean_subset_bad_le {m N n j : ℕ} (hm : 2 ≤ m)
    (W : Fin N → unitInterval) (hwMin : 0 < wMin W) (hn : m ≤ n ∧ n < N) (h2nN : 2 * n ≤ N)
    (hlog_n_ge1 : 1 ≤ Real.log ((N : ℝ) / (n : ℝ)))
    {c_τ c_exp M_req cm : ℝ} (hc_τ : 0 < c_τ) (hc_τ_le : c_τ ≤ 1 / 2)
    (hc_exp_pos : 0 < c_exp) (hM_req_pos : 0 < M_req) (hcm_pos : 0 < cm)
    (hc_exp_le_256 : c_exp ≤ 1 / (256 * (m : ℝ)))
    (hc_exp_le_τ : c_exp * (256 * (m : ℝ)) ≤ c_τ)
    (hcm_eq : cm = (1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1))
    (hM_id : min (1 / (m : ℝ) ^ m) cm * c_exp ^ 2 * M_req = 32)
    (ht_small :
      (m : ℝ) ^ 4 * (2 : ℝ) ^ (m + 1) * (((n : ℝ) / (N : ℝ)) * (wMax W / wMin W)) ≤ 1 / 16)
    (hgrow : M_req * (wMax W / wMin W) ^ m ≤ ((N : ℝ) / (n : ℝ)) ^ (m - 1))
    {D : Finset (Fin N)} (hDj : D.card = j) (hmj : m ≤ j) (hjn : j ≤ n)
    {ε : ℝ} (hε : 0 < ε)
    (hLarge : (1 + ε / 3) * ((j : ℝ) * Real.log ((N : ℝ) / (j : ℝ))) <
      nullExpectedEdges (rankOneProb (m := m) W) D) :
    (nullMeasure (rankOneProb (m := m) W)).real
        {ω | adaptiveEdgeEstimator D ω <
          (1 - min c_τ (c_τ * Real.sqrt (Real.log ((N : ℝ) / (j : ℝ)) /
            ((j : ℝ) ^ (m - 1) * (wMax W) ^ m)))) *
          nullExpectedEdges (rankOneProb (m := m) W) D} ≤
      4 * Real.exp (-2 * (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ))) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hN0 : 0 < N := by omega
  have hn1 : 1 ≤ n := hm1.trans hn.1
  have hj1 : 1 ≤ j := hm1.trans hmj
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hjN : j < N := hjn.trans_lt hn.2
  have hDm : m ≤ D.card := hDj ▸ hmj
  have hDn : D.card ≤ n := hDj ▸ hjn
  have hwMax_pos : 0 < wMax W :=
    hwMin.trans_le ((wMin_le W ⟨0, hN0⟩).trans (le_wMax W ⟨0, hN0⟩))
  let p := rankOneProb (m := m) W
  let s : ℝ := Real.sqrt (Real.log ((N : ℝ) / (j : ℝ)) /
    ((j : ℝ) ^ (m - 1) * (wMax W) ^ m))
  let τ : ℝ := min c_τ (c_τ * s)
  let δ : ℝ := min (1 / (256 * (m : ℝ))) (τ / (256 * (m : ℝ)))
  have hlog_j_ge1 : 1 ≤ Real.log ((N : ℝ) / (j : ℝ)) :=
    hlog_n_ge1.trans (Real.log_le_log (div_pos hN_pos hn_pos)
      (div_le_div_of_nonneg_left hN_pos.le hj_pos (by exact_mod_cast hjn)))
  have hlog_j_pos : 0 < Real.log ((N : ℝ) / (j : ℝ)) := zero_lt_one.trans_le hlog_j_ge1
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hτ_pos : 0 < τ := lt_min hc_τ (mul_pos hc_τ hs_pos)
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hτ_pos (by positivity))
  have hδ_le_256 : δ ≤ 1 / (256 * (m : ℝ)) := min_le_left _ _
  have hδ_lt_quarter : δ < 1 / 4 :=
    hδ_le_256.trans_lt (div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith only [h2m]))
  have hδ_lt1 : δ < 1 := by linarith only [hδ_lt_quarter]
  have hlog_lt_j : Real.log ((N : ℝ) / (j : ℝ)) < (j : ℝ) ^ (m - 1) * (wMax W) ^ m := by
    have hμD_upp : nullExpectedEdges p D ≤ (j : ℝ) * ((j : ℝ) ^ (m - 1) * (wMax W) ^ m) := by
      have h1 : (D.card.choose m : ℝ) ≤ (D.card : ℝ) ^ m := by
        have hnat : D.card.choose m ≤ D.card ^ m := by
          have := Nat.descFactorial_le_pow D.card m
          rw [Nat.descFactorial_eq_factorial_mul_choose] at this
          nlinarith [Nat.factorial_pos m]
        exact_mod_cast hnat
      have hpow_split : (j : ℝ) ^ m = (j : ℝ) * (j : ℝ) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm1]
      calc
        nullExpectedEdges p D ≤ (D.card.choose m : ℝ) * (wMax W) ^ m :=
          nullExpectedEdges_rankOneProb_le_choose_mul_wMax_pow W D
        _ ≤ (D.card : ℝ) ^ m * (wMax W) ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (j : ℝ) ^ m * (wMax W) ^ m := by rw [hDj]
        _ = (j : ℝ) * ((j : ℝ) ^ (m - 1) * (wMax W) ^ m) := by rw [hpow_split]; ring
    have h1 : (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ)) <
        (j : ℝ) * ((j : ℝ) ^ (m - 1) * (wMax W) ^ m) := by
      have hprod_pos : 0 < (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ)) := mul_pos hj_pos hlog_j_pos
      have h3 : (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ)) <
          (1 + ε / 3) * ((j : ℝ) * Real.log ((N : ℝ) / (j : ℝ))) :=
        lt_mul_of_one_lt_left hprod_pos (by linarith only [hε])
      exact (h3.trans hLarge).trans_le hμD_upp
    exact lt_of_mul_lt_mul_left h1 hj_pos.le
  have hs_le1 : s ≤ 1 := by
    have harg_le1 : Real.log ((N : ℝ) / (j : ℝ)) / ((j : ℝ) ^ (m - 1) * (wMax W) ^ m) ≤ 1 :=
      (div_le_one (by positivity)).mpr hlog_lt_j.le
    calc
      s ≤ Real.sqrt 1 := Real.sqrt_le_sqrt harg_le1
      _ = 1 := Real.sqrt_one
  have hδ_ge_cexp_s : c_exp * s ≤ δ := by
    have h1 : c_τ * s ≤ τ := le_min (mul_le_of_le_one_right hc_τ.le hs_le1) le_rfl
    have h2 : c_exp * s ≤ 1 / (256 * (m : ℝ)) :=
      (mul_le_of_le_one_right hc_exp_pos.le hs_le1).trans hc_exp_le_256
    have h3 : c_exp * s ≤ τ / (256 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc
        c_exp * s * (256 * (m : ℝ)) = (c_exp * (256 * (m : ℝ))) * s := by ring
        _ ≤ c_τ * s := mul_le_mul_of_nonneg_right hc_exp_le_τ hs_pos.le
        _ ≤ τ := h1
    exact le_min h2 h3
  have hδ_256 : 256 * (m : ℝ) * δ ≤ τ := by
    have hmin : δ ≤ τ / (256 * (m : ℝ)) := min_le_right _ _
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * (m : ℝ))).mp hmin
    linarith only [hmul]
  have hsub :
      {ω : HypergraphSample m N |
        adaptiveEdgeEstimator D ω < (1 - τ) * nullExpectedEdges p D} ⊆
      ({ω | |subEdgeCount Finset.univ ω / nullExpectedEdges p Finset.univ - 1| > δ} ∪
       {ω | |oddCutEdgeCount D ω / nullExpectedOddCut p D - 1| > δ}) := by
    intro ω hbad
    rw [Set.mem_ofPred_eq] at hbad
    by_contra hgood
    simp only [Set.mem_union, Set.mem_ofPred_eq, gt_iff_lt, not_or, not_lt] at hgood
    have hge := adaptiveEdgeEstimator_ge_of_good_counts hm W hwMin hn h2nN hc_τ_le
      hτ_pos (min_le_left _ _) hδ_pos hδ_256 ht_small hDm hDn hgood.1 hgood.2
    linarith only [hbad, hge]
  have hkl_ge : δ ^ 2 / 4 ≤ min (klRate δ) (klRate (-δ)) := by
    refine le_min ?_ ?_
    · have h1 : δ ^ 2 / 4 ≤ δ ^ 2 / (2 * (1 + δ / 3)) :=
        div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by linarith only [hδ_lt1])
      exact h1.trans (bernstein_rate_le_klRate hδ_pos.le)
    · have h1 : δ ^ 2 / 4 ≤ δ ^ 2 / 2 :=
        div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by norm_num)
      exact h1.trans (sq_div_two_le_klRate_neg hδ_pos.le hδ_lt1)
  have hexp_core :
      2 * (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ)) ≤
        (δ ^ 2 / 4) *
          (min (1 / (m : ℝ) ^ m) cm * ((j : ℝ) * ((N : ℝ) ^ (m - 1) * (wMin W) ^ m))) := by
    have hNwMin_ge :
        M_req * ((n : ℝ) ^ (m - 1) * (wMax W) ^ m) ≤ (N : ℝ) ^ (m - 1) * (wMin W) ^ m := by
      have hw_div : (wMax W / wMin W) ^ m = (wMax W) ^ m / (wMin W) ^ m := div_pow _ _ m
      have hpow_div : ((N : ℝ) / (n : ℝ)) ^ (m - 1) = (N : ℝ) ^ (m - 1) / (n : ℝ) ^ (m - 1) :=
        div_pow _ _ (m - 1)
      have hgrow' :
          M_req * ((wMax W) ^ m / (wMin W) ^ m) ≤ (N : ℝ) ^ (m - 1) / (n : ℝ) ^ (m - 1) := by
        simpa only [hw_div, hpow_div] using hgrow
      have hn_m1_pos : 0 < (n : ℝ) ^ (m - 1) := pow_pos hn_pos (m - 1)
      have hwMin_m_pos : 0 < (wMin W) ^ m := pow_pos hwMin m
      have hmul := mul_le_mul_of_nonneg_right hgrow' (mul_pos hwMin_m_pos hn_m1_pos).le
      have hlhs :
          M_req * ((wMax W) ^ m / (wMin W) ^ m) * ((wMin W) ^ m * (n : ℝ) ^ (m - 1)) =
            M_req * ((n : ℝ) ^ (m - 1) * (wMax W) ^ m) := by
        field_simp [hwMin_m_pos.ne']
      have hrhs :
          (N : ℝ) ^ (m - 1) / (n : ℝ) ^ (m - 1) * ((wMin W) ^ m * (n : ℝ) ^ (m - 1)) =
            (N : ℝ) ^ (m - 1) * (wMin W) ^ m := by
        field_simp [hn_m1_pos.ne']
      linarith only [hmul, hlhs, hrhs]
    have hδ_sq_ge :
        c_exp ^ 2 * (Real.log ((N : ℝ) / (j : ℝ)) /
          ((j : ℝ) ^ (m - 1) * (wMax W) ^ m)) ≤ δ ^ 2 := by
      have h1 : c_exp * s ≤ δ := hδ_ge_cexp_s
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
      exact h2
    have hjn_pow : (j : ℝ) ^ (m - 1) ≤ (n : ℝ) ^ (m - 1) :=
      pow_le_pow_left₀ hj_pos.le (by exact_mod_cast hjn) (m - 1)
    have hratio_ge1 :
        1 ≤ (Real.log ((N : ℝ) / (j : ℝ)) / ((j : ℝ) ^ (m - 1) * (wMax W) ^ m)) *
          (((n : ℝ) ^ (m - 1) * (wMax W) ^ m) / Real.log ((N : ℝ) / (j : ℝ))) := by
      rw [div_mul_div_comm, one_le_div (by positivity)]
      calc
        ((j : ℝ) ^ (m - 1) * (wMax W) ^ m) * Real.log ((N : ℝ) / (j : ℝ))
          = Real.log ((N : ℝ) / (j : ℝ)) * ((j : ℝ) ^ (m - 1) * (wMax W) ^ m) := by ring
        _ ≤ Real.log ((N : ℝ) / (j : ℝ)) * ((n : ℝ) ^ (m - 1) * (wMax W) ^ m) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hjn_pow (by positivity)) hlog_j_pos.le
    have hcomb :
        (c_exp ^ 2 * M_req) * ((j : ℝ) * Real.log ((N : ℝ) / (j : ℝ))) ≤
          δ ^ 2 * ((j : ℝ) * ((N : ℝ) ^ (m - 1) * (wMin W) ^ m)) := by
      calc
        (c_exp ^ 2 * M_req) * ((j : ℝ) * Real.log ((N : ℝ) / (j : ℝ)))
          ≤ (c_exp ^ 2 * M_req) * ((j : ℝ) * Real.log ((N : ℝ) / (j : ℝ))) *
              ((Real.log ((N : ℝ) / (j : ℝ)) / ((j : ℝ) ^ (m - 1) * (wMax W) ^ m)) *
                (((n : ℝ) ^ (m - 1) * (wMax W) ^ m) / Real.log ((N : ℝ) / (j : ℝ)))) :=
            le_mul_of_one_le_right (by positivity) hratio_ge1
        _ = (c_exp ^ 2 * (Real.log ((N : ℝ) / (j : ℝ)) / ((j : ℝ) ^ (m - 1) * (wMax W) ^ m))) *
              ((j : ℝ) * (M_req * ((n : ℝ) ^ (m - 1) * (wMax W) ^ m))) := by
            field_simp [hlog_j_pos.ne', hj_pos.ne', hwMax_pos.ne']
        _ ≤ δ ^ 2 * ((j : ℝ) * ((N : ℝ) ^ (m - 1) * (wMin W) ^ m)) :=
            mul_le_mul hδ_sq_ge (mul_le_mul_of_nonneg_left hNwMin_ge hj_pos.le)
              (by positivity) (by positivity)
    have h32 : min (1 / (m : ℝ) ^ m) cm * (c_exp ^ 2 * M_req) = 32 := by
      rw [← mul_assoc]; exact hM_id
    have hprod_nn : 0 ≤ (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ)) :=
      mul_nonneg hj_pos.le hlog_j_pos.le
    calc
      2 * (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ))
        ≤ 8 * ((j : ℝ) * Real.log ((N : ℝ) / (j : ℝ))) := by linarith only [hprod_nn]
      _ = (1 / 4) * ((min (1 / (m : ℝ) ^ m) cm * (c_exp ^ 2 * M_req)) *
            ((j : ℝ) * Real.log ((N : ℝ) / (j : ℝ)))) := by rw [h32]; ring
      _ = (1 / 4) * (min (1 / (m : ℝ) ^ m) cm *
            ((c_exp ^ 2 * M_req) * ((j : ℝ) * Real.log ((N : ℝ) / (j : ℝ))))) := by ring
      _ ≤ (1 / 4) * (min (1 / (m : ℝ) ^ m) cm *
            (δ ^ 2 * ((j : ℝ) * ((N : ℝ) ^ (m - 1) * (wMin W) ^ m)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb (by positivity)) (by norm_num)
      _ = (δ ^ 2 / 4) *
            (min (1 / (m : ℝ) ^ m) cm * ((j : ℝ) * ((N : ℝ) ^ (m - 1) * (wMin W) ^ m))) := by ring
  have hμ_univ_ge :
      min (1 / (m : ℝ) ^ m) cm * ((j : ℝ) * ((N : ℝ) ^ (m - 1) * (wMin W) ^ m)) ≤
        nullExpectedEdges p Finset.univ := by
    have h1 := nullExpectedEdges_rankOneProb_univ_ge hm1 (by omega : m ≤ N) W
    have hpow : (N : ℝ) ^ m = (N : ℝ) * (N : ℝ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm1]
    calc
      min (1 / (m : ℝ) ^ m) cm * ((j : ℝ) * ((N : ℝ) ^ (m - 1) * (wMin W) ^ m))
        ≤ (1 / (m : ℝ) ^ m) * ((N : ℝ) * ((N : ℝ) ^ (m - 1) * (wMin W) ^ m)) :=
          mul_le_mul (min_le_left _ _)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hjN.le) (by positivity))
            (by positivity) (by positivity)
      _ = ((N : ℝ) / (m : ℝ)) ^ m * (wMin W) ^ m := by
          rw [div_pow, hpow]; ring
      _ ≤ nullExpectedEdges p Finset.univ := h1
  have hμ_cut_ge :
      min (1 / (m : ℝ) ^ m) cm * ((j : ℝ) * ((N : ℝ) ^ (m - 1) * (wMin W) ^ m)) ≤
        nullExpectedOddCut p D := by
    have h1 := nullExpectedOddCut_rankOneProb_ge hm W (by omega : m - 1 ≤ N - D.card)
    have hbase_ge :
        (1 / (2 * ((m - 1 : ℕ) : ℝ))) * (N : ℝ) ≤
          ((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub : ((N - D.card : ℕ) : ℝ) = (N : ℝ) - (D.card : ℝ) := by
        have hle : D.card ≤ N := hDj ▸ hjN.le
        exact Nat.cast_sub hle
      have h2n_r : 2 * (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2nN
      have hDn_r : (D.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hDn
      rw [one_div_mul_eq_div, hsub, div_le_div_iff₀ (mul_pos zero_lt_two hm1_pos) hm1_pos]
      have hnum : (N : ℝ) ≤ 2 * ((N : ℝ) - (D.card : ℝ)) := by linarith only [h2n_r, hDn_r]
      calc
        (N : ℝ) * ((m - 1 : ℕ) : ℝ) ≤ (2 * ((N : ℝ) - (D.card : ℝ))) * ((m - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hnum hm1_pos.le
        _ = ((N : ℝ) - (D.card : ℝ)) * (2 * ((m - 1 : ℕ) : ℝ)) := by ring
    have hpow := pow_le_pow_left₀ (by positivity) hbase_ge (m - 1)
    rw [mul_pow, ← hcm_eq] at hpow
    calc
      min (1 / (m : ℝ) ^ m) cm * ((j : ℝ) * ((N : ℝ) ^ (m - 1) * (wMin W) ^ m))
        ≤ cm * ((j : ℝ) * ((N : ℝ) ^ (m - 1) * (wMin W) ^ m)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (D.card : ℝ) * (cm * (N : ℝ) ^ (m - 1)) * (wMin W) ^ m := by rw [hDj]; ring
      _ ≤ (D.card : ℝ) * (((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) *
            (wMin W) ^ m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) (pow_nonneg hwMin.le m)
      _ ≤ nullExpectedOddCut p D := h1
  have hμ_univ_pos : 0 < nullExpectedEdges p Finset.univ :=
    lt_of_lt_of_le (by positivity) hμ_univ_ge
  have hμ_cut_pos : 0 < nullExpectedOddCut p D := lt_of_lt_of_le (by positivity) hμ_cut_ge
  have hprod_univ :
      2 * (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ)) ≤
        nullExpectedEdges p Finset.univ * min (klRate δ) (klRate (-δ)) := by
    have h1 :
        (δ ^ 2 / 4) *
            (min (1 / (m : ℝ) ^ m) cm * ((j : ℝ) * ((N : ℝ) ^ (m - 1) * (wMin W) ^ m))) ≤
          (δ ^ 2 / 4) * nullExpectedEdges p Finset.univ :=
      mul_le_mul_of_nonneg_left hμ_univ_ge (by positivity)
    have h2 :
        (δ ^ 2 / 4) * nullExpectedEdges p Finset.univ ≤
          min (klRate δ) (klRate (-δ)) * nullExpectedEdges p Finset.univ :=
      mul_le_mul_of_nonneg_right hkl_ge hμ_univ_pos.le
    have h3 := (hexp_core.trans h1).trans h2
    linarith only [h3, mul_comm (min (klRate δ) (klRate (-δ))) (nullExpectedEdges p Finset.univ)]
  have hprod_cut :
      2 * (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ)) ≤
        nullExpectedOddCut p D * min (klRate δ) (klRate (-δ)) := by
    have h1 :
        (δ ^ 2 / 4) *
            (min (1 / (m : ℝ) ^ m) cm * ((j : ℝ) * ((N : ℝ) ^ (m - 1) * (wMin W) ^ m))) ≤
          (δ ^ 2 / 4) * nullExpectedOddCut p D :=
      mul_le_mul_of_nonneg_left hμ_cut_ge (by positivity)
    have h2 :
        (δ ^ 2 / 4) * nullExpectedOddCut p D ≤
          min (klRate δ) (klRate (-δ)) * nullExpectedOddCut p D :=
      mul_le_mul_of_nonneg_right hkl_ge hμ_cut_pos.le
    have h3 := (hexp_core.trans h1).trans h2
    linarith only [h3, mul_comm (min (klRate δ) (klRate (-δ))) (nullExpectedOddCut p D)]
  have hch_univ :
      (nullMeasure p).real
          {ω | |subEdgeCount Finset.univ ω / nullExpectedEdges p Finset.univ - 1| > δ} ≤
        2 * Real.exp (-2 * (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ))) := by
    have hch := nullMeasure_real_abs_subEdgeCount_div_sub_one_gt_le p Finset.univ
      hμ_univ_pos hδ_pos hδ_lt1
    have h1 : Real.exp (-nullExpectedEdges p Finset.univ * klRate δ) ≤
        Real.exp (-2 * (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have h := mul_le_mul_of_nonneg_left (min_le_left (klRate δ) (klRate (-δ))) hμ_univ_pos.le
      linarith only [hprod_univ, h]
    have h2 : Real.exp (-nullExpectedEdges p Finset.univ * klRate (-δ)) ≤
        Real.exp (-2 * (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have h := mul_le_mul_of_nonneg_left (min_le_right (klRate δ) (klRate (-δ))) hμ_univ_pos.le
      linarith only [hprod_univ, h]
    linarith only [hch, h1, h2]
  have hch_cut :
      (nullMeasure p).real
          {ω | |oddCutEdgeCount D ω / nullExpectedOddCut p D - 1| > δ} ≤
        2 * Real.exp (-2 * (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ))) := by
    have hch := nullMeasure_real_abs_oddCutEdgeCount_div_sub_one_gt_le p D
      hμ_cut_pos hδ_pos hδ_lt1
    have h1 : Real.exp (-nullExpectedOddCut p D * klRate δ) ≤
        Real.exp (-2 * (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have h := mul_le_mul_of_nonneg_left (min_le_left (klRate δ) (klRate (-δ))) hμ_cut_pos.le
      linarith only [hprod_cut, h]
    have h2 : Real.exp (-nullExpectedOddCut p D * klRate (-δ)) ≤
        Real.exp (-2 * (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have h := mul_le_mul_of_nonneg_left (min_le_right (klRate δ) (klRate (-δ))) hμ_cut_pos.le
      linarith only [hprod_cut, h]
    linarith only [hch, h1, h2]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (by linarith only [hch_univ, hch_cut])

private lemma rank1_nullMeasure_activeLargeMean_bad_tendsto_zero {m : ℕ} (hm : 2 ≤ m)
    {N n : ℕ → ℕ} (W : ∀ k, Fin (N k) → unitInterval) {δm : ℝ}
    (hn : ∀ k, m ≤ n k ∧ n k < N k) (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hnoN : Filter.Tendsto (fun k ↦ (n k : ℝ) / (N k : ℝ)) Filter.atTop (nhds 0))
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm)
    {c_τ ε : ℝ} (hc_τ : 0 < c_τ) (hc_τ_le : c_τ ≤ 1 / 2) (hε : 0 < ε) :
    Filter.Tendsto
      (fun k ↦
        (nullMeasure (rankOneProb (m := m) (W k))).real
          {ω | ∃ j ∈ Finset.Icc m (n k),
            ∃ D ∈ (Finset.univ : Finset (Fin (N k))).powersetCard j,
              (1 + ε / 3) * ((j : ℝ) * Real.log ((N k : ℝ) / (j : ℝ))) <
                nullExpectedEdges (rankOneProb (m := m) (W k)) D ∧
              adaptiveEdgeEstimator D ω <
                (1 - min c_τ (c_τ * Real.sqrt (Real.log ((N k : ℝ) / (j : ℝ)) /
                  ((j : ℝ) ^ (m - 1) * (wMax (W k)) ^ m)))) *
                nullExpectedEdges (rankOneProb (m := m) (W k)) D})
      Filter.atTop (nhds 0) := by
  have hm1 : 1 ≤ m := by omega
  let p := fun k ↦ rankOneProb (m := m) (W k)
  let τ_kj : ℕ → ℕ → ℝ := fun k j ↦
    min c_τ (c_τ * Real.sqrt (Real.log ((N k : ℝ) / (j : ℝ)) /
      ((j : ℝ) ^ (m - 1) * (wMax (W k)) ^ m)))
  have hNoN_atTop : Filter.Tendsto (fun k ↦ (N k : ℝ) / (n k : ℝ)) Filter.atTop Filter.atTop := by
    have hpos : ∀ᶠ k in Filter.atTop, (n k : ℝ) / (N k : ℝ) ∈ Set.Ioi (0 : ℝ) :=
      Eventually.of_forall fun k ↦
        div_pos (Nat.cast_pos.mpr (hm1.trans (hn k).1))
          (Nat.cast_pos.mpr (by have := (hn k).2; omega))
    exact (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hnoN, hpos⟩)).congr
      fun k ↦ inv_div (n k : ℝ) (N k : ℝ)
  have hratio_tendsto := hRank1.tendsto_div_mul_wMax_div_wMin hm hn
  have hhh1 : ∀ᶠ k in Filter.atTop, 1 ≤ n k ∧ n k < N k :=
    Eventually.of_forall fun k ↦ ⟨hm1.trans (hn k).1, (hn k).2⟩
  have hbranch2 := hRank1.tendsto_wMax_div_wMin_pow_div_wMin_mul_rpow hhh1
  have hRank_unfold := hRank1
  rw [rankOneHeterogeneityCond_def] at hRank_unfold
  have hexp_le : (m : ℝ) - 1 - δm ≤ (m : ℝ) - 1 := by
    have h1 := hRank_unfold.1; split_ifs at h1
    · linarith
    · linarith [h1.1]
  have hgrowth_inv :
      Filter.Tendsto
        (fun k ↦ (wMax (W k) / wMin (W k)) ^ m / ((N k : ℝ) / (n k : ℝ)) ^ (m - 1))
        Filter.atTop (nhds 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun k ↦ div_nonneg
        (pow_nonneg (div_nonneg (wMax_nonneg _) (wMin_nonneg _)) m)
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (m - 1)))
      ?_ hbranch2
    filter_upwards [hRank1.eventually_wMin_pos] with k hwMin
    have hN0 : 0 < N k := by have := (hn k).2; omega
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hm1.trans (hn k).1)
    have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr hN0
    have hNn_ge1 : (1 : ℝ) ≤ (N k : ℝ) / (n k : ℝ) :=
      (one_le_div hn_pos).mpr (by exact_mod_cast (hn k).2.le)
    have hrpow_le :
        ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm) ≤ ((N k : ℝ) / (n k : ℝ)) ^ (m - 1) := by
      rw [← Real.rpow_natCast ((N k : ℝ) / (n k : ℝ)) (m - 1), Nat.cast_sub hm1, Nat.cast_one]
      exact Real.rpow_le_rpow_of_exponent_le hNn_ge1 hexp_le
    have hwMin_le1 : (wMin (W k)) ^ m ≤ 1 :=
      pow_le_one₀ hwMin.le ((wMin_le (W k) ⟨0, hN0⟩).trans (unitInterval.le_one _))
    have hden_le :
        (wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm) ≤
          ((N k : ℝ) / (n k : ℝ)) ^ (m - 1) := by
      calc
        (wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm)
          ≤ 1 * ((N k : ℝ) / (n k : ℝ)) ^ (m - 1) :=
            mul_le_mul hwMin_le1 hrpow_le (by positivity) zero_le_one
        _ = ((N k : ℝ) / (n k : ℝ)) ^ (m - 1) := one_mul _
    exact div_le_div_of_nonneg_left (pow_nonneg (div_nonneg (wMax_nonneg _) hwMin.le) m)
      (mul_pos (pow_pos hwMin m) (Real.rpow_pos_of_pos (div_pos hN_pos hn_pos) _)) hden_le
  let cm : ℝ := (1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1)
  have hcm_pos : 0 < cm := by
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [cm]; exact pow_pos (div_pos zero_lt_one (mul_pos zero_lt_two hm1_pos)) _
  let c_exp : ℝ := min (1 / (256 * (m : ℝ))) (c_τ / (256 * (m : ℝ)))
  have hc_exp_pos : 0 < c_exp := by dsimp only [c_exp]; positivity
  let M_req : ℝ := 32 / (min (1 / (m : ℝ) ^ m) cm * c_exp ^ 2)
  have hM_req_pos : 0 < M_req := by positivity
  let C_det : ℝ := (m : ℝ) ^ 4 * (2 : ℝ) ^ (m + 1)
  have hC_det_pos : 0 < C_det := by positivity
  have hc_exp_le_256 : c_exp ≤ 1 / (256 * (m : ℝ)) := min_le_left _ _
  have hc_exp_le_τ : c_exp * (256 * (m : ℝ)) ≤ c_τ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hM_id : min (1 / (m : ℝ) ^ m) cm * c_exp ^ 2 * M_req = 32 := by
    dsimp only [M_req]; field_simp [hc_exp_pos.ne', hcm_pos.ne']
  let q : ℕ → ℝ := fun k ↦ 4 * (Real.exp 1 * ((n k : ℝ) / (N k : ℝ)))
  have hq_tendsto : Filter.Tendsto q Filter.atTop (nhds 0) := by
    simpa [q] using (hnoN.const_mul (Real.exp 1)).const_mul 4
  have hq_sum_tendsto : Filter.Tendsto (fun k ↦ (q k) ^ m / (1 - q k)) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun k ↦ (q k) ^ m) Filter.atTop (nhds 0) := by
      simpa [zero_pow (by omega : m ≠ 0)] using hq_tendsto.pow m
    have hden : Filter.Tendsto (fun k ↦ 1 - q k) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hq_tendsto
    have hdiv := hpow.div hden one_ne_zero
    rwa [zero_div] at hdiv
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hq_sum_tendsto
  filter_upwards [hRank1.eventually_wMin_pos,
    hn_top.eventually (Filter.eventually_ge_atTop 1),
    (hnoN.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))),
    (Filter.tendsto_atTop.mp (Real.tendsto_log_atTop.comp hNoN_atTop) 1),
    (hratio_tendsto.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 16) / C_det))),
    (hgrowth_inv.eventually (gt_mem_nhds (inv_pos.mpr hM_req_pos))),
    hq_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    k hwMin hn1 hnoN_half hlog_ge1 hratio_small hgrowth_small hq_half
  have hN0 : 0 < N k := by have := (hn k).2; omega
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hn1
  have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr hN0
  have h2nN : 2 * n k ≤ N k := by
    have h1 := (div_lt_iff₀ hN_pos).mp hnoN_half
    exact_mod_cast (by linarith : 2 * (n k : ℝ) ≤ (N k : ℝ))
  have ht_small :
      (m : ℝ) ^ 4 * (2 : ℝ) ^ (m + 1) * (((n k : ℝ) / (N k : ℝ)) * (wMax (W k) / wMin (W k))) ≤
        1 / 16 := by
    have h1 := (lt_div_iff₀ hC_det_pos).mp hratio_small
    dsimp only [C_det] at h1; linarith
  have hgrow : M_req * (wMax (W k) / wMin (W k)) ^ m ≤ ((N k : ℝ) / (n k : ℝ)) ^ (m - 1) := by
    have h1 := (div_lt_iff₀ (pow_pos (div_pos hN_pos hn_pos) (m - 1))).mp hgrowth_small
    have h2 := (mul_lt_mul_of_pos_left h1 hM_req_pos).le
    rwa [mul_inv_cancel_left₀ hM_req_pos.ne'] at h2
  have hsub_union :
      {ω : HypergraphSample m (N k) | ∃ j ∈ Finset.Icc m (n k),
        ∃ D ∈ (Finset.univ : Finset (Fin (N k))).powersetCard j,
          (1 + ε / 3) * ((j : ℝ) * Real.log ((N k : ℝ) / (j : ℝ))) <
            nullExpectedEdges (p k) D ∧
          adaptiveEdgeEstimator D ω < (1 - τ_kj k j) * nullExpectedEdges (p k) D} ⊆
      ⋃ j ∈ Finset.Icc m (n k),
        ⋃ D ∈ (Finset.univ : Finset (Fin (N k))).powersetCard j,
          if (1 + ε / 3) * ((j : ℝ) * Real.log ((N k : ℝ) / (j : ℝ))) <
              nullExpectedEdges (p k) D then
            {ω | adaptiveEdgeEstimator D ω < (1 - τ_kj k j) * nullExpectedEdges (p k) D}
          else ∅ := by
    intro ω ⟨j, hj, D, hD, hLarge, hbad⟩
    refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj,
      Set.mem_iUnion.mpr ⟨D, Set.mem_iUnion.mpr ⟨hD, ?_⟩⟩⟩⟩
    simp only [hLarge, ↓reduceIte]; exact hbad
  calc
    (nullMeasure (p k)).real {ω | ∃ j ∈ Finset.Icc m (n k),
        ∃ D ∈ (Finset.univ : Finset (Fin (N k))).powersetCard j,
          (1 + ε / 3) * ((j : ℝ) * Real.log ((N k : ℝ) / (j : ℝ))) <
            nullExpectedEdges (p k) D ∧
          adaptiveEdgeEstimator D ω < (1 - τ_kj k j) * nullExpectedEdges (p k) D}
      ≤ (nullMeasure (p k)).real
          (⋃ j ∈ Finset.Icc m (n k),
            ⋃ D ∈ (Finset.univ : Finset (Fin (N k))).powersetCard j,
              if (1 + ε / 3) * ((j : ℝ) * Real.log ((N k : ℝ) / (j : ℝ))) <
                  nullExpectedEdges (p k) D then
                {ω | adaptiveEdgeEstimator D ω < (1 - τ_kj k j) * nullExpectedEdges (p k) D}
              else ∅) :=
        measureReal_mono hsub_union (measure_ne_top _ _)
    _ ≤ ∑ j ∈ Finset.Icc m (n k),
          ∑ D ∈ (Finset.univ : Finset (Fin (N k))).powersetCard j,
            (nullMeasure (p k)).real
              (if (1 + ε / 3) * ((j : ℝ) * Real.log ((N k : ℝ) / (j : ℝ))) <
                  nullExpectedEdges (p k) D then
                {ω | adaptiveEdgeEstimator D ω < (1 - τ_kj k j) * nullExpectedEdges (p k) D}
              else ∅) :=
        (measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ j ∈ Finset.Icc m (n k),
          ∑ _D ∈ (Finset.univ : Finset (Fin (N k))).powersetCard j,
            4 * Real.exp (-2 * (j : ℝ) * Real.log ((N k : ℝ) / (j : ℝ))) := by
        refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun D hD ↦ ?_
        split_ifs with hLarge
        · rcases Finset.mem_Icc.mp hj with ⟨hmj, hjn⟩
          have hDj : D.card = j := (Finset.mem_powersetCard.mp hD).2
          exact rank1_nullMeasure_largeMean_subset_bad_le hm (W k) hwMin (hn k) h2nN hlog_ge1
            hc_τ hc_τ_le hc_exp_pos hM_req_pos hcm_pos hc_exp_le_256 hc_exp_le_τ rfl hM_id
            ht_small hgrow hDj hmj hjn hε hLarge
        · simp only [MeasureTheory.measureReal_empty]; positivity
    _ ≤ ∑ j ∈ Finset.Icc m (n k), (q k) ^ j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rcases Finset.mem_Icc.mp hj with ⟨hmj, hjn⟩
        have hj1 : 1 ≤ j := hm1.trans hmj
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]
        have hchoose := choose_le_mul_exp_div_pow (N k) hj1
        have hexp_pow :
            Real.exp (-2 * (j : ℝ) * Real.log ((N k : ℝ) / (j : ℝ))) =
              (((j : ℝ) / (N k : ℝ)) ^ 2) ^ j := by
          have hsplit :
              -2 * (j : ℝ) * Real.log ((N k : ℝ) / (j : ℝ)) =
                (j : ℝ) * (-2 * Real.log ((N k : ℝ) / (j : ℝ))) := by ring
          rw [hsplit, Real.exp_nat_mul]
          congr 1
          have hneg2 :
              -2 * Real.log ((N k : ℝ) / (j : ℝ)) =
                ((2 : ℕ) : ℝ) * Real.log ((j : ℝ) / (N k : ℝ)) := by
            rw [← inv_div, Real.log_inv]; norm_num
          rw [hneg2, Real.exp_nat_mul, Real.exp_log (div_pos hj_pos hN_pos)]
        rw [hexp_pow]
        have hjn_div : (j : ℝ) / (N k : ℝ) ≤ (n k : ℝ) / (N k : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hjn) hN_pos.le
        have h4_le_q : 4 ≤ (4 : ℝ) ^ j := by
          simpa using (pow_le_pow_right₀ (by norm_num) hj1 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ j)
        calc
          ((N k).choose j : ℝ) * (4 * (((j : ℝ) / (N k : ℝ)) ^ 2) ^ j)
            ≤ ((N k : ℝ) * Real.exp 1 / (j : ℝ)) ^ j *
                ((4 : ℝ) ^ j * (((j : ℝ) / (N k : ℝ)) ^ 2) ^ j) :=
                mul_le_mul hchoose (mul_le_mul_of_nonneg_right h4_le_q (by positivity))
                  (by positivity) (by positivity)
          _ = (4 * (Real.exp 1 * ((j : ℝ) / (N k : ℝ)))) ^ j := by
                rw [← mul_pow, ← mul_pow]; congr 1
                field_simp [hj_pos.ne', hN_pos.ne']
          _ ≤ (q k) ^ j := by dsimp only [q]; gcongr
    _ ≤ (q k) ^ m / (1 - q k) :=
        geom_sum_Icc_le_of_lt_one (by dsimp only [q]; positivity) (by linarith)

/-- **Type I error of the adaptive scan test tends to $0$**: under `RankOneHeterogeneityCond`,
$n_k \to \infty$, and $n_k / N_k \to 0$,
$$\mathbb{P}_0\bigl(\widehat{T}_{n_k} \ge 1 + \epsilon / 3\bigr) \to 0.$$ -/
theorem rank1_nullMeasure_adaptiveScanStat_ge_tendsto_zero {m : ℕ} (hm : 2 ≤ m) {N n : ℕ → ℕ}
    (W : ∀ k, Fin (N k) → unitInterval) {δm : ℝ} (hn : ∀ k, m ≤ n k ∧ n k < N k)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hnoN : Filter.Tendsto (fun k ↦ (n k : ℝ) / (N k : ℝ)) Filter.atTop (nhds 0))
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun k ↦
        (nullMeasure (rankOneProb (m := m) (W k))).real
          {ω | adaptiveScanTest (n k) (1 + ε / 3) ω = 1})
      Filter.atTop (nhds 0) := by
  have hm1 : 1 ≤ m := by omega
  let p := fun k ↦ rankOneProb (m := m) (W k)
  let ε₀ : ℝ := ε / 3
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; linarith
  let α : ℝ := (1 + ε / 6) / (1 + ε / 3)
  have hα_pos : 0 < α := by positivity
  have hα_lt1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let β : ℝ := Real.sqrt α
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hα_pos
  have hβ_lt1 : β < 1 := by simpa using Real.sqrt_lt_sqrt hα_pos.le hα_lt1
  let c_τ : ℝ := (1 - β) / 2
  have hc_τ_pos : 0 < c_τ := by dsimp only [c_τ]; linarith
  have hNoN_atTop : Filter.Tendsto (fun k ↦ (N k : ℝ) / (n k : ℝ)) Filter.atTop Filter.atTop := by
    have hpos : ∀ᶠ k in Filter.atTop, (n k : ℝ) / (N k : ℝ) ∈ Set.Ioi (0 : ℝ) :=
      Eventually.of_forall fun k ↦
        div_pos (Nat.cast_pos.mpr (hm1.trans (hn k).1))
          (Nat.cast_pos.mpr (by have := (hn k).2; omega))
    exact (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hnoN, hpos⟩)).congr
      fun k ↦ inv_div (n k : ℝ) (N k : ℝ)
  have hcons0 := rank1_adaptiveEdgeEstimator_ge_eventually hm W hn hn_top hnoN hRank1
    (fun k ↦ nullMeasure (p k)) (fun k ↦ activeSubsetFamily m (N k) (n k) (p k))
    (fun k D hD ↦ (mem_activeSubsetFamily_iff.mp hD).1)
    (rank1_nullMeasure_subEdgeCount_univ_concentrates hm W hn hRank1)
    (rank1_nullMeasure_activeOddCut_concentrates hm W hn hn_top hnoN hRank1)
    c_τ hc_τ_pos
  have hlarge0 := rank1_nullMeasure_activeLargeMean_bad_tendsto_zero hm W hn hn_top hnoN
    hRank1 hc_τ_pos (by dsimp only [c_τ]; linarith) hε
  have hscan0_typeI :
      Filter.Tendsto
        (fun k ↦ (nullMeasure (p k)).real {ω | scanTest (p k) (n k) (1 + ε₀ / 2) ω = 1})
        Filter.atTop (nhds 0) := by
    let q₀ : ℕ → ℝ := fun k ↦ Real.exp 1 * ((n k : ℝ) / (N k : ℝ)) ^ (ε₀ / 2)
    have hq₀_tendsto : Filter.Tendsto q₀ Filter.atTop (nhds 0) := by
      have hrpow :
          Filter.Tendsto (fun k ↦ ((n k : ℝ) / (N k : ℝ)) ^ (ε₀ / 2)) Filter.atTop (nhds 0) := by
        simpa [Real.zero_rpow (by positivity : ε₀ / 2 ≠ 0)] using
          hnoN.rpow_const (Or.inr (by positivity : 0 ≤ ε₀ / 2))
      simpa [q₀] using hrpow.const_mul (Real.exp 1)
    have hq₀_sum : Filter.Tendsto (fun k ↦ (q₀ k) ^ m / (1 - q₀ k)) Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun k ↦ (q₀ k) ^ m) Filter.atTop (nhds 0) := by
        simpa [zero_pow (by omega : m ≠ 0)] using hq₀_tendsto.pow m
      have hden : Filter.Tendsto (fun k ↦ 1 - q₀ k) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub hq₀_tendsto
      have hdiv := hpow.div hden one_ne_zero
      rwa [zero_div] at hdiv
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hq₀_sum
    filter_upwards
      [hq₀_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hq₀_lt
    have hq₀_nn : 0 ≤ q₀ k := by dsimp only [q₀]; positivity
    exact (nullMeasure_real_scanTest_one_add_half_le_geom_sum (p k) hm1 (hn k).2 hε₀_pos).trans
      (geom_sum_Icc_le_of_lt_one hq₀_nn (by linarith))
  let q_small : ℕ → ℝ := fun k ↦ Real.exp 1 * ((n k : ℝ) / (N k : ℝ)) ^ (ε / 3)
  have hq_small_tendsto : Filter.Tendsto q_small Filter.atTop (nhds 0) := by
    have hrpow :
        Filter.Tendsto (fun k ↦ ((n k : ℝ) / (N k : ℝ)) ^ (ε / 3))
          Filter.atTop (nhds 0) := by
      simpa [Real.zero_rpow (by positivity : ε / 3 ≠ 0)] using
        hnoN.rpow_const (Or.inr (by positivity : 0 ≤ ε / 3))
    simpa [q_small] using hrpow.const_mul (Real.exp 1)
  have hq_small_sum :
      Filter.Tendsto (fun k ↦ (q_small k) ^ m / (1 - q_small k)) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun k ↦ (q_small k) ^ m) Filter.atTop (nhds 0) := by
      simpa [zero_pow (by omega : m ≠ 0)] using hq_small_tendsto.pow m
    have hden : Filter.Tendsto (fun k ↦ 1 - q_small k) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hq_small_tendsto
    have hdiv := hpow.div hden one_ne_zero
    rwa [zero_div] at hdiv
  have hsum0 :
      Filter.Tendsto (fun k ↦
        ((nullMeasure (p k)).real {ω | ∃ D ∈ activeSubsetFamily m (N k) (n k) (p k),
          adaptiveEdgeEstimator D ω < (1 - c_τ) * nullExpectedEdges (p k) D} +
        (nullMeasure (p k)).real
          {ω | ∃ j ∈ Finset.Icc m (n k),
            ∃ D ∈ (Finset.univ : Finset (Fin (N k))).powersetCard j,
              (1 + ε / 3) * ((j : ℝ) * Real.log ((N k : ℝ) / (j : ℝ))) <
                nullExpectedEdges (p k) D ∧
              adaptiveEdgeEstimator D ω <
                (1 - min c_τ (c_τ * Real.sqrt (Real.log ((N k : ℝ) / (j : ℝ)) /
                  ((j : ℝ) ^ (m - 1) * (wMax (W k)) ^ m)))) *
                nullExpectedEdges (p k) D}) +
        (nullMeasure (p k)).real {ω | scanTest (p k) (n k) (1 + ε₀ / 2) ω = 1} +
        (q_small k) ^ m / (1 - q_small k))
        Filter.atTop (nhds 0) := by
    have h1 := ((hcons0.add hlarge0).add hscan0_typeI).add hq_small_sum
    rwa [add_zero, add_zero, add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum0
  filter_upwards [(Filter.tendsto_atTop.mp (Real.tendsto_log_atTop.comp hNoN_atTop) 1),
    hq_small_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hRank1.eventually_wMin_pos] with
    k hlog_ge1 hq_sm_half hwMin
  have hN0 : 0 < N k := by have := (hn k).2; omega
  have hwMax_pos : 0 < wMax (W k) :=
    hwMin.trans_le ((wMin_le (W k) ⟨0, hN0⟩).trans (le_wMax (W k) ⟨0, hN0⟩))
  let ℋk := activeSubsetFamily m (N k) (n k) (p k)
  let B_const : Set (HypergraphSample m (N k)) :=
    {ω | ∃ D ∈ ℋk, adaptiveEdgeEstimator D ω < (1 - c_τ) * nullExpectedEdges (p k) D}
  let B_large : Set (HypergraphSample m (N k)) :=
    {ω | ∃ j ∈ Finset.Icc m (n k),
      ∃ D ∈ (Finset.univ : Finset (Fin (N k))).powersetCard j,
        (1 + ε / 3) * ((j : ℝ) * Real.log ((N k : ℝ) / (j : ℝ))) <
          nullExpectedEdges (p k) D ∧
        adaptiveEdgeEstimator D ω <
          (1 - min c_τ (c_τ * Real.sqrt (Real.log ((N k : ℝ) / (j : ℝ)) /
            ((j : ℝ) ^ (m - 1) * (wMax (W k)) ^ m)))) *
          nullExpectedEdges (p k) D}
  have hsub_total :
      {ω : HypergraphSample m (N k) | adaptiveScanTest (n k) (1 + ε / 3) ω = 1} ⊆
        ((B_const ∪ B_large) ∪ {ω | scanTest (p k) (n k) (1 + ε₀ / 2) ω = 1}) ∪
        (⋃ j ∈ Finset.Icc m (n k),
          ⋃ D ∈ (Finset.univ : Finset (Fin (N k))).powersetCard j,
            if D ∉ ℋk ∧ (D.card : ℝ) < (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) then
              {ω | 1 + ε / 3 ≤ adaptiveSubsetScanStat D ω}
            else ∅) := by
    intro ω hω
    rw [Set.mem_ofPred_eq, adaptiveScanTest_eq_one_iff] at hω
    rcases exists_card_le_and_adaptiveSubsetScanStat_eq_adaptiveScanStat (n k) ω with
      ⟨D, hDn, hEq⟩
    have hAD_ge : 1 + ε / 3 ≤ adaptiveSubsetScanStat D ω := hEq.symm ▸ hω
    have hDm : m ≤ D.card := by
      by_contra hlt; push Not at hlt
      have := adaptiveSubsetScanStat_eq_zero_of_card_lt hlt ω; linarith
    have hμD_pos : 0 < nullExpectedEdges (p k) D :=
      lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hDm)) (pow_pos hwMin m))
        (nullExpectedEdges_rankOneProb_ge_choose_mul_wMin_pow (W k) D)
    by_cases hDℋ : D ∈ ℋk
    · left
      let target : ℝ :=
        (1 + ε / 3) * ((D.card : ℝ) * Real.log ((N k : ℝ) / (D.card : ℝ)))
      by_cases hle_target : nullExpectedEdges (p k) D ≤ target
      · by_cases hbad : adaptiveEdgeEstimator D ω < (1 - c_τ) * nullExpectedEdges (p k) D
        · exact Or.inl (Or.inl ⟨D, hDℋ, hbad⟩)
        · right
          push Not at hbad
          have h1_le : 1 ≤ target / nullExpectedEdges (p k) D :=
            (one_le_div hμD_pos).mpr hle_target
          have hmin1 : min 1 (target / nullExpectedEdges (p k) D) = 1 := min_eq_left h1_le
          have hτ_sm :
              2 * c_τ ≤ (1 - Real.sqrt ((1 + ε / 6) / (1 + ε / 3))) *
                Real.sqrt (min 1 (target / nullExpectedEdges (p k) D)) := by
            rw [hmin1, Real.sqrt_one, mul_one]; dsimp only [c_τ, β, α]; linarith
          exact scanTest_eq_one_of_active_subset_and_estimator_ge hm (p k) hDm hDn (hn k).2
            hε hc_τ_pos (le_rfl) hτ_sm hμD_pos hbad hAD_ge
      · push Not at hle_target
        let τ_D : ℝ :=
          min c_τ (c_τ * Real.sqrt (Real.log ((N k : ℝ) / (D.card : ℝ)) /
            ((D.card : ℝ) ^ (m - 1) * (wMax (W k)) ^ m)))
        by_cases hbad : adaptiveEdgeEstimator D ω < (1 - τ_D) * nullExpectedEdges (p k) D
        · exact Or.inl (Or.inr ⟨D.card, Finset.mem_Icc.mpr ⟨hDm, hDn⟩, D,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ D, rfl⟩, hle_target, hbad⟩)
        · right
          push Not at hbad
          have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (hm1.trans hDm)
          have hDN : D.card < N k := hDn.trans_lt (hn k).2
          have hlog_pos : 0 < Real.log ((N k : ℝ) / (D.card : ℝ)) :=
            Real.log_pos ((one_lt_div hD_pos).mpr (by exact_mod_cast hDN))
          have hτ_pos : 0 < τ_D :=
            lt_min hc_τ_pos (mul_pos hc_τ_pos (Real.sqrt_pos.mpr (by positivity)))
          have hμD_upp :
              nullExpectedEdges (p k) D ≤
                (D.card : ℝ) * ((D.card : ℝ) ^ (m - 1) * (wMax (W k)) ^ m) := by
            have h1 : (D.card.choose m : ℝ) ≤ (D.card : ℝ) ^ m := by
              have hnat : D.card.choose m ≤ D.card ^ m := by
                have := Nat.descFactorial_le_pow D.card m
                rw [Nat.descFactorial_eq_factorial_mul_choose] at this
                nlinarith [Nat.factorial_pos m]
              exact_mod_cast hnat
            have hpow_split : (D.card : ℝ) ^ m = (D.card : ℝ) * (D.card : ℝ) ^ (m - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hm1]
            calc
              nullExpectedEdges (p k) D ≤ (D.card.choose m : ℝ) * (wMax (W k)) ^ m :=
                nullExpectedEdges_rankOneProb_le_choose_mul_wMax_pow (W k) D
              _ ≤ (D.card : ℝ) ^ m * (wMax (W k)) ^ m :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = (D.card : ℝ) * ((D.card : ℝ) ^ (m - 1) * (wMax (W k)) ^ m) := by
                rw [hpow_split]; ring
          have htarget_low :
              (D.card : ℝ) * Real.log ((N k : ℝ) / (D.card : ℝ)) ≤ target := by
            have hprod_pos : 0 < (D.card : ℝ) * Real.log ((N k : ℝ) / (D.card : ℝ)) :=
              mul_pos hD_pos hlog_pos
            dsimp only [target]; nlinarith [hε, hprod_pos]
          have hratio_ge :
              Real.log ((N k : ℝ) / (D.card : ℝ)) /
                ((D.card : ℝ) ^ (m - 1) * (wMax (W k)) ^ m) ≤
              target / nullExpectedEdges (p k) D := by
            rw [div_le_div_iff₀ (by positivity) hμD_pos]
            calc
              Real.log ((N k : ℝ) / (D.card : ℝ)) * nullExpectedEdges (p k) D
                ≤ Real.log ((N k : ℝ) / (D.card : ℝ)) *
                    ((D.card : ℝ) * ((D.card : ℝ) ^ (m - 1) * (wMax (W k)) ^ m)) :=
                  mul_le_mul_of_nonneg_left hμD_upp hlog_pos.le
              _ = ((D.card : ℝ) * Real.log ((N k : ℝ) / (D.card : ℝ))) *
                    ((D.card : ℝ) ^ (m - 1) * (wMax (W k)) ^ m) := by ring
              _ ≤ target * ((D.card : ℝ) ^ (m - 1) * (wMax (W k)) ^ m) :=
                  mul_le_mul_of_nonneg_right htarget_low (by positivity)
          have hlt1 : target / nullExpectedEdges (p k) D < 1 :=
            (div_lt_one hμD_pos).mpr hle_target
          have hmin_eq : min 1 (target / nullExpectedEdges (p k) D) =
              target / nullExpectedEdges (p k) D := min_eq_right hlt1.le
          have hτ_sm :
              2 * τ_D ≤ (1 - Real.sqrt ((1 + ε / 6) / (1 + ε / 3))) *
                Real.sqrt (min 1 (target / nullExpectedEdges (p k) D)) := by
            rw [hmin_eq]
            have h1 : τ_D ≤ c_τ * Real.sqrt (Real.log ((N k : ℝ) / (D.card : ℝ)) /
                ((D.card : ℝ) ^ (m - 1) * (wMax (W k)) ^ m)) := min_le_right _ _
            have h2 := Real.sqrt_le_sqrt hratio_ge
            have h3 : 2 * c_τ = 1 - Real.sqrt ((1 + ε / 6) / (1 + ε / 3)) := by
              dsimp only [c_τ, β, α]; ring
            calc
              2 * τ_D ≤ 2 * (c_τ * Real.sqrt (Real.log ((N k : ℝ) / (D.card : ℝ)) /
                  ((D.card : ℝ) ^ (m - 1) * (wMax (W k)) ^ m))) := by linarith
              _ = (2 * c_τ) * Real.sqrt (Real.log ((N k : ℝ) / (D.card : ℝ)) /
                  ((D.card : ℝ) ^ (m - 1) * (wMax (W k)) ^ m)) := by ring
              _ ≤ (1 - Real.sqrt ((1 + ε / 6) / (1 + ε / 3))) *
                    Real.sqrt (target / nullExpectedEdges (p k) D) := by
                  rw [h3]; exact mul_le_mul_of_nonneg_left h2 (by linarith [hc_τ_pos])
          exact scanTest_eq_one_of_active_subset_and_estimator_ge hm (p k) hDm hDn (hn k).2
            hε hτ_pos (min_le_left _ _) hτ_sm hμD_pos hbad hAD_ge
    · by_cases hD_small : (D.card : ℝ) < (n k : ℝ) ^ (1 / ((m : ℝ) + 1))
      · right
        refine Set.mem_iUnion.mpr ⟨D.card, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hDm, hDn⟩, ?_⟩⟩
        refine Set.mem_iUnion.mpr ⟨D, Set.mem_iUnion.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ D, rfl⟩, ?_⟩⟩
        have hcond_true : D ∉ ℋk ∧ (D.card : ℝ) < (n k : ℝ) ^ (1 / ((m : ℝ) + 1)) :=
          ⟨hDℋ, hD_small⟩
        simp only [hcond_true]; exact hAD_ge
      · left; right
        push Not at hD_small
        simp only [Set.mem_ofPred_eq, scanTest_eq_one_iff]
        have hfl_gt : nullExpectedEdges (p k) D < regFloorVal m (N k) D := by
          by_contra hle; push Not at hle
          exact hDℋ (mem_activeSubsetFamily_iff.mpr
            ⟨⟨hDm, hDn⟩, Or.inl ⟨hD_small, hle⟩⟩)
        rw [regFloorVal_def] at hfl_gt
        have hreg_gt : nullExpectedEdges (p k) D < regAdaptiveEdgeEstimator D ω :=
          hfl_gt.trans_le (regFloor_le_regAdaptiveEdgeEstimator D ω)
        have hTD_ge : 1 + ε / 3 ≤ subsetScanStat (p k) D ω :=
          hAD_ge.trans (adaptiveSubsetScanStat_le_subsetScanStat_of_le (p k) hDm
            (hDn.trans (hn k).2.le) ω hμD_pos hreg_gt.le)
        have h1 : 1 + ε₀ / 2 ≤ 1 + ε / 3 := by dsimp only [ε₀]; linarith
        exact (h1.trans hTD_ge).trans (le_scanStat (p k) hDn ω)
  have hsmall := rank1_nullMeasure_inactiveSmallSubsets_le hm1 (hn k).2 (p k) hε
    (by dsimp only [q_small] at hq_sm_half; linarith)
  exact (measureReal_mono hsub_total (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)) hsmall))

end AdaptiveNullTypeI

end Papers.arxiv_2104_04047
