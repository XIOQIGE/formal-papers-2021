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

public import Papers.arxiv_2104_04047.AdaptiveConsistencyBounds

/-!
# Active-Family Cut Lower Bounds and Inactive Subset Concentration for the Adaptive Scan Test

This module provides the subset-family partitioning and concentration bounds used in the Type I
error analysis of Theorem 3.1 (`main.tex:387–391`) of Mingao Yuan and Zuofeng Shang,
*Heterogeneous Dense Subhypergraph Detection* (`arXiv:2104.04047v1`):

- `Papers.arxiv_2104_04047.activeSubsetFamily`: the active subset family $\mathcal{H}_k$ of
  vertex subsets $D$ with $m \le |D| \le n_k$ whose expected edge count lies above the
  regularization threshold ($|D| \ge n_k^{1 / (m + 1)}$ with $\mathbb{E}_0[A_D] \ge b_D$, or
  $|D| < n_k^{1 / (m + 1)}$ with $\mathbb{E}_0[A_D] > b_D / e^2$).
- `Papers.arxiv_2104_04047.rank1_nullMeasure_activeOddCut_concentrates`: uniform relative
  concentration of the cross-cut edge count $A_{D, D^c}$ over $D \in \mathcal{H}_k$ under
  $\mathbb{P}_0$.
- `Papers.arxiv_2104_04047.rank1_nullMeasure_inactiveSmallSubsets_le`: geometric-series union
  bound over inactive subsets $D \notin \mathcal{H}_k$ with $m \le |D| < n_k^{1 / (m + 1)}$.

## Source correspondence

- `main.tex`:
  - Section 3 (Proof of Theorem 3.1, `main.tex:450–482`):
    `activeSubsetFamily`, `rank1_nullMeasure_activeOddCut_concentrates`,
    `rank1_nullMeasure_inactiveSmallSubsets_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ProbabilityTheory unitInterval ENNReal NNReal Topology

namespace Papers.arxiv_2104_04047

section AdaptiveNullCutBounds

/-- Geometric-series upper bound $\sum_{k=m}^n q^k \le q^m / (1 - q)$ for $0 \le q < 1$. -/
lemma geom_sum_Icc_le_of_lt_one {m n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑ k ∈ Finset.Icc m n, q ^ k) ≤ q ^ m / (1 - q) := by
  by_cases hmn : m ≤ n
  · have hbij :
        (∑ k ∈ Finset.Icc m n, q ^ k) =
          ∑ i ∈ Finset.range (n - m + 1), q ^ (m + i) := by
      refine Finset.sum_bij (fun k _ ↦ k - m) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hmk, _⟩
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        rcases Finset.mem_Icc.mp hk₁ with ⟨hmk₁, _⟩
        rcases Finset.mem_Icc.mp hk₂ with ⟨hmk₂, _⟩
        omega
      · intro i hi
        have hi_lt := Finset.mem_range.mp hi
        exact ⟨m + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel_left m i⟩
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hmk, _⟩
        rw [Nat.add_sub_of_le hmk]
    rw [hbij]
    simp_rw [pow_add, ← Finset.mul_sum]
    have h1q_pos : 0 < 1 - q := by linarith
    have hgeom :
        (∑ i ∈ Finset.range (n - m + 1), q ^ i) ≤ 1 / (1 - q) := by
      rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right
        (sub_le_self 1 (pow_nonneg hq0 (n - m + 1))) h1q_pos.le
    calc
      q ^ m * (∑ i ∈ Finset.range (n - m + 1), q ^ i)
        ≤ q ^ m * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hq0 m)
      _ = q ^ m / (1 - q) := mul_one_div (q ^ m) (1 - q)
  · rw [Finset.Icc_eq_empty hmn, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hq0 m) (by linarith)

/-- The regularization floor $(|D|^m / N^{m - 1}) (\log(N / |D|))^{2m}$ in
`regAdaptiveEdgeEstimator`. -/
@[nolint defsWithUnderscore]
noncomputable def regFloorVal (m N : ℕ) (D : Finset (Fin N)) : ℝ :=
  ((D.card : ℝ) ^ m / (N : ℝ) ^ (m - 1)) * (Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m)

theorem regFloorVal_def (m N : ℕ) (D : Finset (Fin N)) :
    regFloorVal m N D =
      ((D.card : ℝ) ^ m / (N : ℝ) ^ (m - 1)) * (Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m) := by
  dsimp only [regFloorVal]

lemma regFloorVal_pos {m N : ℕ} {D : Finset (Fin N)}
    (hD : 1 ≤ D.card) (hDN : D.card < N) :
    0 < regFloorVal m N D := by
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log ((N : ℝ) / (D.card : ℝ)) :=
    Real.log_pos ((one_lt_div hD_pos).mpr (by exact_mod_cast hDN))
  dsimp only [regFloorVal]
  positivity

/-- Tail bound for the adaptive subset scan statistic $\widehat{T}_D$ when
$\mathbb{E}_0[A_D] \le b_D / e^2$. -/
lemma nullMeasure_real_adaptiveSubsetScanStat_ge_le_exp_of_le_floor {m N : ℕ}
    (p : Hyperedge m N → unitInterval) {D : Finset (Fin N)} (hm : 1 ≤ m)
    (hDm : m ≤ D.card) (hDN : D.card < N) {ε : ℝ} (hε : 0 < ε)
    (hμ_le : nullExpectedEdges p D ≤ regFloorVal m N D / Real.exp 2) :
    (nullMeasure p).real {ω | 1 + ε / 3 ≤ adaptiveSubsetScanStat D ω} ≤
      Real.exp (-(1 + ε / 3) * (D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) := by
  have hD1 : 1 ≤ D.card := hm.trans hDm
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log ((N : ℝ) / (D.card : ℝ)) :=
    Real.log_pos ((one_lt_div hD_pos).mpr (by exact_mod_cast hDN))
  let b := regFloorVal m N D
  have hb_pos : 0 < b := regFloorVal_pos hD1 hDN
  let target : ℝ := (1 + ε / 3) * (D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))
  have htarget_pos : 0 < target := by positivity
  rcases existsUnique_nonneg_klRate_eq (div_nonneg htarget_pos.le hb_pos.le) with
    ⟨u₀, ⟨hu₀_nn, hu₀_eq⟩, _⟩
  have hu₀_pos : 0 < u₀ := by
    rcases hu₀_nn.eq_or_lt with rfl | hgt
    · rw [klRate_zero] at hu₀_eq; linarith [div_pos htarget_pos hb_pos]
    · exact hgt
  let t : ℝ := b * (1 + u₀)
  have ht_gt_b : b < t := by dsimp only [t]; nlinarith
  have hsub :
      {ω : HypergraphSample m N | 1 + ε / 3 ≤ adaptiveSubsetScanStat D ω} ⊆
        {ω : HypergraphSample m N | t ≤ subEdgeCount D ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, adaptiveSubsetScanStat_def] at hω ⊢
    have hden_pos : 0 < (D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ)) :=
      mul_pos hD_pos hlog_pos
    have h1 :
        target ≤ regAdaptiveEdgeEstimator D ω *
          klRate (max (subEdgeCount D ω / regAdaptiveEdgeEstimator D ω - 1) 0) := by
      have hmul := (le_div_iff₀ hden_pos).mp hω
      dsimp only [target]; linarith
    have h2 : target ≤ b * klRate (max (subEdgeCount D ω / b - 1) 0) :=
      h1.trans (antitoneOn_mul_klRate_posPart_div_sub_one (subEdgeCount_nonneg D ω) hb_pos
        (regFloor_le_regAdaptiveEdgeEstimator D ω))
    have h3 : klRate u₀ ≤ klRate (max (subEdgeCount D ω / b - 1) 0) := by
      rw [hu₀_eq, div_le_iff₀ hb_pos, mul_comm]; exact h2
    have h4 : u₀ ≤ max (subEdgeCount D ω / b - 1) 0 := by
      by_contra hlt; push Not at hlt
      linarith [strictMonoOn_klRate_Ici (le_max_right _ _) hu₀_nn hlt]
    have h5 : u₀ ≤ subEdgeCount D ω / b - 1 := by
      rcases le_max_iff.mp h4 with hle | hle
      · exact hle
      · linarith
    have hmul := (le_div_iff₀ hb_pos).mp (by linarith : 1 + u₀ ≤ subEdgeCount D ω / b)
    dsimp only [t]; linarith [show b * (1 + u₀) = (1 + u₀) * b by ring]
  let μ := nullExpectedEdges p D
  by_cases hμ0 : μ ≤ 0
  · have hμ_eq0 : μ = 0 := le_antisymm hμ0 (nullExpectedEdges_nonneg p D)
    have hzero_ae : ∀ᵐ ω ∂(nullMeasure p), subEdgeCount D ω = 0 := by
      dsimp only [μ] at hμ_eq0
      rw [nullExpectedEdges_def] at hμ_eq0
      have hp0 : ∀ e ∈ subHyperedges m D, (p e : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ unitInterval.nonneg (p e)).mp hμ_eq0
      have hae_all : ∀ᵐ ω ∂(nullMeasure p), ∀ e ∈ subHyperedges m D, ω e = 0 := by
        rw [ae_all_iff]; intro e
        by_cases he : e ∈ subHyperedges m D
        · have h01 : ∀ᵐ ω ∂(nullMeasure p), ω e ∈ ({0, 1} : Set ℕ) := by
            have hm : Measurable (fun n : ℕ ↦ n ∈ ({0, 1} : Set ℕ)) := Measurable.of_discrete
            rw [(hasLaw_eval_nullMeasure p e).ae_iff hm, ae_iff]
            exact bernoulliMeasure_apply_of_notMem_of_notMem (p e) MeasurableSet.of_discrete
              (by simp) (by simp)
          have hnot1 : ∀ᵐ ω ∂(nullMeasure p), ω e ≠ 1 := by
            rw [ae_iff]
            simp only [ne_eq, Classical.not_not]
            rw [← measureReal_eq_zero_iff (measure_ne_top _ _),
              nullMeasure_real_eval_eq_one, hp0 e he]
          filter_upwards [h01, hnot1] with ω hmem hne1 _
          rcases Set.mem_insert_iff.mp hmem with h0 | h1
          · exact h0
          · exact (hne1 (Set.mem_singleton_iff.mp h1)).elim
        · exact Eventually.of_forall fun _ h ↦ (he h).elim
      filter_upwards [hae_all] with ω hω
      rw [subEdgeCount_def]
      exact Finset.sum_eq_zero fun e he ↦ by simp [hω e he]
    have hprob0 : (nullMeasure p).real {ω | t ≤ subEdgeCount D ω} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null ?_ hzero_ae
      intro ω hω h0
      simp only [Set.mem_ofPred_eq] at hω h0
      linarith [hb_pos.trans ht_gt_b]
    exact (measureReal_mono hsub).trans (by rw [hprob0]; exact Real.exp_nonneg _)
  · push Not at hμ0
    let δ : ℝ := t / μ - 1
    have hexp2_pos : 0 < Real.exp 2 := Real.exp_pos 2
    have hbt_mu : (t / b) * Real.exp 2 ≤ t / μ := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hb_pos hμ0]
      have h1 : b * Real.exp 2 * μ ≤ b * Real.exp 2 * (b / Real.exp 2) :=
        mul_le_mul_of_nonneg_left hμ_le (by positivity)
      have hcancel : b * Real.exp 2 * (b / Real.exp 2) = b * b := by
        field_simp [hexp2_pos.ne']
      rw [hcancel] at h1
      nlinarith [ht_gt_b, hb_pos]
    have htμ_gt1 : 1 < t / μ := by
      have : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
      have : 1 < t / b := (one_lt_div hb_pos).mpr ht_gt_b
      nlinarith
    have hδ_pos : 0 < δ := sub_pos.mpr htμ_gt1
    have ht_eq : (1 + δ) * μ = t := by dsimp only [δ]; field_simp [hμ0.ne']; ring
    have hchernoff :
        (nullMeasure p).real {ω | t ≤ subEdgeCount D ω} ≤ Real.exp (-μ * klRate δ) := by
      have h1 := nullMeasure_real_subEdgeCount_ge_one_add_mul_le_exp_klRate p D hδ_pos.le
      rwa [ht_eq] at h1
    have hlog_ge : Real.log (t / b) + 1 ≤ Real.log (t / μ) - 1 := by
      have hlog1 := Real.log_le_log (by positivity) hbt_mu
      rw [Real.log_mul (by positivity) hexp2_pos.ne', Real.log_exp] at hlog1
      linarith
    have hμ_kl : target ≤ μ * klRate δ := by
      have h1 : μ * klRate δ = t * Real.log (t / μ) - t + μ := by
        dsimp only [δ]; rw [klRate_apply, sub_add_cancel]; field_simp [hμ0.ne']; ring
      have h2 : target = t * Real.log (t / b) - t + b := by
        have htb_eq : t / b = 1 + u₀ := by dsimp only [t]; field_simp [hb_pos.ne']
        calc
          target = b * (target / b) := by field_simp [hb_pos.ne']
          _ = b * klRate u₀ := by rw [hu₀_eq]
          _ = b * ((1 + u₀) * Real.log (1 + u₀) - u₀) := by rw [klRate_apply]; ring_nf
          _ = t * Real.log (t / b) - t + b := by
              rw [← htb_eq]; dsimp only [t]; field_simp [hb_pos.ne']; ring
      rw [h1, h2]
      have hmul := mul_le_mul_of_nonneg_left hlog_ge (hb_pos.trans ht_gt_b).le
      linarith [hb_pos, hμ0]
    refine (measureReal_mono hsub).trans (hchernoff.trans (Real.exp_le_exp.mpr ?_))
    dsimp only [target] at hμ_kl; linarith

/-- Lower bound for $\mathbb{E}_0[A_{D, D^c}]$ on the active subset family $\mathcal{H}_k$. -/
lemma rank1_nullExpectedOddCut_ge_on_active_family {m N n : ℕ} (hm : 2 ≤ m)
    (W : Fin N → unitInterval) {δm : ℝ} (hδm0 : 0 ≤ δm) (hδm1 : δm < 1)
    (hwMin : 0 < wMin W) (hN0 : 0 < N) (hn : m ≤ n ∧ n < N) (h2nN : 2 * n ≤ N)
    (hRank : 1 ≤ ((N : ℝ) / (n : ℝ)) ^ ((m : ℝ) - 1 - δm) * (wMin W) ^ m)
    {C : ℝ} (hC_pos : 0 < C)
    (hC_bound : (wMax W / wMin W) ^ m ≤ C * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1)))
    {D : Finset (Fin N)} (hDm : m ≤ D.card) (hDn : D.card ≤ n)
    (hactive :
      ((n : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤ (D.card : ℝ) ∧
        regFloorVal m N D ≤ nullExpectedEdges (rankOneProb (m := m) W) D) ∨
      ((D.card : ℝ) < (n : ℝ) ^ (1 / ((m : ℝ) + 1)) ∧
        regFloorVal m N D / Real.exp 2 < nullExpectedEdges (rankOneProb (m := m) W) D)) :
    min ((1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1) * Real.log ((N : ℝ) / (D.card : ℝ)))
        (min ((1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1) * (n : ℝ) ^ (((m : ℝ) - 1 - δm) / 2))
          ((1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1) *
            ((n : ℝ) ^ ((2 * (m : ℝ) - 1) * (((m : ℝ) - 1 - δm) / 2) -
              (m : ℝ) / ((m : ℝ) + 1)) / (Real.exp 2 * C)))) *
      ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) ≤
        nullExpectedOddCut (rankOneProb (m := m) W) D := by
  have hm1 : 1 ≤ m := by omega
  have hD1 : 1 ≤ D.card := hm1.trans hDm
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hm1.trans hn.1)
  have hDN : D.card < N := hDn.trans_lt hn.2
  have hlog_pos : 0 < Real.log ((N : ℝ) / (D.card : ℝ)) :=
    Real.log_pos ((one_lt_div hD_pos).mpr (by exact_mod_cast hDN))
  have hm_sub_pos : 0 < m - 1 := by omega
  let cm : ℝ := (1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1)
  have hcm_pos : 0 < cm := by dsimp only [cm]; positivity
  rcases hactive with ⟨_, hfloor⟩ | ⟨_, hgt_floor⟩
  · have h1 := nullExpectedOddCut_rankOneProb_ge_of_floor hm W hδm0 hδm1 hwMin
      (hm1.trans hn.1) h2nN hRank hDm hDn hfloor
    refine le_trans ?_ h1
    have hmin_le :
        min (cm * Real.log ((N : ℝ) / (D.card : ℝ)))
          (min (cm * (n : ℝ) ^ (((m : ℝ) - 1 - δm) / 2))
            (cm * ((n : ℝ) ^ ((2 * (m : ℝ) - 1) * (((m : ℝ) - 1 - δm) / 2) -
              (m : ℝ) / ((m : ℝ) + 1)) / (Real.exp 2 * C)))) ≤
          cm * Real.log ((N : ℝ) / (D.card : ℝ)) := min_le_left _ _
    calc
      _ ≤ (cm * Real.log ((N : ℝ) / (D.card : ℝ))) *
            ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) :=
          mul_le_mul_of_nonneg_right hmin_le (mul_nonneg hD_pos.le hlog_pos.le)
      _ = cm * (D.card : ℝ) * (Real.log ((N : ℝ) / (D.card : ℝ))) ^ 2 := by ring
  · have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbase_ge :
        (1 / (2 * ((m - 1 : ℕ) : ℝ))) * (N : ℝ) ≤
          ((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by
      have hsub : ((N - D.card : ℕ) : ℝ) = (N : ℝ) - (D.card : ℝ) := by
        exact_mod_cast Nat.cast_sub hDN.le
      have hDn_r : (D.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hDn
      have h2n_r : 2 * (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2nN
      rw [one_div_mul_eq_div, hsub, div_le_div_iff₀ (by positivity) hm1_pos]
      nlinarith
    have hcut_low :
        cm * (D.card : ℝ) * ((N : ℝ) ^ (m - 1) * (wMin W) ^ m) ≤
          nullExpectedOddCut (rankOneProb (m := m) W) D := by
      have h1 := nullExpectedOddCut_rankOneProb_ge hm W (by omega : m - 1 ≤ N - D.card)
      have hpow := pow_le_pow_left₀ (by positivity) hbase_ge (m - 1)
      rw [mul_pow] at hpow
      dsimp only [cm]
      calc
        (1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1) * (D.card : ℝ) *
            ((N : ℝ) ^ (m - 1) * (wMin W) ^ m)
          = (D.card : ℝ) * ((1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1) * (N : ℝ) ^ (m - 1)) *
              (wMin W) ^ m := by ring
        _ ≤ (D.card : ℝ) * (((N - D.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) *
              (wMin W) ^ m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hD_pos.le)
              (pow_nonneg hwMin.le m)
        _ ≤ nullExpectedOddCut (rankOneProb (m := m) W) D := h1
    let α₀ : ℝ := (m : ℝ) - 1 - δm
    have hα₀_pos : 0 < α₀ := by
      have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      dsimp only [α₀]; linarith
    have hNwMin : (n : ℝ) ^ α₀ ≤ (N : ℝ) ^ (m - 1) * (wMin W) ^ m := by
      have h1 : (n : ℝ) ^ α₀ ≤ (N : ℝ) ^ α₀ * (wMin W) ^ m := by
        rw [Real.div_rpow hN_pos.le hn_pos.le, div_mul_eq_mul_div,
          le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)] at hRank
        linarith
      have h2 : (N : ℝ) ^ α₀ ≤ (N : ℝ) ^ (m - 1) := by
        rw [← Real.rpow_natCast (N : ℝ) (m - 1)]
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN0) ?_
        rw [Nat.cast_sub hm1, Nat.cast_one]; dsimp only [α₀]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hwMin.le m))
    by_cases hlog_le : Real.log ((N : ℝ) / (D.card : ℝ)) ≤ (n : ℝ) ^ (α₀ / 2)
    · have hpow_split : (n : ℝ) ^ (α₀ / 2) * Real.log ((N : ℝ) / (D.card : ℝ)) ≤ (n : ℝ) ^ α₀ := by
        calc
          (n : ℝ) ^ (α₀ / 2) * Real.log ((N : ℝ) / (D.card : ℝ))
            ≤ (n : ℝ) ^ (α₀ / 2) * (n : ℝ) ^ (α₀ / 2) :=
              mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) ^ (α₀ / 2 + α₀ / 2) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ α₀ := by ring_nf
      have hmin_le :
          min (cm * Real.log ((N : ℝ) / (D.card : ℝ)))
            (min (cm * (n : ℝ) ^ (α₀ / 2))
              (cm * ((n : ℝ) ^ ((2 * (m : ℝ) - 1) * (α₀ / 2) -
                (m : ℝ) / ((m : ℝ) + 1)) / (Real.exp 2 * C)))) ≤
            cm * (n : ℝ) ^ (α₀ / 2) :=
        (min_le_right _ _).trans (min_le_left _ _)
      calc
        _ ≤ (cm * (n : ℝ) ^ (α₀ / 2)) * ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) :=
            mul_le_mul_of_nonneg_right hmin_le (mul_nonneg hD_pos.le hlog_pos.le)
        _ = cm * (D.card : ℝ) * ((n : ℝ) ^ (α₀ / 2) * Real.log ((N : ℝ) / (D.card : ℝ))) := by ring
        _ ≤ cm * (D.card : ℝ) * ((N : ℝ) ^ (m - 1) * (wMin W) ^ m) :=
            mul_le_mul_of_nonneg_left (hpow_split.trans hNwMin) (by positivity)
        _ ≤ nullExpectedOddCut (rankOneProb (m := m) W) D := hcut_low
    · push Not at hlog_le
      have hchoose_le : (D.card.choose m : ℝ) ≤ (D.card : ℝ) ^ m := by
        have h1 : D.card.choose m ≤ D.card ^ m := by
          have := Nat.descFactorial_le_pow D.card m
          rw [Nat.descFactorial_eq_factorial_mul_choose] at this
          nlinarith [Nat.factorial_pos m]
        exact_mod_cast h1
      have hμ_le_wMax :
          nullExpectedEdges (rankOneProb (m := m) W) D ≤ (D.card : ℝ) ^ m * (wMax W) ^ m :=
        (nullExpectedEdges_rankOneProb_le_choose_mul_wMax_pow W D).trans
          (mul_le_mul_of_nonneg_right hchoose_le (pow_nonneg (wMax_nonneg W) m))
      have hwMax_low :
          (Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m) / (Real.exp 2 * (N : ℝ) ^ (m - 1)) ≤
            (wMax W) ^ m := by
        have h1 := hgt_floor.le.trans hμ_le_wMax
        dsimp only [regFloorVal] at h1
        rw [div_le_iff₀ (by positivity)]
        have hmul := (div_le_iff₀ (Real.exp_pos 2)).mp h1
        have h2 :
            (D.card : ℝ) ^ m *
                ((Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m) / (N : ℝ) ^ (m - 1)) ≤
              (D.card : ℝ) ^ m * ((wMax W) ^ m * Real.exp 2) := by
          linarith [show (D.card : ℝ) ^ m / (N : ℝ) ^ (m - 1) *
              (Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m) =
            (D.card : ℝ) ^ m *
              ((Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m) / (N : ℝ) ^ (m - 1)) by ring]
        have h3 := le_of_mul_le_mul_left h2 (pow_pos hD_pos m)
        have h4 := (div_le_iff₀ (pow_pos hN_pos (m - 1))).mp h3
        linarith [show (wMax W) ^ m * Real.exp 2 * (N : ℝ) ^ (m - 1) =
          (wMax W) ^ m * (Real.exp 2 * (N : ℝ) ^ (m - 1)) by ring]
      have hwMin_low :
          (Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m) /
              (Real.exp 2 * (N : ℝ) ^ (m - 1) * C * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1))) ≤
            (wMin W) ^ m := by
        have hw_div : (wMax W / wMin W) ^ m = (wMax W) ^ m / (wMin W) ^ m := div_pow _ _ m
        rw [hw_div, div_le_iff₀ (pow_pos hwMin m)] at hC_bound
        have hC_bound' :
            (wMax W) ^ m ≤ (wMin W) ^ m * (C * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1))) :=
          hC_bound.trans_eq (by ring)
        rw [div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hwMax_low
          (by positivity : 0 ≤ Real.exp 2 * (N : ℝ) ^ (m - 1))
        rw [div_mul_cancel₀ _ (by positivity)] at hmul
        calc
          (Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m)
            ≤ (wMax W) ^ m * (Real.exp 2 * (N : ℝ) ^ (m - 1)) := hmul
          _ ≤ ((wMin W) ^ m * (C * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1)))) *
                (Real.exp 2 * (N : ℝ) ^ (m - 1)) :=
              mul_le_mul_of_nonneg_right hC_bound' (by positivity)
          _ = (wMin W) ^ m * (Real.exp 2 * (N : ℝ) ^ (m - 1) * C *
                (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1))) := by ring
      have hlog_2m1 :
          (n : ℝ) ^ ((2 * (m : ℝ) - 1) * (α₀ / 2)) ≤
            (Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m - 1) := by
        have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hcast_sub : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        rw [← Real.rpow_natCast (Real.log ((N : ℝ) / (D.card : ℝ))) (2 * m - 1),
          hcast_sub, mul_comm (2 * (m : ℝ) - 1), Real.rpow_mul hn_pos.le]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hlog_le.le
          (by linarith : 0 ≤ 2 * (m : ℝ) - 1)
      have hN_pow_pos : 0 < (N : ℝ) ^ (m - 1) := pow_pos hN_pos (m - 1)
      have hNwMin2 :
          (n : ℝ) ^ ((2 * (m : ℝ) - 1) * (α₀ / 2) - (m : ℝ) / ((m : ℝ) + 1)) /
              (Real.exp 2 * C) * Real.log ((N : ℝ) / (D.card : ℝ)) ≤
            (N : ℝ) ^ (m - 1) * (wMin W) ^ m := by
        have hmul := mul_le_mul_of_nonneg_left hwMin_low hN_pow_pos.le
        have hcancel :
            (N : ℝ) ^ (m - 1) *
                ((Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m) /
                  (Real.exp 2 * (N : ℝ) ^ (m - 1) * C * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1)))) =
              (Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m - 1) /
                (Real.exp 2 * C * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1))) *
                Real.log ((N : ℝ) / (D.card : ℝ)) := by
          have hpow_split :
              (Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m) =
                (Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m - 1) *
                  Real.log ((N : ℝ) / (D.card : ℝ)) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          have hN_ne : (N : ℝ) ^ (m - 1) ≠ 0 := hN_pow_pos.ne'
          rw [hpow_split]; field_simp [hN_ne]
        rw [hcancel] at hmul
        refine le_trans ?_ hmul
        refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
        rw [Real.rpow_sub hn_pos, div_div, mul_comm (Real.exp 2 * C)]
        exact div_le_div_of_nonneg_right hlog_2m1 (by positivity)
      have hmin_le :
          min (cm * Real.log ((N : ℝ) / (D.card : ℝ)))
            (min (cm * (n : ℝ) ^ (α₀ / 2))
              (cm * ((n : ℝ) ^ ((2 * (m : ℝ) - 1) * (α₀ / 2) -
                (m : ℝ) / ((m : ℝ) + 1)) / (Real.exp 2 * C)))) ≤
            cm * ((n : ℝ) ^ ((2 * (m : ℝ) - 1) * (α₀ / 2) -
              (m : ℝ) / ((m : ℝ) + 1)) / (Real.exp 2 * C)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      calc
        _ ≤ (cm * ((n : ℝ) ^ ((2 * (m : ℝ) - 1) * (α₀ / 2) -
              (m : ℝ) / ((m : ℝ) + 1)) / (Real.exp 2 * C))) *
              ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) :=
            mul_le_mul_of_nonneg_right hmin_le (mul_nonneg hD_pos.le hlog_pos.le)
        _ = cm * (D.card : ℝ) *
              ((n : ℝ) ^ ((2 * (m : ℝ) - 1) * (α₀ / 2) -
                (m : ℝ) / ((m : ℝ) + 1)) / (Real.exp 2 * C) *
                Real.log ((N : ℝ) / (D.card : ℝ))) := by ring
        _ ≤ cm * (D.card : ℝ) * ((N : ℝ) ^ (m - 1) * (wMin W) ^ m) :=
            mul_le_mul_of_nonneg_left hNwMin2 (by positivity)
        _ ≤ nullExpectedOddCut (rankOneProb (m := m) W) D := hcut_low

/-- Deterministic reduction showing that on the active subset family $\mathcal{H}_k$, if
$\widehat{p}_{D, m}(\omega) \ge (1 - \tau) \mathbb{E}_0[A_D]$ with $\tau$ small relative to
$\min(1, \mathrm{target} / \mathbb{E}_0[A_D])^{1/2}$ and $\widehat{T}_D(\omega) \ge
1 + \epsilon / 3$, then `scanTest (p k) (n k) (1 + ε / 6) ω = 1`. -/
lemma scanTest_eq_one_of_active_subset_and_estimator_ge {m N n : ℕ} (hm : 2 ≤ m)
    (p : Hyperedge m N → unitInterval) {D : Finset (Fin N)} (hDm : m ≤ D.card) (hDn : D.card ≤ n)
    (hnN : n < N) {ε τ : ℝ} (hε : 0 < ε) (hτ_pos : 0 < τ)
    (hτ_left : τ ≤ (1 - Real.sqrt ((1 + ε / 6) / (1 + ε / 3))) / 2)
    (hτ_small : 2 * τ ≤ (1 - Real.sqrt ((1 + ε / 6) / (1 + ε / 3))) *
      Real.sqrt (min 1 (((1 + ε / 3) * ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ)))) /
        nullExpectedEdges p D)))
    {ω : HypergraphSample m N} (hμD_pos : 0 < nullExpectedEdges p D)
    (hest : (1 - τ) * nullExpectedEdges p D ≤ adaptiveEdgeEstimator D ω)
    (hAD_ge : 1 + ε / 3 ≤ adaptiveSubsetScanStat D ω) :
    scanTest p n (1 + (ε / 3) / 2) ω = 1 := by
  have hm1 : 1 ≤ m := by omega
  have hD1 : 1 ≤ D.card := hm1.trans hDm
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD1
  have hDN : D.card < N := hDn.trans_lt hnN
  have hlog_D_pos : 0 < Real.log ((N : ℝ) / (D.card : ℝ)) :=
    Real.log_pos ((one_lt_div hD_pos).mpr (by exact_mod_cast hDN))
  let α : ℝ := (1 + ε / 6) / (1 + ε / 3)
  have hα_pos : 0 < α := by positivity
  have hα_lt1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let β : ℝ := Real.sqrt α
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hα_pos
  have hβ_lt1 : β < 1 := by simpa using Real.sqrt_lt_sqrt hα_pos.le hα_lt1
  have hβ_sq : β ^ 2 = α := Real.sq_sqrt hα_pos.le
  have hτ_le_half : τ ≤ 1 / 2 := by
    have : τ ≤ (1 - β) / 2 := hτ_left
    linarith
  let μD := nullExpectedEdges p D
  have hreg_ge : (1 - τ) * μD ≤ regAdaptiveEdgeEstimator D ω :=
    hest.trans (adaptiveEdgeEstimator_le_regAdaptiveEdgeEstimator D ω)
  have hden_pos : 0 < (D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ)) :=
    mul_pos hD_pos hlog_D_pos
  let target : ℝ := (1 + ε / 3) * ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ)))
  have htarget_pos : 0 < target := by dsimp only [target]; positivity
  have hpersp :
      target ≤ ((1 - τ) * μD) * klRate (max (subEdgeCount D ω / ((1 - τ) * μD) - 1) 0) := by
    rw [adaptiveSubsetScanStat_def, le_div_iff₀ hden_pos] at hAD_ge
    exact hAD_ge.trans (antitoneOn_mul_klRate_posPart_div_sub_one (subEdgeCount_nonneg D ω)
      (mul_pos (by linarith) hμD_pos) hreg_ge)
  rcases existsUnique_nonneg_klRate_eq (div_nonneg htarget_pos.le hμD_pos.le) with
    ⟨u, ⟨hu_nn, hu_eq⟩, _⟩
  have hkl_u_le : klRate u ≤ klRate (max (subEdgeCount D ω / ((1 - τ) * μD) - 1) 0) := by
    rw [hu_eq, div_le_iff₀ hμD_pos]
    have h1 :
        ((1 - τ) * μD) * klRate (max (subEdgeCount D ω / ((1 - τ) * μD) - 1) 0) ≤
          μD * klRate (max (subEdgeCount D ω / ((1 - τ) * μD) - 1) 0) :=
      mul_le_mul_of_nonneg_right (by nlinarith [hτ_pos, hμD_pos])
        (klRate_nonneg (le_max_right _ _))
    linarith
  have hu_le_max : u ≤ max (subEdgeCount D ω / ((1 - τ) * μD) - 1) 0 := by
    by_contra hlt; push Not at hlt
    linarith [strictMonoOn_klRate_Ici (le_max_right _ _) hu_nn hlt]
  have hu_le_div : u ≤ subEdgeCount D ω / ((1 - τ) * μD) - 1 := by
    rcases le_max_iff.mp hu_le_max with hle | hle
    · exact hle
    · have hu0 : u = 0 := le_antisymm hle hu_nn
      rw [hu0, klRate_zero] at hu_eq
      linarith [div_pos htarget_pos hμD_pos]
  have hA_ge : (1 - τ) * (1 + u) * μD ≤ subEdgeCount D ω := by
    have h1 : 1 + u ≤ subEdgeCount D ω / ((1 - τ) * μD) := by linarith
    have hmul := (le_div_iff₀ (mul_pos (by linarith) hμD_pos)).mp h1
    dsimp only [μD] at hmul ⊢
    linarith [show (1 - τ) * (1 + u) * nullExpectedEdges p D =
      (1 + u) * ((1 - τ) * nullExpectedEdges p D) by ring]
  have hβu_le : 1 + β * u ≤ (1 - τ) * (1 + u) := by
    by_cases hu1 : 1 ≤ u
    · have h1 : 2 * τ ≤ 1 - β := by linarith [hτ_left]
      have h2 : τ * (1 + u) ≤ (2 * τ) * u := by nlinarith [hu1, hτ_pos]
      have h3 : (2 * τ) * u ≤ (1 - β) * u :=
        mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hu1)
      have h4 : (1 - τ) * (1 + u) = 1 + u - τ * (1 + u) := by ring
      have h5 : (1 - β) * u = u - β * u := by ring
      linarith [h2, h3, h4, h5]
    · push Not at hu1
      have hu_sq_le1 : u ^ 2 ≤ 1 := by nlinarith
      have htarget_div_le : target / μD ≤ u ^ 2 := hu_eq ▸ klRate_le_sq hu_nn
      have hmin_le_sq : min 1 (target / μD) ≤ u ^ 2 := min_le_of_right_le htarget_div_le
      have hs_le_u : Real.sqrt (min 1 (target / μD)) ≤ u := by
        simpa [Real.sqrt_sq hu_nn] using Real.sqrt_le_sqrt hmin_le_sq
      have h2τ_le : 2 * τ ≤ (1 - β) * u :=
        hτ_small.trans (mul_le_mul_of_nonneg_left hs_le_u (by linarith))
      have hprod : τ * u ≤ τ * 1 := mul_le_mul_of_nonneg_left hu1.le hτ_pos.le
      have h4 : (1 - τ) * (1 + u) = 1 + u - τ - τ * u := by ring
      linarith [h2τ_le, hprod, h4]
  have hTD_ge : 1 + (ε / 3) / 2 ≤ subsetScanStat p D ω := by
    rw [subsetScanStat_eq_nullExpectedEdges_mul_klRate_div p hDm ω, le_div_iff₀ hden_pos]
    have hdiv_ge : β * u ≤ subEdgeCount D ω / μD - 1 := by
      have h1 : (1 + β * u) * μD ≤ subEdgeCount D ω :=
        (mul_le_mul_of_nonneg_right hβu_le hμD_pos.le).trans hA_ge
      have h2 : 1 + β * u ≤ subEdgeCount D ω / μD := (le_div_iff₀ hμD_pos).mpr h1
      linarith
    have hkl_ge : α * klRate u ≤ klRate (max (subEdgeCount D ω / μD - 1) 0) := by
      rw [← hβ_sq]
      exact (sq_mul_klRate_le_klRate_mul hβ_pos.le hβ_lt1.le hu_nn).trans
        (monotoneOn_klRate_Ici (mul_nonneg hβ_pos.le hu_nn) (le_max_right _ _)
          (le_max_of_le_left hdiv_ge))
    have hmul : α * target ≤ μD * klRate (max (subEdgeCount D ω / μD - 1) 0) := by
      have h1 : α * target = μD * (α * klRate u) := by
        rw [hu_eq]
        calc
          α * target = α * (nullExpectedEdges p D * (target / nullExpectedEdges p D)) := by
              rw [mul_div_cancel₀ target hμD_pos.ne']
          _ = μD * (α * (target / nullExpectedEdges p D)) := by dsimp only [μD]; ring
      exact h1.trans_le (mul_le_mul_of_nonneg_left hkl_ge hμD_pos.le)
    have hα_target :
        (1 + (ε / 3) / 2) * ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) = α * target := by
      dsimp only [α, target]
      have hne : (1 + ε / 3 : ℝ) ≠ 0 := by linarith
      calc
        (1 + (ε / 3) / 2) * ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ)))
          = (1 + ε / 6) * ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) := by ring
        _ = ((1 + ε / 6) / (1 + ε / 3) * (1 + ε / 3)) *
              ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ))) := by
            rw [div_mul_cancel₀ _ hne]
        _ = ((1 + ε / 6) / (1 + ε / 3)) *
              ((1 + ε / 3) * ((D.card : ℝ) * Real.log ((N : ℝ) / (D.card : ℝ)))) := by ring
    linarith
  exact (scanTest_eq_one_iff p n (1 + (ε / 3) / 2) ω).mpr (hTD_ge.trans (le_scanStat p hDn ω))

/-- Active subset family $\mathcal{H}_k$ for Type I control. -/
@[nolint defsWithUnderscore]
noncomputable def activeSubsetFamily (m N n : ℕ) (p : Hyperedge m N → unitInterval) :
    Finset (Finset (Fin N)) :=
  ((Finset.univ : Finset (Fin N)).powerset).filter fun D ↦
    (m ≤ D.card ∧ D.card ≤ n) ∧
      (((n : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤ (D.card : ℝ) ∧
          regFloorVal m N D ≤ nullExpectedEdges p D) ∨
        ((D.card : ℝ) < (n : ℝ) ^ (1 / ((m : ℝ) + 1)) ∧
          regFloorVal m N D / Real.exp 2 < nullExpectedEdges p D))

theorem mem_activeSubsetFamily_iff {m N n : ℕ} {p : Hyperedge m N → unitInterval}
    {D : Finset (Fin N)} :
    D ∈ activeSubsetFamily m N n p ↔
      (m ≤ D.card ∧ D.card ≤ n) ∧
        (((n : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤ (D.card : ℝ) ∧
            regFloorVal m N D ≤ nullExpectedEdges p D) ∨
          ((D.card : ℝ) < (n : ℝ) ^ (1 / ((m : ℝ) + 1)) ∧
            regFloorVal m N D / Real.exp 2 < nullExpectedEdges p D)) := by
  simp [activeSubsetFamily]

/-- Uniform cross-cut concentration on `activeSubsetFamily` under `nullMeasure`. -/
lemma rank1_nullMeasure_activeOddCut_concentrates {m : ℕ} (hm : 2 ≤ m) {N n : ℕ → ℕ}
    (W : ∀ k, Fin (N k) → unitInterval) {δm : ℝ} (hn : ∀ k, m ≤ n k ∧ n k < N k)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hnoN : Filter.Tendsto (fun k ↦ (n k : ℝ) / (N k : ℝ)) Filter.atTop (nhds 0))
    (hRank1 : RankOneHeterogeneityCond (m := m) W n δm) :
    ∀ δ > 0, Filter.Tendsto (fun k ↦
      (nullMeasure (rankOneProb (m := m) (W k))).real
        {ω | ∃ D ∈ activeSubsetFamily m (N k) (n k) (rankOneProb (m := m) (W k)),
          |oddCutEdgeCount D ω /
            nullExpectedOddCut (rankOneProb (m := m) (W k)) D - 1| > δ})
      Filter.atTop (nhds 0) := by
  intro δ hδ
  have hm1 : 1 ≤ m := by omega
  let p := fun k ↦ rankOneProb (m := m) (W k)
  let δ' : ℝ := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hkl_pos : 0 < min (klRate δ') (klRate (-δ')) :=
    lt_min (klRate_pos hδ'0)
      (lt_of_lt_of_le (by positivity) (sq_div_two_le_klRate_neg hδ'0.le hδ'1))
  have hRank_unfold := hRank1
  rw [rankOneHeterogeneityCond_def] at hRank_unfold
  have hδm_bounds : 0 ≤ δm ∧ δm < 1 := by
    have h1 := hRank_unfold.1; split_ifs at h1
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨h1.1.le, h1.2⟩
  let α₀ : ℝ := (m : ℝ) - 1 - δm
  have hα₀_ge1 : 1 ≤ α₀ := by
    dsimp only [α₀]
    have h1 := hRank_unfold.1; split_ifs at h1
    · have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    · have : (3 : ℝ) ≤ (m : ℝ) := by
        have hm2 : m ≠ 2 := by
          intro h2
          have hev : Even m := h2 ▸ by decide
          exact ‹¬Even m› hev
        exact_mod_cast (by omega : 3 ≤ m)
      linarith [h1.2]
  have hhh1 : ∀ᶠ k in Filter.atTop, 1 ≤ n k ∧ n k < N k :=
    Eventually.of_forall fun k ↦ ⟨hm1.trans (hn k).1, (hn k).2⟩
  have hbranch1 := hRank1.tendsto_wMax_div_wMin_pow_div_rpow hhh1
  have hbranch2 := hRank1.tendsto_wMax_div_wMin_pow_div_wMin_mul_rpow hhh1
  have hNoN_atTop : Filter.Tendsto (fun k ↦ (N k : ℝ) / (n k : ℝ)) Filter.atTop Filter.atTop := by
    have hpos : ∀ᶠ k in Filter.atTop, (n k : ℝ) / (N k : ℝ) ∈ Set.Ioi (0 : ℝ) :=
      Eventually.of_forall fun k ↦
        div_pos (Nat.cast_pos.mpr (hm1.trans (hn k).1))
          (Nat.cast_pos.mpr (by have := (hn k).2; omega))
    exact (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hnoN, hpos⟩)).congr
      fun k ↦ inv_div (n k : ℝ) (N k : ℝ)
  have hm_sub_pos : 0 < m - 1 := by omega
  let cm : ℝ := (1 / (2 * ((m - 1 : ℕ) : ℝ))) ^ (m - 1)
  have hcm_pos : 0 < cm := by dsimp only [cm]; positivity
  let M_req : ℝ := 2 / (min (klRate δ') (klRate (-δ')) * cm)
  have hM_req_pos : 0 < M_req := by positivity
  have hlog_ev := Filter.tendsto_atTop.mp (Real.tendsto_log_atTop.comp hNoN_atTop) M_req
  have hn_half_ev := Filter.tendsto_atTop.mp
    ((tendsto_rpow_atTop (by linarith : 0 < α₀ / 2)).comp
      (tendsto_natCast_atTop_atTop.comp hn_top)) M_req
  have hexp_n_pos : 0 < (2 * (m : ℝ) - 1) * (α₀ / 2) - (m : ℝ) / ((m : ℝ) + 1) := by
    have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 : (3 / 2 : ℝ) ≤ (2 * (m : ℝ) - 1) * (α₀ / 2) := by nlinarith
    have h2 : (m : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hn_third_ev := Filter.tendsto_atTop.mp
    ((tendsto_rpow_atTop hexp_n_pos).comp
      (tendsto_natCast_atTop_atTop.comp hn_top)) (Real.exp 2 * M_req)
  let q : ℕ → ℝ := fun k ↦ 2 * (Real.exp 1 * ((n k : ℝ) / (N k : ℝ)))
  have hq_tendsto : Filter.Tendsto q Filter.atTop (nhds 0) := by
    simpa [q] using (hnoN.const_mul (Real.exp 1)).const_mul 2
  have hq_sum_tendsto : Filter.Tendsto (fun k ↦ (q k) ^ m / (1 - q k)) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun k ↦ (q k) ^ m) Filter.atTop (nhds 0) := by
      simpa [zero_pow (by omega : m ≠ 0)] using hq_tendsto.pow m
    have hden : Filter.Tendsto (fun k ↦ 1 - q k) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hq_tendsto
    have hdiv := hpow.div hden one_ne_zero
    rwa [zero_div] at hdiv
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hq_sum_tendsto
  filter_upwards [hRank1.eventually_wMin_pos,
    (hnoN.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))),
    hbranch1.eventually (gt_mem_nhds zero_lt_one),
    hbranch2.eventually (gt_mem_nhds zero_lt_one),
    hlog_ev, hn_half_ev, hn_third_ev,
    hq_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    k hwMin h2nN_r hb1 hb2 hlogM hnhalf hnthrid hq_half
  have hN0 : 0 < N k := by have := (hn k).2; omega
  have hn1 : 1 ≤ n k := hm1.trans (hn k).1
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hn1
  have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr hN0
  have h2nN : 2 * n k ≤ N k := by
    have h1 := (div_lt_iff₀ hN_pos).mp h2nN_r
    exact_mod_cast (by linarith : 2 * (n k : ℝ) ≤ (N k : ℝ))
  have hRank_ge1 : 1 ≤ ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm) * (wMin (W k)) ^ m := by
    have hden_pos :
        0 < (wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm) :=
      mul_pos (pow_pos hwMin m) (Real.rpow_pos_of_pos (div_pos hN_pos hn_pos) _)
    have hnum_ge1 : 1 ≤ (wMax (W k) / wMin (W k)) ^ m :=
      one_le_pow₀ ((one_le_div hwMin).mpr
        ((wMin_le (W k) ⟨0, hN0⟩).trans (le_wMax (W k) ⟨0, hN0⟩)))
    have hlt := (div_lt_one hden_pos).mp hb2
    linarith
  have hC_bound : (wMax (W k) / wMin (W k)) ^ m ≤ 1 * (n k : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1)) := by
    have hlt := (div_lt_one (Real.rpow_pos_of_pos hn_pos _)).mp hb1
    linarith
  let ℋk := activeSubsetFamily m (N k) (n k) (p k)
  have hsub_union :
      {ω : HypergraphSample m (N k) | ∃ D ∈ ℋk,
        |oddCutEdgeCount D ω / nullExpectedOddCut (p k) D - 1| > δ} ⊆
      ⋃ j ∈ Finset.Icc m (n k),
        ⋃ D ∈ (Finset.univ : Finset (Fin (N k))).powersetCard j,
          if D ∈ ℋk then
            {ω | |oddCutEdgeCount D ω / nullExpectedOddCut (p k) D - 1| > δ'}
          else ∅ := by
    intro ω ⟨D, hDℋ, hgt⟩
    rcases (Finset.mem_filter.mp hDℋ).2.1 with ⟨hDm, hDn⟩
    refine Set.mem_iUnion.mpr ⟨D.card, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hDm, hDn⟩, ?_⟩⟩
    refine Set.mem_iUnion.mpr ⟨D, Set.mem_iUnion.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ D, rfl⟩, ?_⟩⟩
    simp only [hDℋ, ↓reduceIte]; exact (min_le_left δ (1 / 2)).trans_lt hgt
  calc
    (nullMeasure (p k)).real {ω | ∃ D ∈ ℋk,
        |oddCutEdgeCount D ω / nullExpectedOddCut (p k) D - 1| > δ}
      ≤ (nullMeasure (p k)).real
          (⋃ j ∈ Finset.Icc m (n k),
            ⋃ D ∈ (Finset.univ : Finset (Fin (N k))).powersetCard j,
              if D ∈ ℋk then
                {ω | |oddCutEdgeCount D ω / nullExpectedOddCut (p k) D - 1| > δ'}
              else ∅) := measureReal_mono hsub_union (measure_ne_top _ _)
    _ ≤ ∑ j ∈ Finset.Icc m (n k),
          ∑ D ∈ (Finset.univ : Finset (Fin (N k))).powersetCard j,
            (nullMeasure (p k)).real
              (if D ∈ ℋk then
                {ω | |oddCutEdgeCount D ω / nullExpectedOddCut (p k) D - 1| > δ'}
              else ∅) :=
        (measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ j ∈ Finset.Icc m (n k),
          ∑ _D ∈ (Finset.univ : Finset (Fin (N k))).powersetCard j,
            2 * Real.exp (-2 * (j : ℝ) * Real.log ((N k : ℝ) / (j : ℝ))) := by
        refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun D hD ↦ ?_
        split_ifs with hDℋ
        · rcases Finset.mem_Icc.mp hj with ⟨hmj, hjn⟩
          have hDj : D.card = j := (Finset.mem_powersetCard.mp hD).2
          have hDm : m ≤ D.card := hDj ▸ hmj
          have hDn : D.card ≤ n k := hDj ▸ hjn
          have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (hm1.trans hDm)
          have hDN : D.card < N k := hDn.trans_lt (hn k).2
          have hlog_D_pos : 0 < Real.log ((N k : ℝ) / (D.card : ℝ)) :=
            Real.log_pos ((one_lt_div hD_pos).mpr (by exact_mod_cast hDN))
          have hlog_D_ge : M_req ≤ Real.log ((N k : ℝ) / (D.card : ℝ)) :=
            hlogM.trans (Real.log_le_log (div_pos hN_pos hn_pos)
              (div_le_div_of_nonneg_left hN_pos.le hD_pos (by exact_mod_cast hDn)))
          have hcut_low := rank1_nullExpectedOddCut_ge_on_active_family hm (W k)
            hδm_bounds.1 hδm_bounds.2 hwMin hN0 (hn k) h2nN hRank_ge1 zero_lt_one
            hC_bound hDm hDn (Finset.mem_filter.mp hDℋ).2.2
          have hmin_ge_M :
              cm * M_req ≤
                min (cm * Real.log ((N k : ℝ) / (D.card : ℝ)))
                  (min (cm * (n k : ℝ) ^ (α₀ / 2))
                    (cm * ((n k : ℝ) ^ ((2 * (m : ℝ) - 1) * (α₀ / 2) -
                      (m : ℝ) / ((m : ℝ) + 1)) / (Real.exp 2 * 1)))) := by
            refine le_min (mul_le_mul_of_nonneg_left hlog_D_ge hcm_pos.le)
              (le_min (mul_le_mul_of_nonneg_left hnhalf hcm_pos.le) ?_)
            refine mul_le_mul_of_nonneg_left ?_ hcm_pos.le
            rw [mul_one, le_div_iff₀ (Real.exp_pos 2)]
            dsimp only [Function.comp_apply] at hnthrid
            linarith [mul_comm (Real.exp 2) M_req]
          have hcut_ge :
              cm * M_req * ((D.card : ℝ) * Real.log ((N k : ℝ) / (D.card : ℝ))) ≤
                nullExpectedOddCut (p k) D :=
            (mul_le_mul_of_nonneg_right hmin_ge_M
              (mul_nonneg hD_pos.le hlog_D_pos.le)).trans hcut_low
          have hcut_pos : 0 < nullExpectedOddCut (p k) D :=
            lt_of_lt_of_le (by positivity) hcut_ge
          have hch := nullMeasure_real_abs_oddCutEdgeCount_div_sub_one_gt_le (p k) D
            hcut_pos hδ'0 hδ'1
          have hexp_bound :
              2 * (j : ℝ) * Real.log ((N k : ℝ) / (j : ℝ)) ≤
                min (klRate δ') (klRate (-δ')) * nullExpectedOddCut (p k) D := by
            rw [← hDj]
            have hcancel : min (klRate δ') (klRate (-δ')) * (cm * M_req) = 2 := by
              dsimp only [M_req]; field_simp [hkl_pos.ne', hcm_pos.ne']
            calc
              2 * (D.card : ℝ) * Real.log ((N k : ℝ) / (D.card : ℝ))
                = (min (klRate δ') (klRate (-δ')) * (cm * M_req)) *
                    ((D.card : ℝ) * Real.log ((N k : ℝ) / (D.card : ℝ))) := by
                    rw [hcancel]; ring
              _ ≤ min (klRate δ') (klRate (-δ')) * nullExpectedOddCut (p k) D := by
                    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcut_ge hkl_pos.le
          have h1 :
              Real.exp (-nullExpectedOddCut (p k) D * klRate δ') ≤
                Real.exp (-2 * (j : ℝ) * Real.log ((N k : ℝ) / (j : ℝ))) :=
            Real.exp_le_exp.mpr
              (by nlinarith [min_le_left (klRate δ') (klRate (-δ')), hcut_pos])
          have h2 :
              Real.exp (-nullExpectedOddCut (p k) D * klRate (-δ')) ≤
                Real.exp (-2 * (j : ℝ) * Real.log ((N k : ℝ) / (j : ℝ))) :=
            Real.exp_le_exp.mpr
              (by nlinarith [min_le_right (klRate δ') (klRate (-δ')), hcut_pos])
          linarith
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
        have h2_le_q : 2 ≤ (2 : ℝ) ^ j := by
          simpa using (pow_le_pow_right₀ (by norm_num) hj1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ j)
        calc
          ((N k).choose j : ℝ) * (2 * (((j : ℝ) / (N k : ℝ)) ^ 2) ^ j)
            ≤ ((N k : ℝ) * Real.exp 1 / (j : ℝ)) ^ j *
                ((2 : ℝ) ^ j * (((j : ℝ) / (N k : ℝ)) ^ 2) ^ j) :=
                mul_le_mul hchoose (mul_le_mul_of_nonneg_right h2_le_q (by positivity))
                  (by positivity) (by positivity)
          _ = (2 * (Real.exp 1 * ((j : ℝ) / (N k : ℝ)))) ^ j := by
                rw [← mul_pow, ← mul_pow]; congr 1
                field_simp [hj_pos.ne', hN_pos.ne']
          _ ≤ (q k) ^ j := by dsimp only [q]; gcongr
    _ ≤ (q k) ^ m / (1 - q k) :=
        geom_sum_Icc_le_of_lt_one (by dsimp only [q]; positivity) (by linarith)

/-- Union bound over inactive small subsets $m \le |D| < n^{1 / (m + 1)}$. -/
lemma rank1_nullMeasure_inactiveSmallSubsets_le {m N n : ℕ} (hm : 1 ≤ m) (hnN : n < N)
    (p : Hyperedge m N → unitInterval) {ε : ℝ} (hε : 0 < ε)
    (hq_lt : Real.exp 1 * ((n : ℝ) / (N : ℝ)) ^ (ε / 3) < 1) :
    (nullMeasure p).real
        (⋃ j ∈ Finset.Icc m n,
          ⋃ D ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
            if D ∉ activeSubsetFamily m N n p ∧
                (D.card : ℝ) < (n : ℝ) ^ (1 / ((m : ℝ) + 1)) then
              {ω | 1 + ε / 3 ≤ adaptiveSubsetScanStat D ω}
            else ∅) ≤
      (Real.exp 1 * ((n : ℝ) / (N : ℝ)) ^ (ε / 3)) ^ m /
        (1 - Real.exp 1 * ((n : ℝ) / (N : ℝ)) ^ (ε / 3)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let q_small : ℝ := Real.exp 1 * ((n : ℝ) / (N : ℝ)) ^ (ε / 3)
  calc
    _ ≤ ∑ j ∈ Finset.Icc m n,
          ∑ D ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
            (nullMeasure p).real
              (if D ∉ activeSubsetFamily m N n p ∧
                  (D.card : ℝ) < (n : ℝ) ^ (1 / ((m : ℝ) + 1)) then
                {ω | 1 + ε / 3 ≤ adaptiveSubsetScanStat D ω}
              else ∅) :=
        (measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ j ∈ Finset.Icc m n,
          ∑ _D ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
            Real.exp (-(1 + ε / 3) * (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ))) := by
        refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun D hD ↦ ?_
        split_ifs with hcond
        · rcases Finset.mem_Icc.mp hj with ⟨hmj, hjn⟩
          have hDj : D.card = j := (Finset.mem_powersetCard.mp hD).2
          have hDm : m ≤ D.card := hDj ▸ hmj
          have hDn : D.card ≤ n := hDj ▸ hjn
          have hDN : D.card < N := hDn.trans_lt hnN
          have hμ_le : nullExpectedEdges p D ≤ regFloorVal m N D / Real.exp 2 := by
            by_contra hgt; push Not at hgt
            exact hcond.1 (Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.subset_univ D), ⟨hDm, hDn⟩,
                Or.inr ⟨hcond.2, hgt⟩⟩)
          simpa [hDj] using
            nullMeasure_real_adaptiveSubsetScanStat_ge_le_exp_of_le_floor p hm hDm hDN hε hμ_le
        · simp only [MeasureTheory.measureReal_empty]; positivity
    _ ≤ ∑ j ∈ Finset.Icc m n, q_small ^ j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rcases Finset.mem_Icc.mp hj with ⟨hmj, hjn⟩
        have hj1 : 1 ≤ j := hm.trans hmj
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
        have hNj_pos : 0 < (N : ℝ) / (j : ℝ) := div_pos hN_pos hj_pos
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]
        have hchoose := choose_le_mul_exp_div_pow N hj1
        have hexp_pow :
            Real.exp (-(1 + ε / 3) * (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ))) =
              (Real.exp (-(1 + ε / 3) * Real.log ((N : ℝ) / (j : ℝ)))) ^ j := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hbase_eq :
            ((N : ℝ) * Real.exp 1 / (j : ℝ)) *
                Real.exp (-(1 + ε / 3) * Real.log ((N : ℝ) / (j : ℝ))) =
              Real.exp 1 * ((j : ℝ) / (N : ℝ)) ^ (ε / 3) := by
          have hsplit :
              -(1 + ε / 3) * Real.log ((N : ℝ) / (j : ℝ)) =
                -Real.log ((N : ℝ) / (j : ℝ)) +
                  (-(ε / 3)) * Real.log ((N : ℝ) / (j : ℝ)) := by ring
          rw [hsplit, Real.exp_add, Real.exp_neg, Real.exp_log hNj_pos]
          have hlog_inv : Real.log ((j : ℝ) / (N : ℝ)) = -Real.log ((N : ℝ) / (j : ℝ)) := by
            rw [← inv_div, Real.log_inv]
          have hrpow :
              Real.exp (-(ε / 3) * Real.log ((N : ℝ) / (j : ℝ))) =
                ((j : ℝ) / (N : ℝ)) ^ (ε / 3) := by
            rw [Real.rpow_def_of_pos (div_pos hj_pos hN_pos), hlog_inv]; congr 1; ring
          rw [hrpow, inv_div]; field_simp [hj_pos.ne', hN_pos.ne']
        have hjn_div : (j : ℝ) / (N : ℝ) ≤ (n : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hjn) hN_pos.le
        have hrpow_le :
            ((j : ℝ) / (N : ℝ)) ^ (ε / 3) ≤ ((n : ℝ) / (N : ℝ)) ^ (ε / 3) :=
          Real.rpow_le_rpow (div_nonneg hj_pos.le hN_pos.le) hjn_div (by positivity)
        calc
          ((N.choose j : ℝ)) *
              Real.exp (-(1 + ε / 3) * (j : ℝ) * Real.log ((N : ℝ) / (j : ℝ)))
            ≤ ((N : ℝ) * Real.exp 1 / (j : ℝ)) ^ j *
                (Real.exp (-(1 + ε / 3) * Real.log ((N : ℝ) / (j : ℝ)))) ^ j := by
                rw [hexp_pow]
                exact mul_le_mul_of_nonneg_right hchoose (pow_nonneg (Real.exp_pos _).le j)
          _ = (((N : ℝ) * Real.exp 1 / (j : ℝ)) *
                Real.exp (-(1 + ε / 3) * Real.log ((N : ℝ) / (j : ℝ)))) ^ j := by
                rw [← mul_pow]
          _ = (Real.exp 1 * ((j : ℝ) / (N : ℝ)) ^ (ε / 3)) ^ j := by rw [hbase_eq]
          _ ≤ q_small ^ j := by
                dsimp only [q_small]
                exact pow_le_pow_left₀ (by positivity)
                  (mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos 1).le) j
    _ ≤ q_small ^ m / (1 - q_small) :=
        geom_sum_Icc_le_of_lt_one (by dsimp only [q_small]; positivity) hq_lt

end AdaptiveNullCutBounds

end Papers.arxiv_2104_04047
