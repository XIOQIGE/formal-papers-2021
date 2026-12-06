module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Ramchandran, Rajarshi Mukherjee, "On
   Ensembling vs Merging: Least Squares and Random Forests under Covariate Shift",
   arXiv:2106.02589, https://arxiv.org/abs/2106.02589. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02589.RandomForestBiasDeterministic

/-!
# Theorems 3 & 5 under Deterministic Equal Cluster Counts (`arXiv:2106.02589`)

Completes the deterministic equal-cluster-count (`n_t = m`, `n = K * m`, `main.tex:368`)
counterparts of Theorems 3 and 5:

* `theorem3_rf_uniform_deterministic`: Theorem 3 (`K = 2`) under `detTrainingDataMeasure 2 m p`.
* `theorem5_multiCluster_bounds_deterministic` &
  `theorem5_multiCluster_contiguous_merged_bounds_deterministic`: Theorem 5 (`K = 2^r`, `r ≥ 1`)
  under `detTrainingDataMeasure (2 ^ r) m p`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_02589

open scoped Papers.arxiv_2106_02589

/-! ### Section 1: Deterministic Equal-Cluster-Count Theorems 3 & 5 -/

section DeterministicTheorems3And5

private lemma det_tendsto_bias_zero_of_rate_bound {f : ℕ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hf0 : ∀ m, 0 ≤ f m) {k_m p_m ε : ℕ → ℝ} (hk : ∀ m, 1 < k_m m)
    (hp_pos : ∀ m, 0 < p_m m) (hp_le : ∀ m, p_m m ≤ 1)
    (hε_lim : Tendsto ε atTop (nhds 0))
    (hbd : ∀ m, 1 ≤ m → f m ≤ C * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4))
    (hp_log : Tendsto (fun m ↦ p_m m * Real.log (k_m m)) atTop atTop) :
    Tendsto f atTop (nhds 0) := by
  have hr := tendsto_rpow_logb_one_sub_three_quarters_zero hk hp_pos hp_le hp_log
  have hupp : Tendsto (fun m ↦ C * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun m ↦ C * (1 + ε m)) atTop (nhds C) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hε_lim).const_mul C
    simpa only [mul_zero] using h1.mul hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
    (Eventually.of_forall hf0) ((eventually_ge_atTop (1 : ℕ)).mono hbd)

private lemma detRfNonemptySquaredBias_nonneg {K m p L : ℕ} (a b : Fin K → ℝ)
    (prob : Fin p → unitInterval) (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ) :
    0 ≤ detRfNonemptySquaredBias K m p L a b prob S W := by
  rw [detRfNonemptySquaredBias_def]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

private lemma detRfSquaredBias_nonneg {K m p L : ℕ} (a b : Fin K → ℝ)
    (prob : Fin p → unitInterval) (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ) :
    0 ≤ detRfSquaredBias K m p L a b prob S W := by
  rw [detRfSquaredBias_def]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

private lemma detRfNonemptySquaredBias_empty_S' {K m p L : ℕ} (a b : Fin K → ℝ)
    (prob : Fin p → unitInterval)
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ) :
    detRfNonemptySquaredBias K m p L a b prob ∅ W = 0 := by
  simp [detRfNonemptySquaredBias_def, linearRegFun_def]

private lemma detRfSquaredBias_empty_S' {K m p L : ℕ} (a b : Fin K → ℝ)
    (prob : Fin p → unitInterval)
    (W : (Fin K × (Fin p → ℝ)) → (Fin (K * m) → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin (K * m) → ℝ) :
    detRfSquaredBias K m p L a b prob ∅ W = 0 := by
  simp [detRfSquaredBias_def, rfForestPrediction_def, linearRegFun_def]

/-- **Theorem 3 under Deterministic Equal Cluster Counts (`n_t = m`, `n = 2 * m`, `main.tex:368,
400--413`)**: establishes (i) Ensemble `(S/8)` and (ii) Merged `(S/4)` bounds for both
non-empty-cell and full squared bias, plus convergence to `0` under `p_m * log k_m → ∞`. -/
theorem theorem3_rf_uniform_deterministic {p : ℕ} {k_m p_m : ℕ → ℝ}
    (hk : ∀ m, 1 < k_m m) (hp_pos : ∀ m, 0 < p_m m)
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ m, ∑ j : Fin p, (prob m j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ m, ∀ j ∈ S, p_m m ≤ (prob m j : ℝ)) :
    (Tendsto (fun m : ℕ ↦ k_m m / ((2 * m : ℕ) : ℝ)) atTop (nhds 0) →
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
        ∀ m, 1 ≤ m →
          detRfNonemptySquaredBias 2 m p (treeDepth (k_m m)) twoClusterA twoClusterB (prob m) S
              (rfUnifEnsembleWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB) ≤
            ((S.card : ℝ) / 8) * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4)) ∧
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
        ∀ m, 1 ≤ m →
          detRfNonemptySquaredBias 2 m p (treeDepth (k_m m)) twoClusterA twoClusterB (prob m) S
              (rfClusterMergedWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB) ≤
            ((S.card : ℝ) / 4) * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4)) ∧
      (Tendsto (fun m ↦ p_m m * Real.log (k_m m)) atTop atTop →
        Tendsto (fun m ↦
          detRfNonemptySquaredBias 2 m p (treeDepth (k_m m)) twoClusterA twoClusterB (prob m) S
            (rfUnifEnsembleWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB))
          atTop (nhds 0) ∧
        Tendsto (fun m ↦
          detRfNonemptySquaredBias 2 m p (treeDepth (k_m m)) twoClusterA twoClusterB (prob m) S
            (rfClusterMergedWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB))
          atTop (nhds 0))) ∧
    (Tendsto (fun m : ℕ ↦ k_m m * Real.log (k_m m) / ((2 * m : ℕ) : ℝ)) atTop (nhds 0) →
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
        ∀ m, 1 ≤ m →
          detRfSquaredBias 2 m p (treeDepth (k_m m)) twoClusterA twoClusterB (prob m) S
              (rfUnifEnsembleWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB) ≤
            ((S.card : ℝ) / 8) * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4)) ∧
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
        ∀ m, 1 ≤ m →
          detRfSquaredBias 2 m p (treeDepth (k_m m)) twoClusterA twoClusterB (prob m) S
              (rfClusterMergedWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB) ≤
            ((S.card : ℝ) / 4) * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4)) ∧
      (Tendsto (fun m ↦ p_m m * Real.log (k_m m)) atTop atTop →
        Tendsto (fun m ↦
          detRfSquaredBias 2 m p (treeDepth (k_m m)) twoClusterA twoClusterB (prob m) S
            (rfUnifEnsembleWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB))
          atTop (nhds 0) ∧
        Tendsto (fun m ↦
          detRfSquaredBias 2 m p (treeDepth (k_m m)) twoClusterA twoClusterB (prob m) S
            (rfClusterMergedWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB))
          atTop (nhds 0))) := by
  let pmin : ℕ → ℝ := fun m ↦ (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(treeDepth (k_m m) : ℤ))
  let E_ens : ∀ m, (Fin (treeDepth (k_m m)) → Fin p) →
      (Fin 2 × (Fin p → ℝ)) → (Fin 2 × (Fin p → ℝ)) → Prop :=
    fun m θ zStar z ↦
      z.1 = zStar.1 ∧ zStar.2 ∈ unifClusterBox (p := p) twoClusterA twoClusterB zStar.1 ∧
        z.2 ∈ unifClusterBox (p := p) twoClusterA twoClusterB zStar.1 ∧
        z.2 ∈ dyadicCell (fun _ ↦ twoClusterA zStar.1) (fun _ ↦ 1 / 2)
          (splitCount θ) zStar.2
  let E_mer : ∀ m, (Fin (treeDepth (k_m m)) → Fin p) →
      (Fin 2 × (Fin p → ℝ)) → (Fin 2 × (Fin p → ℝ)) → Prop :=
    fun m θ zStar z ↦
      z.2 ∈ dyadicCell (fun _ ↦ twoClusterA zStar.1) (fun _ ↦ 1 / 2) (splitCount θ) zStar.2
  have hS_lim : ∀ (f : ℕ → ℝ) (c : ℝ) (_hc : 0 ≤ c),
      (∀ m, 0 ≤ f m) →
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
        ∀ m, 1 ≤ m →
          f m ≤ ((S.card : ℝ) / c) * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4)) →
      Tendsto (fun m ↦ p_m m * Real.log (k_m m)) atTop atTop →
      Tendsto f atTop (nhds 0) := by
    intro f c hc hf0 hbd hp_log
    by_cases hS : S = ∅
    · subst hS
      rcases hbd with ⟨ε, _, _, hle⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
        (Eventually.of_forall hf0) ((eventually_ge_atTop (1 : ℕ)).mono fun m hm ↦ ?_)
      simpa using hle m hm
    · rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨j₀, hj₀⟩
      rcases hbd with ⟨ε, hε_lim, _, hle⟩
      exact det_tendsto_bias_zero_of_rate_bound (by positivity) hf0 hk hp_pos
        (fun m ↦ (hp_le m j₀ hj₀).trans (prob m j₀).2.2) hε_lim hle hp_log
  have hcell_ens : p ≠ 0 → ∀ m, ∀ zStar : Fin 2 × (Fin p → ℝ),
      (∀ k : Fin p, zStar.2 k ∈ Set.Ioo (twoClusterA zStar.1) (twoClusterB zStar.1)) →
      (∀ θ D i, rfUnifEnsembleWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB
        zStar D θ i = rfIndicatorCellWeight (E_ens m θ zStar) D i) ∧
      (∀ θ, MeasurableSet {z | E_ens m θ zStar z}) ∧
      (∀ θ, pmin m ≤ (clusterPointMeasure 2 p twoClusterA twoClusterB).real
        {z | E_ens m θ zStar z}) ∧
      (∀ j ∈ S, ∀ θ,
        ∫ z, Set.indicator {z | E_ens m θ zStar z} (fun z ↦ |z.2 j - zStar.2 j|) z
            ∂(clusterPointMeasure 2 p twoClusterA twoClusterB) ≤
          (clusterPointMeasure 2 p twoClusterA twoClusterB).real {z | E_ens m θ zStar z} *
            (1 / 4) * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) ∧
      (∀ j ∈ S, ∀ θ z, E_ens m θ zStar z →
        |z.2 j - zStar.2 j| ≤ 2 * (1 / 4) * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) :=
    fun hp0 m zStar hzStar ↦ by
      have hdisj := pairwise_disjoint_twoClusterBox (Nat.pos_of_ne_zero hp0)
      have hcb := ensemble_cell_bounds (n := 2 * m) (L := treeDepth (k_m m))
        (a := twoClusterA) (b := twoClusterB) (ω := 1 / 2) (by norm_num) twoCluster_width S
        (rfUnifEnsembleWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB)
        (fun z hz D θ i ↦ by
          have hzbox : z.2 ∈ unifClusterBox (p := p) twoClusterA twoClusterB z.1 := by
            rw [unifClusterBox_def, Set.mem_univ_pi]
            exact fun k ↦ Set.Ioo_subset_Ioc_self (hz k)
          exact rfUnifEnsembleWeight_eq_gated hdisj hzbox D θ i) zStar hzStar
      rw [show ((1 / 2 : ℝ) / 2) = 1 / 4 by norm_num] at hcb
      exact hcb
  refine ⟨fun hlim ↦ ?_, fun hlim ↦ ?_⟩
  · have hE : ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
        ∀ m, 1 ≤ m →
          detRfNonemptySquaredBias 2 m p (treeDepth (k_m m)) twoClusterA twoClusterB (prob m) S
              (rfUnifEnsembleWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB) ≤
            ((S.card : ℝ) / 8) * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) := by
      by_cases hp0 : p = 0
      · subst hp0; have hS : S = ∅ := Finset.eq_empty_of_isEmpty S; subst hS
        refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun _ ↦ le_rfl, fun m _ ↦ ?_⟩
        rw [detRfNonemptySquaredBias_empty_S']; simp
      · have hdisj := pairwise_disjoint_twoClusterBox (Nat.pos_of_ne_zero hp0)
        have hbase := detRfNonempty_asymptotic_of_cell (K := 2) (p := p) twoCluster_lt
          (pmin := pmin) (c_p := 1 / 2) (Cw := 1 / 4) (by norm_num) (by norm_num) hk hp_pos
          (fun m ↦ by dsimp only [pmin]; norm_num) hlim prob hprob S hp_le
          (fun m ↦ rfUnifEnsembleWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB)
          E_ens (fun m θ i ↦ measurable_rfUnifEnsembleWeight twoClusterA twoClusterB θ i)
          (fun m θ zStar D i ↦ bdd_rfUnifEnsembleWeight_of_disjoint hdisj θ zStar D i)
          (hcell_ens hp0)
        rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
        refine ⟨ε, hε_lim, hε_nn, fun m hm ↦ (hbd m hm).trans ?_⟩
        have hS_nn : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
        have h1ε : 0 ≤ 1 + ε m := by linarith [hε_nn m]
        have hrpow : 0 ≤ k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) :=
          (Real.rpow_pos_of_pos (zero_lt_one.trans (hk m)) _).le
        calc
          (S.card : ℝ) * (1 / 4) ^ 2 * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4)
              ≤ (S.card : ℝ) * (1 / 8) * (1 + ε m) *
                  k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) := by gcongr; norm_num
          _ = ((S.card : ℝ) / 8) * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) := by ring
    have hM : ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
        ∀ m, 1 ≤ m →
          detRfNonemptySquaredBias 2 m p (treeDepth (k_m m)) twoClusterA twoClusterB (prob m) S
              (rfClusterMergedWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB) ≤
            ((S.card : ℝ) / 4) * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) := by
      have hbase := detRfNonempty_asymptotic_of_cell (K := 2) (p := p) twoCluster_lt
        (pmin := pmin) (c_p := 1 / 2) (Cw := 1 / 2) (by norm_num) (by norm_num) hk hp_pos
        (fun m ↦ by dsimp only [pmin]; norm_num) hlim prob hprob S hp_le
        (fun m ↦ rfClusterMergedWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB)
        E_mer (fun m θ i ↦ measurable_rfClusterMergedWeight twoClusterA twoClusterB θ i)
        (fun m θ zStar D i ↦ by rw [rfClusterMergedWeight_def]; exact bdd_rfMergedWeight _ _ i)
        (fun m zStar hzStar ↦ withinCluster_merged_cell_bounds (K := 2) (n := 2 * m) (p := p)
          (L := treeDepth (k_m m)) (a := twoClusterA) (b := twoClusterB) (ω := 1 / 2)
          (by norm_num) twoCluster_width S zStar hzStar)
      rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
      exact ⟨ε, hε_lim, hε_nn, fun m hm ↦ (hbd m hm).trans_eq (by ring)⟩
    refine ⟨hE, hM, fun hp_log ↦ ⟨?_, ?_⟩⟩
    · exact hS_lim _ 8 (by norm_num) (fun _ ↦ detRfNonemptySquaredBias_nonneg _ _ _ _ _) hE hp_log
    · exact hS_lim _ 4 (by norm_num) (fun _ ↦ detRfNonemptySquaredBias_nonneg _ _ _ _ _) hM hp_log
  · have hE : ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
        ∀ m, 1 ≤ m →
          detRfSquaredBias 2 m p (treeDepth (k_m m)) twoClusterA twoClusterB (prob m) S
              (rfUnifEnsembleWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB) ≤
            ((S.card : ℝ) / 8) * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) := by
      by_cases hp0 : p = 0
      · subst hp0; have hS : S = ∅ := Finset.eq_empty_of_isEmpty S; subst hS
        refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun _ ↦ le_rfl, fun m _ ↦ ?_⟩
        rw [detRfSquaredBias_empty_S']; simp
      · have hdisj := pairwise_disjoint_twoClusterBox (Nat.pos_of_ne_zero hp0)
        have hbase := detRfSquaredBias_asymptotic_of_cell (K := 2) (p := p) twoCluster_lt
          (pmin := pmin) (c_p := 1 / 2) (Cw := 1 / 4) (by norm_num) (by norm_num) hk hp_pos
          (fun m ↦ by dsimp only [pmin]; norm_num) hlim prob hprob S hp_le
          (fun m ↦ rfUnifEnsembleWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB)
          E_ens (fun m θ i ↦ measurable_rfUnifEnsembleWeight twoClusterA twoClusterB θ i)
          (fun m θ zStar D i ↦ bdd_rfUnifEnsembleWeight_of_disjoint hdisj θ zStar D i)
          (hcell_ens hp0)
        rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
        refine ⟨ε, hε_lim, hε_nn, fun m hm ↦ (hbd m hm).trans ?_⟩
        have hS_nn : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
        have h1ε : 0 ≤ 1 + ε m := by linarith [hε_nn m]
        have hrpow : 0 ≤ k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) :=
          (Real.rpow_pos_of_pos (zero_lt_one.trans (hk m)) _).le
        calc
          (S.card : ℝ) * (1 / 4) ^ 2 * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4)
              ≤ (S.card : ℝ) * (1 / 8) * (1 + ε m) *
                  k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) := by gcongr; norm_num
          _ = ((S.card : ℝ) / 8) * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) := by ring
    have hM : ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
        ∀ m, 1 ≤ m →
          detRfSquaredBias 2 m p (treeDepth (k_m m)) twoClusterA twoClusterB (prob m) S
              (rfClusterMergedWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB) ≤
            ((S.card : ℝ) / 4) * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) := by
      have hbase := detRfSquaredBias_asymptotic_of_cell (K := 2) (p := p) twoCluster_lt
        (pmin := pmin) (c_p := 1 / 2) (Cw := 1 / 2) (by norm_num) (by norm_num) hk hp_pos
        (fun m ↦ by dsimp only [pmin]; norm_num) hlim prob hprob S hp_le
        (fun m ↦ rfClusterMergedWeight 2 (2 * m) p (treeDepth (k_m m)) twoClusterA twoClusterB)
        E_mer (fun m θ i ↦ measurable_rfClusterMergedWeight twoClusterA twoClusterB θ i)
        (fun m θ zStar D i ↦ by rw [rfClusterMergedWeight_def]; exact bdd_rfMergedWeight _ _ i)
        (fun m zStar hzStar ↦ withinCluster_merged_cell_bounds (K := 2) (n := 2 * m) (p := p)
          (L := treeDepth (k_m m)) (a := twoClusterA) (b := twoClusterB) (ω := 1 / 2)
          (by norm_num) twoCluster_width S zStar hzStar)
      rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
      exact ⟨ε, hε_lim, hε_nn, fun m hm ↦ (hbd m hm).trans_eq (by ring)⟩
    refine ⟨hE, hM, fun hp_log ↦ ⟨?_, ?_⟩⟩
    · exact hS_lim _ 8 (by norm_num) (fun _ ↦ detRfSquaredBias_nonneg _ _ _ _ _) hE hp_log
    · exact hS_lim _ 4 (by norm_num) (fun _ ↦ detRfSquaredBias_nonneg _ _ _ _ _) hM hp_log

/-- **Theorem 5 under Deterministic Equal Cluster Counts (`n_t = m`, `n = K * m`, `main.tex:368,
1138--1152`)**: establishes both (i) Ensemble `(K / 4) * ω ^ 2 * S * k_m^(...)` and (ii) Merged
`4 ^ (r - 1) * ω ^ 2 * S * k_m^(...)` bounds for non-empty-cell and full squared bias for all
`K = 2^r` (`r ≥ 1`) and `ω > 0`. -/
theorem theorem5_multiCluster_bounds_deterministic {r : ℕ} (hr : 1 ≤ r) {p : ℕ}
    {a b : Fin (2 ^ r) → ℝ} {ω : ℝ} (hω : 0 < ω) (hwidth : ∀ t : Fin (2 ^ r), b t - a t = ω)
    {k_m p_m : ℕ → ℝ} (hk : ∀ m, 1 < k_m m) (hp_pos : ∀ m, 0 < p_m m)
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ m, ∑ j : Fin p, (prob m j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ m, ∀ j ∈ S, p_m m ≤ (prob m j : ℝ)) :
    let K := 2 ^ r
    (Tendsto (fun m : ℕ ↦ k_m m / ((K * m : ℕ) : ℝ)) atTop (nhds 0) →
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
        ∀ m, 1 ≤ m →
          detRfNonemptySquaredBias K m p (treeDepth (k_m m)) a b (prob m) S
              (rfClusterGatedEnsembleWeight K (K * m) p (treeDepth (k_m m)) a b) ≤
            ((K : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
              k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) * (1 + ε m)) ∧
      (Pairwise (fun s t : Fin K ↦
          Disjoint (unifClusterBox (p := p) a b s) (unifClusterBox a b t)) →
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
          ∀ m, 1 ≤ m →
            detRfNonemptySquaredBias K m p (treeDepth (k_m m)) a b (prob m) S
                (rfUnifEnsembleWeight K (K * m) p (treeDepth (k_m m)) a b) ≤
              ((K : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
                k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) * (1 + ε m)) ∧
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
        ∀ m, 1 ≤ m →
          detRfNonemptySquaredBias K m p (treeDepth (k_m m)) a b (prob m) S
              (rfClusterMergedWeight K (K * m) p (treeDepth (k_m m)) a b) ≤
            (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 * (S.card : ℝ) *
              k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) * (1 + ε m))) ∧
    (Tendsto (fun m : ℕ ↦ k_m m * Real.log (k_m m) / ((K * m : ℕ) : ℝ)) atTop (nhds 0) →
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
        ∀ m, 1 ≤ m →
          detRfSquaredBias K m p (treeDepth (k_m m)) a b (prob m) S
              (rfClusterGatedEnsembleWeight K (K * m) p (treeDepth (k_m m)) a b) ≤
            ((K : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
              k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) * (1 + ε m)) ∧
      (Pairwise (fun s t : Fin K ↦
          Disjoint (unifClusterBox (p := p) a b s) (unifClusterBox a b t)) →
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
          ∀ m, 1 ≤ m →
            detRfSquaredBias K m p (treeDepth (k_m m)) a b (prob m) S
                (rfUnifEnsembleWeight K (K * m) p (treeDepth (k_m m)) a b) ≤
              ((K : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
                k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) * (1 + ε m)) ∧
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
        ∀ m, 1 ≤ m →
          detRfSquaredBias K m p (treeDepth (k_m m)) a b (prob m) S
              (rfClusterMergedWeight K (K * m) p (treeDepth (k_m m)) a b) ≤
            (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 * (S.card : ℝ) *
              k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) * (1 + ε m))) := by
  intro K
  have : NeZero K := ⟨pow_ne_zero r two_ne_zero⟩
  have hab : ∀ t : Fin K, a t < b t := fun t ↦ by linarith [hwidth t]
  have h2r : 2 ≤ K := Nat.le_self_pow (by omega) 2
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ ((r : ℤ) - 1) := one_le_zpow₀ (by norm_num) (by omega)
  let pmin : ℕ → ℝ := fun m ↦ (K : ℝ)⁻¹ * (2 : ℝ) ^ (-(treeDepth (k_m m) : ℤ))
  let E_ens : ∀ m, (Fin (treeDepth (k_m m)) → Fin p) →
      (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop :=
    fun m θ zStar z ↦
      z.1 = zStar.1 ∧ zStar.2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
        z.2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
        z.2 ∈ dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ ω) (splitCount θ) zStar.2
  let E_mer : ∀ m, (Fin (treeDepth (k_m m)) → Fin p) →
      (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop :=
    fun m θ zStar z ↦ z.2 ∈ dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ ω) (splitCount θ) zStar.2
  have hens_lift : ∀ {ε : ℕ → ℝ} {m : ℕ} {val : ℝ}, 0 ≤ ε m →
      val ≤ (S.card : ℝ) * (ω / 2) ^ 2 * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) →
      val ≤ ((K : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
        k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) * (1 + ε m) := fun {ε m val} hε hval ↦ by
    refine hval.trans ?_
    have hS_nn : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have h1ε : 0 ≤ 1 + ε m := by linarith
    have hrpow : 0 ≤ k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) :=
      (Real.rpow_pos_of_pos (zero_lt_one.trans (hk m)) _).le
    have hC_le : (ω / 2) ^ 2 ≤ ((K : ℝ) / 4) * ω ^ 2 := by
      rw [show (ω / 2) ^ 2 = (1 / 4 : ℝ) * ω ^ 2 by ring]; gcongr
    calc
      (S.card : ℝ) * (ω / 2) ^ 2 * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4)
          ≤ (S.card : ℝ) * (((K : ℝ) / 4) * ω ^ 2) * (1 + ε m) *
              k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) := by gcongr
      _ = ((K : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
            k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) * (1 + ε m) := by ring
  have hmer_lift : ∀ {ε : ℕ → ℝ} {m : ℕ} {val : ℝ}, 0 ≤ ε m →
      val ≤ (S.card : ℝ) * ω ^ 2 * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) →
      val ≤ (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 * (S.card : ℝ) *
        k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) * (1 + ε m) := fun {ε m val} hε hval ↦ by
    refine hval.trans ?_
    have hS_nn : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have h1ε : 0 ≤ 1 + ε m := by linarith
    have hrpow : 0 ≤ k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) :=
      (Real.rpow_pos_of_pos (zero_lt_one.trans (hk m)) _).le
    have hC_le : ω ^ 2 ≤ (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 := by
      calc ω ^ 2 = 1 * ω ^ 2 := (one_mul _).symm
        _ ≤ (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ω)
    calc
      (S.card : ℝ) * ω ^ 2 * (1 + ε m) * k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4)
          ≤ (S.card : ℝ) * ((4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2) * (1 + ε m) *
              k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) := by gcongr
      _ = (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 * (S.card : ℝ) *
            k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) * (1 + ε m) := by ring
  refine ⟨fun hlim ↦ ?_, fun hlim ↦ ?_⟩
  · have hg := detRfNonempty_asymptotic_of_cell (K := K) (p := p) hab
      (pmin := pmin) (c_p := (K : ℝ)⁻¹) (Cw := ω / 2) (by positivity) (by positivity) hk hp_pos
      (fun m ↦ by dsimp only [pmin]; rfl) hlim prob hprob S hp_le
      (fun m ↦ rfClusterGatedEnsembleWeight K (K * m) p (treeDepth (k_m m)) a b) E_ens
      (fun m θ i ↦ measurable_rfClusterGatedEnsembleWeight a b θ i)
      (fun m θ zStar D i ↦ bdd_rfClusterGatedEnsembleWeight a b θ zStar D i)
      (fun m zStar hzStar ↦ ensemble_cell_bounds (n := K * m) (L := treeDepth (k_m m))
        hω hwidth S (rfClusterGatedEnsembleWeight K (K * m) p (treeDepth (k_m m)) a b)
        (fun _ _ _ _ _ ↦ rfl) zStar hzStar)
    rcases hg with ⟨εg, hεg_lim, hεg_nn, hbdg⟩
    have hm := detRfNonempty_asymptotic_of_cell (K := K) (p := p) hab
      (pmin := pmin) (c_p := (K : ℝ)⁻¹) (Cw := ω) (by positivity) hω hk hp_pos
      (fun m ↦ by dsimp only [pmin]; rfl) hlim prob hprob S hp_le
      (fun m ↦ rfClusterMergedWeight K (K * m) p (treeDepth (k_m m)) a b) E_mer
      (fun m θ i ↦ measurable_rfClusterMergedWeight a b θ i)
      (fun m θ zStar D i ↦ by rw [rfClusterMergedWeight_def]; exact bdd_rfMergedWeight _ _ i)
      (fun m zStar hzStar ↦ withinCluster_merged_cell_bounds (K := K) (n := K * m) (p := p)
        (L := treeDepth (k_m m)) (a := a) (b := b) hω hwidth S zStar hzStar)
    rcases hm with ⟨εm, hεm_lim, hεm_nn, hbdm⟩
    refine ⟨⟨εg, hεg_lim, hεg_nn, fun m hm1 ↦ hens_lift (hεg_nn m) (hbdg m hm1)⟩,
      fun hdisj ↦ ?_,
      ⟨εm, hεm_lim, hεm_nn, fun m hm1 ↦ hmer_lift (hεm_nn m) (hbdm m hm1)⟩⟩
    have hu := detRfNonempty_asymptotic_of_cell (K := K) (p := p) hab
      (pmin := pmin) (c_p := (K : ℝ)⁻¹) (Cw := ω / 2) (by positivity) (by positivity) hk hp_pos
      (fun m ↦ by dsimp only [pmin]; rfl) hlim prob hprob S hp_le
      (fun m ↦ rfUnifEnsembleWeight K (K * m) p (treeDepth (k_m m)) a b) E_ens
      (fun m θ i ↦ measurable_rfUnifEnsembleWeight a b θ i)
      (fun m θ zStar D i ↦ bdd_rfUnifEnsembleWeight_of_disjoint hdisj θ zStar D i)
      (fun m zStar hzStar ↦ ensemble_cell_bounds (n := K * m) (L := treeDepth (k_m m))
        hω hwidth S (rfUnifEnsembleWeight K (K * m) p (treeDepth (k_m m)) a b)
        (fun z hz D θ i ↦ by
          have hzbox : z.2 ∈ unifClusterBox (p := p) a b z.1 := by
            rw [unifClusterBox_def, Set.mem_univ_pi]; exact fun k ↦ Set.Ioo_subset_Ioc_self (hz k)
          exact rfUnifEnsembleWeight_eq_gated hdisj hzbox D θ i)
        zStar hzStar)
    rcases hu with ⟨εu, hεu_lim, hεu_nn, hbdu⟩
    exact ⟨εu, hεu_lim, hεu_nn, fun m hm1 ↦ hens_lift (hεu_nn m) (hbdu m hm1)⟩
  · have hg := detRfSquaredBias_asymptotic_of_cell (K := K) (p := p) hab
      (pmin := pmin) (c_p := (K : ℝ)⁻¹) (Cw := ω / 2) (by positivity) (by positivity) hk hp_pos
      (fun m ↦ by dsimp only [pmin]; rfl) hlim prob hprob S hp_le
      (fun m ↦ rfClusterGatedEnsembleWeight K (K * m) p (treeDepth (k_m m)) a b) E_ens
      (fun m θ i ↦ measurable_rfClusterGatedEnsembleWeight a b θ i)
      (fun m θ zStar D i ↦ bdd_rfClusterGatedEnsembleWeight a b θ zStar D i)
      (fun m zStar hzStar ↦ ensemble_cell_bounds (n := K * m) (L := treeDepth (k_m m))
        hω hwidth S (rfClusterGatedEnsembleWeight K (K * m) p (treeDepth (k_m m)) a b)
        (fun _ _ _ _ _ ↦ rfl) zStar hzStar)
    rcases hg with ⟨εg, hεg_lim, hεg_nn, hbdg⟩
    have hm := detRfSquaredBias_asymptotic_of_cell (K := K) (p := p) hab
      (pmin := pmin) (c_p := (K : ℝ)⁻¹) (Cw := ω) (by positivity) hω hk hp_pos
      (fun m ↦ by dsimp only [pmin]; rfl) hlim prob hprob S hp_le
      (fun m ↦ rfClusterMergedWeight K (K * m) p (treeDepth (k_m m)) a b) E_mer
      (fun m θ i ↦ measurable_rfClusterMergedWeight a b θ i)
      (fun m θ zStar D i ↦ by rw [rfClusterMergedWeight_def]; exact bdd_rfMergedWeight _ _ i)
      (fun m zStar hzStar ↦ withinCluster_merged_cell_bounds (K := K) (n := K * m) (p := p)
        (L := treeDepth (k_m m)) (a := a) (b := b) hω hwidth S zStar hzStar)
    rcases hm with ⟨εm, hεm_lim, hεm_nn, hbdm⟩
    refine ⟨⟨εg, hεg_lim, hεg_nn, fun m hm1 ↦ hens_lift (hεg_nn m) (hbdg m hm1)⟩,
      fun hdisj ↦ ?_,
      ⟨εm, hεm_lim, hεm_nn, fun m hm1 ↦ hmer_lift (hεm_nn m) (hbdm m hm1)⟩⟩
    have hu := detRfSquaredBias_asymptotic_of_cell (K := K) (p := p) hab
      (pmin := pmin) (c_p := (K : ℝ)⁻¹) (Cw := ω / 2) (by positivity) (by positivity) hk hp_pos
      (fun m ↦ by dsimp only [pmin]; rfl) hlim prob hprob S hp_le
      (fun m ↦ rfUnifEnsembleWeight K (K * m) p (treeDepth (k_m m)) a b) E_ens
      (fun m θ i ↦ measurable_rfUnifEnsembleWeight a b θ i)
      (fun m θ zStar D i ↦ bdd_rfUnifEnsembleWeight_of_disjoint hdisj θ zStar D i)
      (fun m zStar hzStar ↦ ensemble_cell_bounds (n := K * m) (L := treeDepth (k_m m))
        hω hwidth S (rfUnifEnsembleWeight K (K * m) p (treeDepth (k_m m)) a b)
        (fun z hz D θ i ↦ by
          have hzbox : z.2 ∈ unifClusterBox (p := p) a b z.1 := by
            rw [unifClusterBox_def, Set.mem_univ_pi]; exact fun k ↦ Set.Ioo_subset_Ioc_self (hz k)
          exact rfUnifEnsembleWeight_eq_gated hdisj hzbox D θ i)
        zStar hzStar)
    rcases hu with ⟨εu, hεu_lim, hεu_nn, hbdu⟩
    exact ⟨εu, hεu_lim, hεu_nn, fun m hm1 ↦ hens_lift (hεu_nn m) (hbdu m hm1)⟩

/-- **Theorem 5(ii) on contiguous clusters `[a₀, a₀ + K * ω]` under Deterministic Equal Cluster
Counts (`n_t = m`, `n = K * m`)**: ambient Merged forest `rfSpanMergedWeight` achieves the exact
`4 ^ (r - 1) * ω ^ 2 * S * k_m^(...) * (1 + ε m)` upper bound for both non-empty-cell and full
squared bias. -/
theorem theorem5_multiCluster_contiguous_merged_bounds_deterministic {r p : ℕ} (hr : 1 ≤ r)
    (a₀ ω : ℝ) (hω : 0 < ω) {k_m p_m : ℕ → ℝ} (hk : ∀ m, 1 < k_m m)
    (hp_pos : ∀ m, 0 < p_m m) (prob : ℕ → Fin p → unitInterval)
    (hprob : ∀ m, ∑ j : Fin p, (prob m j : ℝ) = 1) (S : Finset (Fin p))
    (hp_le : ∀ m, ∀ j ∈ S, p_m m ≤ (prob m j : ℝ)) :
    let K := 2 ^ r
    let a : Fin K → ℝ := fun t ↦ a₀ + (t : ℝ) * ω
    let b : Fin K → ℝ := fun t ↦ a₀ + ((t : ℝ) + 1) * ω
    (Tendsto (fun m : ℕ ↦ k_m m / ((K * m : ℕ) : ℝ)) atTop (nhds 0) →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
        ∀ m, 1 ≤ m →
          detRfNonemptySquaredBias K m p (treeDepth (k_m m)) a b (prob m) S
              (rfSpanMergedWeight K (K * m) p (treeDepth (k_m m)) a₀ ((K : ℝ) * ω)) ≤
            (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 * (S.card : ℝ) *
              k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) * (1 + ε m)) ∧
    (Tendsto (fun m : ℕ ↦ k_m m * Real.log (k_m m) / ((K * m : ℕ) : ℝ)) atTop (nhds 0) →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ m, 0 ≤ ε m) ∧
        ∀ m, 1 ≤ m →
          detRfSquaredBias K m p (treeDepth (k_m m)) a b (prob m) S
              (rfSpanMergedWeight K (K * m) p (treeDepth (k_m m)) a₀ ((K : ℝ) * ω)) ≤
            (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 * (S.card : ℝ) *
              k_m m ^ Real.logb 2 (1 - 3 * p_m m / 4) * (1 + ε m)) := by
  intro K a b
  have : NeZero K := ⟨pow_ne_zero r two_ne_zero⟩
  have hab : ∀ t : Fin K, a t < b t := fun t ↦ by dsimp only [a, b]; linarith
  let pmin : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ (-(treeDepth (k_m m) : ℤ))
  let Cw : ℝ := (2 : ℝ) ^ ((r : ℤ) - 1) * ω
  have hCw_pos : 0 < Cw := by positivity
  have hCw_sq : Cw ^ 2 = (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 := by
    dsimp only [Cw]
    rw [mul_pow, ← zpow_natCast, ← zpow_mul,
      show ((r : ℤ) - 1) * ((2 : ℕ) : ℤ) = (2 : ℤ) * ((r : ℤ) - 1) by ring, zpow_mul,
      show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  let E : ∀ m, (Fin (treeDepth (k_m m)) → Fin p) →
      (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop :=
    fun m θ zStar z ↦
      z.2 ∈ dyadicCell (fun _ ↦ a₀) (fun _ ↦ (K : ℝ) * ω) (splitCount θ) zStar.2
  refine ⟨fun hlim ↦ ?_, fun hlim ↦ ?_⟩
  · have hbase := detRfNonempty_asymptotic_of_cell (K := K) (p := p) hab
      (pmin := pmin) (c_p := 1) (Cw := Cw) one_pos hCw_pos hk hp_pos
      (fun m ↦ by dsimp only [pmin]; rw [one_mul]) hlim prob hprob S hp_le
      (fun m ↦ rfSpanMergedWeight K (K * m) p (treeDepth (k_m m)) a₀ ((K : ℝ) * ω)) E
      (fun m θ i ↦ measurable_rfSpanMergedWeight a₀ ((K : ℝ) * ω) θ i)
      (fun m θ zStar D i ↦ by rw [rfSpanMergedWeight_def]; exact bdd_rfMergedWeight _ _ i)
      (fun m zStar hzStar ↦
        contiguousSpan_merged_cell_bounds (n := K * m) hr a₀ ω hω S zStar hzStar)
    rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
    exact ⟨ε, hε_lim, hε_nn, fun m hm1 ↦ (hbd m hm1).trans_eq (by rw [hCw_sq]; ring)⟩
  · have hbase := detRfSquaredBias_asymptotic_of_cell (K := K) (p := p) hab
      (pmin := pmin) (c_p := 1) (Cw := Cw) one_pos hCw_pos hk hp_pos
      (fun m ↦ by dsimp only [pmin]; rw [one_mul]) hlim prob hprob S hp_le
      (fun m ↦ rfSpanMergedWeight K (K * m) p (treeDepth (k_m m)) a₀ ((K : ℝ) * ω)) E
      (fun m θ i ↦ measurable_rfSpanMergedWeight a₀ ((K : ℝ) * ω) θ i)
      (fun m θ zStar D i ↦ by rw [rfSpanMergedWeight_def]; exact bdd_rfMergedWeight _ _ i)
      (fun m zStar hzStar ↦
        contiguousSpan_merged_cell_bounds (n := K * m) hr a₀ ω hω S zStar hzStar)
    rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
    exact ⟨ε, hε_lim, hε_nn, fun m hm1 ↦ (hbd m hm1).trans_eq (by rw [hCw_sq]; ring)⟩

end DeterministicTheorems3And5

end Papers.arxiv_2106_02589
